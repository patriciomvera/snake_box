import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 15838806124) (lf 57349)) (node (lf 26941189349415) (lf 1144021519816441908) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101532530700077023300) (lf 9150548925446248644652) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 139652204838996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3375437) (lf 96766553096206) (lf 1155085)) (node (lf 12148170899) (lf 13691805772) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 9150593962542034059310) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 138005084962932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 108861718052886) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 1144031961552699459) (lf 3825655861) (lf 3825655861)) (node (lf 16711950537) (lf 7379562420672666271798) (lf 16711950537) (lf 16711950537)) (node (lf 68727597867061) (lf 828753601303609382) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1026915284114751620) (lf 11543273516) (lf 8781587024572645507120) (lf 1026915284114751620)) (node (lf 8523341871) (lf 131951865233436) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 9298167925027583557696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 828740405889007630) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 1597587) (lf 3457321) (lf 6789140486433576091660) (lf 1597587)) (node (lf 131403519221931) (lf 1135007172595253302) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399305) (lf 7084369475098456277038) (lf 14027399305) (lf 14027399305)) (node (lf 9150666052579048063176) (lf 9298122900026426048596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828891447050372) (lf 3408215) (lf 130851414065166) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 1144026463994478659) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 7379562419573154644020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 1130517865075179532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117659959222406) (lf 3441023) (lf 7305739405685070168100) (lf 117659959222406)) (node (lf 991289) (lf 1135039060579942512) (lf 991289) (lf 991289)) (node (lf 1810635) (lf 9298077847537477845046) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 1130533261190987832) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825524773) (lf 1144021519279570988) (lf 8560226100085774745656) (lf 3825524773)) (node (lf 12953575609) (lf 8264925065921484406828) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 136352864600136) (lf 1925351) (lf 1925351)) (node (lf 2056435) (lf 792716006916489238) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 8560181039900245147660) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 1080969471201927232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 109962840309806) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 9150666047623862812768) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5436219407) (lf 3514795) (lf 108861583835156) (lf 5436219407)) (node (lf 31339772796967) (lf 16912769148) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295802005) (lf 7822338320538517733428) (lf 14295802005) (lf 14295802005)) (node (lf 13577312605488242360368) (lf 10403037198) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10537312397) (lf 900805692213452828) (lf 9003056033251550101540) (lf 10537312397)) (node (lf 1007679) (lf 9297933718055750565916) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 9298122883533751631926) (lf 6510321693) (lf 6510321693)) (node (lf 69827109511223) (lf 16845946950) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15772000427) (lf 1008913530592428078) (lf 8707908152260916215888) (lf 15772000427)) (node (lf 46734412128261) (lf 9297978762848117375020) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 116561923440716) (lf 7852564517) (lf 7852564517)) (node (lf 115457101795695841518534718) (lf 1044926382142717990) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 82472901722126) (lf 13355901063)) (node (lf 7583834161) (lf 954873085252239432) (lf 7583834161) (lf 7583834161)) (node (lf 8117504253868195217548) (lf 131953073193006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 90170356465700) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1946329107) (lf 3285391) (lf 9076545764274534137878) (lf 1946329107)) (node (lf 101717107859607) (lf 1135023665269669972) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 9371900851529957670964) (lf 14430036119) (lf 14430036119)) (node (lf 1085498367650955440) (lf 828747553654112278) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 352291) (lf 1135014318951071772) (lf 127554489745446) (lf 352291)) (node (lf 8389140541) (lf 9150404801462079504412) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 7822338327135587500096) (lf 16980353181) (lf 16980353181)) (node (lf 135805995245751) (lf 639588122027474956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 97318390292645) (lf 12080930868) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 112161729380396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 9298122895628379537484) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 12349145144) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 6124958620587021942796) (lf 1138821)) (node (lf 61026184060967) (lf 12215148598) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 9150593961442522431532) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 138552827412566) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167620109) (lf 3490125) (lf 8560117990604973473806) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 963882476215304259) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 9298239972726016966702) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574767) (lf 698136016963354636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 188423) (lf 3187075) (lf 129752439291926) (lf 188423)) (node (lf 66524816023607) (lf 1117015865977405536) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475983048) (lf 7896071254737473241142) (lf 136354475983048) (lf 136354475983048)) (node (lf 112434676557187077582389332) (lf 11141341222) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691372583) (lf 954870334929666092) (lf 8781695110963702595632) (lf 3691372583)) (node (lf 17114341567) (lf 7896161312436369653788) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 9372062987713613070400) (lf 1843421) (lf 1843421)) (node (lf 16712130793) (lf 1107963582786486286) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 6494001588452941152268) (lf 2483134469)) (node (lf 105015240155279) (lf 1144021519950659638) (lf 105015240155279) (lf 105015240155279)) (node (lf 7181279307) (lf 7896026214343152943150) (lf 7181279307) (lf 7181279307)) (node (lf 1117024664621465800) (lf 9371954912317672259668) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1171471) (lf 3359067) (lf 82473304375316) (lf 1171471)) (node (lf 99517816152213) (lf 14362001443) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 9150449850652492824628) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1130538755796418572) (lf 1974385) (lf 1974385))) (node (node (lf 153935386165268) (lf 112163272884259) (lf 101166076067876) (lf 153935386165268)) (node (lf 136902151184565) (lf 1135043453861691459) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827019) (lf 123157516910646) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 891820488761327684) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7046897703) (lf 864786796906020910) (lf 8707908139066776682552) (lf 7046897703)) (node (lf 1597507) (lf 9371729710346070769708) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 8855392028460266979400) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347516) (lf 936831194992607254) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 9076842996352382992396) (lf 2617368583)) (node (lf 35737416622125) (lf 1135012667535679552) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 8855337970971087274030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 9372063005305799114848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023082331226124) (lf 3228003) (lf 127553281785876) (lf 1225023082331226124)) (node (lf 30239992635415) (lf 17046683715) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 738675560972320788) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 157236471185422) (lf 10469531676) (lf 6789194543922755797030) (lf 157236471185422)) (node (lf 1564843) (lf 9297942725255005323292) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 9298167919530025418806) (lf 8389369933) (lf 8389369933)) (node (lf 113038991888536552793096246) (lf 16846028880) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1417261) (lf 1116988373153112110) (lf 129756331606096) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 136353133035596) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443678910) (lf 891809492369981488) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 90169483231246) (lf 109960357789828)) (node (lf 132503030849709) (lf 1080973874818842696) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 7896161322331974303790) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 96767426232368) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801187861) (lf 3457393) (lf 9076590800270807924758) (lf 46732801187861)) (node (lf 135801968418983) (lf 1144030862041055299) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 9298122882434240004148) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 1044920335768289302) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 783720904101576748) (lf 7305739412282139934768) (lf 1400995)) (node (lf 4094009373) (lf 7527172387765978988572) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 116561118134336) (lf 794719) (lf 794719)) (node (lf 135805189939383) (lf 828739306377379852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 130303739125925) (lf 963869287243235380) (lf 130303739125925) (lf 130303739125925)) (node (lf 127007083520135) (lf 116559775957036) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 9298167931624653324364) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 1098986070345678916) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 5534689831825006821388) (lf 1138823)) (node (lf 61026049777679) (lf 963870381587218467) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012103) (lf 9372062976718496792620) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487820872) (lf 138553498501216) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112710479093899) (lf 3244369) (lf 7674737325460087685134) (lf 112710479093899)) (node (lf 64324987412501) (lf 1080976071694614604) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069898653896) (lf 9372080992216517935150) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 1130494775330652172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838921751) (lf 3416479) (lf 7305658340891777351716) (lf 5838921751)) (node (lf 4362543157) (lf 1144037461594194016) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 7896107283534492270646) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 1044931880975925296) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 127005338427527) (lf 1080958479508570156) (lf 129754184122416) (lf 127005338427527)) (node (lf 1144019871287656622) (lf 9371954881531346681884) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 876647) (lf 7896125307828606435400) (lf 876647) (lf 876647)) (node (lf 136905641238713) (lf 792714907404861460) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 7305739392490930634764) (lf 9463472261)) (node (lf 131403384971407) (lf 12886237248) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 9297978763947629002798) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 9298276022413756923988) (lf 16040960235) (lf 16040960235))) (node (node (lf 385039) (lf 3490139) (lf 6789149498030877360148) (lf 385039)) (node (lf 134702591025301) (lf 15033172035) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 109963242962996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856913489) (lf 1130494775464869902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269907) (lf 783715955829489692) (lf 8781532974780047196196) (lf 1269907)) (node (lf 136352328261814) (lf 1144050657881211000) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056403) (lf 139650191573046) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 1130533261996294212) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7046897713) (lf 11677491246) (lf 135252279214136) (lf 7046897713)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 9298122893429356281928) (lf 1990819) (lf 1990819)) (node (lf 139104664527069) (lf 747687707224096804) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 6493920524759159963662) (lf 9597689991)) (node (lf 4362477615) (lf 1144021520621748288) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 7822338317239982850094) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 9372081028500401651824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3178857) (lf 6125057705276382412822) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 963886881576763476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672278) (lf 123157382692916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057856721) (lf 1044920335634071572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1573020) (lf 954870333855924252) (lf 9002803832771928522790) (lf 1573020)) (node (lf 1466523) (lf 7527082315773431414812) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 9372026953419035902006) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672231) (lf 16846225512) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 59926672416805) (lf 819754099167117364) (lf 135253889826896) (lf 59926672416805)) (node (lf 125908377247941) (lf 109962706092076) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 8265096220299510841420) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 1071953477465129008) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3375433) (lf 6789194530728616263694) (lf 1006739467)) (node (lf 131953275027628) (lf 1135017068199903304) (lf 131953275027628) (lf 131953275027628)) (node (lf 5436448841) (lf 9298113871936450363438) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590573) (lf 138001863737412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626117) (lf 3277173) (lf 9076626829067826954262) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 1080981565829988419) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150857) (lf 9298167918430513791028) (lf 14430150857) (lf 14430150857)) (node (lf 16577880243) (lf 747687708499165220) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557072901) (lf 878301994438541356) (lf 9076626843361478115376) (lf 3557072901)) (node (lf 4362592311) (lf 7822338307344378200092) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 138551351017536) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 1062926487001071628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 130304007577741) (lf 1008913530995081268) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 136350985551916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 9372026965513663807564) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1098987169857306694) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 6789077436038792790028) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 1008913531129298998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012101) (lf 98967723868206) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 139654083887216) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835717) (lf 3424597) (lf 114358739402766) (lf 112711552835717)) (node (lf 64324987297813) (lf 1117004870861127756) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 7896026217641687826484) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 1130504670935449612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100065692762246) (lf 3539325) (lf 8560081973902582349860) (lf 100065692762246)) (node (lf 8120639541) (lf 1117024657037197379) (lf 8120639541) (lf 8120639541)) (node (lf 680011) (lf 7822338321638029361206) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 11812429872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035923583015338118) (lf 1116999921515298860) (lf 135251742343216) (lf 1035923583015338118)) (node (lf 1441187619047702584) (lf 7379481350381815316524) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 116561655005256) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 936830095480979476) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 9076626823570268815372) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 954868679756505152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 7896071250339426730030) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 9298239994716249522262) (lf 16040943787) (lf 16040943787))) (node (node (lf 11678113930) (lf 3408225) (lf 96766955749396) (lf 11678113930)) (node (lf 1098979476296319124) (lf 16643981347) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704470319253) (lf 8855337974269622157364) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129722695729) (lf 936833944174329870) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1279072873654419468) (lf 819744752848519196) (lf 9076689887159191650340) (lf 1279072873654419468)) (node (lf 499755) (lf 6715389547731715719196) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 9371900852629469298742) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 936857584546742342) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 963865983540641827) (lf 127556503011396) (lf 1400875)) (node (lf 1728707) (lf 100067101294636) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9298239987019668127816) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 11006967844) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 6493929531958414721038) (lf 10134610055)) (node (lf 4362477613) (lf 13422362691) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 9371864819434403758126) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 85221681725454) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3244397) (lf 8560027923010472411158) (lf 12013723795)) (node (lf 135802102669491) (lf 1080980471888609364) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134423) (lf 139650057355316) (lf 14430134423) (lf 14430134423)) (node (lf 1085498367919587536) (lf 9933119508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958556) (lf 1116978477548462108) (lf 8707691956389057855526) (lf 15033958556)) (node (lf 1126004372394033306) (lf 7527091322972686172188) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353237) (lf 109964048269376) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440055) (lf 16846274670) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 90673421238059478307651620) (lf 900818892459933748) (lf 135255768875116) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 8855337969871575646252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 9371900864724097204300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293443) (lf 891813890416492600) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11476787339) (lf 3490121) (lf 8560081961807954444302) (lf 11476787339)) (node (lf 1466419) (lf 1144024269602144328) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 9150548926545760272430) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167084) (lf 127553751810152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733704834072708) (lf 3277175) (lf 8560172038198548529174) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1135024764781297750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711868617) (lf 9372026952319524274228) (lf 16711868617) (lf 16711868617)) (node (lf 68727329415253) (lf 1044925283906158628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 8560181059691454447664) (lf 125906229502117)) (node (lf 4228309039) (lf 9298077833243826683932) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 9150548936441364922432) (lf 1843297) (lf 1843297)) (node (lf 66528440393785) (lf 675618018558132238) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1062946280693907596) (lf 1135006073083625524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535120453701) (lf 8855392013067104190508) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 117661971955796) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 1098992667415445584) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 15973023854) (lf 286725)) (node (lf 26941189349391) (lf 864791194952532022) (lf 26941189349391) (lf 26941189349391)) (node (lf 1477224663142154308) (lf 9298122878036193493036) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1908841) (lf 123159664394326) (lf 1908841) (lf 1908841))) (node (node (lf 1946263563) (lf 3391821) (lf 7231952417295469838350) (lf 1946263563)) (node (lf 16308936883) (lf 954875282128011340) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579145) (lf 9298167915131978907694) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 138005219180662) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 3449251) (lf 8560226081394077073430) (lf 954862087519248516)) (node (lf 3825655861) (lf 1080987066810892384) (lf 3825655861) (lf 3825655861)) (node (lf 123159665344712) (lf 7527136373262611120182) (lf 123159665344712) (lf 123159665344712)) (node (lf 66528305913909) (lf 1044926383417786406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026919682161262724) (lf 13087637548) (lf 9076734929752535203888) (lf 1026919682161262724)) (node (lf 1040447) (lf 136349911810076) (lf 1040447) (lf 1040447)) (node (lf 193520556818512) (lf 9150666030031676768320) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554793) (lf 936826796946096142) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7305649320498383061004) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 1135007169977540662) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 7379517380278345973806) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465828) (lf 8855446078252865290324) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918828892453707914) (lf 3424599) (lf 134149948997646) (lf 918828892453707914)) (node (lf 101716973740197) (lf 1144026468625399884) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 7527136372163099492404) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 1130531059214909452) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825393685) (lf 3506559) (lf 8560118002699601379364) (lf 3825393685)) (node (lf 106115288719541) (lf 1144046257687216240) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 9371864823832450269238) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 1130537659237564472) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7046750245) (lf 810743601377476654) (lf 8707800052675719594040) (lf 7046750245)) (node (lf 12953575601) (lf 8855220876281263800364) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 138551887888456) (lf 1990887) (lf 1990887)) (node (lf 2056427) (lf 828744803935518742) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 8560226075896518934540) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1116998271643877440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 7822320302841473335342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 9298240000213807661152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5436219405) (lf 3539297) (lf 8560226080294565445652) (lf 5436219405)) (node (lf 31339772698647) (lf 16912449603) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 7896125296833490157620) (lf 16443416725) (lf 16443416725)) (node (lf 13577312604388730732592) (lf 9530466318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832345229) (lf 900827138327379996) (lf 127554355527716) (lf 14832345229)) (node (lf 417835) (lf 6641611578635998052380) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 9371909859828724056118) (lf 6241820749) (lf 6241820749)) (node (lf 66528440148023) (lf 1044949473161969744) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11745452171) (lf 1080959579020197934) (lf 8781695128555888640080) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 9371765739143089799212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 117661435084876) (lf 6778560549) (lf 6778560549)) (node (lf 140204310388959) (lf 11141185574) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 6493992582353198022670) (lf 13356032135)) (node (lf 925745) (lf 963880277192015939) (lf 925745) (lf 925745)) (node (lf 8707800064226900869260) (lf 136351119769646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 137999716253732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3557007381) (lf 3309935) (lf 91269531746326) (lf 3557007381)) (node (lf 135802102669479) (lf 1135023662652096579) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 8265105214304626065460) (lf 16577650839) (lf 16577650839)) (node (lf 1085497268139327664) (lf 891797948437413910) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 417827) (lf 1144003926019784732) (lf 130853024677926) (lf 417827)) (node (lf 4094074925) (lf 9297978754052024352796) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 7896125303430559924288) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 738667313829806092) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 97318390292621) (lf 13087703092) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 9371909871923351961676) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 891820487486259268) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 6789041407241773760524) (lf 1204357)) (node (lf 61027123601455) (lf 12214362166) (lf 61027123601455) (lf 61027123601455)) (node (lf 110514274869385) (lf 9298167914032467279916) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098345) (lf 139652339056726) (lf 8121098345) (lf 8121098345))) (node (node (lf 5167751181) (lf 3539277) (lf 9002839848374808018958) (lf 5167751181)) (node (lf 1482805) (lf 963882483530252364) (lf 1482805) (lf 1482805)) (node (lf 131955422757064) (lf 9372026949020989390894) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438324271) (lf 1130481581190922252) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 450583) (lf 3219847) (lf 130851950936086) (lf 450583)) (node (lf 466999) (lf 1135030262339436640) (lf 466999) (lf 466999)) (node (lf 136354475966664) (lf 9150449851752004452406) (lf 136354475966664) (lf 136354475966664)) (node (lf 112434528969722038816768052) (lf 16845684774) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88859811120685952352403462) (lf 963864884029186092) (lf 9076843016143592292400) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 8855392004271011168284) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 9372081002112122585152) (lf 15101305041) (lf 15101305041)) (node (lf 136905775456441) (lf 9530572814) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 6789194529629104635916) (lf 4630618117)) (node (lf 131404458762415) (lf 900827140743299136) (lf 131404458762415) (lf 131404458762415)) (node (lf 12175328511995280900106) (lf 8264961095818015064110) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1117024664621449416) (lf 9150666041026793046100) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 122891) (lf 3391835) (lf 6789140490831622602772) (lf 122891)) (node (lf 134702322573461) (lf 14362632278) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879364) (lf 9298023803242437673012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856946281) (lf 10403020812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18790940694) (lf 774708756574732316) (lf 7305793448880598712356) (lf 18790940694)) (node (lf 105565532897460) (lf 1135043458626453624) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 131953610063926) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 936856485035114564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825606693) (lf 918829992434565166) (lf 127555697705016) (lf 3825606693)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9298113886230101524552) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 1044917586049695766) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 127552744914956) (lf 4764852231)) (node (lf 3288719405) (lf 1135014321366990912) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939107644646129676) (lf 9298059828740921819182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 9372081019704308629600) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149538950479886) (lf 3260771) (lf 129752305074196) (lf 149538950479886)) (node (lf 65424633159703) (lf 17047249022) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9371864822732938641460) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 1130493676355878932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 157236471513110) (lf 13087506460) (lf 7231916401692590342182) (lf 157236471513110)) (node (lf 1564827) (lf 9371729701549977747484) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 9371954895824997842998) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672243) (lf 1130533264412213352) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 26941055131685) (lf 1135002774548742190) (lf 9076870055333542608976) (lf 26941055131685)) (node (lf 117111747322053) (lf 8265006130714777223212) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 138552156323916) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443547838) (lf 936845488643768368) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 109960357789828) (lf 3227975) (lf 6494001589552452780046) (lf 109960357789828)) (node (lf 132504104607919) (lf 1117002669690388552) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 8265096203806836424750) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 138000521560112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 96767089967126) (lf 83418980840616371454885892)) (node (lf 135801968418967) (lf 1144030866671910996) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9371909858729212428340) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1107970730551590934) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 810742501865848876) (lf 7674674293757002055728) (lf 1466531)) (node (lf 8389107757) (lf 109961632350236) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 117660629778496) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 882782501905924108) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 130303739125901) (lf 963869282075697204) (lf 130303739125901) (lf 130303739125901)) (node (lf 127008023044231) (lf 117659287601196) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 9371954907919625748556) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 13154451524) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 6051198665889813790732) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 963870386754863158) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490512009) (lf 9372080991117006307372) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803303) (lf 139653010145376) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835723) (lf 3277139) (lf 108861181181966) (lf 112711552835723)) (node (lf 31339638464533) (lf 1080976068271767619) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 7084369478396991160372) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 792718755963994124) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838921751) (lf 3441021) (lf 8560036937906308562980) (lf 5838921751)) (node (lf 66524816023605) (lf 1144037459110920259) (lf 66524816023605) (lf 66524816023605)) (node (lf 778323) (lf 8265042165009354391606) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 1130531061630828592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005875298439) (lf 1080958476085649452) (lf 9076870037741356564528) (lf 127005875298439)) (node (lf 1581121) (lf 9298275991627431346204) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 8855355999663247949896) (lf 942187) (lf 942187)) (node (lf 16712114361) (lf 828743704423890964) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 7674674273965792755724) (lf 10000343173)) (node (lf 131404458746023) (lf 12885450816) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9372081013107238862932) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 3539291) (lf 6789194534027151147028) (lf 95667109314694)) (node (lf 134702322458773) (lf 15033983072) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 7822320306140008218676) (lf 14295916741) (lf 14295916741)) (node (lf 62129856913457) (lf 792718756098211854) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269899) (lf 783712101566103580) (lf 107763145932836) (lf 1269899)) (node (lf 136352328261812) (lf 1144052854756982908) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056395) (lf 8265096208204882935862) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 13154607172) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10920940896786848202788) (lf 13087653934) (lf 8560181070686570725444) (lf 10920940896786848202788)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 9150593976835685220424) (lf 1597603) (lf 1597603)) (node (lf 139105000128748) (lf 792723703497883684) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 7674512145478718750734) (lf 10134560903)) (node (lf 7583703087) (lf 918844280247222339) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 7896125293534955274286) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 9372081032898448162936) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 3211625) (lf 6493992586751244533782) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1008922871206674499) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 131953475846196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856689) (lf 1130533258775068692) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1835164) (lf 963856087936163868) (lf 9076590809066900946982) (lf 1835164)) (node (lf 2056371) (lf 98966515908636) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 9298276005921082507318) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672215) (lf 1130537662727225452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 59926672416781) (lf 864790095440904244) (lf 8781713156148537688168) (lf 59926672416781)) (node (lf 117111747289221) (lf 7822320301741961707564) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 8855392030659290234956) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 1107982274484158512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597722763) (lf 3408201) (lf 7231916388498450808846) (lf 9597722763)) (node (lf 1080969475564880044) (lf 1135017065582231619) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192781) (lf 9371900848231422787630) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 138001997955142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 3309941) (lf 101165136543766) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1117010366271782998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711868629) (lf 9371954894725486215220) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056519836713138) (lf 792723704772952100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6778429477) (lf 864785697394393132) (lf 101166881374256) (lf 6778429477)) (node (lf 4362592303) (lf 7896125283639350624284) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 139650862661696) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 1098955284020101132) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 130303739076749) (lf 1080962877555081268) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 138550008840236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 9298276018015710412876) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 13288669254) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 8559964867118130970636) (lf 1335435)) (node (lf 91277957943850287122137102) (lf 1080963977066709046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490495625) (lf 7896017207143898185774) (lf 13490495625) (lf 13490495625)) (node (lf 132506789388489) (lf 138555109113976) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552966797) (lf 3473749) (lf 9003056021156922195982) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 1135019264605519939) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 8264961099116549947444) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 882790748511567884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117657878806662) (lf 3359103) (lf 9002803831672416895012) (lf 117657878806662)) (node (lf 532537) (lf 1117024662070427760) (lf 532537) (lf 532537)) (node (lf 12765696389844770111562) (lf 7896125297933001785398) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028053) (lf 16845766704) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035927981061849222) (lf 1135001675037114412) (lf 7305793459875714990136) (lf 1035927981061849222)) (node (lf 1441187619047702576) (lf 95669054717996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 117661166649416) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 1044916486538067988) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 101164465455116) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 963875879145463872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 8855301942174068244526) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 9372026971011221946454) (lf 15772246187) (lf 15772246187))) (node (node (lf 11678113926) (lf 3440993) (lf 7674674278363839266836) (lf 11678113926)) (node (lf 1098977826827436180) (lf 16644333688) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443482325) (lf 9298059832039456702516) (lf 16443482325) (lf 16443482325)) (node (lf 62129722499121) (lf 1044920335231418382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1279072875734867988) (lf 878301993364799516) (lf 108862657576996) (lf 1279072875734867988)) (node (lf 1007677) (lf 7379472334386467536924) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 8265105215404137693238) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511283) (lf 1044943975603830854) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3154485291) (lf 963865983540813870) (lf 129755526299716) (lf 3154485291)) (node (lf 1613893) (lf 7896026213243641315372) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 9372026963314640552008) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 792724803009511462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 6789077437138304417806) (lf 11208351879)) (node (lf 62126769446957) (lf 13423370312) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 116559910174766) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 137998239858702) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 3309933) (lf 9076536757075279380502) (lf 14161207443)) (node (lf 105015777091751) (lf 1117009266760155220) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 7896161325630509187124) (lf 14967038151) (lf 14967038151)) (node (lf 1085498367919587504) (lf 16845537300) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1335331) (lf 1116999920441557020) (lf 101166210285606) (lf 1335331)) (node (lf 4362575925) (lf 100066027552796) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 7896107289032050409536) (lf 14832803997) (lf 14832803997)) (node (lf 136905775308983) (lf 16375832692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 90673421184014633310388236) (lf 918833290969448500) (lf 135255903092846) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 9150485875051465343020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8265105227498765598796) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 936849886690279480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 3539273) (lf 8781442890692871716878) (lf 13624270987)) (node (lf 3691421747) (lf 13690830883) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 9298122879135705120814) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 138004279656552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848892909928580) (lf 3309943) (lf 107762206408726) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 1135024762163740739) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239497) (lf 9298276004821570879540) (lf 15101239497) (lf 15101239497)) (node (lf 68727329415221) (lf 1130537657895387172) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229436549) (lf 918828887084392492) (lf 108863462883376) (lf 125906229436549)) (node (lf 516151) (lf 9371864809538799108124) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 9371909865326282195008) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077753) (lf 738668413341433870) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1062944631225090188) (lf 1135006070465912884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 131955623329876) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 1107999866670202960) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 16375677044) (lf 77978150488493595035746308)) (node (lf 61026184060971) (lf 918834390481076278) (lf 61026184060971) (lf 61026184060971)) (node (lf 1477237857751474244) (lf 9371909854331165917228) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 66528037642341) (lf 131955757547606) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167489029) (lf 3440973) (lf 7305739393590442262542) (lf 5167489029)) (node (lf 12282388627) (lf 954875276826345539) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 9371954891426951331886) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574827) (lf 1269896) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 3473785) (lf 114359276273686) (lf 1237015)) (node (lf 66524279136309) (lf 1080987068958376032) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354475983060) (lf 105565330604086) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329300533) (lf 1130531060959739942) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8412526040113556504708) (lf 954857689941966892) (lf 114361021104176) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 138548935098396) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 9372026958916594040896) (lf 193520556802128) (lf 193520556802128)) (node (lf 16712130805) (lf 1044913188003184654) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1089541) (lf 3391789) (lf 8560027917512914272268) (lf 1089541)) (node (lf 97318524477583) (lf 1144014371850010678) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 100067235512366) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 9150593983432754987092) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 6493929535256949604372) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 14227767363) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 105565196386356) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788341934) (lf 1130533258238197772) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 153935386165268) (lf 3539327) (lf 8707691955289546227748) (lf 153935386165268)) (node (lf 136901614297269) (lf 1144046255204073539) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810587) (lf 116560447045686) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 12349300792) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825606695) (lf 819750800632234030) (lf 9076734934150581715000) (lf 3825606695)) (node (lf 12953526449) (lf 9150368781461153497132) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 139651399532616) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 882787999464062998) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9076734909961325903884) (lf 1105927)) (node (lf 1450033) (lf 1116999922857476160) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 7896107279136445759534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662989) (lf 9372026976508780085344) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 149536802717708) (lf 3162467) (lf 9002947938064399990804) (lf 149536802717708)) (node (lf 65424767508519) (lf 16913031292) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 8855355988668131672116) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 16845488142) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990878240020267148) (lf 918820090991370268) (lf 129753378816036) (lf 990878240020267148)) (node (lf 11585104751533025017898) (lf 6715398554930970476572) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389369941) (lf 8855446061760190873654) (lf 8389369941) (lf 8389369941)) (node (lf 69826975162455) (lf 1130533262801600592) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15772016811) (lf 1080971124630487086) (lf 127557308317776) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 7379562415175108132908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 123158993305676) (lf 15906709733) (lf 15906709733)) (node (lf 140204310388927) (lf 828759097586679856) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 6789140487533087719438) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 1080973872671359048) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132620) (lf 138550143057966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 91269868093478) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704491029) (lf 3375473) (lf 6789194535126662774806) (lf 5704491029)) (node (lf 135802102669463) (lf 1135023667417153620) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 8855401024664405458996) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 1130512368188047382) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 1144000075715338268) (lf 9076897053841562697766) (lf 1351843)) (node (lf 4094074909) (lf 7527136358968959959068) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 9298077853035035983936) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 747674513084563468) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 130304007577771) (lf 954862087988478004) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023060679) (lf 8265060173910305767468) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 8855446073854818779212) (lf 7986864231) (lf 7986864231)) (node (lf 3547567) (lf 936856483760046148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8559928838321111941132) (lf 1335429)) (node (lf 61026184060943) (lf 13087719478) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 9371954890327439704108) (lf 14027399367) (lf 14027399367)) (node (lf 7584161865) (lf 131956428636256) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217805837) (lf 3178833) (lf 9076626824669780443150) (lf 42334217805837)) (node (lf 29140480991253) (lf 1008918473160097859) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430988) (lf 9298276001523035996206) (lf 131956429430988) (lf 131956429430988)) (node (lf 13503521126143666995246) (lf 666609718919331852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 712727) (lf 3375485) (lf 6494001601647080685604) (lf 712727)) (node (lf 8120639543) (lf 1135030259721961539) (lf 8120639543) (lf 8120639543)) (node (lf 778333) (lf 9371810780636921724982) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 828759098861748272) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100617059360903) (lf 1008900885470511148) (lf 127555160834096) (lf 100617059360903)) (node (lf 17114325175) (lf 9371909845535072895004) (lf 17114325175) (lf 17114325175)) (node (lf 1843409) (lf 112163608428616) (lf 1843409) (lf 1843409)) (node (lf 16712130745) (lf 738671711876317204) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 96766418878476) (lf 4630683653)) (node (lf 96218744414351) (lf 918839888039215168) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 8855256906177794457646) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 9298239993616737894484) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239499) (lf 3440987) (lf 7305649324896429572116) (lf 3154239499)) (node (lf 101716973625493) (lf 14362001475) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 9371810779537410097204) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856946257) (lf 16845471756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18790940692) (lf 774704902311346204) (lf 8560172045895129923620) (lf 18790940692)) (node (lf 1116998273120780468) (lf 1144050655733727352) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 136351656640566) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 1044942876092203076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7046832165) (lf 11677319203) (lf 129754720993336) (lf 7046832165)) (node (lf 581699) (lf 98967589650476) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9371900862525073948744) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 1107967980832997398) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 129751768203276) (lf 4764917767)) (node (lf 62125695688749) (lf 1144019869408149568) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114897932) (lf 9371846805035894243374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 9298276037806919712880) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 149538950479884) (lf 3309923) (lf 130851816718356) (lf 149538950479884)) (node (lf 93694038668630720082395158) (lf 963886879429279828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672326) (lf 116560312827956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192074417) (lf 747682760227078164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 157236471513102) (lf 954852741669879836) (lf 7674638259462424887334) (lf 157236471513102)) (node (lf 2056383) (lf 7084360458003596869660) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9150666024534118629430) (lf 8389369885) (lf 8389369885)) (node (lf 136905775538391) (lf 1130534363923857512) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 59926672416811) (lf 1135014320159031342) (lf 130855843250256) (lf 59926672416811)) (node (lf 125907840344261) (lf 8855301941074556616748) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 139651667968076) (lf 16443613413) (lf 16443613413)) (node (lf 1148555359906676926) (lf 1044931879700856880) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13422895238) (lf 3293511) (lf 6789149494732342476814) (lf 13422895238)) (node (lf 132504104607917) (lf 1117002666804314179) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 8855392014166615818286) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 101165472743480) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626131) (lf 3539313) (lf 7674674279463350894614) (lf 99516339626131)) (node (lf 105015642742935) (lf 1008923970718318659) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8855446060660679245876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 10403102742) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 878300894926897196) (lf 8560118009296671146032) (lf 1351717)) (node (lf 8389107741) (lf 7822320292945868685340) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 131954281152576) (lf 778327) (lf 778327)) (node (lf 9372063017957968363702) (lf 936825697434468364) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 97318390243469) (lf 963877534721294388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 123156845821996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 9150666036628746534988) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 936857583271673926) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 6493920523659648335884) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 963870381587324982) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 6715425586424339398702) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 136355548954736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049477) (lf 3375445) (lf 8560226076996030562318) (lf 95118293049477)) (node (lf 64325255864357) (lf 1080976073842098252) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 7527091336166825705524) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1130500272888872972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 3473789) (lf 91270471270436) (lf 118209782145171)) (node (lf 466997) (lf 1144037463741677664) (lf 466997) (lf 466997)) (node (lf 778315) (lf 9298059833138968330294) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 1130533260654116912) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819750800901554310) (lf 1080971124496269356) (lf 130853695766576) (lf 819750800901554310)) (node (lf 11806208975238779568176) (lf 6715398563727063498796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 9298077857433082495048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712016057) (lf 882786899952435220) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 8560117989505461846028) (lf 11074084997)) (node (lf 131403384938639) (lf 13087801408) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 7379562416274619760686) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 8855446079352376918102) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597698182) (lf 3318163) (lf 8560081965106489327636) (lf 9597698182)) (node (lf 828761849185206420) (lf 16107044931) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443416787) (lf 7896107282434980642868) (lf 16443416787) (lf 16443416787)) (node (lf 62129856716849) (lf 1130500273023090702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1286173) (lf 810737553593761820) (lf 8560181053094384680996) (lf 1286173)) (node (lf 516157) (lf 1144052852273938499) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 9150539923744552026166) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 13154345028) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1333122668064800806) (lf 954858789453594670) (lf 108864805060676) (lf 1333122668064800806)) (node (lf 1630403) (lf 9371756731943835041836) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 9298167929425630068808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105000128732) (lf 828752500516913188) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 8559955861018387841038) (lf 11208302727)) (node (lf 401453) (lf 918844288233209928) (lf 401453) (lf 401453)) (node (lf 130305886871693) (lf 8265060175009817395246) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 85221547507724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 3309929) (lf 6789140491931134230550) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1008922877850550356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134471) (lf 136351522422836) (lf 14430134471) (lf 14430134471)) (node (lf 132507057660081) (lf 1130537656821645332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15033958556) (lf 1080949679992627228) (lf 96768163708966) (lf 15033958556)) (node (lf 1400987) (lf 7896017197248293535772) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 9372062982216054931510) (lf 15101304989) (lf 15101304989)) (node (lf 140204444672183) (lf 15838961772) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 59926403915789) (lf 878307492533633076) (lf 129757942218856) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 7896107278036934131756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 9150539935839179931724) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 11812274224) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476770955) (lf 3424585) (lf 7305703364793423233038) (lf 11476770955)) (node (lf 131954281685166) (lf 1135017070347386952) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510223437) (lf 8265105211006091182126) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 114359612276816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 3162487) (lf 7305793441184017317910) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 1117010363385823299) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255881) (lf 9150666023434607001652) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 828752501791981604) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044026257412) (lf 900814494413422636) (lf 8560172052492199690288) (lf 88255274414894044026257412)) (node (lf 532543) (lf 8265060165114212745244) (lf 532543) (lf 532543)) (node (lf 17114587351) (lf 9150539929242110165056) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 9396355084) (lf 2039929) (lf 2039929))) (node (node (lf 792728653582860428) (lf 1116991674574110772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1035945575395639430) (lf 139649520484396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 9372062994310682837068) (lf 16577847527) (lf 16577847527)) (node (lf 3178773) (lf 1044949471886901328) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 82472767504396) (lf 1597579)) (node (lf 97318524510375) (lf 1116992774085738550) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 8264952088618760306734) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 139654620758136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907278172292) (lf 3539285) (lf 127552879132686) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 1135019269370642508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 9150404814656219037748) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 1130511268005314572) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117659959222418) (lf 3383707) (lf 96768029491236) (lf 117659959222418)) (node (lf 8120705081) (lf 1135039058432458864) (lf 8120705081) (lf 8120705081)) (node (lf 1827037) (lf 8265060179407863906358) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 936849887965347896) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8486322024707295297670) (lf 1135014320024813612) (lf 7674728341350577111096) (lf 8486322024707295297670)) (node (lf 1441187619047669808) (lf 7822203208151649861676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 123158724870216) (lf 1876163) (lf 1876163)) (node (lf 2072827) (lf 1098959682066612244) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 7674728317161321299980) (lf 13221601413)) (node (lf 8781442908838841073806) (lf 1008911876090257472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 9371810776238875213870) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 9298276023513268551766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288457229) (lf 3473761) (lf 101165002326036) (lf 3288457229)) (node (lf 1098979476296204436) (lf 16643981379) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832803989) (lf 9371846808334429126708) (lf 14832803989) (lf 14832803989)) (node (lf 62129454063665) (lf 1130531059349127182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279072875734867980) (lf 864780749122306076) (lf 114360215797796) (lf 1279072875734867980)) (node (lf 516147) (lf 94568469331996) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 8855401025763917086774) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511271) (lf 13288824902) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 11745468587) (lf 963877534318641198) (lf 114362497499206) (lf 11745468587)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 9298276015816687157320) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902398014) (lf 828753600028540966) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 7674521152677973508110) (lf 13355835527)) (node (lf 7583703085) (lf 954873083104755784) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 117659421818926) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 137998642511892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 90170020102166) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1117009263874179139) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038103) (lf 8265096207105371308084) (lf 14967038103) (lf 14967038103)) (node (lf 8892402629997261095088) (lf 738675561106538518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 1134996726765027356) (lf 7305793449980110340134) (lf 303139)) (node (lf 4362575917) (lf 7896026204447548293148) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 8265042170506912530496) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 16846323828) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 90673421238059478307651596) (lf 918841538447507508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 9298059827641410191404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8855401037858544992332) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 1044936277747367992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624500363) (lf 3244363) (lf 9002803819577788989454) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 13691543628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584096337) (lf 9371909855430677545006) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368015970476) (lf 138004548092012) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519248530) (lf 3375481) (lf 7674737329858134196246) (lf 954862087519248530)) (node (lf 1515577) (lf 1135024766928781398) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 9372062981116543303732) (lf 16711950549) (lf 16711950549)) (node (lf 68727597867109) (lf 16845668388) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 810742502000967812) (lf 918841537910636588) (lf 8560226095687728234544) (lf 810742502000967812)) (node (lf 8523341879) (lf 116558702215196) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 8855446067257749012544) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583224) (lf 747675612596191246) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1062946280693858444) (lf 1144013272338382900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 57729796874311) (lf 8265105209906579554348) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 136353669906516) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 13959757904) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 16509894774) (lf 1106053)) (node (lf 26941189316623) (lf 12214255651) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 8855446056262632734764) (lf 13490512069) (lf 13490512069)) (node (lf 8121032805) (lf 136353804124246) (lf 8121032805) (lf 8121032805))) (node (node (lf 3020136461) (lf 3457357) (lf 7674674275065304383502) (lf 3020136461)) (node (lf 16308953267) (lf 954875284275494988) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 9150666020136072118318) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574823) (lf 2056328) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188435) (lf 3539321) (lf 127553416003606) (lf 188435)) (node (lf 4362543159) (lf 1117015863829921888) (lf 4362543159) (lf 4362543159)) (node (lf 136353804878024) (lf 7822284278442500816950) (lf 136353804878024) (lf 136353804878024)) (node (lf 68727329169461) (lf 1130533259983028262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368103) (lf 954857684640227372) (lf 8707908134668730171440) (lf 1368103)) (node (lf 12953575599) (lf 139648446742556) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 9298276011418640646208) (lf 1843423) (lf 1843423)) (node (lf 136905775554745) (lf 1098956383531728910) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409392645) (lf 3440941) (lf 90169349013516) (lf 1409392645)) (node (lf 131403519221927) (lf 1144014369366499382) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 7822239238048180518958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425608) (lf 9298167936022699835476) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828892453707908) (lf 3539287) (lf 7674521155976508391444) (lf 918828892453707908)) (node (lf 134702591025331) (lf 14228676692) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045637) (lf 7822284277342989189172) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712696983726) (lf 1130537656284774412) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18790662164) (lf 100066497421366) (lf 9002839860469435924516) (lf 18790662164)) (node (lf 136902151184567) (lf 1135043456478969976) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 117659958689846) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 16845832248) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7046832167) (lf 878301994572759086) (lf 114361557975096) (lf 7046832167)) (node (lf 106115624272048) (lf 9297942734051098345516) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 7896161336625625464904) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347548) (lf 891795198718820374) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 114358605185036) (lf 1543626759)) (node (lf 3288719405) (lf 1135012670153392192) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 8265042160611307880494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 9298276029010826690656) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149538950201356) (lf 3195235) (lf 114359142055956) (lf 149538950201356)) (node (lf 65424767508503) (lf 17046986878) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 9150503893848021368884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 698140415546802196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 157234323701774) (lf 918841536836894748) (lf 9076897052742051069988) (lf 157234323701774)) (node (lf 1564851) (lf 95667980976156) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 9150593966940080570422) (lf 6241820701) (lf 6241820701)) (node (lf 69826975031351) (lf 13959913552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8633859947400709554314) (lf 1116988376039227438) (lf 8781713142954398154832) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 105564659515436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 131955086458956) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 882802293115224112) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9195012228) (lf 3162439) (lf 9002749776382260445198) (lf 9195012228)) (node (lf 106114751783085) (lf 1080973869248479299) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 139649654702126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 137999850471462) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704687637) (lf 3408241) (lf 8560081966206000955414) (lf 5704687637)) (node (lf 100617327796375) (lf 1144030864524427348) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 9150548929844295155764) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 936833944711200790) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 1144021518205829148) (lf 7231952435987167510576) (lf 1368227)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 9371864829330008408128) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 792710509358350348) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95119232770189) (lf 954870335466537012) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497927) (lf 9371864818334892130348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 9150593979034708475980) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 1044942874817134660) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 78074720927756) (lf 1597573)) (node (lf 25841409253391) (lf 954863187500105782) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 9372026947921477763116) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 136354475212896) (lf 8121032777) (lf 8121032777))) (node (node (lf 95118293049483) (lf 3211601) (lf 101164599672846) (lf 95118293049483)) (node (lf 64324987412517) (lf 1008918479804039244) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430984) (lf 9372062977818008420398) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735787) (lf 1130484879725854732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838659591) (lf 3391869) (lf 6789149506826970382372) (lf 5838659591)) (node (lf 8120639543) (lf 1135030264486920288) (lf 8120639543) (lf 8120639543)) (node (lf 761939) (lf 109963377180726) (lf 761939) (lf 761939)) (node (lf 136905641320661) (lf 936845489918836784) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 127005875364007) (lf 1008913530458210348) (lf 8781713125362212110384) (lf 127005875364007)) (node (lf 17114325167) (lf 9150593952646429409308) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 7822338331533634011208) (lf 876645) (lf 876645)) (node (lf 16712114409) (lf 747678911131074580) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 7231952416195958210572) (lf 4630814725)) (node (lf 131403384971431) (lf 918841539252813888) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 9372026969911710318676) (lf 7449960523) (lf 7449960523))) (node (node (lf 122887) (lf 3473755) (lf 8560027921910960783380) (lf 122887)) (node (lf 134702591025317) (lf 14362894422) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 7527172400960118521908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946225) (lf 747682759824424974) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1286299) (lf 878296495806578716) (lf 8707745998485074772004) (lf 1286299)) (node (lf 136351858475188) (lf 1144050653250650179) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728715) (lf 138550679928886) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 1130531062973005892) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7046897701) (lf 11678277678) (lf 130854232637496) (lf 7046897701)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8855401035659521736776) (lf 1990851) (lf 1990851)) (node (lf 114852565098911132447113276) (lf 10067443734) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 5534689832924518449166) (lf 4765048839)) (node (lf 401455) (lf 1144019866924638272) (lf 401455) (lf 401455)) (node (lf 114912724082829) (lf 112161863598126) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429613) (lf 9372063014101892137072) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1204243) (lf 3342691) (lf 134150351650836) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 963886874261880899) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 117659824472116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507191877809) (lf 1130504671472320532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15101075613) (lf 954848888547205148) (lf 8560081975002093977638) (lf 15101075613)) (node (lf 1466539) (lf 7379508363183486566428) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 9298239977124063477814) (lf 15101305045) (lf 15101305045)) (node (lf 136905775538359) (lf 15570526312) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 59926403964941) (lf 1144009973803499566) (lf 134154378182736) (lf 59926403964941)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 7896161338824648720460) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 1062946278210371632) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13422895236) (lf 3342663) (lf 91268994875406) (lf 13422895236)) (node (lf 105564995961004) (lf 1117002671837872200) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843418185) (lf 9150539919346505515054) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 138001058431032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 3195253) (lf 9002839852772854530070) (lf 117108525670547)) (node (lf 135802505322663) (lf 1008923977362178134) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101255893) (lf 9150593965840568942644) (lf 15101255893) (lf 15101255893)) (node (lf 16577880275) (lf 16845553686) (lf 16577880275) (lf 16577880275))) (node (node (lf 3557138469) (lf 819749701120606252) (lf 8707691961886615994416) (lf 3557138469)) (node (lf 1564735) (lf 112160655638556) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 136352327729216) (lf 1040479) (lf 1040479)) (node (lf 9372063017957968232630) (lf 1044912088491556876) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 130304007577765) (lf 1008905283517022260) (lf 130304007577765) (lf 130304007577765)) (node (lf 963880284776317062) (lf 131952938975276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 9298239989218691383372) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 1044943974328762438) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 81373255860236) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 1008906383028650038) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399365) (lf 7379508373079091216430) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 138554572243056) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093893) (lf 3391829) (lf 9076734911060837531662) (lf 112710479093893)) (node (lf 64325255864341) (lf 1117004868713644108) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438002440724053245970) (lf 100067638165556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735727) (lf 828747552983023628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145159) (lf 3506557) (lf 6789194542823244169252) (lf 118209782145159)) (node (lf 8120639541) (lf 1117024659922944112) (lf 8120639541) (lf 8120639541)) (node (lf 1007711) (lf 112162400469046) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 1130534360165761072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1035927981531652258) (lf 1116987276527599660) (lf 134152230699056) (lf 1035927981531652258)) (node (lf 11806208975238779568176) (lf 7084333445201925619756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 9371864833728054919240) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 891794099207192596) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 8707691942095406694412) (lf 13221568645)) (node (lf 131404458745999) (lf 954868685058244672) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388921869) (lf 105564793733166) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 9150666042126304673878) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 3375457) (lf 9002803822876323872788) (lf 95667109314694)) (node (lf 1098979476296319140) (lf 16107724912) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295916693) (lf 8265042163909842763828) (lf 14295916693) (lf 14295916693)) (node (lf 62129722695761) (lf 828747553117241358) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1279055281468375052) (lf 878300893853155356) (lf 8707755005684329529380) (lf 1279055281468375052)) (node (lf 499763) (lf 1144052856904466556) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 9298113876334496874550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 16845930564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1333122668064800804) (lf 954870335063883822) (lf 114362363281476) (lf 1333122668064800804)) (node (lf 1663171) (lf 7527091331768779194412) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9371954905720602493000) (lf 7315726437) (lf 7315726437)) (node (lf 139105000063196) (lf 1044925282631090212) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 6124994650483552600078) (lf 13355786375)) (node (lf 7583703085) (lf 13422362659) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 8855355985369596788782) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 137998105640972) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3195245) (lf 7305649325995941199894) (lf 14161191059)) (node (lf 101717107957927) (lf 1080980466318344259) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650899) (lf 138550545711156) (lf 16577650899) (lf 16577650899)) (node (lf 132506789224625) (lf 10403086356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1835200) (lf 1116982328255512604) (lf 8560118003799113007142) (lf 1835200)) (node (lf 2056363) (lf 9297969746852769595420) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 9372080996614564446262) (lf 14832804045) (lf 14832804045)) (node (lf 136905775440087) (lf 16846258284) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 90671650296583557193433100) (lf 900818886352863267) (lf 135255500439656) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 8265042159511796252716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 9298113888429124780108) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 882806691161735224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3457353) (lf 7674638246268285353998) (lf 13624254603)) (node (lf 131954281685164) (lf 1144024264971190339) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965261) (lf 8855401021365870575662) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 138002669043792) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283269) (lf 3252619) (lf 7674728322658879438870) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1117010368419266646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950551) (lf 9298239976024551850036) (lf 16711950551) (lf 16711950551)) (node (lf 68727597867123) (lf 1130504672546062372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99517413499013) (lf 900814488306475052) (lf 107763951239216) (lf 99517413499013)) (node (lf 8523358271) (lf 9150503880653881835548) (lf 8523358271) (lf 8523358271)) (node (lf 139653010940118) (lf 9298113881832055013440) (lf 139653010940118) (lf 139653010940118)) (node (lf 66528440393833) (lf 666610819303374862) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1062946280693907620) (lf 1116999922052169780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 9372081008709192351820) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1071971069651173456) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 6493992581253686394892) (lf 1335443)) (node (lf 97318524510351) (lf 1116992771199623222) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 9297969756748374245422) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 139654889193596) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918820095354028164) (lf 3359063) (lf 129751902421006) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 1144026466477916236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9371765743541136310324) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 936833944040112140) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 3408255) (lf 7231952429390097743908) (lf 963870385950048390)) (node (lf 8120705081) (lf 1135039055815114819) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 9150503894947532996662) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 1044936279022436408) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3288653861) (lf 1144008874291871788) (lf 8707746009480191049784) (lf 3288653861)) (node (lf 1441187618913452080) (lf 7895990184446622285868) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 131954818023496) (lf 1876131) (lf 1876131)) (node (lf 2089211) (lf 9933226004) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 107761535320076) (lf 11074183301)) (node (lf 8781505959783715651726) (lf 1080969474624847936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 7527172397661583638574) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 9372062999808240975958) (lf 1941613) (lf 1941613))) (node (node (lf 5435940877) (lf 3490145) (lf 107762072190996) (lf 5435940877)) (node (lf 1499191) (lf 16644595832) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 112162266251316) (lf 16443416773) (lf 16443416773)) (node (lf 13577312605488510795824) (lf 1130533258372415502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10478164998020038557708) (lf 878307490923020316) (lf 8707908128071660404772) (lf 10478164998020038557708)) (node (lf 516139) (lf 8264916049926136627228) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 9150548930943806783542) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511255) (lf 13288562758) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11611234443) (lf 1008901984982138926) (lf 127556637229126) (lf 11611234443)) (node (lf 55531042086981) (lf 9150404810258172526636) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 9372081006510169096264) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544365527102) (lf 936839991085629478) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 8559964868217642598414) (lf 11208417415)) (node (lf 532529) (lf 954873077803057219) (lf 532529) (lf 532529)) (node (lf 8707854109071898132676) (lf 123156980039726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 85222218596374) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3244399) (lf 6494001593950499291158) (lf 1220629)) (node (lf 135802505339063) (lf 1117009268907638868) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650887) (lf 8855392017465150701620) (lf 16577650887) (lf 16577650887)) (node (lf 1085498367919390896) (lf 747682760361295894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 319523) (lf 1134992876326379548) (lf 114360350015526) (lf 319523)) (node (lf 4362575901) (lf 8264961085922410414108) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 112163071557696) (lf 14832738461) (lf 14832738461)) (node (lf 140204310421687) (lf 16846340214) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 90673421238059478307602444) (lf 12080021539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 9150548943038434689100) (lf 7986815079) (lf 7986815079)) (node (lf 3449251) (lf 1107986672530669624) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7453250302387237781643) (lf 3293515) (lf 9076590795872761413646) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 13690830915) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 8855446057362144362542) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 138004682309742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 3408249) (lf 8560181045397803286550) (lf 954862087049461892)) (node (lf 35737953558581) (lf 1144031964036055126) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711852233) (lf 9372080995515052818484) (lf 16711852233) (lf 16711852233)) (node (lf 68727597867093) (lf 792724804284579878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1026919682631049378) (lf 11544059948) (lf 8707800048277673082928) (lf 1026919682631049378)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (node (lf 193520556818524) (lf 9150593972437638709312) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988264484920) (lf 792711608869978126) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1433647) (lf 1144013269854871604) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 8855401020266358947884) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 138552693194836) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 15570370664) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p38574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219247ac90911e94d2e2f8840926931724313534790da1a3445a88e2a68b00e40a0807503c602729a1c14101f54d06318867aa67f1024310533d85c6066a99dc6310d414ce636285ed0d414cc61d99330a66f1fc44075335838a0d62998c04126614cce48888b90af94cc620c83daa65f130407d532d83c60d62995c85f10d14ca63b787710bea4a9a46ac86d11aa1842993c52908bd13762d486a689b3137426c853691ab22d446a53258b521cb292ec06324b94c8e37485d30b694b662e984bf25b11a961d986a4a6430e940a843e38bd2132c1f142f98bf6015c1f942f785ee0d1c17c531f8b8e1e44313531d8016001c08c531b800e046a3c3c6e90f0e1dc21f6c3b507d94c66212806ca62f1d4c3aa811ca62b1e6c2b383830f7a4c4e8f3814aa47f018c91f531189be0fb2987c5230a3a0e343e541218062019c00880a0823b0484009811ca61b1d54944473782ca00ec0be473186420c6c65446818e6e166c398467d8d02166433e530b8902154423453098f32152404592b10ca20774983c915105323ac4144d778e021c0c6bb530583760862981c07301394c0616f82d906b14bfe1c582f0a5fb034c08d52fb88fa11dc6e24b7581162dd297cc0d301fd4bde07a82b8a5eb01cc059477380e602823b7c76f0b461dca8c0d17f23021aac8be444d870e1132425c925068a216c42548439206210a979c1f703fa06fc04f52f189361bca477c90b11dd4bbe03980b4a5db05a40df8022a5d700542da52e98bd60f861d683e0a5cf0eb402783e291e3238447852e584fe0d62971c04101f54b860b385f90b694b7e2fc805503312236433888c9e4706f411c4ed59e460a4c76a52dd89564b6e48988999206226296cc3b3083600dc1ed52d78832188296ac5ed0c454b4e187831f1a01243e1b983968fbb243c3ee88b90afd2406489877d0fbf1f7c48052d186c21ea2967c53f0f4d0f1e1d583c690cf242443352cd8a4a14d423047a98f321ea2965c05300d14b263cc83670f514b0e3d092c2a58f0eac2dc83ff078d4b160f28358a5871bac29b52c1837a01e405940a78e521ed2051c0a30012029a95fc47501914aae955857ea57b155c1e58460a5771e7c2ba87670f954ae63e482e304814ade1bd810b02954ad630f84830dc549de1b99276a5671c9438985b4a5630dac32887aca55f0d8429f8565255b1604955c39b255322fc46088568f6f1e7c1c485730f9617d42a987b70c624a6a953c573254911360de8267047d111e223851108994a963cf83890f994a8e2b6810d02924a86268929fa46e204294ec55d0f6d4a6e3ce87b50f6e1ba42e685b4820709ac36d40fd81fa002c081406f82ca00d42ea82af030501b6037800700d94a6602083d68faf006400980b48fab00143eb87d4a52f18dc21843f580c20fd294ac79f0e961f2c29386f2a52716043df9291a3ca22da947c8bb0ff7240c3fd43f5876a13ac2fd83f4a51b0e3c3e7528b82ce0b840cd5289871a1f22943c4c30a094a160b385f303314a0e03c822d01654a062e38622a4ff0a1c1ac527d8aae119293dc27f05e549d693a80b2a4f3010407f527786c20e6a93ac01902351f3e3cf87ce91e7173c22c83d48fb71f6c47952738bae010c1ec5271916a2192937c119003202ca40cc90b103149b62f89262a4d703541ac5269807e0acc07f407f826601fa933c223043a0d62932c07b01690fbe1da83eea4c70ed41f8525d876a497292bc56917d9203692b880ca4c31a0c11f47e78fce20323d3c7990f4d497e05a8019023149762ff83f0833b059c0ce525b81b2046292cc0d30231495e48e88b6a4ab03cc0778022a4a704d40a95251876a0fd2927d2390b0149361da85ff07e9492e0b385ff033948f6336923ca49315442408460a48f1a0c35f48d991ee2362922c55108c1490e2a992418f3a1eda42fc90b10bd48fe2ff819a913f247444f523d8906118a91dc7f11171209648888248fcf1f9c45b8580a47347d445c48a59182229291bc7df11451f263cf87c8a46b04cc05a52338e020d9c3d552318c1605bc88c522fa44a18c433c48e991d21afa916c83b1206244a915c7df10860b3a914c1bd047518ae2cb876c897312e429b46298c52165c31552278b4616a434e52258b2e166434e5223a3c2245a910c0810c7e486a48dc5f50ed923a648d891d11c91f863f088e8a3fb0da48fe520f86ca483a90fc2fb069e090a90ec16902d60d6290dc1bd03f14866132825917b1485e2178536a42b1e7433a87b8903b1e6440e5213801202d2908c0590169483e3cc854d0e021eaa906c8590731200e42887f19222200a3f1c7e30fe1482e1b0835d17b920e64888838a4130edc1dc8536a40f12542575205892a1342901c2a323f1239e47386c2a40309941cd51ff8c9207728fec54d0c921eb28fdc27f23f306f41ac51f78a9a04ea462c0df025121668fa8850903b15343d546a58ba60f6a351c909103902ee35185a10d4902e605c801101751f963f288588fa71f4c4628594905f23ac417482b923a20aa473c8e723eb244448751f380a202d28f8c26506ea0e6c8f7c14d23db213c8f5c91d101947a60a691e7924620564608814a3cb247448d51e39236247442751e18fc620221cfc80312221faa1cec39f066a0e728efc54106be04ea2c2c42d08bd160e2c2850d0b05477618383710739) (ReplayFast.packedGroup 6 0x163e03684250b1d44be36692d4a247171c2f787830c45436602993628b1f163c83447d5871a0d622c7d3c900da0fdc89e841b22760eb4025911502be4efc974886910de02fc42f881f0b1e44b48128031276e4db486c80110026242c89f81f1024202742198141215e00b406883c70faa16fc056914103160afc1619123074a1e4c198490b887616f41e183c7094600b49a190ae8b1f4454974886711a221ac46f93bf279e4f740d49129074a163c2dc86110d5209dc0f891448b1f44bc0f8827704de1aa436481ff0c2244c42c7890aa7bb02fc81353db8af2054a89cc2bf05960cc43c69138a7b3041c9a653d783e21b241385137886610ec09081f1226d4d361d5804902be4d329eac10b1a4d4f4e2a987b8a7a315e40ab51df8fe2477a9e7c5b70d6e18429e6c05325f94f2e2fb9250a793104c03640cf875601c495c802b019e21729e3c1f12249033e00280cf02354d8e9b18066a257106c89553c58aa2117a9a6c07100564d329d4d12320424ea488f52b980564ae29e1c5bf07913446086810b1a214f062e483d8a77f178c2f59134a77b17bc3c58626a77700dc869c05700d1434686890d9034e434a889c28501b9443e8899123221e069c88b534da69a4ae29d4c02b257217849d446a5898a1a929d9c05707dd4e2e217807ea43f0e2c90f5367887a0f1a965c05325964d8e005811aa6a7030405f901ea69b001442e532380ee114c94b5309a3d6052a96bc5e107c14ae621e92c6a563173c1ec5119a3ea22ca889d2b12232069488952b1835206c48865275844e49be2fc8198a4bf0afc08e52338bfe0fca8ffc5f107e547f62e6934c923b0e3495c491180724eca485c5e70d1924261b593089207016493748f980b249d247bc05924bd23ae1b591fe91c3014403348cf8bda4e2a466c6af26c5232e2e2935291930ecc99148c18f264d9a1f1c3ad07c522fe3cc92b0814f1e7405347b78f6e4a9a45ac5c925ad1ebe3cc87ae82eb05740ba43c387560f0a1e2c3ab0789062e0af818a8f831e6c3e047bd8f361ef2459c79923f9216e3cc92328f571e643d547ad8f321eb23dfc79b0f7d205e42d88169017216c40547ff90b61ffa3f9c85b0fe5212646088489163230445f48899182222243cc8c110f11ff646087fc906b22d441a47d9916a1f62436c8b510d9221e475888690ef23ac43b482191d620823f7c8eb0fdd21d648188749077240c41d48479222211a419c9111065220e488888290fb247443e483f923a20fa24bc8e1092d1f4647087d0915f238447c442b91ee10aa448c8f7112109f6485827c800b24240024595919e1652456c8cd0b2922ae4658594915323242ca451b9166146a449c8ad0a3521fe457851a90fb22a428d48499162146a423c8ab0a35125e4498496885721f4215483590fe10aa1a2c849068920ce423834484fb20cc13e47d1906a09f2002c7d100091f663ec8004a77317dc1f653b780a64db296fc16725bd4bc63d092f0a5d3013c9745297876e4a5a94ec79d25394a661d9929891e70ecc479528b80be4a2a941c05b2505037609880dc8de71e8437941c782d2071a3e3c79f0f8d1f2e3cf87ca8f9b1e7c3e6419982ce06620cbc167032d10c61db8430828b04bc0a2418582ca06120c1c165030505fe0b2817e830305940c0419582ce06521ebc3b307ad0f761d983dc8c7b1e8c31e47b58f3a1ed23d9c79d0f650fce1da83f2851305ac14444a1877212820bec16502f91ee63ce87b8903b0db440e43d987660f621eac3b307a913ae2fd84eaa6af05a49ab535f80b64d7a95dc38d2575492e031924aa4e70ecc93952158aba48529dac34f06920bca9d9c14101f24ec600c809ca75f015c9d6c5f724c50be620983b509be0be29d5c6310ced4ea699583e0a74f0154033535b8b9e4d6a9d2c27523f209da9d1c05300cd47ee13a827710130e2c8fd423390120d144608848833701540b392df0bf208bc119819a909b015499e481f909a207a9d0c42f08c9066e0cd939f85ae0d629cec05100d14e6e0338009016d4e6601b841b25954e5e2fa86310b69484e9098066a72b059c17185fd032d4cf60b3933ca62317ec98848979222225a9c9c80307291e1e2fe82e30f0d4e460f8827687930eac1e453578c6a4d5a91fc167247d228e266851b1146240c456523f85c248fa9c7c05d24a14cce9998896a67b17f499e538d83d60d62926c063249912de25b853689d70ed403084eb07e5231e346859511ba242c46352938ace4a4a9c5c6cd0c494e2609a93878726054246bc90b11ad4e162df84a90e15237e47b88dea6c7074c2de844126c54cc62e484c12661211648e884506894e0e1d28276a67f17c499f538184420d629bfc6e90ed54df62d486a0a6f700cc03443f1876a17c420a83f0a6f3059c91f53778eb60bda9bac4c30a150f6e1d983daa6e700cc03353718b321a829b7c5ef0c454db60188066a6d7171c3135369806201a29adc3b3007a4d6a172c4e305ca04729b3c2b109861cca9b2c3a526c10a961528358a6c718b432a42df85b20b7c9965361828205429afc22525094d762d285a700454d6e22e83d888b7116c2298536a67f172499f5359828200e404f5357843e079403c81c6a6ab1d2c2da53538da6188a177c2e905de0d629a8c3a504e94d3e48588c70b294d36962867a90cb059c0cd47db8fb6)) (q (ReplayFast.packedGroup 6 0x160a3f9c7f3118553de0a286a508c553d62e986a507b653ce04b8144a9e305340efc80d0afd076e0ef833903b553be1b48087027953b61fc8fd8a9d7156ca74c71b0f6921263cc8848a9cf151438387af25b6481aa72d2970a6d538e2b09240a9b30d7412494d8a9c3017427654df8baa061221ac519086a12b2a6ec38f29b71d4c120c5750f9508f61208349047922fe29e924f117d53660dd81dca9af19a422f54d58d2e533a424c8490f59534e3f2851aa9a315cca67c38f0f99526e380836b0c921ea44898915107620a4a4d54cda3c61ef2a65c7010e0636aaa64c3870475531e2ea8180a98b17f40cb54c38a7e216aa60c49f01b952fe02d819489d713ac91982f2a90f521c48954bd870615bc3df54bb8c16095c8c654b98aea4a92150c36302de0c5c15054b78ba20602a2ac0df28a952d62a487aca463095c91854b38f361d0413d884b0f7952c60c6832ea95f1bbc25054ad8de2500aa55c0e7219d50de3be94370f7949860549260a953211441181d8a94f20c410c54a580be0652a51d11d232252862e8817ea93f1d543e5549d8f361e646df4841906621041664831902a20c2916d22d0539526e12b816f03b252661a1829ca92f05fca4ac5d50ba21ee2a14c5672851524e32885490f5d209e2a488be872f0d74a468851072e0cfc19e81dd053e20ec413548d904a20e4a4654918686072c14e548f8d2e4c32a46c1dd06860a7aa45c71d0f6952262e69340a90f226425754858fb222b2a41c6670cb616d2a40c37728bf15aca2f547f86ee1ef2a1dc919287551f61b387070f55134645284d0a8cf154c2b9838d24821f2c3e6865f28cd51ee34487bea8f309fc15c54778a521192a3ac5cf07b521264248916a8e715bca1554258a8a1df4a1287aaa8e321643d6546f8aa61ed2444c889088551b64218810a8d7154ca2754698bf2065aa33c5f5253551968f287bea8c7202c44e54618fca241aa2fc73f0f7951760fa945b8ba2060aa2cc60b04c61b0aa2bc8e70f4d515637a82b8a8a7016c011541983d60d64144859b2831514637f87011965513e3359240a8731d04a1586ff287123a647487bea89b220c22451e9870647a43de544b8bf60fb2a24c7410e8e38daa23c0e3027551168fa885aa8870aeca20c34f03ed50fe1a481f6a87b151437f87aa8a2b1454224543b8dfe20729bed3290bea4df2a1cc77d286f1f7c4905435913212aaa19c387047d50c625a8536a85f1d1c3de542d82220b3aa15c37d28531d043de428f851e2112a10d421088904fe1b18543011a03a409f54278bda1892a12c7df1225508e3fc8124a843221c40348a5914a248a444c889122d507e2ea817ea83b244c3ef8780a83710c429b47f98fe21fe2a0cc5a90ced505e01f817ca82b041439c82f4a8270c9c31454118b9605faa07cd9f0c1e3852a06c06107dd4afe04580b10496053495f940b8fde204aa04c5cb280f00d40c05405a5ca1ccaa01c0d5051150069f48358a7ff016408d53f788ee4fda9fec5730f954eb602e93aca78712a49e144bd80b612f29fdc5a326f94fe601d8180a7ef0f1c99592e889b7175c26d53e5807e4f929fac6ed05114fce0cc880910c94fc601f85d50566060a9f7c03d07ad13a62749250a7db175c02183dca52f01dc94b53eb838e0d629f4c639038d136e02183da89ab136c26a85368d4b0104352487f910e21fa9f3c14126054f962e593e3855a060a9f0c06124d94f7e2e183c6a6cf170c9b353dd885a18f29ecc5f10c494f2613f82f4a78f017493653bf8f2a107c31453a98bfe06629b2c1e106b14d8e31385ed0dbd4d4e44c8892a69b17540c1534384fe0e2c17a52c78b2e498a035c03500d5497e2e58180a28b21940cc8183101206028a0c5d7030544fe1a481f8a277108403651398dae189289bc05526d944d62eb8180a26707b40c043f180ae0fc2898c03502f944b601a8066a257130c07f4469803203fa231c4630a4211a225ec23524dd12de25e84b6a0d31c342da4049a0d2012402a936d27ba44f2890c3a502ad447e0f590d78c6a181a868c385074d42be2bf8847117142b60699278a15709fc15a50258bfa0662811c1c50b69235646a83e0898b13141ee490b8b4219da448c6390c0f01d40e34049a0d24454036842500da0fdc44892e910de207c2f5804b0092242c103818b0c0e042c868490b80924472448d13d009244ec02b936d26a521ae2bc81548d47489496a4607a4be062a2c7c5ed0b8a1b1431140ad8b8a188a024d06900da10942c78049222a44f43ba806d07ee4ba4434886b10be2244056841b225a02fc812803126da0044009890b227e07c4090809d08660504857802d078a128c2828579029e11fc3548276815b0fdc89e92e910de207c2f5804b0eea02b41d28331057e062c305860703fe09bc20d93dd03e244cc351843b22891a8e435889110d2217c1e1847f0946033e2bc8504815b0fdc974886910be012c0d4841b2752447c018936d0b72004c05692c7078600b42519343215502b6219843b278e0482024d115227a01b40678049082644d2024d12b0826435c0d49121074a44e402490ad26ca4f6481140498bc60eac024815f01a200b49a69023226e4b1c42e86a3000a02b40c540cfa76e033a888c43b258d033e06784132221033e895805302be01242099135019e408a895c4132255) (q (ReplayFast.packedGroup 6 0x16d293bc25124ed57363af85b4ab331944acc55cb83824f72ae4c14108cd571e3f28398ab8b15b40a655c3a3d657061ba814cab7f026c0fc55bd816256ee0858146ab731a649ee55b786c2209c4848919067e1f941cd5133807644caadac1130ada052a473c64708ee239ca5a55b38a5e117aad8c0f501360512a5ac647296956be12f95a6ab5b050423155ab8a9a53ba2ecc3cd0bb156a6459854d244653baad3c31b073956962da959b031e0bcaad1c2a903f5568637c934eab3f19248c8559d83fa07ec0de8274ab371d3c3ac85b4ab33022c0ee559782820ad2acac26902f206f40fb559381165402ac6c6910d2a16d2a7bc55f29ed4afe1bf92bea7ef11ec9fb52938f364a4a288c55b2b1910d62888434aa6f14ec257549186c65242a9ac7232a6953d62e994f4a8f70e04a3d4f298aca481277ccf291df154662f99536a9cf0d9ca7354fd8ada5462a4dc55d29f9511e18b949aa3d315bc8f4536786ca511a014c02926cd125e1d884968fa3058c3e8427d82c609f2215c3af085520d61d78834ab130da4a8a55678ade5622a17c37d285d545e1b69566a7bf00bc9ef54938baa545aa3ec54528f94f0e01693c289d317dc274531186d6524a465c3b526210f8e2f988ca809b01341f1555d8ba25572aacc2ab2ab113162e984c4a26b010c89a55918ac21ed2919c06324654e5e1c492a5272e1f2aa4cd49903ad54562a59514ab1f15041b2857f2476542aac6ceb70ba2060cac5c0f3028954d613f80f52a6956261c187bca8ab0db42a687f123ea04eca2a881cab0f041498455858a8a03941b6813aa85f15aca1755838e9e1d64a8955818ad60ddc39f94cd2ae555fe2b9838d0f9555f61ae8259072953d61ea855f29e955ee2a394eeaac7152cab1557980a208f2abbc523028955d62b285410afd55ce18f839ca5434a840a55571829a502c065556f8ada04340a5556d8afe4a443de556b8e3a1ecaa29c23b047e01cca295441a8820adaab4c3612879559e2a6813c8a2b19b40fc40c98a96022406487e90fd647ac44185150299559633a929caac7022409e5561871e1a5c3e453558ea24d52aafc34306e20e54160c2c10425557601d81f30309116622884590a6d0b4e2e6953085a30b4c19e82d0aab70e3c05c555981aa4fd2262c0410989555e7be8f7f034e3e12a92cf7d033e3dea997c24f0702086279cc13102664cba795c85f1e853ca67948f3907f63caaa8ec05b25dd4bae00b92eaa70b14b41a587cca65f059401d80229e8716e41e34f3b8ece13b2796d24f0f593ade01d8eb69cd354747344f1f9e223d5278ec0432aa13c0e0f794109dff1b247814e799cda3bfc73c4e659cf239940d48e6c9e233acc7424e619cc239940d08e6c9e1b01049974f019e0239e23edc7db27093c0e2fc822726753c0673281a31cc13bfe0d78e609df33cb47a14ef58da617cc3124eb78ba207cc0c04eb39d66014c098812f023601b427a81529d673acc75b803326323bfa75bd3191d663adc7864ed19e3e3be40d08f029d933b240d781a91de13b2677a81a31e013ade0188ed11d923a5ca9395251e3a02fc75b4ec9806a06bc76e81231d913b467748ed102463c7a786ceb31dff3bfc78f8f0d2aa63be40d093a71e053c367598f1f1e763c440d28f029dff3accaab8f3b2ab23bfc0d48f0caab306c40d38f009e77015479d55579d66554caab81af03464e9c78055579dea06a49d38ef09e774db4aa04f2d9e5a3cea9b7c78b26dd554e01a9550aa371b4c2e2867aa7b31b4c2e293d89d673acc01880071d720e94aa05321826204cc2d585ad00453ace7598ef3825e4c82759ceb300ce015498c951b1e223bcc77f4eb38ba25544aa981809d5f3abc75955558bea1a82aa9c1f31d1155460f794b6aa9f0d540978133013e028c01d81f6aa9b00c404f554b8a6a04bc29281330146027401e845eaa8f15bc0a6552580a248d29d4c54d06da1eb275dd1ed073139d603193a89cb3396472a80bf1ce93abe75d81a71d5d4cbe098812f265d3ae609781509d2715bca3991e7256d18962e286249d133a2472a8e891d2604bc06195251ce93a26749954100a2549caa38e8901863ae2aa3c0bd01823a7a787c10b18513a4eaa08e932a8e3acc05f95271e1d55260588c28aa8f01447345541aa4e5502794c3fd07fe3ca2aa2c3930665539e07394e6aa8718c499c5541aa823c6491a954301823a22aa1d54101863c62796c3f91e59550674f8f19017a48d475c553f8e1a1bcaa9ec12f02a954ee38687b4aa7304bc0a955378f22188aa9ac3250571537e01f94deaa6716a433f55318c624b82779c1a31de554be0bb81f4a6bb04c4099935caa5b0c9c0a8552b8422313aa94c5a10cfd2cee59d8089179d549e09795258b1a054a46dc8db24e20f1aa91c53f29e315a4a785521833e44f2a8fc37507313a6ea8f843f08763a6aa8fce9f08823caaa8ece61033e3992a8dd51b035a069c778551b9df2067c7815519821a0522053c559014d545e157817eaa2b023409e55138cb219942da55118ac21ed4920870d2a0d543e3d186370a6d54360b481670471542e2a09446a9bf0acca6f550987660edc22f44b5896a1412a83c6630cae16d2a82c7150e4e16d2a81c56728524a442bf550184aa0332a7fc5a30b2e1ccaa7ec66908cd50a61be9428a9f748ec2c054f9901a) (ReplayFast.packedGroup 6 0x31ac37f8f87017a3dca40dc1c9051605ac1a78281054607d404780950046270450c8029849e0624b8e910d00da4db403383f72052009401b914b0b8605d440d9271005210848a6566f86da1534b37571d849e06247dd571b92321ebab8cc1e906b15c5e1278fd4ae2b093c735571382ae34ec1d3570f9cd639bc0d88e7aaddf57b47bf56e79efe3d9c05f8fcaad6f042c187907112064392b55d2d50c4617bc3e756618642351aad8c32302ad4486b5b8fc29a77448469d5577855a55daacbc55b2b6134ee0ab826d1a76059cacb827f2d560bd42fe8199002e016c02a9660adcb3dec7c081af1f09598613f96612dca188c0bc85c7056d5b9613f96e51d0a59a2b30c27f1d0a59a4b728f8b2cc257c43058ffeadcb09fcb7256ab9a76565c13f805f03321694b738153025e5b8c743835903c25aac97656e98bfa016c0cc55979a765784a5f95ed1f1534ee69d827f05e25bbcb5895972dd23202acbcd3b04fe055cb77826d02a604bc17896b105e61ce4b87879f0ebe0d64acb81e12c52574c39685c72e235bc47f0570fae1a5bd4b3091e8ae1b5ba472456ef84fe0bcc178874f0eb61d6413f96672d62054c097966925d6046cb7780212b3534ee69d96fd1856351c05883212e17423c9cd8fe0ae13188c96a85ef0f915c0e2f7876cae030db48fb943b901650ea69dd70129b60474b818c2b1a765c1e05c97058162043483057038616042c879570182ae09b4b7fd6f72dfb0c2c08590f3263a3f82b7bd6f718555bee2508536adf315b41c1942f02264c4ab7bcd451a965bd61bf96c8ade746acb78cfc303523ffab77ce8724395bb61b6942323ed5bae1548358ad63014cb588066add30c847f056e7a74e5ac60bb96b0adcb599cacd56e382ee03c415a539b80a24e6ab70c27f0eaa0bcab6fc6830f995b767ea80552a5f54bc0335663816257cc344966310255b6e1c383a6ad8f06f411c922901521a0cb639546adb305e4a2056d7a8d253143e456d580aa4092b69c23f047217e4b68c05510c954be9b6952ead9f182c19091ab235e17b434f56cd8f425842b65c39302ad5b2634495f32d8f479ca5e5693871e5a4ab62cc5503123472b61d65f01360ab40fa531da63a4e8aacac6672b295b0640980b1105e084aa0ad41502555afe08582cead7b1a0c10c55d38ab6574ab5dc56f256d5ae62a4843f0f595ade7dc81a31ffd5a6613f966710121e84b4c56b586e20c1c1cc56b384260d0c16656b180660ad2b57c10b1a915ab664195bd1a915aae14080d305695aa614082b6acf359e46a456a7869e0aeab52c3610f555a8e3b387cead431c74ac854a78d12529ab4fd5f317415a76427839cab2f04bcacb8358ad3719acab5569984fe20241c587a32b495a5e19c8394ad2b1a6c94656938d361a64b0856918eaa4c3c3da568f8c9637a2b46c081011605142af8de8ad1719b40fe56898f9215d43b852fba5f63832b43c0b921015a160589080ad0747ac05882c90a2e0532b1cd6392ac55a06904929aacff31ac0c48d32acfb19a494e567b86be558ab3cc1891905571eae38924a8e751cc5de5677a626559ab3ad567282a052ab2ec7f104b25972b39c16b2c2959c613481bd071e1a5cab096030bfa48a2930d4bd24c2551ab37c7ad2446545aa3bc51d28ed59b61a382b4acd711ac06556698f4607041ac566782f21c8415b42c9a3d620ac1648844a8e751cc60455f38ade57cab32c6f50579598e417821aacc302c463f565f8136583ab2ec8510735596eae28e02acb358ec1ca565784f22112b2ac37f0299594e098828123f10b56109834305a9594624a92a2a84b1bfca1254f381e253cab27c6650bb1593618581892c9741c4a5f9148ab8b02c41bf95c4ac9320a44035647890619b436c564596be558c68e52f5a5ea590e00387728fb71b9c3bb87daab2f079cacb56418cce05e40fd54e58286026ca72563f80be0662b1ec72d0571584e07680f100454a561c6827f0c3e4a5498687552c264aec347869305e60bd497592e10042046ab1dd1ed028d58e6401839aac6f47b41cd563586ea0c7c75d956eac670f2c23156318dea4bdab17c3b52bd558b60588146ac0b09cc84053718b2e4dc2aead4b517ca5754b024e238dea1c8c3d585451c4558ae1a78355204558a61a782b6ac4f043469d56238dea1c8cb11562585061bcab11c7a90f5619242a28bf68fb71f6c9e15621856e0ae4b0fc03f030158763fe8856ac3719245f2529585061c4494a561988ce105c2325617837a48a411f921b03ee059c039805b2a9e05dc8a291f90b4a58561408022ac271c843cb5611a3f2487414185b48593084c1648146aaf30154abc560f8abe0512b06ceb70575582e34b86e0ac131fec09555cd8eca5732b03c359037207723f1c7e310ad58166e8882717ed580e11d95f9047d5806216842f038d552e29285352a961192811d21d20460d62affc03b24bd57f605c95ed210157ee0c381b4abf3016c43255b784b256daaf1c24f2bc557de30f86e0abeb0a0c1ac55f381620532af8c0b1190157be2cd85970ee157b60588c5eabd7019c21355e9a3da0e52af3c03d07b9579622b848cabc706248aa55e180aa0652aefc0bf205957760de8f1f240607d2aedc3cb08bd57660fb95d785460d62aeac5450c921eb2ae9c0f5028957462af809b028a0ab40fe55cf8d36)))) (q (q (ReplayFast.packedGroup 6 0x1c8c915d57717ed10fe915815318be00a4040843f0f3e0e24a3982452e8e022c0dd95ed025e20ac3f48dc50abe4cbc0a2848305565acc232574780522fb2b59d60106b110fe915843f0116317c0dd976702a60dfc04095d301625d1cb59827f070a5dbc409882f0426061c179914b0dd21cb42cb84e30ed55ace058837f29ee204c408882f10865acc694574781620dfcba3827f070a5dbc40987ef105e084c10c81870d060bcc3c19773acd61b62ba3c0b129ee204c40887ef105e210c10c86832e8a4cbc30f84830db15d16b598d1ca9ef57ccade8d4aa65f59aca7b443faece054c62f837f24560204ae986f50052302c6068bf701625a7c2a2880f102647d4417843f23ce0e143d5967706725d1221fc02902a65a7c4088843102620bc3f7880f23ea0204ae98bf70a8a02c437a812f2e8e032c23583a32d662ef413f843f04264cbc0c3868305e61e0c36c443f88d602040dc833906b21ebc2918533087e11945f256b38216062418596b2ae8f0e9c1c2964d177948ae62f802924560914bb983892bda5d1c5f65773a4560914bb98c5ead0702c41bf9682aeeb204cb3b882f2e895d1e0dd882b2e8d5dce1bf80b12ed25dbeaf98e12aedb0dfcbb68e4aad8302c4bb456adad5a59e4b60531186fe303405897692d3d48ae62f9473074e0d1c1c2931106fe5dcc6a496ad1c96391cbb7810b10221d04187833724555dce014837f23ce0dacbb7c02906fe479c0dd824b01625a0eb4197478fd20312b25cdeb1a3a3a4c6f353118dea054c01487212ece5dbc98892b500da3d9c0a080972e8d4c460dd977126223524b3c80b12c955dc668e80b12c99592e185964aaedf0dfc606976d81625da4af9576ba1ae0d62bb4d40b01895d9e0149738aecb248c40a956eaec74794ab35761ac920772bafc18705e55d761bb839aaeb70c8409657598a4614cc22f57578eaa0bd2baac85907355d4e42c881c8963151c25857519c9239041c08689043112c607284b0ae9f155c22f574d88f60332ba5c7fb024d5c060729700ae930c84095531186d64c449839598ae8f060415a56df86f20e046a5482b86fe47ac415814d0432158cb6f5683a3d65a0caf98d4aae8b061c1095743981a5bd4603574184a6092c603547387120e9a8f3cc0d2d3e479ca3942c1901e204c419882f05815cfe0d7914eae37202cb8d56e984fe452cb7482f4ae7b3ef47d881af1f815cee400838123d657cab9cc24f04aa2e82b9bc66b29c55cd64018398ae671d0cb98c495254315b4950572f873e03323fcc7f902595c9e2a39726ae2f5c5c7e6572d855a0512b95d3a326da015417d57298a8e0d7cb93c0e502755c0eb8191aaae4b014402a8238ae47219411c40298052055a159c2b32dff07cc0a254bf8cd650fea1f83a680535bfca5f80292a72054c9c6c79d0ac256449c694e2ae43182c8c6538d85620a9c9c68144ae3f0a8cb8c57179f66068c7dd5715a9c6054ab89c0e5240d5bfe1d094bfa97e28661c38a18ad9b16942d5869ca3fb55943ce91fca97f52fc1c496cd074d5b769b98033002603eab30c30b2cc152fea5f96cd84da00a43ce95650746054c8fec12f0ac25644a71865f03e247f41558144ad6317e434f54bf874e0e1401481532b22538c38e866b2dee5ac428a8189061652fc8a456b1990a5ac461556c38be6188ab3bc56f070609fc179914b0e720414b3b54bf8052065ca3494bf2bc217ccb6185152ddd5b0e33586daad631454b58830d22e55ac628a837b1c823204b22c1892cc5032623b80c898ff022409c4515849e098c63f4029805214541c38156aaef15143d3552f86da558a9cac6832979145601485150712055a8fbc36d23ed14560ab802907421452989cc8518563a4c6404515a72a4c4c014838506de0d241a38e112aee30ac6a5824f016215bcaf9880f10261fc43f785152dc60dbc1a49571018a02040fc96412ba619b41ee8d1d087a3f1c83980512a5d14565af836d2a2e1454b225617893a1d3438896248a2b020428a557780520d1c185810b21e65ac47f0539580520e14b7f5313874600a2901c30b22e500a601481569a770e0c2b79313297900a601481bd04ce480c69d8153025e5b0c9ca85970b4217e40c885f3089a54bcb0b86db0c7e4bbc0fa95772bb9585e33b8e872c2d4e56191832904ce06f44329603002e0154b6e939502f207dc2c796ccadbb1e8cb0456cdadba5b1e7ff81ad1f71582631895d8aa4b47ac0a35395ad9a4b82901c02904ce34ec90180289fdb0fec7f65203837a054c0978239272a0144901539582a604bc0de952f24054b061c196c6a407206c7439202a4e33f0c8a6cfd5034e3ffa8a5c27f05e134ee0148a1984ce0e9a014cd3b2e2600a40ab8329064657849ca94692e2e30ac6408e930f923212014c1572e2634ec1918029143230ac12780b120533f54028908094330bf4085837b2bda051c4e0d6091021206e7e18fb9033e3f52014d71306460ca469d8e1102a604bc40d89c1005230ac12780b120525c5450c8f7ea0534db40fa92c1210100a67088d3b2e260c8c0a9812f10360ca44e082fd03920a2c01490291d0e0d6496096ef2bda5492814c10b26e64db415d81fd028a574c2e6851d0e5a1ba409587cb0fee32147b9d1eb2d7528669608358938304bc0bb82af00ce3f541278c811d0e0d6496081e72ba6) (q (ReplayFast.packedGroup 6 0xc84b3b8f2724cd263e0a9812f2dfa0c8c21f838b04fe2dd4bb796fd0646054c21f838b04fe00a45ba96b704d6263c1b58b030c92091458280292dfa09fc989843f071604bc5ba8deb284a3d5c80092672746452a6f5c43f2dfa0e2c13f80291c462434a4f8e12960b0dacaea890d122a527c3f7976b1bd52c0e21f827f071604bc99a8029160a2c0cbb98e44931f10fc13f838b025e4cd4014898f131a3034bb9c7212cee58840bd9771a4ce4e9c743576f8f3e499cb70576d8ca23792b7ed6fd02ad5dae23b808b01995d9e0e1809127155d160409744adfb2dd469483a52df959d62e29708ab63172c2e382bc96eb2dd4ad8967502ad567e33e959f1bc95d462e6867eaceb2dd4b3a8fd52e8f4c74875810b1a515d1606f8144ae871a0c054823cae73502c0a3567586520bf421f802927d259d434b92a50ac65ce22d4c5a90b421dc2b9cc2552e715d063fd8810ae732ef408589c1256d59d612a967482f703c40bd82bcadef533c3e485750bfa1dc2b77d5c70f7d2dd6afa815691fb00a46048b7511f950560b48167047523f613f8029181a3024a4f87f711fa0c84a0a877ca60f0dac12e864911d64c1c3d456e98aea1f3ab5bd5d301ea4fe2b56d46d0599547611f951d0475543605a950cad3f0ad486b8180ad0701449775675977a30347498c08acb715bcab856518ba219e2b25c7470f811c8613f87210e22569299ac7a32669583e2d08678abeb5b6c21f55e38f4257d2a79d2ef17c94fa612a8263180d2f9611f82390bf221925bac6ff17ed2cfe5ba8b3f01122f9203cc07927d140a69b680310022027221fc15720521e7421f8029074254e40a9856129c6564415882a72ed605125bac08716e94c4e2af94f2a3cf4dcc9b68144a053054c21f802902ae0c8c1d083a52e7240a4b6b91e7262606ecaf1837f2d59578e0dd8029087e055cb9c83a106460bf41b595e3016220ac3f487f710460314acc80811a3a157cb288144abc710fc0ab83a106465b5c0ab83a52bc54c4e0ab83a50646596a8f3d7391856042c05c95ed2dde4c7482c5029805210fc0a981572e720e94191832923ce4c4c0dd837f2d5a0dac058968312123f5481480812c964dccb0751e7a3ce2e82b2dd5e3177950b63a1942caca3037c096564d86ba0e6ab11c18705e1388eb118e22a7f3435c9fc82b4a9ef24343d654a7990a5aec615549f8ade0e0c8f591e52ce9479e1bf91e6a6af0e34a4f50d7856a175415c4345868a57ca21fc1570052435c1c483a7087e09c2464c683254910fe0a990d707120e9c122812f087e1e7490e959129c61734053967d0cae1b24af692a50f9215d439c802926ae596c1bf881310221fbc417884317da232454795cd2e894d5e635965118e9435e0148c5f21ae5d0421f81532b221c74ba181bb294e02c41bf838529ee204c41797512dee0e8cb5b50d782a6317c21f95910e2a1c742b094e3014e1e74014967d0cae2fb4b2683a70da604bc5f6837f0b9a02c4b4f940521ae4d5c0e381450022537c9b996e4ad3f02c412594f7102620443f7882f10862324ba2564d870a0dfca7b88130fde0e8c058824b2ee2232604580c4887f10fc01488c90712529e13883a6a4071ddc1674dd186fe02c46e848c9805210fc4644dd1a94e57ca464d73904e20e9c1c288c9240630aa464c0b12c9a5bda1a2c815068910fe46483890f3e5d1c21f8c5f1c220dfc0dd95ed0172054c014879906d6374413c827f068a2054ade8d289ba304bc15c962106b216640e3801126e63e2a464c43f2e8e2324bb38029284a09e41a3827f1ba206ec1bf94f72d5a203c3cc836b106537460a98c83190a30ac1b58dd12cff042cb35c30b1381509615b85d12c414c461b5943c91932324058837f2e8e06ec21f80292e724c44a12880f102620443f7882f10860864341966b04fe0adcb1085cb2ee559ae41280b10376054c01496ad0f320dacacc88332e8a09e415b82b9226a0504b358462a84b02c40a394f7020a09fc8a596e905ea17f40cc80551f154c4646480b106fe5d1c0dd843f00525ce41a38385056e5884a7b85cb102620bc10c868307461b6a464c43f2e8e00a4b9c8c83190a15bc1b58153005223246e8880f1026204441287ef0ff64c4413f82b7057205b489a8141265e3154231846b2bda032a997c08b0ca2076a988cc2b2457042c6edc30b025537461c1856f2d76052cab78c2b020a31d413f82f525ee1ce43ad8c6b19020c84a1248c9868e0e1415c8c2b01be042c95b830b0f5f20443fd8124887f054c62f843f1bb60e24a3982450d921b54af692a50f921474294974703761ba4097879f243a173431f86f510561fa448680c50102022cae9872d0f5e1d4432c88c908c11ebe6e88de90a8a0dac3d74ddb82a61bd462f843f0c7e48ac98880812ba6022c05881bb04960dfc2e6932f04fe0e14bb78813102220bc91b8213030e0bcc8a587390dd20414396875b0eb2376c2af86592aef051497592fc9bb737ac6e88ddb0ade4812997c0b10376092c1bf94f72d5a203c409836b23ea20bc3d782130a8a59fa988c0b10376092c1bf976d06d60774411882923d624540a6850d0f5d48ae62f815306fe10fc31f80290dea302c606969f101e47d498880812ba648aa988cc5f00524c4462f837f00523034b4f880f23ea302c21f863f0dea09141d3838523ce) (ReplayFast.packedGroup 6 0x46b4a509128adbf47acab75645a83e52843d954a9a6e600cc00980fea94f0204b0353b58f5e052a71ad21d266a0d6493395a5276a4bfc00b80211ba31d6c08d4c83a7d209c4bd596df19065644a7194e90dea18fc6e88ba12c8a2ef26e8cdd12dbe1e6c1b1816f295206eca534c07980e05bc1c28327074e09c418a97f50102022c6f2855f028a505c7da9373031a014c71a57f5afea1cdc0be80351ed15fd67da902100624e9c9db8e35a1aa4ddc0868e34af570e14bd557f383e20512bedc6492fb55fc61089154853f0d6c14f57ef807e07d2bf6c09b2cbe07d406f816d05355a3e165814a9817586cb478c0aafd707c413957e986c21eb2bf3c49d0a6d5f963a6875729054da69a293688403080416657e3ad761d04bf0c8112d7f210cb5f57df86f60e0c6a557dd83760d8c41957db8e021ea2becc66d2b7d5afe13d83032d7d049e0868126afaf168c26e576587065d94a2f54a798562e8463594a706c6039c181880f10720a7a234c00908d137461a1827b1ba230aabeac4a12fa715dc29b57d1812a0512bcec0a92f395db608690f2aebf203c4098833105e09e4baf82129c87586c6f48c0b0c96390ab0dd76d0c8e586abb6d76d180d5f3e37688fcaa1b006c00a950caf87155c23397c308c95f362e98732af9707d431897c98ba219dabe3c01b002a02cabe2c65f0ce25732b11c34304f2588c10957c38796123abe0c5570a6e114c2634e278e06389ab44c36d2d11086e133838704355efe3a08b14af7b037c14d498f8706263abddc28705e55bbe1bb96eeaf733f547fe80c31ee95ede2d385ad0d395ed62d780210511498600c809e9a9347ac8f292609a8b34746a294b51a915e8e1ad97a2af671a24af680b9017641ea6e8c2531ba1592e2b5964aac730d7cb1c57b186ce52d2bd7d71b244651f2bd6c3112e6a4d9abd5c327074d53a62ac94e8af53317c3448e0caf4f0a1417a57a5aef6213abd1c3772f430c4c1cc579f821a04a2bcdd1eb23ca551ca5e80a92f35526e1d983b72e1a526abcac55d2f295e7608287390d06487abcdc68304855e660c7921eaf2f18fc92057958cde5e4e38c87b8ad470e34b5150698aba4a743da865d0cde41a2bc8c5f10b695e3e38d87b8aa2b001c05b423384f608cca8a56dfadbe30ac1be8c84af1b0dec41f91eb059a051c0c380a9047101e611880788397072c422576baed65d1abc5c37507295de62e89778af13063411c578785ce08e2bc2c1bd24365e0e0fb97818076172c0c152f1850e1c3c978577f843a4ed2bbed02d0e6e4472bbdd1eb2a8d5de601a8182aeef05bc5f65773a3d64794a4f834f24c1086e0de9221123e203c930421784360cfc10b57718b9607f2b19c4832c655dae4058919241d5d8e18a832119dd5d1e2a69366ae370d942a380e902755c0e1b88398a4430db42a687f123ea4882930c38324c15a26a979223296956d61bd95b4a443545c91087acacf340ec39b9128a283010c8a0546d822615b4167946d029559de13596daacc70c2c18a8c9aabeb002c00980668e3f1c7c2da4c839906392c1c095f4ac5f15341b6971b2a2d57d628a8c832cf2392cb318e42a69b07e40fb803b2699575600d800d013d573e2948460aaef00ec01c82b4a70359842844b15aec6213a47ec6992b9d10fe31885f90d3900a60ab95d5087e0e94191802927d23f5401493e92e8d10fe21f838711fa1e740149539162a0e9cafa827f25764e0499a926702a61ed48a582f31c8a1c5439387652aed57d621f838711fa2c54053879d2a724874aea802902a61584b5094e32b221c5439397092d1219ec98995f5069e0aac0a2845708ba142cb30962f0d365bdc121562f8e4e1c54a8292eb2c5d5986977805d00a2109aafac8fd2b221c9ca718029087e0e1c3ce921d0e2a5a84b44867b26260e9c1ac969f04424a942ba9286967f001c07d4b15967e09fc47e8029087e054c2b083872a721e74722814501e203b4afa92672cc259dc58a5661870e09fcb30914b0e3a1e741ac81c3243a008c08b9286acc350943dc51b1857200fc15b4e4582824fe259fd5d511fa00a472287b52b22157459f80a3091a4bec8234e459c8a0a0c47e95d50e3a34a47079661236238329a2c011000e0282722c8fd00523914a1287b29c8b10fc1c388fd074e1e74aea80290e3a1c54bb5856129c618fc9a2814501be383c69496611c8a46c670987412362182cb814e459c8a5dbe09697412d755dae47e871d2cc2029c0148fe12dba37aab44c3870b56168434c9689272d4e061c3851d0a4a4e04952570d803a003c04e56fd8ade0e0c0a556438e5215643dc55478706551a9a2d3f9268a3c7c1ac55d5887e0e1c47e879d005209acb3e83a72a72575434b956102a64a942b095910aea0ac41538787028a0d6411e81c32c8602d2aeac43f070e09ac1d3832305fa00a40a995d5005223f4b3e85612b220ac40a281211fa9575612a8c0d177a5aec08589c0a003155c233852f098d390604095009c47383423d8d9c9bd75a7c01a82b496eb0fdc9ef4b058c162c14a1e4b038b46188a4c7c39923da5aea47ece1102ae10fcb7e827f16ea00a4191826b02a65adc4c788fd2576141247ec12f087e23f45814b058dfe507247ec43f071609fc01496b711fa04bc1228b0526265dc421f838b229659dc9d1970c96070e2c13f8e411c8a))) (q (ReplayFast.packedGroup 6 0x1494bcb8f1e8463156495987b4844304343d7956e841f47ac41f8845028e083c16642158d1215bc13d837d0f360934bee81bb123e203c41687c12d1e08520cdc27b2fb905c60ab802902e20e240a9812f0f3e08c41108515065e536c08e96270d3238341318c0b20b257b40de844d0472066c7d04c0b82a608c4110851502e20e2419794db0d32072417e812f0f3e02e43eb81bd2d5e0d643e4958b2c3607d40fb809b28311a66b13811d27d243aa28ac3a5044308c40b881532cc60884af6970a84430e241d3812f0a2a15d43e592a52cc61e7c110835919ba57d47f04515acc60474b1390f2846305c41c48153025e1e7c34c85151afe08c460581bd19db0d6416b8238981705c434c83271c1a0e246bf8e0f181659d4a508cd124622fb2605c15329c633b2118c171071235fc34c83271c1a08c4b3a8e0f180f098cb90423182a605c46bf92bb0d320c9c28a8231037a5e1490d81f72b7e02540c185d7091a4e02118c15329c605c41c48d7f0d32383428a812f0f3e4fa46058e2304620d6416c8c070f95388e0a98d7f27d2538c0b88e0d18164a94603cc0700a23f526bfc3a50d31145634c8515074a57f234cc17107121a641d38d7f04ce383471196751c1e5d8c30591aa9c8704347d14e2382a6538c7078ced99a22fb4a238e10980f1f5c294851d016a4bbc00493cd02891a660a9817107120e9c6bf826725761e7c0978755261a5dfc34c869b044e0d6417b97bb050a046c00392eb02fa301c7118ced062a3342711c5c50b9a1e5a676c17126ae14a43aa930f02a6538c676861d22ee123c7118e43234533b65f68ced0c923842676d1592352068c8924c07980e33b26bfc0b92bda35fcbb1908e9aff054c0b892bb07120e9c13895ed01721d549ab930d261e14a46bf905305ee0bcc06c811b000e014c97d93d70c624ce40a2912b0f2d4bee0a996c525f612347c156c58136597c9e6d7c301fd414e13892751dfe17e4003805f0d42166431c818303f6026c0a092fb091a414c091905c9aff05c49ab85290eaa4c3c986815307120e9c13895ed01724aec6bf809b2cbe5b1417b93cd1f015b1693a8eff00265f0c93c8466acf304bcb3c56af8e720e243cf87d719ba0d6411881bd254a2ef45d8857504f631545fe56278216589ab46d7b52f9d59e62b09680acb70decbf0564b861e04aa713c36123e133c62ea872e9907320c7138cf099071c04641525baf8e496c2da561b871e04bc3cf95910e321c3490e83592f6a23f2af9c5612fe6538aa00c019050a50028bfc6b72309302e33e8c0b091a4bec8bf55f18246431a909c051242554560049514ab17562c90d85d10306567e00480070169562e01d92ef2947060c009859b051151b62ba87cc81930dfc05880c8a4b74bac00e80b2a35b41b483281a3211145de30e85c9091e117a85cc7d705113c6e3388e358e321eca6bfd5ed091a4bec8434d7d87125c242e385c50f653376378828898ab0deca3648378ab249020b8c1711c251056085978c839f591488e4171805233440b8815682e7156c04a958a82e3073c41b879d0052054c0978cdd02e206f41c3826706b238d41d3417199ba073c41b8e0d02a6538c32f95910b9a559401485151afe5d8c3058c55074a3f548c6806d00de107421184152d8644748bb918522f645540b8817327ed315630596cf1fc246ac344806d0846315423b91a699bb073c41b81532b221584097879d005233740de838704ce0d64bd58de51afa4fd266ec1cf106e53a4706815329c61584097879d005233740f281f1074a0e8c1ac814501aa03fc01983151fc120de70681cf02a604bc85c838704ce0e9c41b826300520cbc0de8f1b06b20b5c9604837870e099c1d397ab04c620da6a2c05f24b520de17e8fd5263a43acb5781bd025e3c6c1ac827906ce352441b890d2fda042c6a250b981765ea4af680b9214138d696082d7065d37960a293f103e936061be964a9aff073cab28de708ee098c64083812be2596a6bec01329e5337628a81cf29c656442b095650f3a5eac014966319ba1e441d08515025e073c0148d7d028a07ac0f9835927ea004c0ca936d2e2d35f6014966301be35f4bb78c2a9afb1454bd94cdd9f8a01b4af091492d8a11dc210916a97ef02c4ab84bcb870257ca0e7c02919a22f2c1ad93e906ee0e6c428839304ee1e6c01481ce85230e2cbb941cf97da05bc88e94a32efa507ca0b81cf232e42e4148883297972f2c5fb4c838dfe33725fbc02919a12f2e9f4802917ee054c64182771afa2f2c6bf816f2976504488e4c8397da4fa40148d812c8a320c0b793832239320e0148d812c8a05bc6414d81a7d200a46c0816f2cf20204045968d1bca379ca238de89b0300a40b797632359320ebb1912897ef4fa4014815317ee09dc6be8bcb02de528c31f864929c636025fbd3e90052567ca7196450c7e2fdcbbb94a3074a598c8944bf7ab3e5644386871900525914a74879d0f4a04bc1c28327180e5eac6418e35050a586c5fb80e7062a42f47f0803301fd586e0b783152251567ebfa8bed27d200a40b7961b2cf20204045968d074a567c6f4568d8abe05141d29417223959e61d2977cac3705bc0149663235b59e489491ad0102505cb4681450abe586abfacbed064e00a40b797f5062a59e489494172d195fd60b783270052301c3248315235b) (q (ReplayFast.packedGroup 6 0xae79b8eb711de60bcc3785e70b720f7cbf68d8d084e00ac1e3885f07c1179e75180c31e2500aec3785d11d6e00b40158e8f30d63a549f181b11d310f862f397ed10d20f84022912cb0e723bcc178f37078a1b62c34c43d15010f163d187a102ca172c1e285b5150210ec21e9868878b172cbf687a30f421e742f998730cee61dc78392e910d261d442f91331d4a00ac21e83c51b1a0f1c30b84a30b7e1cb47a9587586ae0d3411d9874b0ef10ec3568dc6b0eb3c1c78a86b504123182c39c5f30b965fb43d183570f420d340b286a90c2a61c421d843d30c63c1c75291331e2a08ec1048c40b0e3371c6c68a810c2a16d2c37c7a30f3a17440f7867eb0db00d4470404b80964b5ac35c7a30f421e740b28eb70ba23a8c2da86150ced61a6c318f56b0cf07b4090586591de3d22c28c02b30a1618e75b8eac9da710ec21e8ed31d6e3a3ac2ec7a10f3e17f4171876cb0af21a442f985691df44ec74347098b721b9c3bb861111a6217c47783c907861c24c2e8e7c91ab3afc798804b0b722352b58c7a30f3e089cb5858579eba3cdcc2b8edaa7c700fc9f1586190ca3c2ac2fcf510eee3d7273bce7707f239c2c17c5330a46118475b845eafdb60bc74352e79ce60fec738481fa4e614cc2918f1d25ce11922cac15f0dce0b2c2ca818b903e062abc8c1650b965e42ad0c7a30f420ed4bf648d791ae5684329585d8c82000c9a7585b8f421e7cc2cc5fd0ed561563d0879f0f1a6152c2bc3fb278561562fd84df0ed533c63d0879d055e1e4c67858538e7e3d7abc8c7a30f420ed4bc84773807607b43b9585188820f1ac27c4e1281961363d187a102ca0ecc2eb85b4b0970ca4b3b540388e6191c79642a98552500a107c37506b609ec1ca820f109d5e1e1a79786a8470394a119726b0931a24949584788fa02c4c2058458cda1b7ac21c36b0c923cb2b49c79f2d2561062b4853f1c1960fe2b48f2ca79b0e2c9e6583d8aa6522ac1dc3092e0560e61c487cab06f042c95b83030f5d60d67e181a11f7160ce2168464b06306848aa582f87ee01b2c16c41d00d94b9e0f69134a27307b4aff4423884644e246dc5eb25cd2336220802b11b62332c15c06d1fc153361bb856b299a5d72c14c55708cd571eae3947ea52315a42c092912acd609e23c84751b25609602a8198967f004c59f582386920e9aa7dd4fb02714cce29d85652666481ac10c10b06f64fa2c0fc55502894cde8fb9337029560769b393372add5e96bd2839c84b7096cb26430d8c160c343c0581bad4a1de41cc581986c2096c32494712c99605e35f87e1117960561c787c8b02717c41f653dd8cba4f72bd0c38328bd51ee1ad97a090971e6c0dd884b28f560462b2857eb01f13dc0a95487a8fa1c1ca4356ff825e5c7c29196feadc30c94b704c7f8a9631fa94ac325252956e60e295b8aa33171ca8c550b86ca542a274c06109d1514e1aa8f1f0c7e07e2a0ad41528a552661b1949890930d84424548d86c65232a59c37d29653cb629f8f2c89d7018427557ff86be5ffab6cc5c72db151962b394650afd5fd627097f4b01b45dc45b573d876a059cb9e580b856e1a9415a580986d61eaac03c01901f5601629f854112c1600e1b4813cb00306c40d58fb6afff5cd409e4dd78162375a911d223104d5ff61ba956eaff7017c97e565581625952bfcd6e7017a03047b657f781863d82bfac06107e55fce008800701395066a0c8580afdb17fc2da57e1807a0f62be7c3832525579e22e95e6af873f5c1fd8fd8adff0ab4b7f57bb9f9a3f1c1fd8fc8ad1f5a3c2635465a8ca22dabdac347056d5ece00c800b01415ea606b80faaf2f067c7df577782ca5ddabc7c5610f715e3621383b3079a16d2bbec37725254c0eabb93029f7b136c0f684629f773ef47dd577782d207dabb9c53d0a763582628c53d0a763142bb7c53f0a762b92baec3612eb95d8e26d8462aeab22bc3a4573d8bfe544a992c5cd264a19fab90d6210b461cb2b7dc5c70b960adab79c5c907b535e63a087471af14aae1bb92aaade3150429e853b16e15b3e7b48fc501863f6ab62d5050f7155b62b3956c9f7b5b140d381b11f795b167e081a51fb95abe07d969e85030a04b5755338b3654cab57c35305065beab39d67305720adc0b29612ad3b157c22f568fa4e60af2b3ac5690fce0522b31c25904a225a2b1ec27f071a0bc2b0dc5d1280d54a62cb952883bf15a40ef8148a8630dd41cd4b798a7e150429e8b78897712eca18561584be093c61a55fd9d363d52af6c5cf07a9579e2e795e6ab170d1c15d5489871a1d7cbdd54478ad2493a035c05700d55066406814aa7d315a40ef814aa3df0dd48f753cdab9a1f3a3eac79f04fe1f529ded6f32de23ed40d1973c9f773eec7e681a91f894e068f5969ca5e7172c2e392f303fa07dc01c96a6a673172c9de530f80b2016c8a552fb86ba0d844cd52318a7e14f46f94c39849630e25cbc25f172d46a623c8d94a2ef47ac95b5159a43a58541ac4b97849e09545cb51258b46165c396505386c25d54b524e23aad20d849064e0d8b0220340a64dd786fe53c26bfc53f0a7a14ec6eb4cdd8e2e131a374c2b90dd2302e86b963c8e3f22c42c1420f86fe083a387c70f0e3d200eac488032c9920fe2d7859d0e6520b62ac978e8f835644a4494e28d33173433d4515a26a528439b8462849b) (ReplayFast.packedGroup 6 0x22ec3f891f50baa1fec8fb951727522a1c01683e109fe217454c84f1151647dc070951712520ea40418005021e5d222f1c0892841177e2b284f9155d17762db85dd0766296c2108fea8bbb0ecc8db45db910e110a2dbca5b06da15342ed85dd0ee618442db86550bc516de2a6836d0bba1dcc308846b0bbe16da3b9c4f90a0213fc577877315a918462ee85df0fa6184456a47d38bba177c3bd836d09f61f4c48b91e12ac51f4e2a6885b0bc11dee58484fb15bd177e2ee85df06da1534b808af70ee71254b9380e50e13201444c84ac8bbf13d42788b092e022b522eec54d0e1217742ef47098a9a1dcc2efc8b90ef6177c27c87088ee711ac3e945db94b6176c23587730bc616dc2a6877b11721f4e8fa93a907661fc4a8b80810c7e118c540477b8bbe13c455345e388d613ec2f18a868b6f2b5454785570b6d1dce2ed8a5b0a9a5ebc2ea88b90caa1c2427c85df0bc11c26b808abe8bbf177c2bf465588d614042f197011531194e1bb83988c23003c09a801d08d6178c04f83b3150e02242ed903e8bcf005c00780668bc715442db45e1805227c22efc565155d17761b687f123ea5ae4a8b45db887a10ecb3745d58fe247d48fb84a9103916f63cf8573241116de1db83b32a12118431f80812cdd164e297974e8b2317d4364933a85b70b6c9cf44bd8b2e168433d4417abce13140a2440f86d6192429f87ac87c316f4c2843df835a0f240d7916a879346840d5917c878f10742e488ce878b4904a71855302a9057e01783c88007057c0018417078701b4743415f9e92000c0af834d883601b20e9c36d241a4ea20afc15f0006074c78e8e7c83a7057c73e8e6b1d6e030c72b415f9d0e000cc26815f0bea17e41f080432fda4e8c1a6852b0f3e0d4c29884ed05f6106c1e3415f8c7e0d5c1e181d308d60d340af86dd30da08fc630824f01623ad20e9c003078661342ed97ed0c065e442f685f303a660b41e243c79b363694b7c8d0e878b39cc7358e7f1cce18b4104934725d10f0e001846b103e106c74341d38d761ab478985ed1e2d057e35b86ad1e9901be02d80b48057026c0a940038056000cbc88f4080070f1c037846b305e0594001815f07c239f42e8986f2b4239ac0d38e6682bf000c1da806f08d660bcbf687a306ae1e841a681651e963cbc73d8eb70ba261bc75195a10b6a3c4c21e8f050bee3d3411d8209082630fa001c3e102be0ed403797ed0f461e840b28e7b1cfe39c42db86b70bee0eac21d85b50baa3a041e281d31cae0f7c9e788d311a2217c47a911127860f0c0018e5d11ae164c2078e67034e39ac0f68737055a06a4737440f8bee4de403182bf24a2132426f87491d050f7e73d85e30bbe399c741806324ea4cf4b8741d388761adc2db92b910c2217c46c88d30c2216442f186551cce074c03192751cd50f163bb877b1d066154737415f80de5fb431686ad07c239ec73885b70bba10ec1e28e6b07be395c95c885d10c2217c46c88d30ca64f3c05f8e5b02be399c1128e7482bf39c41d5815f03521f4c73786f719e23a021efc06f1ce210ec341846b305e5fb41ab834d22661dcc2cb85d51cb63a046c683df24a2018c73382432a550f7e26f84f91d061ddc6e443c580de0f84738843b075639ec2ee85b70d5a1a0c31f83b508d660bcbf68357069a1e741a98531048a0f7c46686dd18ae395c6f783c5047600ecb87805d247e4cf4a0a8cf101ba3a0c74082ad0e121c1c66243c5848a1a0c1ab834d047e39d462b820d07890f8602b912c80df3d240158f4100de3a1a1efc1ff041239d473343c780563d02037c40f00d500ae015986480971e8c2f6879f0d3900ae477982f0f461e843cf81650056012c2e585ed25d616d4007925f00de1a741ab86cd03f24db4743406f8f461e74362867680973cdc1ef843b087a012c7a58eb71d45012e79b83df087a618c015804b1e6e0f7c21e84bd0bc210ec1e386a92fda3c5473e81b1034e3c8478388d5109a01bc8ec87771ea5012e0158f3707be10ec21e88ef305e5fb43d1879f30de179c7a58ea51e0e07b4899877303521cdc2ea8ebf1e420ab4c2b804a878f23bcc17879f078e3d2c7528e8b244a44ca1efc02b1e6e23bcc1783df2fda0f841e38e8f1e963a443ed8f130d76364cc3684269d230f1c7a596b11e0a16f4bf6879f244a4ba489988691d46217cc284e8f91de0f84c178dc707c223bcc1783c70d6e3d5a745c4bd0fb71e8c1ab834d0f3e1a7405d85f904710f860158f3711de60bcbf683e11d1e3adcc378ea30fb63a2c25ec4bd1d2261b47334e91834e61b47354e8f87c23cdc477982f2fda1b8c7a887db1d1e1dccc368e569d1f3a2cc338e5a8fb716e41ef804b1b1a21a4213885f1e860f0c01684a31db63ab40a096dc87c302fc1f045e7844e17e435343e19d8a61b474343c59d7a3ad40d38eb080573d644778f37305e0f140159877078e3d2c3588dc711de60bc79b83df078a00acbf69877078e3d2c3588d9f084e10f47529867226e61d21e3c7a30f3a5f22015c8ef305e3cdc1ef83c52fda1e8c3d085230f3a14c40b298731d6e174433f986f0bce00aca418a5b1502109c21e8e9503623a649f1806f098e3b4c75384a9154d00ae79b8eb711de60bcc3785d10bce5fb42d2802b087a3a540d881a71d32395c74893e300de00d42fe8ed31d4e060c754828b0fb5))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c72d92bb0aea283472e8bf712953976097855f2411396eb3e85791cba16742d7872f0042003c07c8e5a9cbb59f42ce85af0e5e0ecc1db855f08c2050472dc50507660ee42ab84c693c70dfcc0e41999cb616940108017146a278c50692bb18aa0c8c1358199023658f272dccf12cfa2b1472bc53f3041364e19483a697ef15042bc8bf699e311d45404c55864651ca094c0e302512fdec108ab2961f150429e89469253130c0a248d5936e24a446a4b0986fe2fda522d1eb2ca924a600e85ab2aca071c2d2859d002e003c0c082710332019c4948a4516125eac5874a45ab2204bc3ce82a714892c26097879d004216bc1448a4587420d62494c017001e5644ab2827100ce16940cc859d030233c43c78fba91ab26dca7195910ac204bc3ce85ab0b4a167400b800f0cf629144948145223e07cc5848c552f560674033878f11a931562d2801718aa0e9c1c2819d19e316942ce8017001e019c31193bc98ab005c2d2859d0042003c2d783a106b20a2416b8067161f188c46ac017003a02ccaab971704c62352584d4e30ac205140f9812f16120e849c64b09acda0e9a494c9b729c616ac2ce867b148a56440a0859d004216bc26188c124d224a2522d5910042003caf983a323fa44aa4dbc561076a005c00783b329c656445228145136e1b543698067084e2c3a4dbd67d2b22538c3358561148a05145598b092cee2c3c1fb83a706de51cc4338563098616942d586a7136e14ec62a857d116e47ac662c14d18af02c44d94c558d5216cc2d5859d0b5e11ac23a98710dc12c3e010800f09864dd4b5080fe961356442b08a45028a16742d788c095ef000c8a24aef8cd2538a572c0f9098d2b7e33587b2932b15744ca4ad5825a1fec42983988f5f5ff408687ae95a30c441cc4a8b876e0ecc3368a8a954f0e947d94a998042003c07c4a9590b2547a522c00f003a59f4b9b80a093ef1e3c3c98fdc93db0c8c86848fb86c258d246dc55d2915235e13f838d2ead21b62ac84c6860b09ec182874318a921a605896e490cf1e7409785612411218e13f83230571217e4a389610b56167400783b3003a029433f892f104e194448b91bb209a22c421e858290330d84b5a46f984fe0c8c2f4c38505e116de0418a9d0b56167400783b3003a029433f899d011a562481f904d0fe210ec2db45bf8c3e1b8a253d23b0b050ea6054814882bf008400783b302be48240978f330f6a129c07d83a91dad129e09795390ee613ec46b43a9895205d6572808312a1057e1d98f3700061e743cf83530b4a008400785af02be128c2548edb01fe0adc0ba83a90ed63d7c25386ff166e1cfc57e44a78f3e16bc2d2876b1ebe0ed47a08021002e2bdc265811b1ddd0ea60018efd0b4a005c54c417582be0ecc79b84a91db6005c0ba84f915a905d6264800306a6057c2518021001e0ecc79b84a91db603fc15b8a95094e16fc1da8f410f3a169400b83b918ae0fdc27a886316122cac37c886709da3d7c2f4886d02ea21a446d986082eb0ecc79b80031dfa00bc0ae879d0b5616741d4885f10324d3c9ef81750c8610cc0e4867f1ead21b62f482bf05c21d2478588fb10da236a433c79f1662159c3ce8b2b00063bf42d285af0eda61741918f0b148a067c1b092aa90c713d400183530946008400783b31e6e12a476d80ff056e129c3ce879f0b4a16bc37f8b0f166e218c39c876d0646292c1bb956c90c727dc7af415f87663cdc2df800306a62a9c4318a9513ce0adc4f6815f07ee315a0afc4c907663cdc0018efd076a3d042d283b902be217443388db1e16617494584ec93db2b7c3cf8aeb0b4a16bc568876b30a5218e55383b31e6e000c77e85bf0f3e16942d789ed0516315c1fb84f102be1dac4318f5f11e21b9c38589f7b0be109474349ed95de27b42788c5693db1e7c50089f70b4a16bc3b5985313d92bbe0018efd07663cdc2df83b51e821e7c2d28021002e16bc14a8f2718ae0fdc278815f0ed621747af8867009a3bbc08f82e125d23c2a553c017001e2a9c27f8aee98af005c0078aef80d23a1a56ad37b1d0d2a9e0018efd06a6169400b8a9513ce0adc54cc3250f2a3d4443281a31e152a560018efd0042003c145829901fe3b6a547c3b707723d6c7ae8536936f2a1c4db92bf13112a2e2af809b08cd29a61c696e093e311d42c049c581ca53ea4cac3b70766535a4beca5514d216ac2ce83b7077229d433b86471eaa3d5c29b494386ba58d2494d82303e923d609785550b7923be133921a91b32a8c41389a091af29d4041894291ab02c44e248d391a62a54328899491a7191c324897c91a30e1c79148cf8916123c2a885bc919b1c7c48b48618aea14da40fc56906f650623e9c0e5076e0eccb93813906d2020491e899c8ef71544a8440838106494c3b9c655076a0edc1dc810f0b0e16241fc8f3d1e8214da32ac3b30b0e162479b8f33241118461fc8ff28bc3488cac445dd84ca0e722eac017001e01a22dbc8b90b050f860b08163106503861bf98468107020c1f080e115aa5ebc2f043e18b6e043e2c685870b123d1c7a4920881c3296c27d84a30106296c27f877b2ed61782041c5b70b06038404185dd076622e43f891f50baa47dca8b881d2752037c04086f50c7e400455340e18bba038445c87f123ea545c22093a881c316dc2c140838b6e160c2ee8a5b1172) (ReplayFast.packedGroup 6 0x177e0d28ab30b0e16241ef8017001e00743ce946b24120294aa086c9248116ce4a38083153912de8a481a322d910d624a80e5086a21f2253c58d1d3e3a842c481d18b0e48220d2c1a5096e074429e85b3145d074634181d1094e5f3a0d2c86b07be09ac1c381a5094e3d242bc953903a2159c25b81990d06005c00e8eb1016a26dc73896770b023c4c8fc8ed28b67129c0e886830ace0ddc3df871f1245129e25b8cf0887357a4bfe41d187be066456541b180ce60d20d2c56907be066425b85b3154610e452881d10d8e129c36786cb08d61a0c2ef88b911861fc48fa87e5105a0dd452885a5002e20dc09794e31dae0d843d592ad07321bd417e944100064fcc0d881a522c120deb3d8966905b2a8c46c89a1166e5624a7189668bbf11ac2c0443983a212dc1ef86c7094e1b3c23581990d065f3c2b489ed145260342c041d1896e0f7c36384a70d9e11ac0cc84390b662cc450081d1166e511c42d45b3896e0f7c36384a708d61a0cbe741d195461674007801d29c620dc0528967030a2684046902d209a074481344a79ce2538c58744a5a23a11068a181a7222910e61ef86c708d612dc0cc868308721104a718b0f2efa259c2538a0088830f7c23584b703321a0c738977d159510e625b84411ce210e42d989d4887312dc22083df0d96066434184a5087116ce1ef86cf08d6066434197ab0b0622dc8f29821297a28a2252ce7109fe11ac2ea8569119d10e625b84411ce20f7c36386cb08d60664341859d0042003c2d7873501fe2bac73883b50766039c85f90c12192432c76c90cf07f61c1c2528a75153a177c21c444187be1b3c36394e3105a2a642208951126e24fc07397ab0f6624ec3c983032179110625b83df0d8e538c5878a99105a11ac0cc83b30b6628044ee89e70ace03944e290bf0882432a253c4a72a1516ce25b83df0d8e538c587846b033216cc565486b87be06642d585a50d4d16f612a816f203d16ce2b385b2896f12dc1ef83b7076621ac74a855f0b7a5a7423086c9230a47140d68eb7227916f643583df1d2a12dc24183df0d8e538c0cc86830ad21754467853f0b7a29d2467c581116e47942de94bd14f116f61da83b30b7921ae1ef8e811cfd16f67f588cf1fe512de1ef83b7076611ac4ca84b72d3a39fa2dbc0b10496416225bc3df0cda18fc235899503322b2c5629395123e47d429f87ad06d6260a1efc4b715665b3475683de896f0f7c23596cd096e15443bd8f110b7912de1ef8ab708ee2a021efc86b07be5b34007801d096e23d4921809d0b6d234e1ba825a896f12dc0ab486bad9a12dc78383df0b56167433d886b12fa2aca435c4b710d5233e1fd8ffe8f8716ac2ce8eb50cf512de25b87c307be5b342d5859d11a6233c921897d0cf5234eb8685b71566283475181750b06256c45c87f123ea234c04186ff301224ba2dbc79f0ae616242d5859d0cf20edc1d9920908ce16dc7aa48d3933a55ec4b045b791a62c844ce864b153912de78a96cd0f3e16dc12684b692fb163475e45b79e2a1f0c1ef96cd0b5616942ce83b5076619e4b868f210b6e2acc2a784fd09f625f42de86210b1a3be2790c3b7076660a278ad6cd0ae6233e0a987c3ad9a23d45598a0d0f86142c47a8ab3141a04bc3cf855b241215d428447c38f865b3447a8ab3141a21b23e1d6cd11ea1e7c78a85ab0b4a1a84b6688f51566283409783df0b3a003c3e18227119e060421085a50b3a188c78ec3a527791f0eb6687c30aea158c28e85ab0b4a1a8447a8ab3141a04bc1c483df0f3e008400b801d074e233c05a841f0a0a046c7898359045e0bec1d983b9065e03d405384c70dea3c5c29f857b117247d4c0489829e2f2c844ce94bb16553c4e09785a5002e0d3c676972287bf5b343cf85ab0b4a005c00e83df025e3c4c1c486a1037a099c1d380b519da2f9278ace5d09193c4eb6683df1e0f23d40ab494b8ad215f2436c5a50b3a0ed400b800f076621b21efc94b021e5b342d585a50d420f7c00e800f013e05640de838f0f3e1674007826703f207d431f83a72bba060a1efd56507bd3c16aec83a69ddf605c2c14ee5867e0cd40ee4e779cee3b92437c00303ed217e1c194648b6f16dc42f418b831621ba436c6232bd512de1db83b3077212dc25d886c9db74b9c73d4aebaf9e2baa76bca4b2efa2cda769c8b7117247948fa94bd11b22cda75fc00306ae099c0fb49cd95fa57144e648d184ce234275ec5ab0b3a0edc1d9970d08c2118c75ac55d0cf13ac658797ce9d4f0dd41af9200955f0d6c1889702946b5ff48f6951e941b3ab474581990042005c51a838929b6046c5578ea7141a53e4ada4ead83323aa623e8ab69d4f16ac2d28755261a0c9cbd582f7044e1a8221cc439215d3a8e2a0853b12a13a6623e98269d2b0edc1d986cb0d8a5a723fcd72701ca1fe2748c10d27d13a3ebfe8afc83330664745c39327a13a0e1fb850a907f4aa41cc483795be19ac41b883e9d035594a4d495b92b6020c5954e7f92960f7e0418ac487930f7c1e44e73a88a22e20ccc19927a215a4739826b048a2c244d94e738ad2007400b80b51ce626cc73ec24f161139ce34b9561047a4cf4a394e718a7e14f454e4e5b81ce60da5fbc9b702a516ce2be923b2a150666678819917ee11ac2d985ab0b4a0ed400b800f0b5e11e452d861f00ce5e325fbc28b08d6)) (q (ReplayFast.packedGroup 6 0x4e2433d27723da2f2a425c79d049a0d6241bc00f071606f413f88092ca604cca29957700464c3cbc4482d87125ba23e9c34f05691dce0b781da8dbb003c2e895308cab003c79c95408ca7002c98d45df863a097c1ce45af82ba170c01794848b3b0964b26427d84fa2112295c35f3075074613f949e82bf2264442400f8ca62acc3b98a5b0ca62acc007812f0aaa177c27d85010b3a16bc39681d10a56057a007c00f02a1194e2bc800f02ad169639c8f288a4711f42c143dfa3be22e21dac35b15a106662b987c6821f187c36e408386be194a00ec38d0f99005e1c194f92add003e04183b507be2acc29f8539025e0664007810f002e007475480b5089a148c3cf92090aea160c45b91eb11aa2732291c3df1566066475485a50b050ee613180ca876b066400783df1566043c00b801d1d5202d42b48581089a22dc8f5852318ae160445b91eb076a0ee4662967506fe0dec08289a729fa26f42ba8f3a80430e1401045ab864649ea1dbc47d070261221d9d0812fe246520cec38704ce48a20ccc19d1cfe06741d983df156606640078a8b0ad20edc2d2c8b723d6148e007810f002e007405a844d15962f2c4d943b799e216021d9c00f07be2acc7388a8b30090aae2b389f0833b0f7c5fb408387be054a007c3df001e054a010c3232791003e0ce83df136e1f4c0ce85612482020c22b819d001e19540108561028a03fcb5083df136e04bc29185a50b3a005cac888d529be0aac158838700ce188c1d39267277906760ce85ab122e22c41ef8ab30caa5dbc041846b1295067641b884b0caa020c2d28021002e003c2af848300d20ecc22b86d10daa0514bd580ff30960ca40ce8fba8767157c1db83b308ce020404185231cba158c1ef8ab30caa5dbc2358581117a1fbca8089828b5716ac2ce867f106e212c1ef8ab303321954bb7808308d6043c2b48581116e22e48f587f1105a0e0c244861f02063312425c3df156620dc32a808308d63a0c2c188b923ea212c2418abf13062b141b58827287a2a1a425c97914ea29bc9888a60906f0f7c55986552ede148c41b8e5d0ac6020c2358581117a1fbc1db83b30b56167433c855f08ce0204433898307be2acc041846b0caa212c2c188b923ea16942ce886b0c463c5a435c40f06d62b64a1e8b1a90cf020c23582450199212e41b808307be2acc50685231cba123c27c8576906f0f7c3e9c48d0105195632a812f0a46156c90483df1566020c2468199091213c42bb47c3870655ba32ac6550ab6020c920959108ae24a232ac08308d60f7c5598583117247d456289830ab60edc1d983b90a7e0dacc0487ad0dea18fcae484c68bcf14fcc0444b7835e3ee20d5d10f096e06ac0d6819f22ad12de25b81a12e7d17561c0884a8af702c4a9143458f360e0c1a2446187121f220bad24f081d020e2ea857b0b5616741db83b30106195475e969d0cf21f0c43640838af605d42ea83df15660edc1d9967d033226744d0853f0ace020c497855f2d3a118431f8867133215fca8188b912e247d442d92cf12da1bd437f827f06464bdc4c441758baa15ec1ef8ab3076e0ecc41b846108c64af432a85390abe157431f856902ea15fc45c87f123ea179c3e9896090cf0ed400b83b30c3e4db4213483790ce0f7c559857b2cfa0edc1d9800f003a0274b4e863f0a4639742b188371589219e2bd800f003a02741db83b32d3a17542d5859d0cf21f0c43685d48f870ed400b83b32b224db43c784268cab0edc1d984610f86118a2f3c7ad27520dac49745d594b60f7c55984790baa3ff22bdc57b0bce3ff22bdc3df19e22aca291c52b0caa11ac291879d0f3e0f7c5598acb158a260c2b3853f0af622e48fa98090dea057a32ac79d0a460ecc1db865508be18fc3cf83df15662b2c56289830ace20de29f836b0ef71f743d646558f3a16ac2ce800f0766007433f80a10caa3cc47a298691d4919563ce8ac5150219444c145b386ae21ba1efc5890b0e0f7a253c3fd1fc50f7e1ef879d049a48221efc14f1cfd069689e97971f95043e0d28ab3094e053c1ef810f034a2acc2538555025e219c90485b30f4a16741da85af0766057c79b8f411e920fe432a8a2a87bf043c0d28ab3094e1554097886724120f7c24388371455043e08788670b661e940d28ab3094e155447a859d0b5e1dcc53c815f0cab13ec280872c821f16cc43381a51566129c2aa86830b1a1dcc087865502be1bd43bd890d23ca52f23bdc3610f525a9431f843b0a8a1dec52a84fb150d219e0d28587156516ce25381a51566177c0d28ab30b6613dc280858715fa29d40d28ab3094e155409783b50042005c00783b3241220dc08d8069021a39da41bc3df076a005c00783b30d9601a476d45b3834a2acc25388f50b6620dc5258b37165629d41bb84f515fa517c49188151d1d20de0d28ab3094e177e2c388668b6706943b98ab282bf057c54744a7834a2acc253855107be12143bd866d07660edcb868460894f177c41b84a70b651c7e0cf81ad1f81129e43585df02a2069455983df0b56167400783b3003a16242c3809f0e3e19fcafe920901120ecc2538ea508763a72435c5df02a2069455983df001e007441b85890b0e027c435871f84da1c7a435c9610b5616741d9867f125e57f4328808b1d4a482241bc1a50b1a2aca38fc0172a8248241ab800303e9) (q (ReplayFast.packedGroup 6 0x5a40b597771e220d624ecc9f3162e1c0458e49d3960e27bc3808b0a932319d4bbb497584b209944c8495d82ce05a400a801b2f6e02d4121838b14110be617f839c852b02c44e1406980d2167c0068169003e16c40b589d3029e03e427e873512ba0e941d182f906b21e7c14a89fd13ca27e449a83830ade25d499b8105021617a44e8495d89fa007c00689d3029e03e40b3801502ca25744f2897513b2019c7c98f8d03423e3a4ecc00d002a0e8403389e092bb13f400f800d13a6053c07c8069002a27641d0806712ba038c4f0c16702d205ac0b28e6906b239ac4678eca92bb003400a80670b3e16c439a801f01f225344ae89750e0e3e724ecc01f001a03e400a806713c225344ba89d893c3003400a806701c627660b38165062a3ed4859819f216117a60b3816b0bd1274e27b801f002a046c0348a5d13c2274c4f4810d2ffa47ac40a884f1246276451b956713f928de4e98a8b103227424ecc9d306c21ce451b89fd0ae62a2c3e589d1071e284c4ec4a3786c2059c0b588670e8e547c4d189d105fa4bfa4f0caf913c213f451b4af980d229741b3886b155529764fc8ea3148e2be41ad8a3493c32974006801f094603fc2cf85b100d21cd400a89e11cbe291c38380671f39397e5668ac094cb0ddc5324acd86ea299672f947c94bb039c4f049d986ea268c75a82512cb125d607280e7126901a62c68501001a00540348a5d0b4e13dc1f984fd0b3e0f6c00f80ff02ce05944ba89d9159a039449a95910f261e3c9de49758b1a1404006801500d2169c27b83f309fa167c1ed816702ca039c5668f971f2a3e347c78f99005e170c9fb8a6528d605bc4ba4acd9f2e3e541fc8f9894bb13f427b8501159a00542d383f3003e043408d8a5d0b3e00341ed801500d23e947d383f90b1a3ea2767c00d003651acb3e80a09d9b003400d809d2aca5752763c1052df93af6793921c9cbf24646e8c7e50769284e181830713a50be60b3800d002a007c0978ebb01f2374408c8a131d7a24d40858ee11dbe3b1c16280e51dd6397c4f282f92a4e1e2427f8ee31dce3ba41fe89d89d7b007c00a8dd102323c940b381651d7a0a4c76e82c31de13af676682c31d8d284e00f80151ba20464006812f1d7603e449c89d101c63b1c086980f142537461a58167002a007c0b58dd09d77003400f816b02ca0adc15a872301f529c6097879d243929ae53589d90e0229c275ac0b113453ac6427850d26113ab64cb896b0e02266a754c5690ade384a752d1ef073937461788dd105e53a8e4fc8311148d3a8612a825f049e25cc4b483872a19148632b85210f9a1474920452186924904290863c9d3f26f49444e9d8ec62b1274dc38b037a08fc0978359050a0a1c36e808f012a008a74ac6970f9d3a3eb7397f92fee3e0a741c47d17dd3a067d48f9902463f6a73fc23f134208e273bd7651aad027e0088007013d39c675d814a9cbb1e642a2884699e3152c0728139077a201c40288871132111428c84ac998b0dd412896372ca9315e0e293dc921f11e42c142498492243a5fbca8f0f952cde152832e9663159453a4b2b8ec61d742da4b2186ee0c7ca2f91e301052c6e2b49654961f0d84a38839a95fb0d7c043965d30052bae2b3853b0fba51f21e3d207078e55ba56cc37707691bb61ac86ed0f691b760de823924361b740fa4ad18ae660e23f1c7e301992b2e12c975c958b15d43e34abf86b61534bd64ab78d06113234cc56129c6564454c869894fb0d04ab747d78fae4fd234ec5730aa61f2c54787cc8cef5cd4b934423821a5cc21e3c89910210b1e16382c322a508ae87482c521bd012e33b83c70bda167c2d684230456012c0b4816b00360d64292812f0a6a3d5422f954d1d3629f233bc3c70bda17142118676845708ac13a83890d3d19de31885ed0d3a550c1c7804b0b1e171433b8ab70f061c343e588fd0a5a487255bc7b50a3a14943e5921d136d19de33b867903e24b3490e89b70f961474ae74ab3a6de1e2caf7488d87fa11fc44692d695471684192827f0b46165c4cc4a9da26a586c2314a99aa763c6c920865f0b692a3e2fa92410c6224fa545c7552afd2a1e02e83ee950318c42fb85b4873f03141cf813c94f3610419a8f2c94eb14ec2bf485986c250f442c881894df15a4a0c4a618ee21f543b54a5b807a579c1ee85d30f71295631980770861003e00793cc94a3003cb394a4b801e5b12517c00f22b108c600782309457003cb09470f801e1c3a514c00f2f89283600797e49403003c8344721801e1c8247ec00f11f9279e007969293bb003cb0849d5801e408a4e6c00f2c5527160079698937b003cae649b7801e4d524d9c00f2b05269e0078f389343003ca9842d3801e0b4a4cec00f2905266600795a4932b003cac64989801e566a4c1c00f272d25f6007951092f3003ca834971801e544a4b6c00f2a09259e007925492c3003ca33495b801e4bb24a8c00f25c1251e00792b28f6f003c3db493f801e4a6a2dac00f0b69008e007802292771b4c9c847538aea1d4c3e34937898242b2497c4c124f11dee29f85670ef524a601c93e691eb1514a4348d9806e0f5a46ad02505ea065214bc307131d0a5600182951dee3bec14b8eca852b3b5414a82991d9d233e0cf8e66910b382c62e86891c0921be2cb876a90db532ca288cba90d70c4451a413981ca) (ReplayFast.packedGroup 6 0xbca4a6c54715f924e605889aa926b05ac0b282ba92630c1c50e492b8ae65352493c73908451e0e0d18e668efb0d841898a9510b51db691c98108d1743ac16591988cef15a495b45e7aea60e622eac10b2e6516de1af867688bf551cba194bc858f15a4147c53f0afd0a360438136848f1df4a30839c84571214371421584964202104c5610289081658a8082820325d451f825d12e502ce50989d10622280a052cea113d20e1405280b302d6059419482b7056a08240808167040a1e0c0d54209802a4962059c10113d20e1c1c28389002a007c10480b3133d08262d889e907120e142d3876d02020e1c00a801f023208240b38165042a1d0408590db033e438210ac997048e271a104c16704121d044e381890216437a104c10b21d10816102820904564392104c2cb058e4522102d171058e43a2080c0a513d20e14080896e8397059c0b2911d306245ca080c385070e2694123816b02ca072c08083a1056d072e0b2911c82030e142d38387134a091c10a81a303423f548b9918d084a4c7a052c9e9070e0e142cf85b102ca029408087a5040a1cbc0e5896f13a22694123816f2235072e4f48387071208244fe81cb133d08262cf85b102021e94102872f13d20e241c285a70eda02941c38165041225a44d189c702de1d048a342098b3e16c43d2872f02ce06248a89165048e1d044cb420582021e6405289e9070e0e241b7806904120a344cf896b12d226341b3827b0ade14fc0c487ab042a24348f28845040a1efa0e5c1cb139d0a36080836b041201a405289e9070e0a344d189bf04f605bc180922d0bcd0a361048189048e08560b39154841327a41c3838502ca25bc4e889a5048e04fe0b7911c8203040409f41cb82ce0594123818902de443209fc9e907120e1c4cf8385144a005400f80b38232042c4e78015003602cc2db4101814a27a41c3813f0202003400a806702ce5c72080c10113d20e1c00a801b01660e14006801f02ca25bc51089d10376092ca74836301620d1483180ff051a4142080c01f13d20e1400a8119070e006c059838906de169c2d8876d020225bc50e89d1049602c418c83a120e104060b380b10396092c080896a839741ac83f82cb20b104fe4b48385070e26944d1879b002a007c08c810b027e203cb7e413f870a0e1c4d2830304f60d8c1b78839106652441d090e482035f8c4cb40a593d20e1c1c2838906de0294080899b166627e451085d51395040608089e9070e0e141c4836f0f3215a409f89fd133e28944e78367037609ec419880f256d04fe4f48387027e056e4d18385070e269400a801f0232042c18183a121e504fe08085690a7e08543ba89e9070a0dbc0ad8015003e04fc3de94bd0dce1794341868b03961c1408c8209124e22ac74897548413059c1049155059643aa104c1670412042c87142338d060ecc106820920dd072e4f4838702ce005400d896b0166092c1d9413f924620545e54101842a01a44f48387070a0e241b7898d1622285c4df85d513dd029637a82152b22003400d89e90f6a15740528539003e53a40808387070a0e241b7892b039627f451289cf153e258c573836304f606ec09f808d01d2200474688448397007c0068101039627444ed8935011a117cc0141cb86c61e6c0e5894d136a283c54181bb0465072e1b1879b02ca072c4d28a05127206ec09f808d01d22004147901283970d8c3cd816504f6175449889ab2e3603a404688012026072c80a492b93d20e141c4899f12d625bc4c2892b2e36117e7b98800842b1bd44f4838507120dbc10a946f08be267c4b5899712de26343a094292d7e248222fc21513d20e241c2838706de117c4fa8b2d143a271c2eac79b04f65f744078bca88bf1bd4a378387070a0e241b7845f0f6a14e42ac85d50ace255c4e887412ad9255e1b18703136a2b9450745d593fa1c0c573445f9622285c4df8af913dd08564f48387070a0e247568b07042a18fc1c4838506d629ac22f870113fa15bca15891f23ea1eb49d4853f126a053c4e9445f952e27d210ac5b107120e142d3876d070e117c4ec821506d629ac32491d9161627d459689c704f615bc2ea4215966627e451082151395117e1c48385070e0dbc22f8b0713e6274c535895713fa1c045964a6b943a1c044e849f38b5a169c24289e58d4e1b7a4abc53f152e540c4fa445f92ae117c53589e513e6274c2778ac10b62169c3b68a5d0ca247645858b2d143a1d1c57949f38b62169c3b689f314ba194423691d9117e2c2c2b38b2c93e72ccc5938e931441255e4f285570a9e156c4e9895716662c9c4fc8a211396159c1b18ae492af16c42d3876d14ba194441391d9122e2c2c8f0958912ad117e4f286f513e6120c1e58ae108c614bc263814108bd27ce2d885a70eda2c1c3cc836b14ba152432891d9161627d450e89c704f606ec4f94b0b8e0227f43a089d094bb29744ed4b0796662c9c4fc8a2113962be61b1856f15cb06eca594ae18906576a54bc701157527ce42294f693d327a40b3816513e63c2c0cf8efc93e727cc7354a5d8e022a5a4f4c16902d627a41ac49e593ca2c9c4fc870315c1117e006801f0aae0f2c22f852f15c9279652e89e50dfe27d256dc1a71f6d12960b3816509492976380870715b528de0b381652e2d27ce006801500cd27a60068015003604bc04e954093c3)))) (q (q (ReplayFast.packedGroup 6 0x18fc37a8eb50282026c49a806913b252d452e404b82ae08440b38165074a0e8c4c6852d0f9a3984764804b1da104060ad810102a5056e0ad8ecf12fd056e368810184224d440b38015003e05ac080838d1da504062f4821112ae053c0ad85b10b3e16b42d3925b13b604044e3831f211d255e2d685a7042216c42cf925b270e26bc0ad45e9842201a4192896904ea01a41928015074617a44ab92fc84230b241368211146125fe097921c842325fc9c3879f025e48741c685b10b3e16b42d3925b001a005403389a902ce05948908fc31f161b3410890029353005400f811913863eba4bfc2c904da0294122897f149a273c59989db24ee21448fa93871d762a7c2a49053161e1bd431f8eb5028224d44fe947d10b62b9c59684f300d22bfc5888475255d25fe164826d12fe26a42d685a70b3e003400a85b124b602c40338f8a92ff0294122897f139602c418d97a492ff09141b0897e9d77026c3368eb495573aec03442c98b62167c2d685a724b60b244d7c3a302023b04762921c859328c4052824525f60b244bfc10112fd0b2605292fb0b62167c2d685a724b609143dd83750736213c08089af1d860b224bfc3750736213c8f59547158d0b268f595c501622b1c4bf8aab03760b2495d8a089da70bcc178876702353af61d18ebc9d9f003400a80671d0d3b3623e98429d9709ec4194ec780ce398275ac16902ca07ea758c361052d3ab6a3494c50f8d3a8e37086310dc50bb6adf863f1e59034617682e706b1013621e83f927be4cac026400581a2011c0024ea1855e557274ac28529811d3e3a7828705e93a36134921a920314fc380890110b539a618c8701283a28da733c5c70b8a1ee2731c00b000e047a72fc2e105ae0372676c37504b63ac4c0c43c9879244f2390c3250e412b862ab8ae097ef000cb8c45d586f61752435c35b10d504e62a38138964f0ffc7f64b23868e5e1a58ec03327452c5e1c78e948b570e142d548d7864a235a4e6c3491399295622a8a54962b1984ae54b0b8006398a160c37905812c1e018972a85930de41644af98f3a5a02579c79d2cf12b961c58cec95770cf4b1142d586f20b5254bc12f29c92a5619b955e93330e2c4cc4a8382625002538c16b2d19290e1c796f68e430e2c390428186a20a0251fc1ef1f7928de1b197da945b0decbf14a1d861e50b250bc12f2719283e001971e940b0dacacc49c5864a27124fcc5c52db127d600195d6939b0d5c4e649f38aea4a3462b8b2a93d315d459587ca93c315d44e9c389133d268e14386f2933f2fdc952499ba42a19d404d965f27e256724cbc3750b3926461c494da931f06f4bec483f907e15fa119c245046642841039162931b05a40b5879f07120d624b7c79d06b124f60589060833f059c006801500ce24f40cf8fc2927b05947dc4931871e0d62425d547041a52f234fc6b30d562c3a252c54b2ffd0e860b384a5052a45540d1918c852b067c0d6916082b727d44c64101816226ba052c1010f3a02940ad921d2a7a212c4f0415b926202942d685a702ce005400f816500360a541d083a3070e0e14a5f899b13225f1c34f935912d204640ad823313e6442c09190cc82b70e1c0ad493182020a541c48930814b003400d893d013a29c414a83a3014924f614a810113360e8c498ca7102a5212e0b4816b0746212a368c3a302ad0e461b29562852b055c080c0150aa60404538893d052a51ac767814529c60e441c596632f8e24c49b98e8f0da228da498c39304dd0e4608082952cfa154ca358ecf028a24f41c989a312620e44495966304de00549b989d28723007c00a811912620e4c1c88a25133e2a7c085808b066240621c8c931072224c41c98a0512de022c198903a87233a4c4c7835d132d0a560808a7113460a541c78ac712ba3a4c55d4295803e00540808a7107220e3408c97c713d234ac085829520c127a6080839129c624f44d18a71071a27a42a985ad0b4e0994350801f002a046449897c70726059c4f9832d05620514bf590eb13f2270a4f9c16722b646bc84790f30422270e08589a4872324f44f486f5020229c41b789a3138e0c7c4e1826507221ce41234391927a268c1c9810114e20dbc4e3831f13860e440b389f3141e0bda4e1cb23138615bc14a8a1384a23a92507c10504ca0e7442791eb141e58b44e74a0f84ca0e7442791eb1d8d271e58b8b2d2d92271a4f9c101127a0e4c2d685a70d3e5f1c4f48553002a27cc13a82b1028a4db40b389f9138609947ea49f984a20eca4f9c9a32a8a24f24f7c1f129c527a6ac8810092e70ac4196493d8202053c5184101a70e27bc49e89731d9a27a408089f3205925ce043808912e6559451649f586fe26a24f9d387134627bc521893d13d228fc76685a70b3e188c13b860b2aca28b4044904a93df16340b4879d02d63b344cd83a306b2003400a8067246a39624f4cecd0f3a00340b4801502d627a44f79243133659dcbe386d50746019c72c835893d33b344f489efa70e28c24f4c3a51335276e1bb8373139d274e1988fc493a31284a0d49bf87160bea4d5c6c70daa08f24d1d83d00d104060b48165048a266c0fa8100933705a40b281f5014926364d48a3f2d9229324c2c0b11d4925d60b383a31e163c2490e496b82ce059478e496982d6059415a49638a7e3a42498c31f1261255e0b3816b0eb6) (q (ReplayFast.packedGroup 6 0x27fc5748543088637444454aab8886057e0af84aa9547083452c488987560ebc4444a9f93d6522c57a487981ce2b5242bc87910ad2a661af831127264d9a515c63f14550d2e1a5869c95230994b1c4a8f871e1a72540c95f0e122b8a444c3610a92222253ecadd0e130eac1d8854701ca1c24b9448898c8e2224a5a4a6b91ea22842674a5d8a9a0eac1d880e50e125612526d4632e4d292e1d583b11419178e1d583af2cf6152c2f148d38fca234a523c31f0bb928c609a81509437286cab74a2b9106110a514c31f010521fe43f844493e715b41d883af1cba27ca512c05726d9274e3cc83b1075e21f4400958513a6256228dc3b1075e146c40b814a944315b4bfe8a1b902248dc4e74a0986c2547a4f9c8a1139d27a618f8e22802b099400a48498a92191c424413d87620ebc28d88171016053405f813c914b0eac1d886ff0a8a4b74ab444cd899a2294bd044b186c20dd4c0d420d89ea083444b8aad0ada273c45388172ffa27a44f98a01141212c2506c0e5095928262b689cf114e205c34e8a0386de55ba258c3ab149e51bc37a84b1029e2592500c56d139e229c40b87c293e727a427a84fb155a15b44e788a7102e5ff40868a3902ce5bf457449e989ea13ec1068aad0ada273c45388172ffa27a44f98ae3147215344fec14f129d27ce1d883af1cba151c524814f12bd27a62b689cf114e205c53e88f493b31bfc2a284aa841b13ec27a8501123e203c42888a113b214344e78acf15ea15142a38afb12a61e74097814f14760dd495b831f029a28544ed8b012ae65e8ca5e951f13d608341ae89bb1012262a4ecc4fb09ea14044ec856d155927860a7895293b3228440783b1075e273c5678af513a62bec4ec889510fa1e6c58092b7142a276e1c6869c93b30eac1d884ab095a1bd4072959112a5274e1d583b1075e1e6437f94351125273e1d883ad021a133a4e5c6f528dd271e18a812c938b02c463049c382825fbc07f49bd83ce27d24dbd5d301ea5adc0f382b4936b1bd43c049b38b061fcca8049afac861ca4b0649a9837a0a140fb8e8d0076008a4d2c55b033e131a48bd1a91bd1212e8f591e510950aae2a482aa91eb0ebc1d88846899b143c286873f099922c632e815a8a2751f447a89170a2622c453a499f8aa61b063c987b48b830c0c1838ca88b2b01748ff41b7990633bc71287071c8d03ee01c926101f5011e305832104c65164360812b019606dc0da87810efe18b434380470b8216520eac25d0fc220843f7860b2a020c84a2c81d5036d267633688ee933314f4155400d871215740064995805232da4c6c1c300fd062e0de8242802b191c00a404f809e062c97449899312038c0738b6c93132d3c0728cb293071734319815a801b00344cf497f801a274a4bec00d13c125e600689e892eb00344f94971801a3a7a4b6c00d150125ae0068b2a92d300345474967801a2a6234cc00d0d311a76006869c92c3003474d495d801a2a8a41bc00d106d003e006800e92af00345254947801a5e32118c00d046124fe0068a2a92730034579470f801a1c3a49ac00d145123f60068a0c8f6f00345004721801a1c82368c00d11f916d600689c48b6300344de45ad801a2be22d3c00d136d167e00689b2876f00344ce43a1801a2662165c00d13290b260068988858b00344c142c3801a25f2108c00d12f1072e0068970836300344b6419f801a259a0b5c00d12c105a6006894682cf00343db4165801a24fa0adc00d0b69008e006802282332fdc0c0400d833e00341d081cb0f2a00347ea83a10b4e167c2128626820322dc53a40b3a56e47b48ee40a5b06a3f82025c1a122c1007e8d5915b034644a200ac549161d0036052800d06c2005400f824502ce05a41ba839b109e2b1cbcd838b052e282200dc64f118d005600f804b02d2059c34b838f0486005400d80b4814b0294560404b8096003651882c902ce003400a8165036101a62b48ecc80973a2c0b3800d002a05940258119003e0e3c3cf801f1462169c2cf85b102d64e1c09789d48097012c0b2800d002a019c7dc404b82e2012c00f8167001a00540b5816500d204048ad983527464dcc97f8969016504062d3859f02ce003400a816500ce44843ca862280d3007c2d3859f02ce003400a81650342068c080838b02b6019c89086230f224dbc0348935200e49647d782cb12b9056e2d3859f002a46ac7f0862326e625a40344101803e0404767800d002a019c2d685a70b3e059c0b291211d0a188c4ee8068820309dc025c5a70b3e003400a83a50201007e2d3859f001a0054108804b074a007c0b88101829e019c555862312d5007e02583930422007c08089750da214fc164815b139e0624512415b82b60b14161931485930e947928ebc82b726941db8a1a8097084413a401f8096040410882c9014a09140ad801f0202059c006801502ca280c08cc3a51d8e263200fc245014a0b2410881010096056c5188015003e0e944c6897502323c941618eec8da304040528a47139628840c4897482b70dd40ad89cb144202c42f4d1dd021658ea0add38706ea0e4c1b0839b109e21448f591f502b614342a485450bd21b44acb8cc513691b4654889391c4d17a62d8859f0b5a169c92d806901661cbc19685e921161ea449c863f01363ad22f4d2b714d5056e1b0839b10a247d49c38b0f20a6) (ReplayFast.packedGroup 6 0x4f44a98a0112c904f6200813d0a8e11141d583b1075e1e6c43e889514191006222820d02be2c040868400888b08340af856f0ada2c02106c905029e0832200c13d0a8e0eac1d883ad099e222c4508799112e2cd44e584aa827b1004519813d029e2b24106c1671586057c1068aac8807099c4f6420d95a21ce42b6879907620eb41d7810d09a62284423854d129104f60af840107620eb409e8a3b0ad60e0c08688892add04f61c1813d0ade286a09ec13d02be278209ec13d02be100c1068a01159d100e0af8a0115e90836a74820d0a9a2b0a106c79b02be0ec41d7856f108e203c1c1956f155904f609e83ad099a112a09ec44502be2a240af820d14c61dd43cd856f070604f457d967d15e2182423d8880827b0eac1d883ad075e15341b68847027a21cc20144458a961114225c79b07620eb41d7856b0e7e228a222c79b02be083443f8a6282bf241427787ff02be146c2228a8510ea21cc44b89551259111628d815f120a13bc225887510e6220c4fe83ab075e02242a584448897057c48284f70896215c44d814f12aa257c4a7895890af146c0af88708a37057c3ff890509de08345298a5f08962504539444b8a860eac1d883af248651bc31f86f51555057e3ff820d02be112c529847714cd112e238847b1525057e10684ef0ffe215c48286a91266057c2388a9b029e51ac4a2897b12aa518cabd415f8ffe08341d583b1075e294c539851b0a86490ca37808b0c7e1bd40af844a9267083427787ff10ae2414499894194ba053c4a04933841a13bc3ff8857120a11c452e892d829e251242bc85715091ffe2778aa51266297449984f7041a255444d889d10ee202c3ff8b2914da59f443a95652af624b23ffc93312aa22743ff897781ca5d6a4aac5471495253e1d583b113b124ce4a4814f120924b64c9847b12ed24162008a328bc70de408580b10bc521fe238856f0a960eac1d883af011221fa452c42d02b5222e1d883ad14d51006106840114b122062c6888a8803220410683ab08024e244a48a21155a16342778aa5114a2b0cac894e329ea19a455a847b236d10062008a7e91eb0c7c504488b87560eb48de91b7267e4712444d29f099d220644084f7157922065108aac90f715bc059487190ee21d22f1d7390195137e94c93ef303d12c61f6944b10e111be00392c6880311bc258840114422c02200c4b10802137c510895289bf12c4510820d14c611c42f1440189be1002438c6930331137e2b994d509be12c4106850726ae0dd45108a631376285423888750162042ca92887090eb0eac1d6840289bf137c25884fd14422bd2384c4c30976295410444df886612c426f84010ae61dd42aa820d07560eb438481990f9a0e34af78875119646d243ac4c107b21fb601e981e8e130eac1d6869307da46d4097879f098212cc29b932302891006258840114422bc226fc7750962083428344b189de13dc237820d07560eb41d784b114ee2cbc57484710a861c24452840312ca2cd44398a2b29c512c63f684ef09ee15c410694d509be220425885e30e12215e2388a5e896308344a78941126622942388251150212c4a35808b1259137e3f6857129aa4aec27784f7086608341d583ad08d2137c5368b29143e2724238836106e20c1c128840310ae0e5226fc4ef08661fb423484df041a0eac1d6831f10ea11c4201887b0ffe04b406f981e90eb29cc4528a5e89bf13bc2aa812f0f3e08341d583ad27de137c94b887489bf0eac1d6819909be46d243ac4d5236911a62aa812f0ae25644a7185cd0cae25ac0cc8693042206c49618a55086211a410447ed89de13dc200820d07560ec41d68a6715ae21d43f685432b2211c437a84030956225c439488194fa25623f6c7ed12a921d658c8ad7114a2c7a424d35309591fb63848ad68a3708345338a7328d625da258c3ab075a033420188750fd911be237856f0f3608341d883af111213dc258851b0a9629f443e884f1451146e2b783770f3610041d883af12aa253c4ac854313a60c7c43e8a81109e51ac1cc835d125912c62aa820d08de222427b856f0f360ec41d784b1109e214c43e87df0a86152452f8add15c60c7c3da86f50c1e1e02258c20d08de222427b8377080212c42a1854915ae2b74571831f28d60e641ae898689630834237888909ee15bc1bb879b08020ec41d7887d11ea146c486891f2ace212456b8add063e12c41cc8ae306ba51ac4c34849875e0ec443e88951102155410683ab095612b437a80df0246607c42480810f6a11142388a72911328842b783770f360eac1d883af159e141c2a1887d0a36213c44a810b076a12ac2568a1513d61bd406f832528f111be2b7879b09fa13bc5108af5063e21242378afa90930ec41d7854929a62822237ca2115ea0c7c1068a6308022bc41bb83ab075a51ac4c5957d08e2215443b84028803083442484fd09de0eac1d68a2114c62bd42378400909321242a1820d07560eb452f846f14422b3c27b8add08030c7c304840110f61f942ee4849875622243cd83af076215bc43e888108ee110c31f884924862b0a424c3b1075e2122444c47711122b0c5518477270e222cac886f5157a0eac1d68609080221dc482831f0f01222e9c3847706ea08341d583ad307a53acac8870d29c653d42e6863f236a25b444581990ea6512a445c3ab075e))) (q (ReplayFast.packedGroup 6 0x224c12a8894913738f47498d40912b2eec7498c009127159c445832304fe0a44b5b88b714ea15fc29f8e2091170954444cc0318022ebc327c53f1ce60b1a1a2d7ab3096047432790eb068a042c64c888182de4474425d1311fa9193e08e8255068b2eec601810b0a7e34ec40f8faf0d0611acafb806c842722041098c7918f63a4c1c1853f058e4fa4ab68c291172041439c91f50042216c60d421391020734109811d21d62f2c08591eb110e3502109c881070215ec0e6838503760e043cd89ed179602c4407881323d24204417873911f2084c0c382fb04f20d14bee836b19d115ee2bd8c02839b03a43cd8383109626e463c8c7b173e0b1c29f836b116e22e49f494652ada1dec8fa81070bca1cec32181cd0c9e216c45588451d261f42425c24b1096300c443c8b7058d2206bd5811d10fe45cc87583291e1e0474875810b17763264058816f21023f54c36911c90ff093c12a8b9e8daf1b5c7b7487daece008a43ac73910670084bfd85aa8fbb0c3ca1c44d3876e26a2100c80f102220cc421820088e7596c95b444b8faa0c8c2d881792c51047e17380d9023d11163ee885a875f50f491c8a74823f017c08f43ad86525b6a1d5c1bd071e1a5c13495612452547437885fd076e3a321a0c27f28aa055219dc3612856478cc1d42a1837a0e2c40492c12bc616cc0c783b6841b0c9c148415f82de06cc3bb82a12e8a52620acc349293d0556407891f2ace5bf439c8105004104f613697aa81d3057c22285410ad203a409e83af0afe1e641a088b711724fa48f587f1020a11cc524810d26ce4adc57d89fb14461d9c010413d81d21114106815f0a822cd43cc83ae81d311142b4820d02be150409e83af0afe0d0419d88b711724fa48f587f10276037c0749367256e048c4ff8a2708961ca44318a4e81d303a409e815f0ab225f409a8158827b03a42228569041a057c2a08135027a0eb41d7857f09a60cec79f88b9080e1fc40aa850b13225c9c57440e9875611142b4815f0a8215fc45c87f101d2156443a950b153d21d60af84450a820ebc1a08e9081d3057c2228541075e15a41a083ab1d22057c2228541075a03a457a948b2ad6134c79f840711e50eae3ba83ab027a14121d5c15f088a15041d7855907561ed425f8f34841b11142b3815f0a820832439c61b0dc521c62ac81690f711c8e391886290af1e5c30c89a302b50ec638787970c324bc40ad40e9959e27ac222815f2e3603a4402889907611d5e3ab874d02b5211e19196da8fff15643da47cf871a1d7c3e74633893a58922d6c79f270a16b429b863324811db634785208ea71d9c58b452386ea388a267c25b0eda213a266c5ef095a188a221c75329ea110c10440918122025c01144ad8b8e1714bc7415f82be1114256879b0a4512b60af8445099e2b0c25684cd0f360ebc29d8aa4899b59f4a748abd0706159c2668ab50b065bd445b88bd136247ac8f295470f7e02a4341844d03aa2602256ca7f0f3614f41d743b187560ec429d84ac8ea7010435294752f1d176e206850a8a8712642ad84f10e52590c07a95d326b6131a221d5e72f1d057e222844302be2af2255c56904ca02ca236d4e32b22195c0b486931d39057e0af84ab0a7211b45618543099d12ae2368ac302be25242b084ab0a8725f456444ab94660c7c2b4844a82bf057c556446d8ffe1112221c94902be04f4221846d08e612ac3ff8aed132228f2291c53f075d12ae57d8991149111ce1c984ce88db057c4a4844308da2cd21d7c3b1075e15a4857446d827a1ffc5894443888604f41d583b129c65644a7486f508da2c4c5508ae90a7619a42558b25112e22e409e8523162511b6ac886f529d2110c09e83ab076211cc2368aed159e2a2429d84ab2aca59f444e898b11a62bc2236d59129c653a42b0948b0f3a04bc23685750802579c22c8209093e49e2239d4e9088604f43a9884708e614ec2a18aed0bb628f2239c4732b221bd41d883ab29d21d4c2558897117204f4576847d1295211e221884715e22bbc5444847a9d25644a71856108da2644200967d14811d4e5428acf1472176e2ba800c88e726445194443888610cc2b0813d29c65644a74863f0dea105c2a1847308da2bb42b484d288e710cc2a1813d07560ec41d78b1315d22c9425584730bb6226a236c70d0b9a0eac1d694db0ea60e3c4b682d32a8645748d986c10352466a221c433027a0eac1d883af29c653acac882c30c7e150c37a88470956226c443844308da2bb440b8b12908f2b3c40b8ae888db11b4556881709f229da40bc6930ea51ffe2b487fe82b304f40ac4543827a205c56985431519205e29d853d15091ffe1d783b10f3214fc42388b9051d1db613b829082bf04340af444b87620ebc2bf844b116e0cec43e451b8a7e1db442d44d387560ec41d78f35215d133e09e815688970ec41d7883f068242ba167ca95059d057e0af844b0889133623e8ab488970eb41d88565099e48dc45d88a7102e052cada8341111614e429e853f12922a940a5837f2dfa112c5508b352cfa148c592444b9586564492087250e26282c53f89b10da219744b84445827a2ac2200c56114b6082402084c507ba173cbc7420d8f360ec41d790ae82bf04f41d883af0ada04344e789f3114e48dc40b814b0682224c29d8543161a2a34b3e8170827b057c482814f041a) (q (ReplayFast.packedGroup 6 0x99c910880f0556086c71f976b0af5234e70397011bf1229e27e88a71bf20eb4bd78cce916b01b44804043839a2dfc00d80430172261c05c85510f3e0e249538ad10bea555499d86390b5226a42408585116a256484f8ec1213a426497286b711a526a656892a72aaa16a431c85990bea4cec1c4879f017218844ac909f1d82427497288d30d6e163484c4043808602e44c3c0bb110a256485045e3aa8e382a021c5510ae64a9c56893570a024c5c2fa955528964cec31c86370086545c400807fa3d626e2021c0b926ae0204043807f08ce010c5ff8b9f1776178c5ea4043a6ae0e243cf81fb1d5a01b48a0804300ca4c8451741cd96fe006c4d481cd130e09ac49589b11376377a4d8c9a900362dfc4c3892b04d654bc400880723d620a415589ed13620e1c0de8d491c15196e31f8f1f0b8a28640de844d033a196c2f995f902b61e8416d4987930e370a4ddcde31d265dac68d89ed1985261e044836d0a9a256462e824f073d07366e189a900362dfc0e6984b2a5e200440391eb1052261c4d8cbeb113609549974987925604f4155ce0b2d76349a0e6cdc32a5e200440391eb105226ec0e6813d1362261c1558c7c839b07346a18c7d06f656f24ddc57326ae26e64ac8c5d1a4e0dfcadd49b1973e2f2c60249a996fe370cb448e049347038c0728cda933b612c135866d037a2674bc186e29333022c4c9c1bb049607724c5c26d28e5261e12581bb14092606044847119e125ee4af815092cb039499b495f8036053c6b54959816231724aad5472816031a4a9c0c3201d253e0368fe4929318540c986008bc7094c23d85e2928b19b404d9632928309a44c7493386e230a2496c37318f9241604d968a84335a5c10c490184c63f52479c8a716fd0eb613383ac91bb11d46e148d39c6e5dac67248c787961422453ce052b522faa451c31912012286af18a60913b381c42d8cce913705bc667488b84da364a00dc01b02ad22260de82691a910d16074836b116e22e48f291f5068a52f2374c0e906d60e0c29f8581252622dc45c91e523ea0d16ab398090f5a1b9c2f285bb0c86231a1a0c25918710bb641081b484fb09fca2a40cb86460d0200dce03003654e40a9834511163824065827d04ce38142b48ecd17d509f62b4853f04fa608417696db0f3e349c2b4853f08fa160445c91f5116e47ac7668323111206f457280a914f2053431f8647066a56fc3d58ddf0e02330a176c53f1a7a38dc2bf8321117222ec8fa87fb10b604acbad8ce5020a037c19187d504fe00844db86e884fb15a429f83871b265eac13e847d1d9a160445b88b923d647d495b8c9917760d9c0de82ed296a346a065c5690a7e0e1c71d847d1d9a160460288b7117a06f413391eb0fde4adc6a18263019603340548081089a486c0fa86dd050e2fda445c345111638140708c5c911731ec71c86ab8ad211f473e434580360d14a9c8e090a7e09ac3558697111659c4c1088a104aa2eea445d56104d651cc34b879f2f56315448e9301037a070c05a805111163f52449c255110f05bc7d946ab8ad21aac6a18847821659ac95b46ab8a7e09acbd58e3f058e22e48fa885b0af7211c67543459c123174109c53f1bad04fe33692b48203093cab8401b9c06006c09f810104ce06f41c38e091a9222dc10941018202084c45b91eb05572f2c62e42138a7e159c2c0820d88fa381209fc01b02a609b409f81bd070e263c1068d49116e0aac6e1420d84da263c1c381bd1bc2352445b8998827f006c704813f039a47ac44341cd97965aec614413f8a7e09b4bd582c7116e22e48f591e523ea2f2cb7e956718f2216c08287390042306a00dce03003604fc10683a51c12091410985670399084e1c1853f0ace2ffc23e92910b024a4c39c88b7117a47ac41096fd2d7604145dd934305ee2ebc0c38367062a06d4355983e841b159c00d8e090a7e04fc1068ecd042614fc71b8e93058e34f445c89ed23ea216c67242138ace3b3429f821304fb608469e42138ace14fc1938291116e15fa106c56717fe11f42c088b723d65aec5dd820d113904fe2b38101027e07367668e04827f2e7cb7a8bfe820331ecb7a8e388037054c00d8245074a0e8c135813f039a0d1429f827d06d60404109830b1851084e1c182128203159c2bd8315183654d413f8c69293e04021a2c56718f62f2c18a830b23d633a46a088b72a6a29d471042c1821634fa09fc26b074a0e0c09f853f0426317213ec383173e084e05894f0827f31ec058970a8037006c09f82fd2ced04fe09f81cd839a0e0c1a2827d113614fc1b582c11d26084a160c79b18f234fc5e580b103760b0213ec2fd070a09f41b5857b18f20b1c18c88b703a2306a2bdc3830f362f2c05881bb23d21ce4baf43458af62e7a13ec38305fa38f46018c7b063206ec5e580b12eea33a209fc2fd2f560e9c08e836f027e14fc43f90eb0216084eaa494f0827f04746018c7b1a8202c4125810b0172416200dc0e902a6084c1a281ff0d52224c1c1813f023a225444d853f06d643ac0858a111a7e5194ab6877b0e761cf4321801a827f0e0c1c381ff0d521e6c15f889d1c1214fc1b5813f058e4fa4a32956d0ef622dc45c81070e761cf43218d4923ea1a340dc885b04fa237209fc9ed1faa339c898813e91433f5489d93190dc122766018889058e0c8c14888b69127) (ReplayFast.packedGroup 6 0x5446e183b500fe35ac7058e0706ea09945548084876b003c6b5826500fe055c547959113b6538c05c895921025fac1048973112a423a03fce05001e055c6b583b500fe370cc1e871b067a0ddc5c68ceb2cf6038c18888051076272c14f407f801e055c6b583b504ca2a2c03f8d1b06e2178a03fc157001e35ac1da807f0aa62764545983d13c2226c54589e104ca229c1ca88510fe259ec5bf489b84ca0cfc1b88b5d177659ecb2489ba80ff01fc6e188d30e372a445bf407f95160994c1e889b13c2229c03f43b59b8635ac00781570e362a3ca71863f29d6564438687190dea04bcc1e879d08ee0dd41328e0b1bf2333c2b780e706b60c441da899d11d247c4738884f10a20e2c34180a9020a479441c9567053e1ce413c921f031e275238dc959017235ac132871a80ff0e5403f884e914f0c1c1888c988e3709d48404687831a487a302c35b0622039c1ca961d0259178ec1e8cc316e62a642a38dcf0e3651ba042c56f08ee0c7cab997a5109e215405780ab23d647943f787e12dfa1efcab38605020e1a1c342873b114e178c04280cc927f09fc49f81b112ae583410445218d2e1484a6a851d2ac21d443a58a0104225e4a500c5a7302927feb26839d063e30024fec53b0a7a373a4fdc31f130b09444c249f3850a4cb24f5c095004527861af835b16a9274e4ec838f025e1e74b5089d32b22538c3868719097a1b444ea930d2ab20a24bd9820893a75644bca87b70e1a274a4eccf1b12ce54ec4e9c6d10ea260524e7c74b0da1272638180e72a6d26ee045864b03b926e618a812a8c8b19c432f815a8c0b181432286c291e335ec6bc8d0886830d0447849a99c76512469e495f84c609545ff4933926631dc12e8b9e9267094c1258bfe925b093c1318c7691e32e7c1288bc891d7027c97748d386ee24b244dc37312651f9e44d8bea8e93178c45342d58172256484042178312085c16a86830e721182326d73b2a5d19062b487e716350b3e323864917c5086616781470e72204c8f58199105e213c3418218859f0dd4183810b028e204c40891eb105e210c42782ce8bd30dd42f4400f801e38220e6c06d277903a62b78375002a15241b08b0f20a60e6c3268641109e4794a3f94bd0bca1b9c469400f81d2003c0e6804306c2006c475837517d60964b26884f10a221548f591e523ea2084705869f0d061d24703831f287a15bc0a595470556559c6fc810501521ce490f8187036a183c27d8d9a8e9309641ba964d109e1a7c34191eb1c16215441091e50e923814242856f0296551c1559567020a02a439c921f0a0201b40c392331b360c6c7fe81b507fa3fca457c06d1ff91d263ba825906ea5934427869f10a21fc4ad58b7f1c1647d48f2864911e21a1434384150ade02ccab38aa925a254d43738ccf0e921c1445748eb86c22fac12c943110a21fc447595ab16fd23ae4958e0506c22fac12c943110a247d44af8825071e1e7c4d488f111d6381c51b8cce91d704bcae9827f06b202040dc88ea93530d845f58259286221448fa864913525fa24afc25912562a2c7028649137123c63248df90a8a5fa2074c00f01d2010a46fc62d0bca1b9c32688d38d1a237c45448ad863e0c44673469fa3ca52f4705400f8036010c0e688ad001e1a7c9c3470b8e1623c43ec48ab8f4249fa34fc37506c22504455839b10aa208442791e511a60e2cb2f81bd1c0a257c705979b297a061c112818d2ece067c18d81b51bf2151434f48d386ea25041b088ab0736213c20ad1eb0555003e1c988d302a20e3c2b9879f037a04bc04d8359082a0a1c4dd86d1001d26ee33981fb0bae1634231400f962a003a20ac12f037a0e3c3cf835904f224ac1b0889506ea0e6442789bb048a099420a8d2a93770aa431f89b885530e3c3cf81bd055126e61ba8b0f135314344cec0b31a4d0aa6b2f809b025e0aa40fd859b2bc625ee01f818291a70e3c2b9879f037a0e4c54593fd299e1d2c368867302a20aa6097809b2cbe0d6415481fa915b010c00d81cd115a097c13488d306ea06f41b0839b109e257e8f582ab1c160e2c6a448af915e1f62469c92b115b22ac1ba8361073621448fa8e05296a370a455c2651c09073600d81cd008503a66e195b717d5011e0748046800b03a400245af81d216ba454c0e91151229e07488ac8fb303a445545e381d21f620e6c3931462073405c8c5d24ee213c8f58b7f016226e42f1838d27fa0e343cf9277109e09440978e07016220ac18f908f03724c0244ec7411a4d225618f83071a7d15ee18395e8839b317493b884f23d626e454589590bc5010e00d895f12f62dfc0e68043090a229c135892b113a15ec28088948af726742bd489d8086006c453892b04d607342428b7f11a626ec44ac54d112a200440591eb12320aac4f6889c912b56ac4d48c0513da22524ddc01b039a010c453826b090a234c4958b7f309626a440091eb2f560aaa4d8d3b1023526a62a693672b562eba479c5950dc1234e135866d037a267436f86e303ee1a542e58626914f006c5bf88f311a6229a4c3c06d1f1523ce28088a6827f09b409f48a7817201b44ac8f8a8087006c5bf8043114e23cc469c4fb11a523ce70288a7130e4a9c568869b11e60f0c1c38a1904ce06f44d89301282626a24d8c3c32bde1dc431086f106b226a678f8f190d723d3a4c3c8f30af7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4db2533c1f90ba207d2531c18d022e4dda530c5690b0222dc8f58a5fa56e309252ec0952a2a3a3a52dc76d12d6056c3498ac494b3039c0b4857c94a7341c68183bd1a01293e2ba94d49497147cad94a4992d62b12520ce011bfa50a46924a3d86e20dcc61249578aba255a51dc6ff20a528e636889748ecf1d9c17b47538aea1d4a519c0b1186d28ae26d81fc944f147c24e87b50ce24902496c92d0126008a511c4db28ea07ea498c79f037a24c2510c37528f5287e2b48e0c942302c462d4a0d88fa11e46cf45c1942217045068d0a943755543e64a118b82284250ac117022a008a508c31f06223272506c3191925282e5058ca91b0e1c1c6ba4a0b9aee32ac37f8ca685130a242d18864940b04bc1ac9669037a1a9a2e0c30f0b8127fe1a795a293d709fc17d46618ce619840ad492d925a008a4f0c06d00c927664a080b893a71a9c36d47618ed21d8497549cb9396030405e90469397577c8c249bf8832107c23144af8dfe12ba4cec47d08ea371a4cdc123234d260e00196ea92b73fd45938fe492b311e423a8d968c3b15e42488e991ff9185e30b861d02b5253623a8dcc8a27039c289493f88fa386249cc53f0a7637fa499d50f162924b64ad938a91d311e423a8d8c91bb1bcc0ad48d380660822456c0ff0046023c10446f3893a1bca453c00901fe082244dce1b285234ba44ac9411335222604789ea8ce319c439947d78a761f5a443c38b111121fe29e853b1b8121a6142896e8fcf06f413481f48faf14f46ec470988ea372234fc18905991816a3494c5105912d616d818f076e3afa0afc57902a6006625a8019048a003c0af807f0ac2490432b86632b22513cb3e814f10fe18149a2869f0a0a1c4c11892ef0596063c11e469f90fe1a7cb3b460580fe053c0079591096a178e9438208898b0b6c45582cb047512d60af800f003201fc2b0944f0c0a21fa00cc00f02be01fc2b092412b22513cb3e814f096a178c135967700323a8409084c50e11178e25a800f02be01fc2b09241289e59f40a7801925ea3adc09085e3098a31d438dc0b11efd178eb3e8657074a546c262886918e91316b3e88dc896b003c03f815f2b2215840a7812f0032178c26284b48e1300a4671888717f912d692096770cae198c3ce869f0b4e12d452a97d28d3f0cbc05385048c0b1b04b3b45e380fe003c0af967d0ac2513c00c97b3268a046c0a0924125ea04842f189591efd178e1d286d51d010066007807f2b22053c1048019250d169e2d895608033003c03f815f00321316b3b84158ac21b0216ac013000e03fa106c5a70d26118200cc00f04120b5403f800f2b22053c943800f0f3a01fc097815f0ac2490432b944f07460064b3e951b0daa0e94ac884c50cc6053ca7496a101fe52a40048653038e0d64aac82c905ee140c73a842682bf01fc0a7815f04190e86b608b1a841b003c03f8561248256442e6814f02e210541068209025e1e742f1895f125a07ac50c83870dda0d6450b8e7f0c0a1a7c197858305b622dc13183a08d3f01fcbd587d68c0b0e1c368951c8bc7003c03f84150ac249041068209029e57948c2441580fe053c007820d04120914040815f02e20ed62c188bd0fde0332106c07f029e003c10692872b210e868f291eb08be38ea106c3b500fe08341c38141029e003c2b0812f29d25a84ac8841529520e8436083a687431c3492085cd27e253a41c3879d074a178c32e87b70742556493380a487430b241d0818f01aa0bdc32980fe8bc7173425e898313aa0354bea441584ce06f46f243b580fe08340a7800f0ac21ed494383978ac2274a106c20d017225640079565126609c4840434184e25eaa106c0b912b201fc0a7815f091a426200cc01901aa4faa0b4d28f138d057e1068e02810b0b2c36f407f801e01fcb3e8151001e055c03f946b29c6564431f86571ad6057c0b4808485570c4c1cb40858dea0d0412f88ad010a08c41ba8e0b17d655f442791eb23ca1a7c34182ab2a8e5bf4ab380a912b2041439c979886831bd40d8825f06ea382c5f5835d0ade381c18f8e71198a091c4ce810518ba1ce413f831d831e26fa0b4c00f02ae01fca35892b0682256405c89db0ae6057c6b594e30cae5644097879d02d222b419690710d921f1c49c870929fd05a6007815700fe24ac4ac80b913b615cca7186572b221ca40d884010d261f1c2fd85ef001e055c08e946b12560d040b481b384de1b820b4c4870daa4164839907920ea0fec688415f9ad6055c03f825f001e53acc1e95910dea538c31f946b010b0dd45f58ccf062255f46e18df910a2022c073948c80ff38146b5807f001e09940af808506ea55941da85e316fe0d7c7038beb010e1054705839b15fa37e4427885110aa14348f591e50d3e1fc4410814d029651fc34181370152041439c874118ae037c693838b243e063c0c3827702d2182c18e8d4903660d3c0b682bb0fcd178e5bf800f17d61054a748df8882b0dd44a643b5910a02ec05c895904e641ea0afcd6b001e055c132808500fe0ed470583750aa6178c70389ff063e213c428885523d6479420a869f104a20e44108beb0d062214bd296fd2ace315c05481050e725d9c90f8187031a063c49f815f199d178eab2800e876b0dd4a75983d04ca333c3028df8810b35ac132800f00fe055c547956501722564b02407f9c0a) (ReplayFast.packedGroup 6 0x10a027c5eb009d26de1a789b692f30e1497242e785ce35124aec02b02bd102e20593ba85ff0e2c4ae420f85fe083a2f3c35f0bcd25661ba8e70929716ccaec469985861a6248dc0e3266d06c60d887b4922f14f429d8dd287830984ad343bf87820efc3a448d39862235c60f4777821614ec40f475d837e07042184083860e020a2f0cb9b18ca17845a3424986ba0922397cc0f0c8e304a365cdf1081e37da35cc6891ad9195632290d2830b061401f803b0411191601888d289a703fc03a8208896f099c1c383a7037a12da25ac1bd09a50f3ea518be4834b3c7c5609452818f15d495d8eac809712b4310402ba7a215e4025802b079e031c54d81a4818f4f44015826715860e1c50c83cf037a012c2bc864502a61ae419784b500964f440158a19079e099c1c38ac3037a19142bc81530d721954054819d0d2a0b2c1db8a672f0a0204371846b018d1ae650c838704ce06f4aca83a12dfe0b2ca8e87e68cab28642268695070e099c0de8645158a0edc1978ebf2bb1191645595e3065d0f3e9e8802b1432099c0de8579079e12de0a983e7acbe026c53b41a594320e1c133844d11a217e40d281bd2a72054c5728b372cbd0f3e9e8802b04ce15e4246899d070e09067fe81bd2e4a06f45358a5c84671e74a71856104810196347891a805702e41e7806504660f9c21085790056254a1f3c06d079f02e411980650af200ac53e43b38d724722119c57902a64f44032823307660e94097855f2cbe0e8c8f380550caa07844c184f129510ece03293d1009608cc1d983a508d613c47f0956512720c8455243b384da0e947f08ffd08fa0c8470a4233a7a209b45068579091e22ba0fec233076507ae1e7842680cb4f4425b806513da07f4a5c804b01721c240f595e10e5e44ec36f8953230a457c0f9952083d7012c9e884b700ca27b40fe94b90e1202e42bc815314e61234244973709e2274a032c6cb096e07f439780652276109437040658af2054c9e881fd096e1b2c397973701722b0ca5c8e8714e629f42358645070a2a5454c83a707ce019416d8193083e07aa322c4f10c891cbe05c8579091a267484c918504c62712365c06d096e15e424480b914e519166bf8959129518161db85b28b33015494244dd8162318a25bd3d1096e4e6c1368579091a012c1d2899d2132469c058832118c512de9e8826d133a15e42468ffc85af12dc7ff42418dda19120fec0b90c0a4f440fe95430bda09044f692bb0d4e07040fc424183fa17b4aa1860500964f4412086cb05ae1a9c2cc8627084a29ca1d0c5b31e090b5e1c494730d1e25e455885cb0b8e0cbca21814125e50906561824083fb0b5c03684210c0a07f495d80bb27a215e40a997372fae27b402586e3122e199c2fa872f12a602043bb847507410b5e0fe92bb01764f442bc860502a60e141d397d709ba122436385b314fa2a5454c83e700ca17e416b8a0489bb1b8c7478667134225b454a8a9900c907f63028ac300964f442bc824103fa13743ae815300da012cb9b842109e2245c89287090eef2b3c8e291d10eee473a3aec60528d249c20fed3d10096181456182410af21e7c2ba838928e61f2c349868f12f20cbc3ae83b702f207f40a984d7152d090605d879f07120e9c120832f0382582248dc38912f1137648d85f509b9256645b91eb16362562567d23115492b268319079034641aa563c385115529ce7fe8fd501823e2a4a9c9cb14e6254c84047618ec20bea302d3d104da012c2bc80bb091a0e2495d860504821664897899d22be47141d281a9234d090605d9555048119560529319003d134e0c684d30caa0d62562c38704ce113446886dd031a2a524b0c26711a206344b04ac39e3e3a24560c63f2a9d134e143818f09a521863cf8860957b098c1278c86956b14f429d8dd495631714bb84aad8a3a4c9a1d0c3a1189d2aae06f975a954b19046314aa38aea5a8a550d8211a4518ae2cd862a8743093c1d04a9f98ce540c61247f38c82323a063c5830fe6031a54dc9d902a52a6608b8a9582a62a4e4448141151b045474a470988ea37343848a899d26345a542c0b118c92a060588c6683f35e0c0fc4a7fa2aa46340d1911c94e7272c84c41a58f4219842d9404b834a4f6a00fc01f009606a40d791148097012c8a14a6184ce06f4a2e88ee94bb44b40fa490b8b2e242a30ed1810922470435991c689231abc35c91c2879304c493541a589f24f440d2861d0ac25644a7195652e6e15e42488e990f261e3c1d383491bca07cc1e4461d89f20694b5094e929c607c410495652e6e52a430e41a589f206924e9cd7f131f190453049178dc23a8c35341eb869e0d5c0f58a050db506969e88a7304da15e40d2888b06925f6424488e9115d069603693d114e609b40d283a706925f64474857909123ff20d2c4f327a229cc136806d027a26442bc81a5131e12244748ffc834b4f4413681a50cda597cbec890527c607049f2859713a5069605c806d27a209b42bc848911d229741eb8917034a492c0cb85f312b525662c188b723d615a495b8c15184e144c61849179afe15e453f847512b2245c6578aeb1b1d29fe320982118451c7eb8b871f15b63ec20d2ca5d1d1e0694bc0945b0dc529f67c58fd5017a3dd253ccfcb1f7e069c7fa4a7783ea299c9f14a738af213e4536c06d091e28347fe4a6bae4a)) (q (ReplayFast.packedGroup 6 0x610c6e581db2d420e942238cbe8d3303ac081899d1b8e19f46e4864b8c96160a33ec02b17c1192e0ea88bc868b037c394886282070d14081820b149e25321a2c103041603ac1a2984b04d600ac23588e90c96187ca5086e2868b0d14081820b149e1c221a2c20b04d64f6c1a2802b13da5644a0f80eb0c972f8465f864182de176e12a911c868b082c075802b0d5207fc1a2445f959e2dc21d4d67704d62b0c1c388b7117247ac41292b71a4627b42628ccb03721a62081c20b020609ac015984b149e03ac22f8ccb07522f9a22fc103041609acbd580eb08be14ec29f8ab088bf159c2c088b723d64adc68b43a984aa22020e7cc952a162d62081c02b0416293c13580eb02062f9c6fa85690b0622dc45c91eb23ea4adc69189ed1996530c12a816f039e37da081c20b27b659dc01580eb0bb614ec08183a908be2ad47498d1888bf150c19743a9a7b6082c075802b0bb6040c105812f29c6198cb3b838704d61e74262834f075222dc2c143a98cae159c10591eb075221fa081c53f0ace09ac1c385831afe37cc45b83831a923a4c8f591e50f7e070c0e28d2108be1a0c08145db81d619042ed93db0cfa192a34cc36304aa05bc0ec467d841609ac2b085670b0222f43f788b723ca47acaa3845f015206348f38e4114f9192e01580eb17c1176e2b38581117247d445b820b04d6176a1a2cdcb14f62f8429f8345058d176e075820b1b9619046e494c305220c8c65f45af8b9e174c3d941dbaf56076a24ec49d2a7d156e12a877288935a840a941db870e054ca719591097a1c643868699139a18c4b0140eb8af2055c2b4853d08ea160445e87e101d615d410581db0892192c12e88c90d7d112601580eb2576112228fc98f02a511262b4853d08ea160445b91eb256e2ee20edc57529aa14f42b4847503b6160220ac99102ad076e95d8ae281d703ac4ce81db005614f42b484150b01076e0ed80eb041615e40ab853d0ad2160445e87ef2b2615e4246802b0a7a15a42c088b723ca559c39c91eb2dfa041495b8bb9064e2ba45d68447862a469a0edcadd01d600ac9ed81db082910a645d87df117a1f84a2c860b064218fc4da441588ea22f43f7959317e908b639788bf0c9639420edc475116e47948f5802b041615e4b7e9547297a559c08280a90d061ce4246822d0ac2076c90f818d23ce3ff20edc5e5116e47acaa380ab2dfa041c0848569256e22e4571868508ea220c4128d2d03b62ee2116c8bd0fde00ac33e84750af212348e4959317e6191c5f740eb8a7a15a44f880eb27b6082c2bc8157117247d4015826b2cee5eac20a8a9881d72b742bc80eb02ad050e1c592e481d711d49ed88b723d615a495b820b01d6050c69885612482195c331863f2cee1ed43ce826b070e15a445b91eb117204bc4f684c5069e0ea4a7f8165045a0bec08281170292479c05489ab14e508b613589ed112e220c29e818d045a479c53e80810892146470e8cd9139238021d4c26b070e08c42ad86950ed20bec11e81050751050e2b092410cae198c31f967704d622dc8f58569256e22e444191e5005614f4b7e954708be52f4ab38109020e02ac2ad85e5028629046968a95140e1cec0458449088e10a41df4143815602a42b092410c7e1ed44f6818d2c8a1ccc8f386e514fa02042248447085216bc7dc40eb841609ac45b91eb0ad24adc45e87ef117247d49ed802b0a7a03ac4d289ed15ce564c60940eb841609ac1c388b723d622e48fa91e5005615e4b7e954708be559c6a481050e72070c5798143153202ac0548107026a27b40c6868123ce29f448887370142009401e8feb200a3ee47cf815d09520a6400287f501d5050e28f851d028613b42ed89ca95e7082c45b826b070e35240e281c323ca47ac22f822f117247d454c8103acee063c0c6810295e34dcc6f549a59aae22fc5e1455b814e08c40c7832e820712642ad819f151a0514011803d134a13c498f975102052bb60458b3894bb1a5452e4aebaf7a08224dac9b52f1d12d600184b495d30c949a14731862a1cc2573c8271822216c5da4ae58ad2396a571c8b723d64adc6954add8ad214f42bf4adb82160dec48d4ad78e06446a56ac10b061e4ed2569d589011a5d82567cb511cb62d62560c4e126ed0e066d5971b1975066e1c0879b0335263e2b0897c8417082c6278dd70a7e14e410593d1131e2b3c560847d0a1a53e4b2a4ab19562372a552caa516f12b3eb7a8dc6931f4f441058dd70a7e14ec29c898f1b82372c12584f3014e02e46e48cbf01620c6484083a5211d2b161b583ae958337bc4be8df0956353a46e04aa5a9d25bc24c7cdcb289e2f82320cdc92a06345a105c4750416190463392bb0a7a263a105c20b0c82159c55288bf18c92a960158b9a953732444138ba8953314f454c882715292a66c108d2e952b60845dc4a779c2e209c5f74a05940a10c2535c3a50149297630a86e082530c6409449d384ba192c0458ee4841711d44e9853d00564f6ca71820b0ace160445e87ef0c82289eac98b9a8c8314f4320420b817215e45409099091a1b5436390812142082c12a8ba88417082c50f41db8e76022c12e864b03b616bc2234a058c760d624e9d3d112fa15849ed43df82460f7a4ddc499144d252612e89ba8bd70fa44a441198ba20462248c6bb09210e5e2908396841b168410640438f4a) (q (ReplayFast.packedGroup 6 0x229ca4594eb198227f4200810d0f860e0c95091eb0e8e213c68c8ad90bd65dca453d3db11220ea4075822d003222fc45396f92eca347a45fd7651569229e3d9810d0f865d9440884d1198d22461d4853f1afe143c44893da87bf50bc08883de912303ac1168de1021a0e0c950873f0e8e37cc6909535045a33240758de1111704343e18881902213463fd89b8875303ac11684d11bc6604445b91eb07525ff46b343a991024f6c2b092410cc618fc268822d2e6e2f9c0758de3302215943ce8dd707523162440c22d01d622042688de3302222dc8f597fc910703ac00c4881845a13446b38df7110237d4116888319964f6c075822d1bc6604445c91f50aca2a84748827f06460cd41d787ab2c623762441c0eb045a378c440851b1be92206075822d1bc62a840bd83272cee3162268c4d127b5178eb4d85e28afb15f4400487f8c7e264a424c087176d1f4e13589ec84fb0c9413e4437aeca2dda1cac31106b60e5221ac435027210f421b88488afb227c9024435900210d44024563803215844bf85630afa22dc8f594fd01520434537837f0712538cac885cd0cbe20fc3e98c63126a25c4b5094e92a765eac19382d327ae0bdc1048653068520fe097879f12c224c422689e714e11fce9ab9691261a147438c93412481134ea7186630eda5cdc09783890f3e25c43498a830462084456381c70012134a34fc27b0d3d1f4e2b2857d116e47ac3e947d192e21a4c5418231042222ac44888a7038d1c762b48ada87631d549869295064a1a3c34983b10a0517ae161861329c61584a7497ab064e0e143ac86c90daa140c2f591e70c6b109c2ff82f705e60a1408d4435913210d22f1c71d2ad60c9413f94248b4f20544918d808a7b1db42d38663248111d634b930d2ce10b66aaa86a10bf216aa120c323215508b62bc81570a7a1c2423a85650afa22f43f788b723d608b407585790482178c3e883890f3e12340a987f31e8e5644a7185cd0cf618d4318835908c21e1494385a9218e0b644cd47f387121e7c24681531e8e4414ac894e3023a173433d86350c620d6417584608fa3054cac895c529fa02a451386972ac209acb3b878704791c26075815e8bc709042f180eb001e14f423a85650afa22e48fa88251d220cfc19a8a7712921c222f1c24101d6003c11685e30d2e09acb3b853d08ea15942be88b923ea22dc8f594fd0152247454c45e381d6003c29e84750aca15f445b91eb2b8a319445f8b9a848308b423a853d0af225742b2857d11761f7c12087d10bc612340a985612b22538c1cb87850d8218fc05c846128e6426434182451dde27122f1c5790fa20e2423a80eb02a6178cac894e305fa285c1d2848d0dea461494382092aba44f413181ad0f0238523e8d73702a50906116838908ea15e49ed812f0fa21fcc133848d04811fd637a844a8fe708b49ed812f0fa2257429e84750aca15f445b91eb2b8a3a44a7e8335138a500c63247d18a7a257423a85650afa22dc8f5826d07561fcc3e88c550fa51fce09e87d3ab8a297a1d5c3ab12611f4629e895d08ea15942be88b723d61f4429e84750aca15f445c91f5116e47acae28c192986318a3e8d5c518c91ece13f80f5135e574a3b9d4e30ac21ed42e6820d05851d164d18b5501ce2e2234fc3790d3d1cbe0f087d288970e343cf827f025e0d640df966906465b8c2258a510042017c93d45e381d615e42b094730f6a538c0f885e28e1717d44504709a8062fca224c7d10fb10d0e97c97a701fd095e1e480fe845b4f44075834327b60064224870904ae14f42b284750afa22f43f7822d2d4253a439784750a7a564c52c8bfa845b14f42b284750afa22e48fa8825045a3a4419f83350f5a304c4a48e5084af1c2429e80eb27b600642b284750afa22e48fa844904ae5a849ed870901d6006422484750a7a15942be88bb0ff61c2c23a853d0aca15f445e87ef116e47ac19396772b8a564c5d442578aca14f412b982104d65eac4d2472f8a7a159423a857d117220945da8cf913a63a42384d3db01d6006422484750a7a15942be88bd0fde22ec3fd95930d323042224c0eb27b6006429e870908ea1cbc3a283ad01d61cbc00c85650afe22f43f7844915020ee23a2c53d0aca15fc45d87fb0e1614f42b2857f11761fec3a285612f5649040f88209024f037c09347458a7a15942bf88bb0ff63a44086833502560c5467c940319fd1cbe00c872f11160dbc748472f827a15942bf88bb0ff61c2e39486e5193d1a7e185869e8e1303ac9ed801908ea14f438485650afe22ec3fd87290d321c2c6aa47298222376a385c4030fe51c262b2857f11761fec384869986421a62384ccfd0dcb0c5434cc10d02550d0e1a193da89a303ac268467d81ce4cca268c2ff00310f7e3a384d0868703ac00c853d05fd095e29e83de83b30d8c12b831502de19f40ec808106862baa33ec2570ee511260bd8c8a888f35e439f8d0a87bf05ec54d42ff87063a42105c7450e1505ee1bf8e90822b1d6c1c5812f064a0bfc13f961715d2298c99a815b022a1c8486b817b00460adc0e1898281d715e4075815683b70d7c2a0856906ea15fc41f83df27d1040e2a0982081d7076c34c89910056040c07585791be22f9c23e85691d9a37dca7484490fae376452c8cca83b74f6c10580eb02061a646e38567005615e44ce848d0cfa) (ReplayFast.packedGroup 6 0x15e445f95d301ea0204463801b051e07a4191897910c642ac0dc86f502da232446ac53f18c923262b4857f1d2222e419a882523ea1eac6448ba704ba075a147c10d051d231e45f82d909e207a450694f90ced22fe2b48579115260842bf81e9116e47ac16c801b2ade0cd463283af18da15a403483af17390b66097879f05b22a8a454c53f0a7631c20f4cc31172a01a4616415998c615e40ac815283ab235437c4159aaca029c2b4815914ea160c23e8c6c82b315e40f4812f0f3a22dc8f5867703aa14ec6398c27064605644bc41d5917a22dc2bc81e903aa0e0c45441d59752322c23e81d4915322a41918a9e915353c454f838504fe527c54041e98aba25f428241e783d2079c23148a788fa334a452c1ab22623eea448c4791961220e02a801e90e73ebc7f081231f3d21c605294112e2121a629788688afb15f4b9340f781ee42aa434c557118e131a420c48310e50b6616c863912f11ca63948d2e8fb3111c47844978a665aca215c7d91152125c21590ae837f06fc9c5437d86fa354a103c90f1662312c27f8c708407345427f8d368403042c1008147040e080c420443986ea10e242fd657293d20fe3b2875f03960f42387c755261a1e5c34786930e1d062613d81892b6a044cb56483186ea1534c0c43d188c649f41e888a48fff018408d47f38bda189a1d4d5ed075105960b285fd04791f5e1c1873f08451f561b48ad28eaf195c33182110eae12723e8c4bd01591f3e191827f2df6188cb6185ef0b5512b625692d48f73062462f47b3990a06246a5476d82160c3ca1147518026001cb5747258e4a1ffc32e866f0e261b444b84725ab721ffc43887250d3625c23a3d3fb0f9d18ce3a3865d0cde28e44b587150c651d1e2ae87b92b72255c393869b12e91c7641893048e13052c8f5884f04b51b2ebca87b70b421a6c500451d8cba19bc2d84517909e145c8bb41858ac252540c241658eda5584a6a851d02c905661a7815882c753fc940416182c2058c42245eb84ba0dac47344af892a12ba2d3c7cd0f964fec2fa95550ee2135ca8745638c320b2a2a0c6972ac21d44b01453d8b4e56d229cc6190cce1b8a288c5b12afd12aeacf939c88db1c54108446988da11a221bc44d2a3a10da1d0c1bd070e09b4a27866b15be14941d0934c88bf5efcbd142a784fe0aea0d2d46f248617342a9879d070e099c0de8a19034a25bc376814f054e39fc4758437ab3e29821d4d3ed03f50c16199814306610b3e0de838b10d10a4e1b38eca83b704bc49841cfa9c6198cb9b85610eda04bc3cf838d03b614f43e84103839e040c0758579014e4f6cb508504839f15e40ab81030af203ac00d83a9045a04740868d17039e0ca418590f2839f0434c10850f0a7e22446f94103875204ec07585790206006416781cf023a04340ab8773133a123488241cf859e03ac08183a9045a15e42b080190f6a047408694e3250e0824854955d21ba0cbc879829306163252081c103039d0a3e448850f3041040e1d480eb023a08b408183050aca0434a7480fd21520a3c22f43058206346c6618ae529d2373a081c4370aca040c18298372b1e2d62081cc9502062d42182c0e316b20c145bb443796e6330c2b4958e839f0ea411680eb16f210dcc0888b90fe260840e744379bc2346c5b9871d1985076e3b681b10b2e076a1d4d3d102760ea49ed812f0faa12ac21b84d386461d54bd5930d2efe18e416c443782764f6c1d48323025e1f540758579086d12ae1d4832327b604bc09d87d501d615e41d88437936e14121d4d3d1059e4f6c09d85790752267424684ab0e12160c45b91eb02760434ab7910506fe10dca74839718a112ae09d93db059e0ea438493db027626742c188b723d615e424680eb021a05ec88284370eea158c3f944378e1253f4054856102761ed492085cd045a03ac2bc92870412313c41f97b3268a046a1d4c5610a7a134a167c0eb045a003c288981111761fec08689b9197d0a3e07180e51981076e3498970827708b41d482cf1be204ec6b381db0956348a0edc22d07520b3c0758de302760a3c6b3837510d6076c7488ccb16f61ecc3eb428f9be2359c2b28df7051e230c3f283c0827703ac11682cf1bc604ec6918111086e348c0758de31542143c3eb889129d237d221bc22d059e04ec6fb853f15410f7e1bf96de827703ac11682cf07520f7c6f18df102762dec21b96a10f6637d43eb981108fa10a221bcde302762dec6f88ccb086e1f5ca748df508fa13462148582886f378c1a2c10d3022134445d413b8a8255d474888b9066a1fc4b939367027637641a28cca87bf03ac11682cf1bc60ea46fb853f302222e48fa86cb17ce14fcc0888b923ea22dc8f5810d2ade05ec0ef833518b202a43d682670c7e48842d9896116f50df62b3837d0e8e0f7c287956c859f0b3c1d48437045a14e43e1847d29f114e617f9765122e53a46f64437910608b438482ff0a822a9421b42cf845a0b3c288c53f1b950b3e17f80eb00322de41d482ff16f208b40758b731bc237740ed8d6306da217c3bd8689059e086c62943a9845a17ac9ed83a90a7e37dc3eb94eb1bea03ac6f1850f0a72043444885111a4522461bd874325411446a758df51bc61ecc665831910d6359cb9b924117ce14440b7825522520e9488e45eb91220ea429d850f0a724f6c11680eb0af2)))) (q (q (ReplayFast.packedGroup 6 0x64414580eb047a238435941918d4648940c08295274e1fd2076c57909e229b202dc557093215d443097c1085a1cac38b896b0da220b2027c5790a0a0a2c07581910af2055c02792bb071e51b4113815326260e94319822d0aea164c122805b2276007c54e808101d906462bc85050af20a2c075804f02ae054c1c783a70b260bf42af89ed2a7215d43e5819105ca135c247886103d20abc8c241e98abe4efc210844f2e5a1fd20c8c26304aa34ac5fc8e830eed03b61da847d019f24e416c405bad56107c20c95b10b8a56b2027c57902ae033c14580eb00b60e1c2bc804f04fe0c8c0a98e450abe4c4c0a280ed03220bc427185aa832308940c6887c809f4f6c989812f051603ac02d8387009e089410f88e1045a27d4535404fa7b60a2c07597672626016c1d2804f274e06440f4822f0882160a117c8b923ea3f84190830b177e35342078d5283d3017c17392592d3d064610e9313025e0e1c3ce8191145d013e02d83a50b260fdc9ed9313051603ac0ff81e9263a019c02b822f055e43cc880804f21c508be98e85930b0622ec3fd822f01be04b4190830b1a5908be210852883d3016c1d293db262608b20c8c387044e08740c881e8809f0c2c027405b8af20a2c075838702a64c4c4f683a7045e23dc22b88e10abe164c35992832bf208d402d85970b42547493286792c311ace93893bf0d65115e4f6828b01d60e1c11788f70af2054c98988e10abe0e9c94e87b50562082422b86b39ffa11061578fae83d3578c62b81e8855f042c23e8d2a855b26fc314422f851603ac1c383a713da08bca19823d069e07142bc815326264e9c14580eb0882164c989855f055e0ab4b61925f0b92171415d8141277e118a2c9c5790a150ab69bc87f5055a0604b2885d7028a109c040846b1faa160c45b88bd23d647943f785931202540460745938ace4adca5e8d2b0d661abc8ea42afa24a0abca8c96d10fe911062af929d0f6a06c415881910412479c22b8a72845f0a2c0758387074e15e4a9c89ed088208bcb6989f50d461fd2220c57902a64c4c351922503020a5653f8441052a29fa263c55705460ab408c91350b26131a44bd0071fe6132c7d747f5ad8e3f523e4d6fb2c4102162418a5d039621040424529a20a57c48d3422dae22497c05241e992ae19bc0ad40eb81d64f4400d81030a52236c0bd853f0a7607a41c2822d0e4637fa0f4c10d0992047405c893c83a31e7c0f481d08eb75f640a9452989920dfc086817b0a1e4a8439c8529070a09fc191822d004216ac329805f023604c44f682b500064d94b4f452986fe55bc8f588b70b0611ac086817b0a1e4a8439c853b0a7e040c2648579023a1f24b3e875b0a520df63fa837d1ca51fd61478e768a530e2477684610f961424349852915c24af40e5911f2bc51f261bf956f23d622dc2c1817b0a7e1f2405387f5051e11f472647f588fa353a3e4c4c9019d1d6e718828f1a6d123e87583a521e508b606f837f0aca13240bd810d0a1e4ed495082fd0e724f24bfd927a82bf10cc11640eb81d6057a16cd8211a5503ae9e8801b05b2006c24780eb2cfa15a4b2a91eb116e1a666eb853f0a5b243c2788da2891f006c075967d09a50b6616c848e89a724e46eb448f817215e426984f1141a123c058909889a714b426942d98af2054c2a182d91bae14ec6fd96f51c010b66075857902a60b642af95390aea26441c485a68a5b14fc1bf80e1138a53c2269c37f0ad202c40a691eb116e29d46ff444b8dbe1b8430981ca8763072c2c2420795565a7a0efc53f0a7638b20e8c8d726ae29a4269852d01a105661c686a10f91049eb3e81028037306400d93d1024e0564081839303a2010c29f810d05fe2a040ef41598af2054c2648103025e157c0e8895d0a7e112c1c2827f09f21d6c24b83c309b20082093c01b27a2040c09388db065215e44c881e9023a003c08690f30fea0c2c46941278206236c1d8812718ca14fc2b4857f3042081c619815905fe2572103c8b9116e0ca41c2827f04fa527c5a541278206236c0e8853f0ad215fcc1088bb0ff6081c4ae81272cbd081e2b4853f0afe22dc8f588c7070655b4b7e8739020a00846168ecd172907462b488db065232440e888b714ea081c63884f318f507468f5867718620e140e843b18af20ec40a941598a7e15a4c10857f02b22e54616911911710ec634c853f13221e7c1c9812f0086604445b91eb076215a452f4699820615e40a9899111b631ec3cf812f040e22dc8f5867718620ec6269897883d34aec1d841599692395c5a2401ba7a2040c2bc815302b2318c0f482c7116e47ac00d826d12ba19b4ae894732eca2a04a7e401b83d20b1c45d87fb117247d445b967d0ad215e444b838504fe0c8ca4f801b0a7e2ea41b59809075e1bd497b8c7280374aec34c801a912f07a43fac53f0897608461241e9acfa31920acc10327b605640f48c87191a15a423e8ecd0a7e16045d288b711722574acb965f23d6225c17f8c6f01be56d464792070fea30ba0f4c1e912ba565cb2f85651152037c2bf88b7117222ec8f591e5113e225c8fa87fb2b6a5e8445f88a9021a3a44bcf833511921bd43bc844b1e5231ca464d2070f5631c245fcc31095e309a0f4c569117e231c74981e9070a09fc191949f116e0b1c2c1847d1911231e5d48c8b1d9a324245fc79f025e) (q (ReplayFast.packedGroup 6 0x3840819565051615e40a9818501c24a74337865d0aba1ed4ab2813f1afa09c4a39832f0a3a05644b885a301d70b4c14a40e181c2006c075813f04261aac67b40e181c200ac0078175068b14fc1a24475917608563fd86e482eb00ac007810d110211d2070c2151322003c262853f098e14fc2b2817501c22e6a263c13f302222dc8f58b1b18c11316157847d0b0622dc8f5847596363192157c13f1c2d08363278e14838b2334a61413f87124f6c28d820d1322071423a813d01720474b6b8103027e0aba0e2c51b0712083426295610d2e09aca4796770a821d2c3c581c502b61b6c3328102898b4f6c28d899100321dcc02785790172040c2af8593098a047426397050035131e08184c70b4a2e6a263c11d2e0d131626384c48a37049c28d93db0056262c13685790206597c336890527ca1b8c24185088a37013c28d9677065e146c527810304d655842bc875f010a142228dd3db009e085400d851b29721a0c2938bac8a3700642d58cd6842b4f6c1c48215257652e42ba86830f961ce428d88a30ad216b42398c2e8b5b15a42938473177d146e9ed821525760e242ba87cb0e7216b4542851a8b5b15a42398d528a374aec02780b906320cbc84742158172006410a8c630a36319210ac2151c3616ae29f817a842b0c6428d80b1211e0e9410a8bf28a4f092c29345a584aa05bc2d28aa700da4e6c24180488b4b05bc18a8fb522764e6c02445938e6e505c0a24557900a1fec4e34529a12e417426590908a4f2c6c058837f0e3913a6029811a89c742540d79086899356d469644c7a61a0c9cbd586cd0e1d04fe049813f2cbe067c1f689e0898b0e241068991261a4d5c19387552f561a3c36786c90d9a149c42b84c528ee140c274963f276e52244a342af8af204fc281420384060aba207c26924510c0640b94db068e103c3ab8e3514b506265b1830106fe0622223c4471b121d0c68644c5a7921d3c39a81cb0ba62ab2257cb4102de2d5a251c6930dc1127635c8d7289335ec46c544978f761f621d4d3ef075111a62a284ae888f1324223445795de11a2227c5472e25112633288408883000c9b2441f8d8a196a167c131059d103e3a6849c841b165c10641bf80363072075c28b01d5024e04981be87ef15bc37443cf869e0f3a1f0c38b09890f2e4e180fc876b14ec52c4233825e08ca1bec54514750b9e2d687c685cb1e8437642d982de338216bd67d0b5e0f52157caed16b10a4618b816f04aa52620e8c18f03a108d6317868d106a238a0bac47d02e908be29a849682cb08240b2934525dd06c62b094e30cae06c2048c0910289059634b8165302908b623e8e14843f12cc22c420785ae3f82101c0891091013e2bc8157009e0a2c07581e9820615e425b41dfa68a0822027c04f02050746a32956d29e25e749f440ed871606344f540cf831e27aa027d3d1009e0a2c07587d3019e14fc2b4857f117247d49ed804f051603acc25857901da074407a81df00323a4419a87ad0f5618fc37a886915c214220efd821149e34c20e8c53f304215a42bc81df03a235520efca4f0a09074669c8ac5178503b629f982104d60e1c5dc8d2d0a7e15a42bf88b723ca559c39d88b923ea60843cc836b30121dec37e864323ca47ac1c18d492dfa52f4ab381b9020e17941f084491089033e02793db019e0c8c13f96b7009e4f6c06785692cfa0a2c07580ed127215fa076c32304d6315413f93132cfa612c45b88bb05221fec1038e52819f157c14580eb04d6612c2bc80cf29aa293c29385090a0a0f2c04280f519b9033eb3e828b01d6612c06780ed06fa00642788d2f0cee07448f58dbd116e243a0e8ce931c3d033e29d80ce81db38c469b8e931c65033e2b4967d0afe608445b8d5723ca226a027d3d127b603b40278579019e0064086820303be14fc17f8e913022608419a88b7117234ac44f91f52a6a07443d58e2f0dea07a20efc21f03be54d427f8d2b1b7219dc406890e843f15e417f98211ca207446954203a7b6033c00c804f040614fc17f8e913022608419a88b71172227c8fa840f0f561bd410f95351771087e0868579177207444318bfb0b4a20ca101d3db019e0064076804f043e128cae99535010211f42c188b7117a47ac3f7867704062f0412e974c843f04342bc821f0a7611f42c188b7117647ac3fd96fd0e520744719421f821a0a2c0758387025e15e417f9811116e22ec44f87fb0e5209fc0e893351c661c840f4cf2910ea218a067d3db01da013c14580eb09e60454067821f0a7e07a40348bb8843f24e469781e9821611f440f41918cee34ba076c10311b6013e027810280b7194cb4f404f809e0a2c075857902ae054ca9c83872ba603d49898191074a4fe44db835304fe0a0c076805b03d208b403688e10796090c89d84250d36007c4509551043d07a61138a4281db15e40a9804f2ba64c4c07a8157051603ac0c883a527f209fc4db80ed023a15e40ab83a5070e21cc9d388e1048648943519133003d06462bc81532626013cae9815713da0a2c075953901ea06443cf805b023a00641c383a713da54e428483cb045e07a49d3913b052a531c26341e993da49c43fa81812bde07a2117d70915664efc2e2821f955a1f2a0c8c57902ae27b40278153262603b400c876f023a0a2c0758387074e27b40c881e993da4de49d388968323) (ReplayFast.packedGroup 6 0x3409d802b12821aa400b804f03fe0244034853f05fe00645d689df07ee13c44484091802e013c0068cd88087013c00b8043199a15a400d800d027600ac4a08017009e29d446187e5132e2eb2021c01b001a04ec01589410d52005c02781ff0ad2010c1c180690a7e33346528bad13be09ac1b583f728ca1dec1d7846b11221a0c31f810f19a901a60158017009e049c66b40438ad2006c006813b1282005c0278cad19c22ed4093826b0a7633fcc10836b075e327cbd58cfc805715e4b65802b00d214fc00b804f008501a60158017009e003409d801b195a33e4034817b1769010e17f895d045a334a015c02b002e013c66b94e9009e005c45380910b0500ae2bc96cb002e013c0158cd70ace013c00b8ccd14ea010c006813b116e47ac3db8017009e006c1c18677199a325c29d81d08087159c00b804f0086024666a804f002e229c2148cd28087005c0278a750b0611f466f402b802e013c006813b003632b467c8cff19c211f42b481750eee29d45da8c9f085226cc67e80810f6e0c9c104818f295221c200bce8b0122010c01585130a7e4f4400d801704d6003409d89410abe013c17f801902be05a4279853f304234b20b4cbe90b2619020afc01b001a04ec00b93d10122010c015826b1282157c02797ab0b2619045f84091802e02440938d2f2cfe19da048c01702be003409d80431116006400d8127012208520afc017024e057c6978ae51bfd057e00d800d0276005c9e8826b024e25042af804f2f56164c3408bf31bfe386c12a816f15ad005e00b83670a2614fc02185670afe1dec45c91f50f561c1437d81690ace15fc45b91e523d61e6c0af83832a8e5bf4a5e956702c202ac08385e50c5a10aa0b4c043051e005a023d1eb0f85005e0b48043002e011c69581911d2638520c8d4e91c2d011e0b480170086011c006813b0036024445b890f09e2367a023c0431116006200bc16908fa160c45b91eb002e011ca748190808f005c021847d0b0622ec3ef87fb117a1f8441087ef116e47ac00d81ff0cee011c6964017803605a4006813b08fa160c45b8043002e02468f291eb0abe551cb7e94bd2ace02a408286830e725d9c343819f151a024200bc47d0086005c00c41698086159c445895d03b237ec073816914e90766021800d0276157c23e85831172209441c81e9041a490431f81d8841b159c1da8dfe83d3159c1da8be8838b05bc7dc41038d820bda021c00d0276157c027801b038a144c081894127a209ac1a2804303d2164c279800d17f60b642ed41e9801a193c70e4103a7a20714289853f001a07a4021895d0426040c2b48581117247d4a61820d001a13cc6084213801a38bc0348bfa83d3013c006813b003615940bd81e9041b3b3470c41e9801a2fd20e2c1c5001a049c70f41c5a7a2040c0e28583001a22dc8f586771a610716106804f001a04ec00d8175030a084c00c81c50f6e0c9c0c784f900da02920e2c00d1c3200342688e1c82f706f4b2f809b04ce07d4533897a82eb026c44a867511dd056620781592a3a06340c780090fce299c57b415984d206f41c588ab081e063c25a83b703ed04f613482a08207003449f402b8a7e159c222401ba7b607140f481590d5205ec0158103003613fc6328b9b135a310423c83f68037006c632864f18c5040e0f481c502f6040c00c801b001a324432784f3191d040e0ba8383020613fc4b18c4b08f2005a081c2ff2eca14fc646402b82b207140bd857912ba00ac0ba96f902ae04f41478c30805700ac081417b82f6006458d91eb116e071434c81e8842b22dc296420d801a387a0bdc1c503d2013c1068b1b102247ac3fd88b7121e13fc0bd810d0a7e26e465d420d809e071458d881512460854bd0820d19f60a3e29f82fe842b2c6c8f588b7009e003410682c719fd083658d82151021040e0f481590af2040c4a2850883d307140f48c5b0036144c63241e989a60716081967d02b3013c0ac8c61038a0e0c0ac81e912ba083446a847d143e2a140348b9a841b15e40a9820d08fa0564a7484d118c508360ac847d003615a41da8c5a83d311f400b81c582b205d60068c6682b3071458d81592dea375c0ba91eb116e160c70284f1141907160ac96f51bae14fc70b837f16362054491815928be5bd46eb817529d22c6c40887fb0dca33d20bac53b1bf5056600686ab1c3104fe086807e801b4f4400681e902ea003409f857902b207141cb8152838b15a40278bad19ae3b346694159809e05d409f93db038a229c08181590b0622dc8f58677192d07160ba820d038a013c116c069175908360ba813f009e334a0e2c04f027e33dc67d820d176505d6081817527b60034365813f038a08b42c18159116e47ac33b8d2c838b040c0ba93db131e00640869565027e0c6414781c5023a34ac5dc825d091d0716081817502b24f6a0bac103001a15e425b81751322003c0e2847d042711d42c141c582ea2644007813f068a385a0bac17508fa084c0e2806917e1084e0ba8e1b17e6083623e864a82eb04fc10682ae82b3263c00683970af21c9428240e1837a099c21b400d82b2006c070813f0af2040c027800d02a615d400c88a70b060f7c45b415981c2040c2ae87b50dea00342ba9565027e15e405c815929d2054c00c8341023a05d4695847d2e0a19f462d41758606044436090f282b3))) (q (ReplayFast.packedGroup 6 0x2bbc6cf41e986c213dc00c8a8b1a1e0c1c1c984392c2a091449581e92432026c0de8a6686e313dc00c84fd1516343c183851b03ff2a2c68783711b56086421181ff1895146e1b08a3489e3368c6cf883117a1134e26d980a898f4aec26344d19516131e10c8d0e891f04bc13f94a72ba5011e545804717bd0efe1df91b688eb1af48ea43d789de0f5a222c135131247dc65d442ba2e6469c35e91aa8743099cbc2858f0b8a1bf20eac27f070a0752180c66702f21caca21413b87261aa409d42cd8852085e0b7847883bf37f466a87071c35066e66986ed1c9a1c1c71541658ade256203ec07d06b1010ea748aef05aa077a006c16902ae05ec006967d02ca00a40cd8043085215bc10b94e91cb6131a10bc56f256e2044421810b0d3d010e278851d0a262f2c40787f1104a0e4428d973729c611f431f8042833700340b280290ade59f404892b7101e1fc410b842b0a4e123c0cd839108ea5cdc2224217945a10a20b2c02902a61584b3b86c1065e59da006c00d02ca15fc268416582a6564413583a12cfa1484527928702c90036006851f042e00a42b242178eea024418780b90052051c197905b02a6263c08e400d801a042c2a084d10602134a006c0290aca051c0068090828f02c421a400d86f600a40a38813102220bc421800d037e093c10b400d86f609ec181800d0599159629f84d10e0a11fc2b2814704f60c0cb56451f8216150428f84d08e0b02c41d746fdad860672356ce4f289235322f3c5e70d5e1ab48c146fb8b3621ba376c7010e0638b2374c21313a91b9e1b392c90f5a1c042a485268db70c5436d45ad8a9a16b2372d1870d5a462236dc321091d19c60e486b3010e2da2327ccd301c6193a308cffd0c223faa172c7b524820b94338434185fe0d0438083de8d9701d401146b9874a3e4a359c08901162cf2355c79b0f320f1a351c66f11611a6e18d83211b051a36339868c8d333e147be81a31ef518de31b84648d1b0f3498542ed9b4235646cf8321148e182c17688548ceb19d46e34687a6e244bc28094268cfb104c9d94679857609fc19844a7883218a224ec49d12b62c9c25340f782ee03da33bc31b06420c2c685443da33e468c21e90368ba7174c9e946759b9a1a24627449d92b63f9c1fc8fee8037006c24e8c3c81a30344a52465d8b2e5c8232dc31904410d262b98349037a070450d93fc8b4f169c2d893fc8c9f334c0738b8a8c970ddcae3424d870a09fc3ce8553248227b412692c504e1190e73289788c8346448bf918c8c671a246984497892e111c6bd462f97a2368c51b8cb08bcf464c35d91ca8bb71cfc44e45afabda28aa2bdd2a726fa2b421e0d83d29d603fa105c57b2b69011e5f78047005260f460187c323d6213c1e0404797de0e4c03f82652eba011c42741d386c20ddc2b5831b04be16dc0e996ef0bce082ca6645ad8706607228bc0e30aae47da17cc56f070627040a5420f82160be428b820e8b570c4407387ae80b70e14193827f1066016c9e445a5886a09ac0b445258b2e583a233c0a719a50d461bf80b10e3a5712101d1032342048c86140f981f2080ca2996831d09080e09980b501f204bcbf98e8881f3099c1359383044a099c13580f9070e080c1a885a5000e46c457891231cc9080e2d58535025e14941a8927b1e3e18fc2d2800715e2398489a84671cda395418582028b4b23842d245ab825e0d4498140f984d6099c112835102660e1c07c938324220bc207cc26b04ce4e0c098812f246a567c47b805101f221ca2d2ce6124be399215ac35300060ad229dc3a50172053c0c285a50b5614ec44981be8b57093c38d45a5829e160e32280290ac205a409387b52cfa0484afa912b0411160683283a520c515fe75488468af302441818428892317242e786e2883b124430e86b50d7a474a01bc41d006e0f6a067c38b0ed2033a2b4c27f13da0e14191876905e6063c13845678ada04344b2420b8c5a1b9c2dd820a801b00343dc4565801a1eca0dbc00d036d157600689948a8b00344464541801a589a29fc00d2fbd14ee0068ba08a5b00346e24527801a379a28ec00d1855146e0068b5e8a27003464d44f1801a3472269c00d1a8d13460068d4a899f003469944c7801a31aa262c00d1c5112de0068d5c896b00345d8448f801a33ba23fc00d19e511f60068bbc88f300345f64475801a302222fc00d172111160068b8e886f003423f4435801a317a215c00d190110a60068cd087ef003470743df801a36d21e3c00d1c950ed60068e48875f00346424363801a30321a2c00d1b390d060068db285ff003465b42d9801a311a169c00d17ad0a361b4828c84330c1c085837504a202c410c41ff8e7207fa029c06100a6109a163cb6f08e22daa157c1bd2f96486a154c66105510a863b19694851f03942a384950ada10d2116c423078e1de411042158b8a4eaa109c7a10f46056a0f4c1e903fd08362a9896683ff0e3c9fe41e9939e53420ecc5cb0c4507460068cb71b66344c22f8db683231b140fc417b801a38420b8c2512d09049e006812682d300340b8415f8a8a606209dc377099d049ea27817080d31584097959129c653fc52a8068821f4b6c2344029801a00a2048c00d1a5101a69618210809f09441b995e92b89010e1b1899880570034709401b8d7230da00bc245244100369ed80430036) (q (ReplayFast.packedGroup 6 0x716336822a836b04246d18acd2d9636640c3c39310d60a420c2c7bb03090426084835b06ba1e94b6581b5030e51ac0e24187872606d403f837704c2517c490884302120d7c5b5812f06b60d7419b879d008e560450e8251030e343a130d6cb058636820dac10906be2dacb65812f06b60d743ce80470ade0b0c1ef8da113f6343c0c3946b17562e640d880cf020a177c8f696fc830f2f646698809189104260238d9f2d9651ac08482c30aa61e740c392410c7e0ddc5e88d8d0ade0f7c6628997011609644018d0f188221445b5827f071620940979606830f5b2ca358109058636840c3959129c61bd431f8cb117a23634188808b04b2366407382aa830f04546588b6b06ee0c4c2528d8c821359f40238d9e815f20246874047808e0e4cb6582610d5215bcb7a8c411b460d847588e2706360424b778d0f015225643258683020a1ce490f818709ee0bb2023c0472aca1aa41c982771169011e179826106ee5b2cad7831b109e21548f591e5104202bc2b796f5021221ecbd2814b2ace52f461f8d0f0152041439c868309de487c6c78187036a182c6d082c3008e36545328cae87bf3a4c6d043bf852e343a1ccd6cb2ade13dc6cd4341863e009a188d6cb0586023217fc28b0aba0ddc1b0831f0732213c711839305a6366216cc68b22a90746bb28cb483131f0c6cd408d85b20744046843309de3684bb2800f031251ac0d28daf2dea311216ccda105b23a4c68742d99b42074416c80b123d21cfc14842d99b420744169884f05b2177c61a42d99b42074404682d3109e0f0c16c85df19422f1475c880885b307440468da105a6213cbd18bc503a23684169880107222dac09783c3037a0c5c182982a85a74794bd0829189de01fa0e8c08d0ade1eec6d082d30aba0a2c14884b702d228841ad81d1198a213c44382d8852315742b7829107be152442d890d23d64794aa39655297a02a455b82d885231564093408d886615bc6d082ff101e2144046855d2f46595404584b70b4a0a442ac855d05160724a4b825502de0c5c2de9117268a4db45534291811615741458da1082e0d044898915107620a4148408d86222dacac488071052023417f891f0ade0e0c6d097a10f7a1d042778d0f001e01fc0aa9243196a18fc2ad431185fe203c18842ff868a36841df87f12b122dac40a89232f420bfa20bc43307be157432886e6877f1fc4ac48b6b068a0c463e182ff89de0062179d38916d50b0e1bb839305860d6c1888399109e47acab783be85b732bcb8d8d8e859356443c28198858760f46584211b07a04241c182111ab6222c650421180da60f402194e9039a084400c8daf196a03f413183150d723e42108d56f021a0816ba58810839b053c4c44109872604220e2cbdd175660f40c4cbd52eca2f6a0c2c3931b4a042603f83832ade47ac42795ae820f36ec0578d96804f0d841bb8399109e4794a5e856f23d657044ac885123ea1fc48fb93a9103a545c2dd86f7004e0814084810700e21cf4316874882772d240c48b5680871e94021800d133e04ea008c3ef0022004c4e8413b82761e94021858d001904ee3d28043001a13f428082d700861e94006850128d660f42bf879d027659f40a8812f2b2206143c786e104de0734aac81c4839b09bc0c2812f0f3a0824bd993f5038b499c0e6413b8f4a010c00684fd0a0213dca35983d248651bcb3e94a10f1e053c036813b093a48cc0e6413b81fa028c08e8d111312045480840d9862a0c2c6494061831e447c16d40438ce219a433580610afe198c32b82c9038a178c161861301b20824bd980432b22053c27b87930b1a046c09d40d98bc619c433580610cc6195c0e282c30c26010c0a782c90afe036427b858d25fa04ee37082f7031e09ba06cc67100c2198cac8870d118101860e284fd0bc603f433886630cae071417f86690cd613f416485e3027654b4051850109ee57b403682112f560e8c2c68061093a04544c4901680c339d417b82f300c2036408d413b827609ac0a842ff8ce2195c33586692a3604ea108d5ed0f2e52840368211014607344fb8f6924665f0c08a421186360c546508b4d1946260465341c582a619c40ab83270cc6195c16497ab0da61e5c38682110f62178c33594a10daa0e8ca7486690afe105c02191e70c6a13e434285ff093a0b4c0e282fe8d0b2b0430046358c6a140a338d2410aa65c522bfc57f2e2a1e942bf800d0d925eac0ab457f8afe1b143c793d28b6b429485380c1209d15fea37857f0d92490a2bfc57f0e1a1c643c9946b307a3a8c4a888a48aff1b1c3d2857f248600322bfc6c729c61b3c09dd7ab02a104563388b3a808f04bc3548115064a16d409d8046877f13dc03f40af815e099418d837507260e7442791eb2ade01fc27b8156815f1aa40b48da10afe0e4c1ba8a9116d6099418f839d109e47acab7807f23ca11dc2458da514ae13bc2b795472dfa51fca5e84df1b3202bc05581070e7a1cec34283be8aff0dd400a851f0acb0e3c293c69d1b4514860b4837507260c7c47d8e2300fe13bc6d4451f9b4205a418f8c410a3b0e4c28dc985098e15b403f4397973251ac62543078f4a0dc20ffd05b018243b20f4ca8b1a1e0c1c27b80190a3607a43548a8b1a1e13dc00c811109fa0c1c1c9811d03fe0e5c4cf956504ca09cc87241e989ee006427e81e903fe) (ReplayFast.packedGroup 6 0x5594351856917a903de1a28047022a51ac0d2824c81d30d14055804716d603a46c7958917a651ac0d28da92dea310a074c3450aa6522c6d0946f0e2a490cb3e95650d463a4cbb28d0f0ad2369a065c075008e2dac0558da32b0a366203ac0e9064609fc03a824109860ada03ac0e9014e032c4f6827f070a02ac0238b6b00ea03dc06f828d17ba11040368e8480eb000c01d81ed013a04cc03a897881ef03a44318717064609fc86b80cb014e27b41a280f71b2a011c5b581091b7e044c0438bdd04ce09b462596f51b71044e06580e9014e36fc1c1949d000605b44f68245064609fc1c2804716d6044c5ee83691d5625e40dc81d710be208a089ceab088103de19180ab008e2dacac48c7f01122f7406f872f04821c8c15a897903da36841908e9681970d1407489ed064609fc1c280ab008e2dac8fb951701be0204431824121ae1c5c0658113022a03dc220806d026604c4011930f0b1a3962089c04716d602aca8b8081068a3694084c57315a20b143b2858d07a103a60238b6b015603a406f91f7014e368a074cd0f06f60d140748083014e003cada8815124613f46d2945f1b4103a6687834509fa13bc0b3800f2b6a044c408884315a21ce4994871705060aec15c933905fa0e94168806d229902ae0558cb1068a03a42a98167100a1fec40091e50fe2522c0538da10212559c0aa87411a1d04266d0804716d625dc6d640c984a60322074c109001e04340748da1100a04a63fd974882130d142778d99008e2dac08480e928763682084c0e91b4220143fd804716d625dc6d540e9868a20048f58129001e13dc1a240ab900247ac1a280ab01d204240078129ab6a1f0c6878a8b1b49042607480ab068a059c1088da481d302ac1a288050ff6368407480af02ce369440091eb031103a64058919008e483c5b540af808e2dac6d8810d025102ae0418345051607342ab408389de0d12027c4ef1b61011e00b814f0689009e1908b04802f35640138da5270e005cb6583711b420c7c027851d2d95005e0278373008e0994b65801702d651bc68786f523ba213c42991eb0fbe0e641868da0802f0e4c0a896cb008e005c354839304e6020c0f496cb008e099434e80ab0f8a46641c68d0f29c656442e6834b0aa61e7c1c98da125a61d0c8b9807f065a25ccc0f871514aa268426c82d881575b2cac886f50d3a0e342b9839305921f1c6d0873925a6091a041d4e32b22173434e838d0aa615cc33d84bd0f820b9c16487c709ae16a2027c0171881011e00b96cb0726020c6d08047270e013c6248aef063e312c1b083752c6a388c0b0807e809f0e4cb658083015e368418f851a808f020c6d083932d9603a45b5831f002e009c1ba8109008e369403f88fb2ffa47ac427957d072e5ff4409882f2d9615cc1ba8251016208640278d0f06725af400e40479b420c7c00b8027030a31346cb8251008e36fc0558bdf06ba022c1248855105221fca7140479b425b2c3d284ef008d061600b96cb08ae4aec2638d0f189621640b0c4ef188504260418017004e147c6dd4107a57601fa074cd8d2cf61fc442880830bbe3682041d387015e005c0748c490086020c62540e9815e1344b654083860e5b2a023c017004e31346df8dad06e60df200bd6cb015e24ac00b81c9008e1e9404184f116d5020e02396cb015e24ac00b81c924320dd41ae8393010601fc074820b1a1d03a605796cb151623ec6d04083808e5b2c057892b002e072490c837529ba36841be8d9906ea005c02380af2d9653746d0859d10a247d441287a51256072490c838f0f3e0d746cf8ced0c9218bc085848f1a1d011e057838f0a4e5b2a00bcbd12d9602bc495838f0d3a005c5b580471b720dc42908da0808f5b2c1c7869d1b4609941ba8361002a0e6c427885123d620e46c681db025e5b2c1c78573037a0e4cb2f809b008e578c4ff97fd0cc20a8403f404781be09e4b658573008e368454594ad0f95011e18f80470e0232c2023c29f1961005eb6580af071e1a744958393008e01fc1ba835f2ffa203c8f5884f1d4e0e6c00b8db8808f5b2c1c7869d29ba3684023808309de03a2041c37506be0f0ca8f839b0a560bf404140e9ad9653746d0885123ea1594ab48d98808f5b2ca6e8da11256011c42887f123ea03a4436881d0701011e753804719a503a627796ca815f009c6d240ab804e5b2cab2946b020d020e12288371a1d011eb658aaf144236845458d0e804f011c0139567124a1f944cb8bd0808f5b2c39c80830212009c905804706ee15bc43380af2b6e2b2c4278851188247ac8f28189052e551cb7e87bf0ae2343c05480ab020a1a0c2f2921f046a13bc92e8d9909da124c72e40af804e2f42041c1091b45009e0848da3004e5b2c0c282ff04f9009e0138b6b01060d840da8047197225042b78cc5182d020e1b081b50106275c657825f0ade3314074408386c20efc041884f0726009c5b5812f07862024b0a836106ee1e6c2b78cc502c203a461f40838726009c5b5812f06c20f0c1bb839b103202bcb0a4027804e343c04196cb0726009c687884f23ca50bc03f826104fb13dc6d0426186ee5b2c1c983090676388c2b5807f09de3662013c36106ee1e6c130827f04fa3684514884f10a20584a2a82fd004d09f6130836107860ddc1c9832504fa21441cd8245106e5852130c1b51961))))) (q (q (q (ReplayFast.packedGroup 6 0x68210bc0cb2cfa052c27b800f04da085a0d0cadb0341085e2b681a986fe043448d81a1829e2cf20b6c26b0171052e090826d042e09b409081530196157c1d2828b0b2609ac18a8fb52736051c8324121805210a2065c34b04da0c9409086b30146052c89a80cb04d60e947b4858d1ed63db421d8f710da63dbc05581a91cea3d92065c26d029644d41a5832502421acc051826b2262554ca04803500da44b49d3848700a60e9436c86f90a021a0c2c484f501960c2c1908235185e0a7c5df414b829609b419281210d66028c7b1816d04d64e6a0b6c14b04da0c9409086b301460d2c7b1806d090e13d4024414b84da0c9409086b301460d2c0b683710d9e4a9c0a5416d869606840b6826d064a048435980a304d6052c3dd8167254e0bcc5a38b9b09f61b240b7865118323dc4b1783a52dba59920a5c34b03420df4136832502421acc051826b168e319c5cd854b300605bc1c1856f100230641d283a323d60d44b5d814b184a041401096d522950df61368325024209ac36992430bc10dc603682d91ed90d467b481af1edd0686136832502421acc05183a5034201b416c8f691eda06bc36b41a184d60c94090826d01461acc1d283511ed206bc0d083211ede3d9430f935f09ba3d821a8c6b3273602c480581af034240342cc90088697169413680b102420c943598245018a1fa43f591eb0fe22f2c1d1834b105606ec23c434b88be56241b14121864a09b4122814f0b4a00a405881210db60d2c40987ef062a031404584b486970dfc0148bcb2ade0064123831508fd04860a7826d04d60c942d283a5069602e4058900b02423e021a5c26d011611e219cc0e508d10ca6190908e864b0ca413682450a5a2f840a78b6f06d2021c192432984d6313a192c0b1018a0e7c3f4850d14890ae63e1880f0fe209b4135832905722e9c19291f6865309ac0a78b46864b1f0c40a892301ca0ae45ce97a109fa2e9215cc8130fde203c3f88245010e56ac54280c481f70ca41368d93068e599c4c5984b0052053c28084fd0b121634269832501f60ce437082b90e2225b41a2c06d01550ae6194802909fa134c27b858d029e0ae43cb806d167e17d419dc3f301550ce63c787890c260ae48d883b72f52589207dc347227e1b8c07d878f05710c960e2866d0b0a184c4f242138d22084a188c0b91f150c364279430821f043ca1e4309897e02aa183c36d06d62cf216dc2b505b638da17fc70b0f990bce70f892b18c90bb623b864728b1005e202801685b7183400b42d988e2005a168c47b002d0b261ff801685870ff400b42bb87f6005a15bc3f9002d0ad630780168567182400b400187fa0002155c31b0249075619181d485431b34343429f84960d4214dd3ef0b5d0856362821483b317cc0ec40378b9200da148d46f00510a0e2ba82a084fb60f4014420186f2080213cc347079d0986535881a8427084c4ee424980fe059c007424789ee1052120d16b22de1adc8b641558f2a055211ad241001d088605584f509de0f52108c05929c1082e0de838706b107a6502853683cb3e047bd81a11ef9076e22e8e8e83af1f242e386270da6490c32e41cd883a1874372861d0d621adc8c741c981823de20cfc0ab275a1b82089cfdb02263e02034c5531cce161cac8878f033e072420885f10c4206c403481cc83a33e447cc80c11eed073620885f1303e0b5493141c9833e56443c794e3029e154c733879d039210940e686230fa25b0ca7f82b303a1062612f818883a3206c052827503ca0c120e6c61503621cc41998fe08393067c200858d036b005c0368610833f5644a7185870f3a130c25d8a55303d042600b8731066601b4084418984c6093c61d418598c61a2470e41618bfe17cc0554155884a18a20a2d2b10ba60f6209cd7bb002d000621b8545111e000479541318cca04c40e541378ede3f7c12f84968263084cbf34115a072030c8d24113817e3da2084cfdb29da3f5a07bc0c10186402a074d1353015032e21e902f087640ca055c427093a005a046c3bd002d020e2b5873f286d01d60cf8144809f20fcabf40478966292a00bc017068a013c0b38075011a53a4023956509de032a023c04716d602ac1a2804f248618fc04180f702ce01d40748bab2cfa0e445e740f786d2021ca7789930a1a291441140e997b25bd45ef408d868a013c03a80ab008e2dac0e68c7f051a023416d4083868a013c03a80ab008e2dac04181cd051a03a4046d56517a65c6c5d54083868a013c0b38075008e2daca74808301d2038c65e808d195d03a60558345008e2dac63f828d187e06945e740cb9b42011c5b58da5070602346578d91015f038c32d4083809e53a46d0834502ce01d4055804716d655940418da5070602bc07181d0815f011c5b5828d1756196c5ea404f81560d140238b6b0196368407483652e8e5c6c07183191b5604dc040828d17ba013c625838704ce06f44778e8903ea05b45fb8279053620f43fe84ef015d013e055804716d603a4ba3971b1b56032c6d0831901c60d141bf8221009d03a603a8cb0819701d40558345008e2dac06584fd0889032e055804716d65d1c6d1407580ea02ac1a2804716d6032c0b380e91b5a0394abd8c7f17be55946cb40e9870615bc1a2855329163684a378715248602ac0238b6b01d20394abd81390fae2b5468780f72cfa) (ReplayFast.packedGroup 6 0x1404198805b0221025e27a807880b708bc04b838f037a091402d409780f204dc9cd82a50a020cc433b8097210d04de05c828a82631dbc098908d0182469208ac677066201fc3b781310229025e33b8331012e0442098c25f088d044615f8fe0812f030c04b807881ef140403c4097884a025c07b903500a244b40d69020812f10940609683006242249d381a720d901e6122806d057e01e404b828b022204c4b678fdb27de3f5c16482b71fba4f1c7ec413182620b6409b413182620cc4195827d022201e415f825f1ac235945b281e586da1fe209bc06d012e3ff2098c25f00da01e404b828b0262044426f81371fca23dc16c8fa50216340a09bc06d00f2025c145811114a604dc47b810b1f5104de16c8d5e82230444098c13100520caa098c09700f20afc0368fdb05b214b2088c06d012e0a2c03c82bf048a13f419896cf1fb60b4416c8dc709de04447eb819f0b2a0adc7ec411189225f8204bc58d091201e60ab82bf00da091403c81bb031206f42c6815107ce026cb67407980da0914242828b00f24eb404b84f711e5025e0368485051601e402e8245057e0cc497796ce80f30444117806d090a0a2c2a882bf048a025c31f86650cd23c7c03c8331026e5b3c2b8935b08aa3adc09885a309de1cb44948299057a079203cc24500da04445cb848505160ae404b82f300da0a2c122863f1e3e2e5c19587950dc201e411b95e2812f1214122809706621e543714097822208bc036848505160afc12296cf00e60bcc09b857102a2025c277822b2de6292c05a82110bde18ac31342f380da0afc27b811d1c8601fa088c245057e01b4242811106565b3c109c09b02a104462428245038a61142f681110c4e0cc44fc4111848a1214c2281c50bda01b4145853904be044475c8212822313dc03f806d090a0a2c15f890305e604441278c2085e71e547d14213846e084a15cc44b0ac60ae215fc25f0616341215cc19f0dc2124416541c983923ea2152c25f14650a7e1da847f0e020f1a14ccfe91fe20adc7fc428b848a29ca136c46d052108d6288868f003908be0dd892b172d085e91980aa83cb097c50541df838606f404e41a9835235a20ebc263049e09545d141d58336099450540d18d5a034439f8d508377097c1318255179906a60468d5e82db050459f4149800e0f6a09dc2dd054904961ad887881d3182c88340d18e861ab2065d1d723a21ac48ed405ba4265b4a010c26d04d6032cb3e814b029203440588021150a2e6c5a395ab09f6201427a850114222264007833909b900861d183a501a202c40a481250196052c242967d04da09ac5428b9b168e3064ad588050ff648ac612805b04fe008411780e903424912068c14b01a213d4036826b0621016e0a580cb090a13d403683a509de13dc0a4967d04da09ac13f87510cba134c0eb81d52fea02aa010c14904da09ac0ea97f304d6075437c819300420c8c1c2814b019609b402d827f090a1544117846504fe1964332851126fe5882068c0cb2cfa003c12294fd10261fbc09d826b0196052cb3e800f021a034408e848504da05b47bc8a9d00da0124af0842520ae068c82f40d1819659f400794fd10261fbc12280d10277020406240d181a2032cb3e800f021a052c242826d04d60e9405c905b1ef22a740368049084a06bc82f40d1819605240a5848504da09ac32981a1074a23e49d18e59027614ccb00897901a214540f2413b8196052c24283a50aa209b409d84650da65b920d0c6532fe626c202dc0cb029612142a8826d04d60e1413f805b045e167c232413ba26a4f1475b9244824b0e9413580b9019659f40dd800f0ada0684092813b029609b413581df02de06a45d241df84d609b40d081df062e423a0ddc1a1024a04ec14580cb029659f4136826b09de1a0427a80b900da06ec3808f8703bf02c40b78b9a8377052c06584f500da09acb3e813b01720a2c277868103be13747c341a18276032c136814b090a0a2c28a967d04d606840dd84ef0d02077c05c84dd20cd06ee0d080cb02961214136828b0a2a04ec135816d009213747bd41a18196052c136826b0342049438080cb02961214136828b0a2a04ecb3e84ef0d020c6489341a1890a0a2c28a8319017201247da41258516052409d80cb04da052c24285152cfa09ac05c8a85024a003c277868101fa13d40368f7b1f0e0a647bb4125821a53f440887fb024a5d245c94149829e052a09dc14b029e09ac065967d0296052409d84f7001e068415c8c31151632420d0c26b04da032cb3e814b090a052427b800f05161454122810d2b8a02c440887fb024a2cf425781bb062a23e42c0412581c60c54092413b8196052c27b81492cfa09ac15f800f03420a2c0a7813a83430c0c08880e30ada0dec9da4149829613dc0a4811d0342032cb3e800f04da052c242828b0a2a04340ddc16f062a0e9486a41498342052c545814f0376085c2a694ef100247ac065967d09ee003c2b6826b021a052415c8a80842f032cb3e814b09ee003c13582b9169506ee0a58327070a06841b38799019659f427b800f090a09ac12281bb06fe02c4ab7829f101e204cbaf86832fba20bc2cf86d91576187c47c89868343032cb3e814b09ee003c136826b03422a2c0a78b3d042e15344f142178b5a2ea20d0c0cb2cfa052c27b800f04da09ac10b8b950ada)) (q (ReplayFast.packedGroup 6 0x5de47dd402986c20592006c16902ae07f4014816902ae052c00681532a7200ac0a38435049e4202015c38502b206f44b0869511561812014c157001a054c1c29539005205a40a589d90172567c06a8159037a298434a88ab11c24bbc1db82cb00ba5e140fb85d7015500360b4815700520034197898b005500360a9800d09f200340b480910cda055c0a5806d034e13cc14d8101033e02ac74793791d6e1c7a0d3c8fd0c260edc3ca83a7068e1e3c3794091801a055c0b480290296069c04886130c321e2c3c881f9069e070446e409182ae05a40a580910dc5069e0ab802902d2052c1d3943f227e5e0408086e2801b055c0b4814b0a82047400681a700da3eba0d3c0e10b7d00360b481570a8204740e480e10296187c37086830c7e006427f8169001a00a40db81a70a7a144ca7384ce839305a4336866702ae052c036850302e60f647d2810100ea067c7d48595056e3e9a0d3c47f29ce1312093c2d10199045e086800e8223053c12f40d780ba499206ac1110919028601c80ff06864be406b80d505e2616c177853724ce4cb431d860680c3053c0b48101025e538c093814f04be15843da85cd0f3a1e940068385074e05a4014853b07c20d3c32b804300c2028408b94b10ec10286093814f005205a43d2800d29c6097c1c283a70a7604bc2b087b50b9a1e741f081c30b0602d4539407583923e82030c127029e00a40b487a5001a538c12f8385074e14ec09785610f6a17343ce83e1038659f432b80430422141409794e30ac21ed42e6879d0f4a00341c283a702d20f840e186572cfa1c4c03a82310596028403081a68423073c2b0879d025e4d1410484310aee12e416a41278ac2053c093407b889a10fc468407380f601cc924420b804205420dfd7692a8d06160c28e1483630a2c7fe417d8b1a02aa0bdc3750e1105be2c8827515a202ea095c6b317c2021c5b7412181622a045a38c4f184a5aec044880f0fe25624a8b8b9b28d62a1208ac37b2b7503ee04380891b922f8402180fb1b965d1c65f410180520444b3e802101c20244bd58121020223fc0bd83f70db606c2080c1112cfa05ec0958367022a0d3c1aa835702020dfc1c1816f04160eba0b7c83900420244bd58029022259f4095833d07060ed414f831902de0a7208ac02102221d6c0708114820300840708101022b00a4036811502f906c6380827882fb05f40d8410186ae0d540958ea908d6082c0a3810108690246014812b022259f43558ea9004211ac006853f0422203c0fe875b037206f40a39571037e0a4c04841fd83fa11e2108d2b7012107f612a81fc82570844495837d001a1e940ab826b149e51cc2a0800f05fa04ac3fb91eb2b6a02421bec211125603843a9948f0a110dc619c84dc864f042cb2542118b1a08440a380b902ae097c840420581ca043410287c2848f0e0c2b340178952005a0dbc1570712008412381b7074e141401080e10c3e0c9cb058541023a02e40a39060848f140c0dbc1b7257600320dbc0290f4a15d412381b70d02055c1c48021254a535495d843500ca1f2c39c83710a1602e4088861b028e41f4371824b0852199c23e925708e50dc601084490a150d8e2a784fb098212cc25f968e83d301f40f4435fa05645ac05f907082fb44d4a08817f02fa11bc09c40118022168c1f6435ba74e007a06cc31b01b105be1b1816f08fd0d4616882d91b8d0d2e046903c86732a145198e2314210c4e189951f0efa213c28695c2864b19e41994317ab1627aa188cf9b05863e5a186cfdb1fae0b247ee4303affa47ac42795a685ff04342b683690afa55ec39c880127fa47ac50142f386b610e215fd7fd06c20afa166c35f28610afe8f5830c8573132470342a5844e21c214cd44b2772503490f428b9fe60adc7f5407d80fa14da068c0d11351043e6e48dc31b82043c6e5427b85fe1f2a13cc2b50f01097e010816884af2c2c4678e6a846f3c44aa5422f8d7611d2100c1bd0716202412b414d84ce0e1c0de844d2a3a03e4acf921b03ea27d4a2d4137882610449de413185664712088c48901c3121c0a9814d0906121c014811100422b0c235820101c20eac11b86c711de3afcb3b80810261038608884870042038409b4201890e038408881fd805200840fe414d8906121c014811100422b0c070822f2f5604dc0a681fd909606c6166911c829b08dc36381b080570fdc0158e93012104de0a3968681c3121c0a980e1026e120c2438111048a045401497ab046e5cdc05c8435029a51cc23082e303f905360a3837f07ee05ec754814d101e47d4214885b0a9214b20acc38b037a05620dfc24f037d038608884870052003409b8201086a0e1c0708114846f0e1c070422f890e054a09bc487026e1a5c10842018f320244214857904f60d9c1004137890e04dc108c24f086904de08886c7090e120c1228ac308d6054c01481372f56095423c81b191de16cc0de8095041607dc0c182790b3642e209bc153048a045447785b3010200a41c38245074e04c6197896101522554015411584aa11e2088c48702ad03de7e980c11ff5033e1c581bd2e49025e12f8255178d01e608280cf0361016e02d858d02ad016e0ab805b012e044403c936d01ee045203cc079026e044402880790a02025c03f805b0cee04c20d3d59f0479044603c8111026f1404198405b80f2) (q (ReplayFast.packedGroup 6 0x664006420d89620032100c9db001907f6547800c83f7115c00641f9a7fa00320fbc92b001907ce568800c83ab51bc00641c9b03e00320bed57f001905d6a35800c82d705ac0064173a65200320b3d30b001905960b3800c82b34a9c006414ba49200320a2c571001904ee27a800c823315cc006410989020032081c58b001903fe2c4800c81e7155400640ef8aa6003206cc551001900d631f8f1f052a49c401a945b04fe0462069c00d003a18c428840b58c8208bc1d991c4812b19dc198842a80cf161c0064063801a17e42a889a10c6e056a01fd0030d6a3ff2019c21f28e90046069813b00721b2a005c00d26621fb4b794009801a155409781bd0202002401991e70016607cb2f97d1111200441c5828506b214c472f8f270e62003428083c28023003443285970b1a05841ec84fb07b9002e08080110666002c01992fd00fe1cc4bb64011801a155401991e7001600240de803f0a0200443ca8066807f0034004810100c603640c7838b001600cc97e855523ce06f427e8501002200fc1a9814b05e900fe0068009001648cc1c585550066479c0de812f04020f2404a803f01de07ec2c68ef50155018e00685550066479c00481bd09fa14040088e6f00c621942c6816080c700341c585550066479c00481bd025e0f24100888901de00fc0fd858d1dea0c32019c00d00660b54080800900c6004c05a892f09f6051205ac00d006613f416a40338012015402f8101031a0cac439400b801a002408085550016607cb2f97d1006613d427b858d07ae0422019d37900c62a4a005c00d001613bc16a400b801a002c00481010aaa04bc8f3888901de09a411184f7001a06f419980b50512063c27780ff24f200fc0fd80ad0e6213d401940ef837a056407983ca816b0ccc0de83590e623c9a005c00d001204bc0058013093e03bc069810309ea02d2081c00d0ae217f42ff84ec816b21941e1820080cf163410b4041820601fa008c00d0a0213f405a80410136288a004c101001203641958fe1001a0024080832b00da13ec21294a9303e00440f6801e8023003403684fb29520044280810109ea01fc212842100124c7419581ab001a0cb42e0981f03e61b8c033810d21c9019e34081d5021a43ba02bd0f721fa0aec881404b80ae4f2a008c0090022012c033814f82ca0032033c00d0c8a040419685c1151e51ac03f810300da019c27d82d513de607a081c76f023a053c08e849701a2043413290e480970404008817500960034097810309f61004034816982fa0032081c00d020605162c681088097003402580110aaa051427d94ff0f69053e08690f0828b04040258011001210441968fbb0202012c0088009081a0cb42e081bd29c608cc0f882290225012e00680090202004419685c102ea51ac08181450096053a0a2c00d02060cb42e0946b0be2053a081c00d080205cc0a240338b1a0c32008c1b7001a00cc10685a102ea53ac3ce8555025e13dc2c3801080b316340064033801a05d4a75840128de51ac280878f09160d12004c00d037a0e2c0048175006653ac106840100b21914acf82430bda17dc0be4059801a00cc004820d0eb253aca7182cf071606f42aa83c1115a607c0f8823900b2040a019c00d00120b3c1c5812f037a25bc080803302d2607c4448059164607c41e24169801a0e2c09781bd001200cc167946b0aaa05a4256824327fe13bc1724169806600240808731066606f41c58169001a2c742c6893709f60c320b4c00d0aaa04bc1724033801a00241c581bd0aaa04bc01997d101e60b92019c00d001251ac080833305ee13340de838b0aaa00cc4708969048500ce0068555025e1634a37823305ca17ec1844009801a002408080330e620cccc0f808f0aaa5f440978169039228543b341c9801a0024c0f812f02021554be8808f00660ccc3988169126201fcbb6800d05d655fa0b4c1bd071622ac0e4816927463f820b4c38b05ee21cc3b588e102d107260068a1510e6059627a806c8067003427b800d15160024b2f981f010206f41c5810100fe00cc0e49785048a09a40fb8165062a0c6c65241f7819a1fa43f587ef23ea2154ad7979b1b0a32b424c8d66839324ec10a823a806700cc0e0c06d036f140400640338012597c0de80b5006505960b2847719a60bcc6b641659b960afc6af40b5801a13f428083a880670034004981f0b1a003405585010066017414c4033871606f40978889050a0f0c1ac4009801a002405a8007006601040b281a70f2a163428083ef0155069e27b800c82cb0034020803302ca13dc3294165800e0bdc9bb8759029700342c687890a020cea05ac38b025e02d40a58164816b003409781a7016a00220d3c00d00120e2c27e835325f21e3417d419f89fa00320a5c00d09fa00220a3cb0b0f0639ea05ac4fd04010026006812f037a0e2c4558101028e00240038095007e00cc020814b03f6067c33980b50486163c4b6817c833f0ccc48580ad277905a62fa824282cb080497c835305e105660de945d2435055e27d800c82a713bc0064147801a0404199812f037a0e2c45593610296051c1788353040213bc39883332eda01fa0a7c48b0619052e20782cb0cce3a320a3c00d25f22c7408087310666051c314858d09820c320a3c00d09f64be2080c14f00190356358919481230cc48b9402b8356) (ReplayFast.packedGroup 6 0x10c235832f04da297403682551ecd04960108ac313da0f84a4981b9024a56243ea880101825dea092c5bd197d048607780a3289e04ac33880210f7602e47478125016204844f6961b0b7a3062092c3692a8e06fc407824b0fe2558c6274079821e050c01b815302760e0c2b7810105b2357c6e08dc9063e049474989851c460be465f8d17189e01e46e54143820200640a180372eca35ba0a1c0190ad604bc08786a906ee00dc08697fd101e47ac40a882523ea213c49194811b922ae40d38e1b0f3a05d4a718bf10c7e022c12c835d2afa53640ee83950cee318c0dc814319a9069e2a488672fd25a9469d88df28fd043e1a8810f034e079470c820517020184134828b1c0a5d9470a827d29d6334c2d58dfa840b069c1a8820502763812102c1a71b8e152c1a8810f03ca38643cd828f070637ecc0e846683cb06dc0ab813b1c2a37ec70282010baa34aa0d3c477021e0d441028b6f00c209a413282b703ca15bcb7a80b3189e345c1698dc904fa069c65f886b1b850b4e2b7837504ca0c7cab98ea5109e215405491eb23ca2084b7e947f0f7e041439c86830d6257ec90f42b7836e08040ab813b1b92345c6e085d51b85081609a82051b9a0a7e0b28150840b1e9409d8dc32eca08145588dc883cb11dc6e6410f821e11dc0f2810f06a2385c5c087990516003c14781571bf50a2e09d835083cb0d440cf81e5020209a470b97fd23d6213c18d8a0883cb11dc087c35103ca09a46e5803702022dbc1b6810e83cb371c6e5835104ca0d841ba9431109e47acab7819f8276003a087c15702763704072810e829301648e2413f970237ec0f28e16806f016401b8795036e069c0cf813f05163ff40e081491fd507061648ffe827f00dc0db80590f2a0a7a08bc10d021634f201bc1c1006e069c08b813e838307040db984e8517069c33e41f5a20a0b248834037836e069c0e0803705a619f402c828a838306dc01b8059038206c202bc057056e07d487a42cf85b2373214fc06d05e100de0e0803700b20a7c0db82f0857735b46b88649178d00de0cf9331006e0aec439429f834e067c0db8148822f06dc0d3819f053e052416a81c1059e01640db811705150b4e0d381b73025045e0e082cf00b206dc0cf811703aa09f43c7830d02460b4c7408f9505923e6a169c10101f9045e0d38116853f070402c81b70362070416782d3036e067c26d81c1059e016414f86a5020203f4b5492e285ab069c0db981303820b3c02c81b703620b4e998887285330a6488042b785920adc87f42cf834e06dc96581a700b20aec0db811d070a0bfc0d842bb834e194c0db819f2de60aea149c0ff0a6d07d61498056832310b4217815b07d6008a0aac0b902aa0e1c07c8267037a54742f681f52f0a064431281b70b1d07d60de8267070e0eb450c858f1295055605c959f14c2099c0de81f5000623bc31f83872bba2862052c62902ae18a420c83a10c5204240aa816704525b0c21280b9014a0e9474740a581723a3c78180a482ab18a4084813b01365e0407e8155059e0e141d381f1047214d42998425265a21cc08f8260859f026c314813b02aa03f408e842510e50556ab286290276003c1d082fd021a0554131824f05f2322a0aac10d05fa02e40aa83a505f22a047bf406fa74201bc74742bb80b20aea14fc29f05aa3a040918fab05863e9a0c5c277031609d210cc02104310aee15d984f27320bc215dd84f05760b4c15b82c9237d0aeec27824da36e0aec8e2403382ae054c036803300b2093417980ab05ea0e941d182cf05160bfe3ff811d050a13aa167c2f302ae01b412682f50042054c0cf82cf1ffd0bd60ab806d00b200cc17980ab02a62a1c53940a3acfa513c051424d849a0bce0a981573026055c02c8033036909360ab805900da00cc0a980ab00fe5034086828a8067055c03682f31ffe055c036824d00b2019c1798033033e22bc168940e8067055c01086e309221b8431f935b1e3e3a3cacf83d900661e8416580b885e709340338059097e07540ab806d033e18a42e49349004216842f685f30dbe4d6c74782f307a6545420f867e85e718fc78f93c100660d5ca6480b885cb0084370424d849a130425f819f02a2597c89a832505c90bc67fe82ef85de3ffa126c4c1097e055c0cf9273064a0932177c2c31fe509360ab806d033e093216acfdb1fb20b0c7ee424d849a0b52172c157033e12fc260806d05b63f848a094790ced0b6e03682bd05ab1cc47f042d3a36e46d416191b8857f0afc7e542cf821a0b6a15dc2bb23790afe7e382b71f91011e1e68166807b00f49e096f3008e116a0a4c3ef07da165c0a442a18836236214fc3111f310a7619989eb06610a6e199831706610a6687d82b722090a4e16190f885173ea47d282c91f550a260cd864f218901de04e80a300ee08e213cc0b1189d09ae6e48e1b1c2a5a245c1413381b204cc90b42699abe11dc6b64073a24a4daa006c073001905be0b7800c82430484006425f85fe0032027c04f001909361b1800c846b08d4006424985a600320c3c187001901a6034800c848b49140064239a78a0032119c511001907160e2800c84430884006423184920032117c2a1001908ae2d3800c84531a3400642238692003210fc69d00190866115800c842f093400642158af60032108c219001906960d2800c8333)))) (q (q (ReplayFast.packedGroup 6 0x4112046c0330a0d01d60058059027601d407781752cfa028c021812b00da3db203ac00b02a2008409d805902a6020c01487751d2603144f68681014e01d404640c59a4a5c0469740a7999a5c0466b408da39e40148cb84ab0182428a041c00b00521dd42b7808302a62df40468b850dfe1f745ad8151004227b407e868129562d4a046c00b00b2054c5be813b01de05d4b3e80a305ae010c5b7812b0695020e00580292eca2dfa039cd690fae35aa005c1010052002c0a9976500fd002e039837700520c7c02c80832eca006409d808d014e017403680f302760f0c097800b05de135406b845301b63e2a02ec05901e604ec05383c3025e01b40d88feb1fc2070427084d524da035c5398f8b0d9a017419c40a780b222ba046c05900525d9400c813b008622ba041c07306ee00a418f812f00b22bbcac8840100d2010c37a8083003204ec12686551ff901ce014808d1ae25d9400c8153027635a437f80a700da401415a80731ffd02a65199098814f016402181a91ffa473c96c91b6811b0164014817515de538c5e380431abe18fc045808d0032054c09d840103523f949b4903c811b0e0c39f810d0f864a8440785190a1e5132027c0a7194900a601b80291ade013c0808b82809f00a46b7802100b2013c04680a9018a203c06f80e30fe23354ab180a71b92386cad58bf1060261140e281570fe5031602780a9101e1fc4ab191f71b9259f470d40a9811a054c70387c329fa38740fb84dc811b013c6fe9727100247ac04680c517e202a470e825f2576381a054c0291ade37f402780c517e2021c09a80212e4e20048f5808d13da03f466a80e500b2551c05481d1205244c42de40c5805235bc0108dfd009e5c9c40091eb011a27b466a81750a2e386a046cd2d05725aec08a81451c3a535426e404f86da0da470d817517e100a60148e1d03ee318c1b9804f1bfa02341088d2c811b4aec0be89271c0d013e0148e1d03ee318c00e805902a6381cbfe856d10261fbc26e82511612084406282d91a5a02040278dc880530e4c0a880291c360ddc5778dc90086044c8f5956f1c0e04ec0a98443011a37f2089c0291c3605d45f887e92b25023602c91eb2ade381c09d808d129d00a60148cd514ca061c6fe402986c2044c5c182971a5a219c631856f025e0e4c13f813d012e0c6c1818ea50c965bbc014807f01521ce43418105027601b490f83c324ce3f52089c377157e2ae418d81d30b6e381c07fc1531bf903ee0788aa91c1635ac704834116fd03c606380e1aeca35ca063d76511f6387a048c5231c01017601b925d1196017490f833080eb1c0c3808dfe805735bc7498d04803b00dc03e80910666024403a81f70232038400e86c90d261b1401580c7249a4b7c0cb80ab0b9e08d200ec07d03ee00740a1826e803b046400e8091006e01f4398805b22e5024603e8075006e03fc048814301f63adca5b80f1039102460fb81190cca19b411a826f172e19dc04840fb81c203fc079812f027601f403a815703ee00dc0a1826f022603ec03484a2822704643cf9533264a54a40898771071a007413f8a83034d050e09d823103ee02e403e8075023200dc0ba8667046a047433b8331021a06dc82d411382fa07e419897b481ff01f40a840e7821a0b0203ec02101ce31540ac86930d1e01d431f8f1f03e60e240fb81190f3e00dc09d80ff04f61dc41a786ef00fa07a433681c681cf07dc05c81f30e7201d431f80211e3e040408c81570f3e0384089813b01fe08c407392a3092614dc52a895281cf284407280e701622d0a089c1f70172055c08080fd01c200840e8813b0462043486c85b4811f04ec92640758232023c30d8235006e01d417e8677004251ca03ac119011e186c11a813b023a00dc0898075066210947d1407582260464047861b046a04ec08e81f701c2008405c842500e9044e09d810d0461023e09d8231021a023c070814302f207dc05c81130276436480c90ed017e416a0a1c0e10dc604ec118802102ae07dc01b814302fa1ce40dc8a33254612546b441b9863e0dd42118dfc8287008401b867681b73ff405f8f74811f0384371802103ee09bc0bc80e10dc604ec01086d90232055c0fb879f006e05d40f6814301722a5c0478013295e05f40fc86771d5a0dbc1b891ac811f03cc04d808f26b2479c44480db10e505e60bc80e10dc600dc0fb80210f3e0cc4137817d1de60b7a0bcc0e10dc604ec11880210232055c0fb879f006e0ccc198826f0ce208d40be82e3045205e4b2083550eba06e4afa94af052506e605c8699036f137454288fb1465069ea5781e88287038410586e280e700dcb3e8072824b388c70f412180860b3a03cc54d0a96372a021c0790086054207dc26d0ce1010e08780210086048409282d91b9603ec6e4976b197e27b454440fb9b961dd40a1880f0fe203eca8b414380425aecbd58d16824b0484021810f033e00841c1956f101e204440a87f11086248c0db81252a5e517c6e441259b96386cab18391066e335c50e89ed1a5d04861c18079058e04ec5bf87c3102a248ca2f81b71705010e03c810f008604841638b8302762dfc3eb815716f90486077810f289e010c1c1879b02422f845f882d902762fac14780af17d2029c5d64121821e03bc03c80a3289e04ac33886630c7e07543ce802108d60484b3b8125021e) (q (ReplayFast.packedGroup 6 0x1e1c0c780d1022e43a201ad3190082014c1c3803503aa55941d3949301d500d601d87db00820e1c98c806d006e00cc09d80531d6657d425080d900f604640f986d10a6e05cc2e88a55009206bc01a884d06bd01ee03d922e80a70e1c01d8463008b00c49b697250202077a020c06d000e00ec98c813b006e10cc02084632d064db40228053010a023c06781bb230a463405a854522f5023e1988677011e45b48b3916922d60904000408f80fe04340ff4041a632023c0208051225a0a52020d319011e00dc0208331071600d2020c08f047a01b498c813b006e06acb0d85d1225a033c33686d10cee0102047c0d900aa479c0a84077a626054201dc10900d9003600691f2802308f41c5823b069e070c908831c800f001c2038007002201dc04b803b0212052c9668533011e17fc01b8413026e02a4198833323f61c7a047c0070022059c03b8097007619840478413026e02a406240978be210240a58167085a185c0564077800e10440038407000e004401d81672e7a104c8904011944a01dc057809704de001c063801d006e029c01d81090066101c09d924d1e024ef40a3833106660e2c13f967d01aa593c16586d9021200dc00e840702760e2c13f967d01aa593c165924d039617ec1f4831d00225a9cb30824281ab493439691250df6494402982fa812f001c05780a700ee00ec09d924d012d031e003803b00ee029c057841304ee04ec926871e818b09dc04bc0972e2d02be5128007014e00ec09d924d277a02a61d2871e814f1044003409181b2056c1d8862280ef001c2088a2500ee00ec003810901b200dc019813b249a02442c280a7003a05d4b2385f702b61a9c2ec95950d01029e0a393bd1e0200dc38f83a503c60c1413a409183e21c7a041c0d902b61984c19403b807601de20380068077001c04880770106165c1f283e900764f8c2ff85f7021200dc20980a72926145400582910a49029e75b814b085e14bc31f8f1f0212004c0538333066205dc50782dd2226008a053c19d016e3a3a01dd3e30212059c11c8a4b0076269c21781830302008c15189bd01ba0b7408e4083800e0424041809100ee000c0ad85d1047214d401b8413027649449c780a7249a02a40f388d1060902a62e881670212014c09d80370a2a5fcc080833101da1bec00e827724e1029e00381090122020c0ad85d102ce04ec9c79251082639d405397f3020209bc93840a7821217440418013038a555c35081cd1389020e06c80828123042406c85f10812172c0ad8083885a161475b824480ef001c209813b249a5c42035c10900ee059a009c1ef03da059a003c007014e004c92e806b2e2101de01d80768027020c1d28012811b01641724083814e001c041925d00d6023401b88cb309e0bdc33b80590619023601b808d028a029c001833106660244272813302a24c4c50a4091814e001c198806b02a64974465809100b202e4054955709ba0ad453c80c11f9902a651f826e814f001c92e806d224102461c5829c802701b4003925d24e1001e2f880130b9601640034013806e189a003c08324da001c009981327c2497404893d90472118c01b81910c52171c0108153119605b414d82da81230fc492e881a8107020c048840b0147497489040918066136a041c037269501f603e9801223a06bc7e6407d9f6a3f740d68fc4807f00fc039c11700e500fe01f806880eb4bbc0aa97f280e71dbc0688fac80d3461406a918c80cb098c23b80892e5e31fa02ec59b1605015e2f78623045e056437d403d830a22143a1873f01a218cc6194029831220240dd400b8016015c014803d0042017466c89ed1a620c3c0198e0102022e1c072810b0eda5bb41b48e1f02ea2fd202ec0330016015c700803d00520c640808b8706ca1fe202bc033007a0084014877500b201f40ac81f30a0e019446584910369013e6928e231a5d010e08693d4807b00cc021800b007a35cc0fb8c37003a00a43ba8507257619dc6828379009e2d9c5778371022a5d04193404f807a00a43ba800b1ae6007428392bb0cee35a402187f906da59f46b8403d8086013c0fb801d00520c7c0a88aef017200f4465820d02fa06640a98a3d275e0ce47c5403d809e0074036804f03ee01640a8801d02321e7c02b819905e204bc02c954303624cc401e81c880af013c0fb805902a2010c014831f003a1ce402b860303621dfc99889072cbe1f945cb839c80af016400e82f0809f0544014800b063e010c5778e1f018e02440a98018808700a40a88057009e054c00c805d008603c202ec05902a207dc05c8057009e055c0a9820d003200a4021805d11f62a1202ecf8b2132424c16193192139015e02c800b1ae6357c00e81f705b202e4054404f82a200a43ba831f009e00740fb8507017207ec95d8a3d067201741508f8a809f00a418f8151001638041ba81250087002c01481750086007409d8d7317ea250c00c4043ab2205d402c812f00521dd402181cf03f60834034811d0032141c08684bf00ad010e00580291ae637340908bf5063e022c1ae82590fc65e2a005c02900ea002cbb2800e801701d41c180830052002c03f8b21015e013c039400b82ea03bc3ce8075001600a43ba80212cfa028c0ea86711586010c095866300ce02340ab80a7070a27b439986eb050e07a2053c7bb00521dd402c876f0bb6) (ReplayFast.packedGroup 6 0x1fd400e8101000a00dc019800d002204ec00f8e8700060f3489a91412aca1cb4431817303e600941518029070e3a148fc4029806e02ec01f4025806e04ec0b981f32aca00140094003823a017c08f838505c2046c97e807d0006450410b8c0a803f00140069270803b00740a8801f2cbe44d200fc005006e00340058011003e1fd200ec0370022002c00e801f079a4f8c002800d0fe900460068005000e0bc2006c00b006e18a4006801d06660424253801f00820cc40028fd51d0e00a2006c0370c52004408484a7001a0014080826102c202b4018807514e5004601b86290276001400881730bde015c3e7876b04ce05641d282a480230e9401b8629027600cc0088109094e010400280d9004a0e1401782f707c600c455680a110e500be00880370066058c0ea81f3005e02b40528524805f004401b8629027604040f98031014a0682012c037006600440b18629027600140ea81f30222004a008c3a5022200dc314813b0f9e07cc00680050022004e08e8033006e003c721830b064234d46aa8b61048e354a008c67107c60982006c037000a172c00684a70c52188c09d80112272004c01881812c3e14940ea8653292621ca008c00d004a0014008803504c63f3a008c5cb006e003431492d503b2129c0128eb70076042478f8037000a00bc01e8011031100f60ce80b91d1d00ee2e58037001a188c2f7862902760764012800502fe060401781bb04c607cc3e78e6300e500360198005000e016400684db03610096019863f004a44e40188059001a5d8a018c0370559009631f85cb006e001401d84a70c52188c0ec92d5006a059c084813b0bde00c4bc095ff0bce00940f987cf033a00f47e8403b8b9600dc02c9363001b016420c800c806b172c01b8005094e18a431181d925aa059c084813b0bde0094bc095ff03e61f3c0ce80d1017203dc7c440318b961aa435786bb0c524b540848ff6805f00cc0028fcf1d6e00bc26d841924e100be0038005006200bc02c800d057d00c60558109027100be01b862902125ee2012c109008200440c48005003e3f52008c109003e001400e833306620e2c12b827f23f2001c055801108c657fc40d4011803a0cc4002801f0212001c05585c50b1e02b49b78010803f0074198833304fe0424002827504ee0e2c00f8eb9274a0094299824503e208e2012c275071609fc9d284a7028d007e1c58109044e08940c7818d162a024c330815b008e0f3404c80410472008c29989f2803b007418d83211add00767f08005829e007c01780052bea01b4012803b0066106c03384a100624b7c00e8021038a1124a038294803b00ec01892df2736007401b80d902a204bc577950f0d4e165c01a81c5280e2e5c0db8ac8806b09bc364809b02cd00c60469647036500beb3e800e804b00ecc16800c803f4c640a7806d000a00ec0038433006e00cc20d95f527361284033801f005e00c44e281d7004900c611b80d904c601a49b880bb2a1e08cc10a8094805f007c002814f00da4c6420d8067006e00ec018802f01b24dc405d8223006a08541628585046500d60a8809501a656fa018c005029e4c6401b803300da106c033801f0062559400795f509424e6c01d800701b227147578933006a05440c4869b0136597c564835f04524f8a01ac433006a55540f980ba806b056401a8025804a41e201acabd049e31b43eb8c8a806355949cd803b00aa60940ca926f225a4dcc89282a70092597c01789c5006a066c0d6909a805f098c034401f800a053c03693190836019cafa84e9273600cc01b803b000e09d413883a50202004cab296dd0092003c0188463045205bc162872d057a007cb6a806b0086032c017804d0a51010e4e2804d051100c6138801300620d6a017c4dd0e7e2a02012d07320ee000483a400d806e185430d8090800b01b409d9213001a57d4274802f00da00ec21980370066109420d804100a600840228055274e089c10e912d26da4dcc012815900920574c2c804309c6080c0d790bb206643b48ce8071000a21745ba4043848a14cc2318387000e01dc00781d50cde5014702804301d2381a03bc06b017e013602681af20aa048c82f404da11a420c82d804d210901ae03581af203240c4265903880d7412480d84cb20810116029800d04ce00ec0368425005e011454e801e80a70034035800b00a501ae036841b0076118c0a8800d2aa601b4212802f01b2220c8f34053842609da017c00d074a00ba022c1012051010629a8f11047100be01b8331001a3bcc020818f005d010601b8333066209fc1c5806d0276106c01d804104ee07dc0e5876b160e118a020d1f90cc25d62017c00d005e00dc03b8332805f00dc198833304fe0e2c47093a3063a17d4005818a8007000c8a09653226900361a6806d001a00ba01ac64f033642da017c06d0082021401d9319027600bc0228035035a0124b0d810100d501161c381bd089a5c949b686dc806b57d4274803512be043482f4035870e030405e8045208500be036800700764c6409d95f5008213a4042803300a600d48ba917922fa439c02189ed2ef252a40248101216a00bc2e187450246193c265916d27ee462c426914e806b01041c39319007601b401b80330276014cafa84e9006a55e411e823f225a012408081af00f601a409f407b82b2075435180693046))) (q (ReplayFast.packedGroup 6 0x3e95d800f021a00040be82eb071a4aec04e879f06b24364742403d813a05640f983890f3e28641338097158601aa01dc0c918cd0096b7a803a803f008400f956500825c04019804a803f04d40a8802503e6559401e813b001e007c3af8002807b008401b803c807f00dc0108157007b016400382d10261009601080372aca00940178e1f2e02182c0018e01007a055c0368ffe804b55940128021026a015c07d4025804a28640a6807d00050096ab280250077008463297652e0231740a98c5a804b00842b796552dea205449180252e025e84051802d82a6012a012d6f52aca0102010c06f072605440168025006e01bc01f8265072600ecab2821f03fa556c26e8020807700b401280372aca0174038803a80bb00dc70e403b806e00fc037856f02f62fc2016c03700de00fc132802d06ea386c1b094311c3a01cc427856f2b0d00b60378393007601fc01b803f06ea386c0168bf102be03fa016c06f007e099401b8e1b06c250c442987fb00760094b2f80df005a34b408582aa805b01bc1c98106804b00dc6e4806f007e099401b8063170601bc1ba803f002a00dc70d806f06ea022c0168037007e09940128bbf0bd221ec0588c1103fa2e92012c03f08ee00b401b806f04ca0174034802511da1f948ee8d2c80d300b401b8d2d007e00dc037826510f6387202ec06f006e0dd401f806908ee00b413283930b8200241ce805d014e215403f87e10126323c6aa820f19f9024eac8815329c626eca7f863f248e024a012c03700de00fc13295910e4e19c431f865f0d7e1a0c52480e7004900b60378375015200fc00a80a50726054401680371c3502a601b8dc8814b00dc6e4806f06ea00dc01f80151c3601bc1ba803f152200dc5c180a502d600dc0048e1d014f00dc01f96f518c5029601b8dc900de0dd4045803717e1022e01f847700de099412d808b0fc500b601f806f072600ec03f879d04ca02941ce88550fde00b48b9959105620824040813b024d029618d806e807701bc01f803584ca0c0a016c03500be00ea005c00b0059028e0058e048143002c9b8409f801619d2033c00b00ce08aa04ec00b0445006e005801a8133002c10b4031801600c204bc00b055d025600580670e8d024e03382e68123002c4e2408f80ce5f02046c00b2aa90216033950e80fb002c913407b801609ca03bc00b017501be037803f806e00fa037c03700dd007608e801c80df01bc0808d6e80df01bc0a8407580b24262037c07500de00dc5c18e1d2dea318c01c821b1c3501d6037803717062fc470e836904ba021c03981052dfa203c40987f10fde5c9c09381571bf901ce000807180ae0434703406f806e05940378e1b170656a45f8406f8016019c952806f009a4fec001404d83e6099c50c804d11a2213402c8a72809b002c50c822303e61e7c07c893126021bc402b804c80df002c0b2803704d501ae980809f29e5017e097805e80d3099407980ef2c7200545c94063acf61fc442882cc80bf2024004405da7025ff202bc13b0021015600582ba80a7002c1d0405180165c22026c03702e5006600c8b7e8097002c6fd404980162fba023c00b1a5501160058c608087002c5c040418016385a01fc00b1c2900f6005805c8077002c13b4039aaca069201ac00b04e900c601b8214805f002c70c402d86ea5ff48f5884f2afa177460740298016371a012c11d0001007600e807e804704ec03f402184de420200fc11d003b04340004017863e0e7442a885310ee1fec3ef82d1056604b400b8780800b15b408680e50a8e08b419a800528461de42be4013801635b2008c06d00b2004c0088ffd05923fac30182f1003a136c051401d82a60fb2008c0130c060bc42ff85a31ffa0b247f5801124e64482009c0371ffe001e00586288003000402c91048003000487d8007305a3eba003c007000243ec88382c31f5e4eec88040078002001c87d4001802600041dd846b05320fc47d740139f5e1094000c00d08d6441c1dd8001203a118c12280c3017e10bc7d790eb20c2554c02880b721ba08940d190e2800311ac0fa813b220e16e400086b70d7a1ac488490eb221607c400990a9005a3bfc87193f72202012c7d740138282055c01c9807013900067d7800d0866441c23581f508260004880400d8016043a003c41b1f5d0016526844e80070014003800d02d201640068005003a000c009801f1e3a051c89a914103c20c8c321401f803a004c1c2800300220f3409d800d006e001400f985930b60ba417181590b62018c31c91331cf20d6200fc01d00260e140018011079a0014006800703d6007c112821d031e06341138947085a18f4990845d131a008c14286e8803f00740f98013000600840088005001a001c0f5827101762c544a3819326ba02e40108271070a0034002892d050a11041d28206802700740018011027600dc002817303e6007cab28111074a004a00fc01d003e000c0108271226a00dc008813b02e607cc0068033000a03640888067074a39e4009879d0ce20754933845105025f3200fc01d006e004409d817303e6000c0108005001a001c00f8267226a4e0c9de401f84e202ec58a8601128d000e00e8011001a001400180850172076c10c4003800a00347438011003a001c0f5801f000600cc78680d900ce0404bd4845908b601ba001c005001a) (q (ReplayFast.packedGroup 5 0xdc33b800b000a00d4504801500fe213c8f5800f04f2045468b400f804200dc33b800b0f4a597c00781530671003e01083610f4a0454189804f01ea325a003c0210202002c002800723d6213c47a80370202002c00388130fde02541c680b9025e03cc519800f0136016403a82d10452020c2d08066801f00341dc400b86ea0dfc61b4007820255bc0834005801e00140208d71006a0042002c01f0002001c0028061170e010c59e96f500722d1a003c00b000e00840008019006a0072005c0210016000400380190ada00c2005c0210002001c00c81fd00165d94017400b8042000400380192eca002c0fe8001000e00642b6879d170e35cc02f8265016634c2005c0210002001c00c8bc72eca0c7c0fe800a800f00840a8800703fa00a40248bc717ea0c7c13285dd109e092400b8be8805300dc01081fd0f3a017c00486770a8600a40198d731a621774085812910a500ce01b80211d2600ac6928265002d00a6010802f1d26011a003c021000e15bc014803180260244022831f142500a601096f5186e0c7c13285dd109e092462d80178276005a003c0b90052001c5e3807b02e22e6a014c013005e011495d8211008d001e0109565001a04ec1598006803f003c00f80570042000400c8025003b0384100801c804b250c010401f8042003c6b8835d2c6a004603f813b00420104132801702a637fa007c01100420004002801f001e01845c38b7d0fae04ec00c400f8002003a00fc021000200140078061170e5d940a98018801f04045c24005820205945c2400180660084000800f004a00a4abd801f000a067a014c0212e022fca012c04b17d256a46ff401f8042201c40587ef1232007c1b6943d009622cc5f4401f8082007c5f9400f801e004200fc2d1010e0974066400f804228c40b280010276007c00280e5001e0a345f5401f80423804bb28df8801f008440287fb12ed001e01b8007029100069c4813500020a7c000801f001e00bc6e68d730ce200e431f803a801f008400081350ade3a4c007807702a2009401480470c663092014c01f013e003473e804500ca02640718c18804b007c00680592399003e010801f0002003401c80131abe02241318065019a03946b482490fd10006010801f00f2003c0008025070e06f4133802904363a4c6a48d2f1002100c9b38cd6805300bc70f96891b9900960148041004a387a014c03100520114326802e80635a240128dcc8003007c0078135007a0002007c0131abe5a246b84001806e007c09a8151071207cc0ac808d0142003c018806302160004028805c80c7345c02396891a5d01761fa84e7263a088474281030109) (ReplayFast.packedGroup 4 0x1000600140808042800b00840018007000a00040808307007e009c5be4003800e000c0248013004a0022001c00b0042000c0038005178e357c12e85eb104e2424159890d067e47acab78022800700340a98021001a002c0028007178e000400c8003194a39a40ab82b2800700840a880050f4a03c43cf800700aa2f1c09780f52ba6020400786f5011e126c001400f86d61ea4983890d067e5b7a006c021000e002c5e3800506d6009c6b44007800e05440108001000e010c00680b9168e02c41299081074a0ca2006c007000200340268b86801b00dc01082670002001c0218e9316b6100c0298c06800f04040108007000a004c1ba88fb13d200b403f4007800e002c00680b900ee0404519801b2141003608080370042001c00580e11ae601fc015805f02760f0a005c393006a002602b807e800f00dc09780050f3e040400381bd00be00241c786772bc6002c1ba8035002a01fc14182a900420dd471181531b81002e09781bd0012578c001800d1abe008400285490c8e341402d860b05da515c47286ff23d635a4ada815300fd001e01b8101000a002c0038677001e28cc61b8d0504a6042c08a880f102620448fa87e10ff6210c00888c52cbd0046010800d1abe191ca5a85490d861e9c19b9202801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38574 : (runProg 6 (evenMask 217) (s38574,get4 s38574 0) p38574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h20 h39 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R (R (R Z6877 u4 4) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1149,Z4468,Z1149,Z1149⟩,⟨(R Z1839 u44 44),Z5496,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2626,(R (R Z5822 u39 39) u103 103),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3671,(R (R Z7117 u64 64) u128 128),Z247⟩,⟨(R u93 Z1286 93),(R (R Z4592 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z5578,Z2067,Z2067⟩,⟨Z2786,(R Z6020 u4 4),Z2786,Z2786⟩⟩,⟨⟨Z510,Z3860,(R (R Z7369 u64 64) u128 128),Z510⟩,⟨(R u20 Z1415 20),Z4691,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2285 108),Z5653,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2959,Z6406,Z2959,Z2959⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4339 u39 39) u103 103),Z7663,(R Z932 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5168 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5745,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6737 u4 4),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,Z6948,(R u65 Z32 65)⟩,⟨Z1178,Z4506,Z1178,Z1178⟩,⟨(R u108 Z1862 108),Z5521,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2675,Z5841,Z2675,Z2675⟩⟩,⟨⟨(R Z296 u72 72),Z3718,(R (R Z7169 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1333,Z4619,Z1333,Z1333⟩,⟨Z2133,Z5598,Z2133,Z2133⟩,⟨(R Z2836 u103 103),Z6072,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3883,Z7513,(R (R Z563 u76 76) u79 79)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z4716,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2315 109),Z5678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,Z6516,Z2987,Z2987⟩⟩,⟨⟨(R u20 Z991 20),Z4368,Z7706,(R u20 Z991 20)⟩,⟨(R u80 Z1638 80),Z5426,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6767 u4 4),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,Z7003,(R u65 Z70 65)⟩,⟨Z1199,Z4539,Z1199,Z1199⟩,⟨Z1943,(R (R Z5543 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2742,Z5863,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z363 8),Z3763,(R (R Z7264 u64 64) u128 128),(R u8 Z363 8)⟩,⟨Z1362,(R (R Z4642 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u108 Z2177 108),Z5618,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2865 u64 64),(R (R Z6166 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4151,Z7554,(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),Z5100,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z5696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3006,(R (R Z6600 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u93 Z1077 93),Z4404,Z7803,(R u93 Z1077 93)⟩,⟨Z1730,Z5452,Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3237,(R Z6812 u4 4),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R (R Z7067 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u20 Z1219 20),Z4564,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1972,(R (R Z5562 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2770,(R Z5974 u4 4),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z460 12),Z3823,Z7330,(R u12 Z460 12)⟩,⟨Z1394,Z4666,Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z5637,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2891 u128 128),Z6250,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4184,(R (R Z7622 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),Z5135,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z5718,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3041,(R Z6713 u4 4),Z3041,Z3041⟩⟩,⟨⟨Z1122,(R (R Z4438 u39 39) u103 103),Z1122,Z1122⟩,⟨(R Z1788 u39 39),(R (R Z5473 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z5805,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,(R (R (R Z6838 u4 4) u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z6888,(R u65 Z20 65)⟩,⟨Z1155,(R (R Z4482 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1847,Z5500,Z1847,Z1847⟩,⟨Z2645,(R (R Z5826 u39 39) u103 103),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z262 8),Z3677,Z7122,(R u8 Z262 8)⟩,⟨Z1304,Z4599,Z1304,Z1304⟩,⟨(R (R Z2078 u72 72) u103 103),Z5582,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2796,Z6030,Z2796,Z2796⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3866,(R (R Z7391 u64 64) u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1420,Z4700,Z1420,Z1420⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5657,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2967,(R (R Z6446 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u20 Z941 20),Z4344,Z7674,(R u20 Z941 20)⟩,⟨(R u93 Z1583 93),Z5172,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5751,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u108 Z3086 108),(R Z6746 u4 4),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z6959,(R u1 Z41 1)⟩,⟨Z1182,Z4512,Z1182,Z1182⟩,⟨(R u45 Z1879 45),Z5526,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2679 u84 84),Z5846,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z300,Z3733,(R (R Z7187 u64 64) u128 128),Z300⟩,⟨Z1341,(R (R Z4625 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2156,Z5605,Z2156,Z2156⟩,⟨Z2840,Z6096,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3938,(R (R Z7521 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1452,Z4723,Z1452,Z1452⟩,⟨(R u109 Z2319 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z6534,Z2991,Z2991⟩⟩,⟨⟨(R u20 Z998 20),Z4378,Z7718,(R u20 Z998 20)⟩,⟨Z1659,Z5430,Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z5770,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3180 u64 64),(R Z6771 u4 4),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7025,(R u1 Z100 1)⟩,⟨Z1203,Z4547,Z1203,Z1203⟩,⟨Z1948,Z5547,Z1948,Z1948⟩,⟨Z2749,Z5867,Z2749,Z2749⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3769,(R (R Z7282 u64 64) u128 128),(R (R u8 Z377 8) u16 16)⟩,⟨Z1374,(R (R Z4647 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z2870,Z6178,Z2870,Z2870⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4159 u39 39) u103 103),Z7567,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1490 93),Z5113,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5700,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3023,(R (R Z6628 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z1095,Z4411,(R (R Z7811 u64 64) u128 128),Z1095⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3259 u128 128),(R Z6820 u4 4),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3644,(R (R Z7094 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1231,Z4576,Z1231,Z1231⟩,⟨Z1976,Z5566,Z1976,Z1976⟩,⟨Z2774,(R Z5982 u4 4),Z2774,Z2774⟩⟩,⟨⟨Z478,Z3829,Z7341,Z478⟩,⟨Z1401,Z4671,Z1401,Z1401⟩,⟨Z2233,Z5641,Z2233,Z2233⟩,⟨(R u113 Z2921 113),Z6270,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,Z7634,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5148,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z5725 u39 39) u103 103),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3045,(R Z6720 u4 4),Z3045,Z3045⟩⟩,⟨⟨Z1128,Z4446,Z1128,Z1128⟩,⟨Z1801,(R (R Z5481 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u49 Z2589 49),Z5809,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3392,(R Z6845 u4 4),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z6901,(R u65 Z24 65)⟩,⟨Z1167,Z4489,Z1167,Z1167⟩,⟨(R u108 Z1852 108),Z5507,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2649,(R (R Z5830 u39 39) u103 103),Z2649,Z2649⟩⟩,⟨⟨Z282,Z3691,Z7137,Z282⟩,⟨Z1317,Z4606,Z1317,Z1317⟩,⟨(R Z2082 u72 72),Z5586,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2817,Z6052,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z522 12),Z3875,Z7492,(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),Z4706,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2299 45),Z5666,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,Z6470,Z2976,Z2976⟩⟩,⟨⟨Z981,Z4354,(R (R Z7681 u64 64) u128 128),Z981⟩,⟨(R Z1604 u79 79),Z5186,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2495 49),Z5755,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3093,(R Z6752 u4 4),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z6983,(R u65 Z62 65)⟩,⟨Z1190,(R (R Z4522 u39 39) u103 103),Z1190,Z1190⟩,⟨(R Z1920 u103 103),Z5530,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z5850,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3739,Z7216,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1349,(R (R Z4631 u39 39) u103 103),Z1349,Z1349⟩,⟨(R Z2162 u44 44),(R (R Z5609 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2846,Z6120,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4134,Z7527,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4728,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,Z6552,Z2995,Z2995⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4391 u39 39) u103 103),(R (R Z7732 u64 64) u128 128),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z5777,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3201,(R Z6793 u4 4),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7041,(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),Z4552,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1956,Z5552,Z1956,Z1956⟩,⟨Z2754,Z5871,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z3793,Z7307,(R u1 Z408 1)⟩,⟨Z1384,Z4652,Z1384,Z1384⟩,⟨(R Z2212 u44 44),(R (R Z5627 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2878,Z6210,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4164,Z7575,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1494 93),Z5118,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z5704,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3030,(R (R Z6672 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z1108,Z4422,(R (R Z7817 u64 64) u128 128),Z1108⟩,⟨Z1755,(R (R Z5465 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z5797,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R Z6825 u4 4),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3652,Z7107,(R u1 Z195 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4582,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u8 Z2043 8),Z5570,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2778,(R Z5992 u4 4),Z2778,Z2778⟩⟩,⟨⟨Z502,Z3847,Z7351,Z502⟩,⟨Z1407,Z4679,Z1407,Z1407⟩,⟨(R u108 Z2270 108),Z5645,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2934 113),Z6350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u20 Z897 20),Z4324,Z7641,(R u20 Z897 20)⟩,⟨(R u29 Z1554 29),Z5158,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,(R Z6726 u4 4),Z3049,Z3049⟩⟩,⟨⟨Z1137,Z4452,Z1137,Z1137⟩,⟨(R Z1814 u103 103),(R (R Z5485 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z5813,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3397,(R Z6853 u4 4),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z6921,(R u65 Z28 65)⟩,⟨Z1172,Z4496,Z1172,Z1172⟩,⟨(R u108 Z1858 108),(R (R Z5513 u39 39) u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2665,(R (R Z5834 u39 39) u103 103),Z2665,Z2665⟩⟩,⟨⟨Z292,Z3710,(R (R Z7151 u64 64) u128 128),Z292⟩,⟨Z1327,Z4612,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6060,Z2828,Z2828⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3879,Z7506,(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1429 12),Z4711,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2306 45),Z5673,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,(R (R Z6490 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z985 u84 84),Z4360,(R (R Z7687 u64 64) u128 128),(R Z985 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5421,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6756 u4 4),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z6990,(R u65 Z66 65)⟩,⟨Z1195,Z4527,Z1195,Z1195⟩,⟨Z1930,Z5536,Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z5858,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3759,(R (R Z7237 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1356 u94 94),(R (R Z4637 u39 39) u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2172,Z5613,Z2172,Z2172⟩,⟨Z2853,Z6138,Z2853,Z2853⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4142,Z7537,(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5090,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z5692,Z2329,Z2329⟩,⟨Z2999,Z6570,Z2999,Z2999⟩⟩,⟨⟨Z1042,Z4397,(R (R Z7758 u64 64) u128 128),Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5446 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z5784,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3209 u94 94),(R (R (R Z6805 u4 4) u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z7056,(R u65 Z125 65)⟩,⟨(R u8 Z1215 8),(R (R Z4559 u39 39) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1967,Z5558,Z1967,Z1967⟩,⟨Z2763,(R Z5958 u4 4),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7314,(R u65 Z446 65)⟩,⟨Z1390,Z4660,Z1390,Z1390⟩,⟨(R u108 Z2219 108),(R (R Z5631 u39 39) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2887 u128 128),(R (R Z6231 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4179,Z7583,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5129,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2361 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3034,(R (R Z6700 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z1117,Z4430,(R (R Z7848 u64 64) u128 128),Z1117⟩,⟨Z1761,Z5469,Z1761,Z1761⟩,⟨Z2574,Z5801,Z2574,Z2574⟩,⟨Z3325,(R Z6830 u4 4),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3658,Z7112,(R u65 Z232 65)⟩,⟨Z1254,Z4588,Z1254,Z1254⟩,⟨(R u8 Z2048 8),Z5574,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2782,(R Z6006 u4 4),Z2782,Z2782⟩⟩,⟨⟨(R Z506 u76 76),Z3855,Z7356,(R Z506 u76 76)⟩,⟨Z1411,Z4686,Z1411,Z1411⟩,⟨(R u108 Z2276 108),Z5649,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2952,Z6378,Z2952,Z2952⟩⟩,⟨⟨Z927,Z4332,Z7654,Z927⟩,⟨(R u29 Z1564 29),Z5163,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z5740,Z2435,Z2435⟩,⟨Z3056,(R Z6732 u4 4),Z3056,Z3056⟩⟩,⟨⟨(R Z1145 u94 94),Z4462,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1819,Z5490,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3433,(R Z6860 u4 4),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R (R (R Z6880 u4 4) u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1151,Z4470,Z1151,Z1151⟩,⟨(R (R Z1840 u4 4) u44 44),Z5497,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2628,(R (R Z5823 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z249 8),Z3672,Z7118,(R u8 Z249 8)⟩,⟨(R u93 Z1287 93),Z4594,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2068,Z5579,Z2068,Z2068⟩,⟨Z2787,(R Z6024 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u76 76),Z3861,Z7371,(R Z511 u76 76)⟩,⟨(R u12 Z1416 12),Z4694,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5654,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2962,Z6426,Z2962,Z2962⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4340 u39 39) u103 103),Z7665,(R Z933 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5169 u39 39) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5747,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3080,(R Z6740 u4 4),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z6950,(R u65 Z34 65)⟩,⟨Z1179,Z4507,Z1179,Z1179⟩,⟨Z1863,Z5522,Z1863,Z1863⟩,⟨(R Z2676 u84 84),Z5843,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3719,(R (R Z7171 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1335,Z4620,Z1335,Z1335⟩,⟨Z2136,Z5599,Z2136,Z2136⟩,⟨(R Z2837 u103 103),Z6080,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),Z3885,Z7516,(R u12 Z568 12)⟩,⟨Z1440,Z4718,Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z5679,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,Z6524,Z2988,Z2988⟩⟩,⟨⟨(R u20 Z993 20),Z4370,Z7707,(R u20 Z993 20)⟩,⟨(R u80 Z1640 80),Z5427,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2512 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6768 u4 4),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7010,(R u65 Z71 65)⟩,⟨Z1200,Z4542,Z1200,Z1200⟩,⟨Z1945,Z5544,Z1945,Z1945⟩,⟨Z2743,Z5864,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z369 8),Z3764,Z7266,(R u8 Z369 8)⟩,⟨Z1368,(R (R Z4643 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z5619,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2866 u64 64),(R (R Z6167 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4152,(R (R Z7556 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u29 Z1477 29),Z5102,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5697,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3009,Z6606,Z3009,Z3009⟩⟩,⟨⟨(R u93 Z1082 93),Z4406,Z7804,(R u93 Z1082 93)⟩,⟨Z1733,Z5453,Z1733,Z1733⟩,⟨(R u49 Z2532 49),(R (R Z5790 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3254,(R (R (R Z6817 u4 4) u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z7083,(R u65 Z130 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4567,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1973,(R (R Z5563 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2771,(R Z5976 u4 4),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z471 12),Z3824,(R (R Z7331 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1395,Z4667,Z1395,Z1395⟩,⟨(R u108 Z2225 108),Z5638,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2892 u128 128),Z6258,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4186,(R (R Z7629 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z5136,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5719,Z2382,Z2382⟩,⟨Z3042,(R Z6717 u4 4),Z3042,Z3042⟩⟩,⟨⟨Z1124,(R (R Z4440 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z5806,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R Z6839 u4 4),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z6890,(R u65 Z21 65)⟩,⟨Z1157,(R (R Z4483 u39 39) u103 103),Z1157,Z1157⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨(R u20 Z2646 20),(R (R Z5827 u39 39) u103 103),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u8 Z263 8),Z3679,Z7125,(R u8 Z263 8)⟩,⟨Z1307,Z4600,Z1307,Z1307⟩,⟨(R (R Z2079 u72 72) u103 103),Z5583,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2802,Z6032,Z2802,Z2802⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3868,(R (R Z7394 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z4702,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5660,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2970,(R (R Z6448 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z962,Z4347,Z7676,Z962⟩,⟨(R u93 Z1590 93),Z5174,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),Z5752,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3087,(R (R (R Z6747 u4 4) u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z6971,(R u1 Z42 1)⟩,⟨Z1183,Z4516,Z1183,Z1183⟩,⟨(R Z1894 u39 39),Z5527,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2680 u84 84),Z5847,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3735,Z7204,(R u15 (R u8 Z302 8) 15)⟩,⟨Z1343,(R (R Z4626 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2157 u44 44),Z5606,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2841,(R (R Z6098 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),Z4130,Z7522,(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4724,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,Z6538,Z2992,Z2992⟩⟩,⟨⟨(R u20 Z1000 20),Z4386,(R (R Z7722 u64 64) u128 128),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5772,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),(R Z6773 u4 4),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R (R Z7026 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u8 Z1204 8),Z4548,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1949,Z5549,Z1949,Z1949⟩,⟨Z2750,Z5868,Z2750,Z2750⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z3771,(R (R Z7286 u64 64) u128 128),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1380,(R (R Z4648 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2209,Z5624,Z2209,Z2209⟩,⟨Z2872,Z6180,Z2872,Z2872⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4160 u39 39) u103 103),Z7568,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1491 93),Z5114,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5701,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3026,Z6656,Z3026,Z3026⟩⟩,⟨⟨Z1096,Z4414,Z7813,Z1096⟩,⟨Z1749,Z5459,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3260 u128 128),(R Z6821 u4 4),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3645,Z7095,(R (R Z191 u76 76) u84 84)⟩,⟨Z1236,Z4578,Z1236,Z1236⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨Z2775,(R Z5984 u4 4),Z2775,Z2775⟩⟩,⟨⟨Z484,Z3830,(R (R Z7342 u64 64) u128 128),Z484⟩,⟨Z1402,Z4672,Z1402,Z1402⟩,⟨Z2235,Z5642,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6286,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,Z7635,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R Z6721 u4 4),Z3046,Z3046⟩⟩,⟨⟨Z1131,Z4447,Z1131,Z1131⟩,⟨Z1811,(R (R Z5482 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z5810,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3393,(R (R (R Z6847 u4 4) u64 64) u128 128),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,Z6903,(R u65 Z25 65)⟩,⟨Z1169,Z4490,Z1169,Z1169⟩,⟨(R u108 Z1853 108),Z5508,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2659,(R (R Z5831 u39 39) u103 103),Z2659,Z2659⟩⟩,⟨⟨Z283,Z3703,(R (R Z7144 u64 64) u128 128),Z283⟩,⟨Z1321,Z4607,Z1321,Z1321⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨Z2818,Z6054,Z2818,Z2818⟩⟩,⟨⟨(R u15 Z531 15),Z3876,Z7495,(R u15 Z531 15)⟩,⟨Z1426,Z4707,Z1426,Z1426⟩,⟨(R u45 Z2302 45),Z5667,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z6472,Z2978,Z2978⟩⟩,⟨⟨Z982,Z4355,Z7683,Z982⟩,⟨Z1606,Z5190,Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z5757,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u108 Z3094 108),(R Z6753 u4 4),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,Z6984,(R u65 Z63 65)⟩,⟨Z1192,(R (R Z4523 u39 39) u103 103),Z1192,Z1192⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z5852,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3741,Z7227,(R (R Z347 u72 72) u79 79)⟩,⟨Z1353,(R (R Z4632 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u108 Z2164 108),Z5610,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2847,Z6122,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4135,(R (R Z7530 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4730,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z5688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,(R (R Z6566 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u20 Z1011 20),(R (R Z4392 u39 39) u103 103),Z7735,(R u20 Z1011 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z5780,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6794 u4 4),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7045,(R u65 Z116 65)⟩,⟨(R u8 Z1211 8),Z4555,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1957,Z5553,Z1957,Z1957⟩,⟨Z2755,Z5872,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z3794,Z7308,(R u65 Z434 65)⟩,⟨Z1385,Z4655,Z1385,Z1385⟩,⟨Z2215,(R (R Z5628 u39 39) u103 103),Z2215,Z2215⟩,⟨Z2879,Z6216,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4167,Z7576,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z5705,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3031,Z6680,Z3031,Z3031⟩⟩,⟨⟨Z1111,Z4426,Z7833,Z1111⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z5798,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,(R Z6827 u4 4),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3653,Z7108,(R u65 Z221 65)⟩,⟨(R Z1251 u72 72),Z4583,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨Z2779,(R Z5996 u4 4),Z2779,Z2779⟩⟩,⟨⟨Z503,Z3848,(R (R Z7352 u64 64) u128 128),Z503⟩,⟨Z1408,Z4682,Z1408,Z1408⟩,⟨(R u108 Z2271 108),Z5646,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2942,Z6354,Z2942,Z2942⟩⟩,⟨⟨(R u20 Z898 20),Z4326,(R (R Z7642 u64 64) u128 128),(R u20 Z898 20)⟩,⟨(R u29 Z1555 29),Z5159,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,(R Z6728 u4 4),Z3050,Z3050⟩⟩,⟨⟨Z1140,Z4454,Z1140,Z1140⟩,⟨Z1815,(R (R Z5486 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z5814,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,(R (R (R Z6855 u4 4) u64 64) u128 128),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z6926,(R u65 Z29 65)⟩,⟨Z1173,Z4498,Z1173,Z1173⟩,⟨(R u108 Z1859 108),Z5515,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2666,(R (R Z5835 u39 39) u103 103),Z2666,Z2666⟩⟩,⟨⟨Z293,Z3712,Z7160,Z293⟩,⟨Z1328,Z4615,Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z5593,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6062,Z2831,Z2831⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3880,Z7509,(R (R Z560 u76 76) u79 79)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z4712,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5674,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2984,(R (R Z6492 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z986 u84 84),Z4362,Z7688,(R Z986 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5423 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6758 u4 4),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R (R Z6991 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1196,Z4531,Z1196,Z1196⟩,⟨Z1936,Z5538,Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z5859,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3760,Z7240,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R Z1358 u94 94),(R (R Z4638 u39 39) u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2174 108),Z5615,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2856,Z6146,Z2856,Z2856⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4144,(R (R Z7538 u64 64) u128 128),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1472 29),Z5092,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z5693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3000,Z6578,Z3000,Z3000⟩⟩,⟨⟨(R u29 Z1044 29),Z4399,(R (R Z7762 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z5785,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R Z6806 u4 4),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7057,(R u65 Z126 65)⟩,⟨Z1216,(R (R Z4560 u39 39) u103 103),Z1216,Z1216⟩,⟨Z1968,(R (R Z5559 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2764,(R Z5960 u4 4),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3816,Z7318,(R u65 Z447 65)⟩,⟨Z1391,Z4662,Z1391,Z1391⟩,⟨(R u108 Z2220 108),Z5632,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2888 u128 128),(R (R Z6232 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z830,Z4180,(R (R Z7587 u64 64) u128 128),Z830⟩,⟨(R u29 Z1501 29),(R (R Z5130 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z5711,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3035,(R (R Z6706 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z1118,Z4434,(R (R Z7851 u64 64) u128 128),Z1118⟩,⟨Z1762,Z5470,Z1762,Z1762⟩,⟨Z2575,Z5802,Z2575,Z2575⟩,⟨Z3326,(R Z6831 u4 4),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,Z7114,(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R (R Z4589 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2049 8),Z5575,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2783,(R Z6008 u4 4),Z2783,Z2783⟩⟩,⟨⟨(R Z507 u76 76),Z3856,(R (R Z7361 u64 64) u128 128),(R Z507 u76 76)⟩,⟨Z1412,Z4687,Z1412,Z1412⟩,⟨(R u108 Z2279 108),Z5650,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2953,Z6392,Z2953,Z2953⟩⟩,⟨⟨Z929,Z4335,(R (R Z7659 u64 64) u128 128),Z929⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5164,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5742,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3067,(R Z6734 u4 4),Z3067,Z3067⟩⟩,⟨⟨(R Z1146 u94 94),Z4463,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1821,Z5493,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3434,(R Z6861 u4 4),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R (R Z6882 u4 4) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1152,Z4478,Z1152,Z1152⟩,⟨(R (R Z1844 u4 4) u44 44),Z5498,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2639,(R (R Z5824 u39 39) u103 103),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z260 8),Z3674,Z7119,(R u8 Z260 8)⟩,⟨(R u93 Z1292 93),Z4595,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,Z5580,Z2070,Z2070⟩,⟨Z2789,(R (R (R Z6026 u4 4) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z512,Z3862,(R (R Z7376 u64 64) u128 128),Z512⟩,⟨Z1417,Z4696,Z1417,Z1417⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5655 u39 39) u103 103),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2964,Z6428,Z2964,Z2964⟩⟩,⟨⟨Z934,Z4342,(R (R Z7666 u64 64) u128 128),Z934⟩,⟨(R u93 Z1580 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5749,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3081 108),(R Z6742 u4 4),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z6953,Z35⟩,⟨Z1180,Z4510,Z1180,Z1180⟩,⟨(R u108 Z1864 108),(R (R Z5524 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2677 u84 84),Z5844,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z298,Z3722,Z7176,Z298⟩,⟨Z1336,(R (R Z4623 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2144,(R (R Z5600 u39 39) u103 103),Z2144,Z2144⟩,⟨(R Z2838 u103 103),Z6084,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z3886,Z7517,(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨Z1443,Z4719,Z1443,Z1443⟩,⟨(R u109 Z2317 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R (R Z6530 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u20 Z994 20),Z4374,Z7710,(R u20 Z994 20)⟩,⟨(R u80 Z1649 80),Z5428,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2513 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,(R Z6769 u4 4),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7014,Z88⟩,⟨Z1201,Z4544,Z1201,Z1201⟩,⟨Z1946,Z5545,Z1946,Z1946⟩,⟨Z2746,Z5865,Z2746,Z2746⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3765,Z7269,(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1369,(R (R Z4644 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2182,Z5621,Z2182,Z2182⟩,⟨Z2867,(R (R Z6168 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z722 u94 94),Z4155,(R (R Z7560 u64 64) u128 128),(R Z722 u94 94)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5103,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2335 45),Z5698,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3016,Z6612,Z3016,Z3016⟩⟩,⟨⟨(R u93 Z1083 93),Z4408,(R (R Z7807 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R u113 Z2549 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3255,(R Z6818 u4 4),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7084,Z139⟩,⟨(R u8 Z1221 8),Z4574,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1974,(R (R Z5564 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2772,(R Z5978 u4 4),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z472 12),Z3826,Z7332,(R u12 Z472 12)⟩,⟨Z1396,Z4668,Z1396,Z1396⟩,⟨Z2230,Z5639,Z2230,Z2230⟩,⟨Z2893,Z6260,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4187,Z7630,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5139,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5723,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R Z6718 u4 4),Z3043,Z3043⟩⟩,⟨⟨Z1125,Z4442,Z1125,Z1125⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z5807,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3339,(R Z6840 u4 4),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z6895,(R u65 Z22 65)⟩,⟨Z1158,(R (R Z4484 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u108 Z1849 108),Z5502,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u20 Z2647 20),(R (R Z5828 u39 39) u103 103),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z267,Z3689,Z7126,Z267⟩,⟨Z1315,Z4603,Z1315,Z1315⟩,⟨(R (R Z2080 u72 72) u103 103),Z5584,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2810 u39 39),Z6035,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3873,Z7489,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u20 Z1422 20),Z4703,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2297 45),Z5662,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,Z6450,Z2973,Z2973⟩⟩,⟨⟨Z979,Z4350,(R (R Z7677 u64 64) u128 128),Z979⟩,⟨(R u93 Z1592 93),Z5182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5753 u39 39) u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3088 108),(R Z6750 u4 4),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,(R (R Z6981 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1186,Z4518,Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z5528,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z5848,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3737,Z7206,(R u8 Z303 8)⟩,⟨Z1347,(R (R Z4627 u39 39) u103 103),Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z5607,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2843,(R (R Z6100 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),Z4131,Z7525,(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨(R Z1462 u76 76),Z4726,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2321 109),(R (R Z5684 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,Z6546,Z2993,Z2993⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4389 u39 39) u103 103),(R (R Z7726 u64 64) u128 128),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5435 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5773,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R Z6777 u4 4),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R (R Z7030 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1205,Z4550,Z1205,Z1205⟩,⟨Z1950,Z5550,Z1950,Z1950⟩,⟨Z2751,Z5869,Z2751,Z2751⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z3773,(R (R Z7289 u64 64) u128 128),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1381,Z4650,Z1381,Z1381⟩,⟨(R Z2210 u44 44),(R (R Z5625 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2873,Z6182,Z2873,Z2873⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4162,Z7570,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1492 93),Z5116,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5702,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3028,Z6660,Z3028,Z3028⟩⟩,⟨⟨Z1099,Z4416,(R (R Z7814 u64 64) u128 128),Z1099⟩,⟨Z1750,Z5460,Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3261 u128 128),(R Z6823 u4 4),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3649,Z7096,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1242,Z4579,Z1242,Z1242⟩,⟨Z2041,Z5568,Z2041,Z2041⟩,⟨Z2776,(R Z5986 u4 4),Z2776,Z2776⟩⟩,⟨⟨Z491,Z3832,Z7345,Z491⟩,⟨Z1403,Z4675,Z1403,Z1403⟩,⟨Z2241,Z5643,Z2241,Z2241⟩,⟨(R u113 Z2928 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4320,Z7637,Z883⟩,⟨(R u29 Z1510 29),Z5150,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5728 u39 39) u103 103),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3047,(R Z6723 u4 4),Z3047,Z3047⟩⟩,⟨⟨Z1133,Z4448,Z1133,Z1133⟩,⟨(R Z1812 u103 103),(R (R Z5483 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z5811,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3394,(R Z6848 u4 4),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z6905,(R u65 Z26 65)⟩,⟨Z1170,Z4491,Z1170,Z1170⟩,⟨Z1854,Z5509,Z1854,Z1854⟩,⟨Z2660,(R (R Z5832 u39 39) u103 103),Z2660,Z2660⟩⟩,⟨⟨Z290,Z3707,Z7146,Z290⟩,⟨Z1322,Z4608,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5589,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,Z6056,Z2820,Z2820⟩⟩,⟨⟨Z554,Z3877,(R (R Z7500 u64 64) u128 128),Z554⟩,⟨(R u20 (R u12 Z1427 12) 20),Z4708,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2303 45),Z5670,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6476,Z2979,Z2979⟩⟩,⟨⟨(R Z983 u84 84),Z4356,(R (R Z7684 u64 64) u128 128),(R Z983 u84 84)⟩,⟨(R Z1627 u16 16),Z5419,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z5759,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u108 Z3098 108),(R Z6754 u4 4),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,Z6986,(R u65 Z64 65)⟩,⟨Z1193,(R (R Z4524 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1925,Z5532,Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z5853,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3756,Z7232,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1354 u94 94),(R (R Z4635 u39 39) u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2165 108),Z5611,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2850,Z6124,Z2850,Z2850⟩⟩,⟨⟨Z671,Z4138,Z7533,Z671⟩,⟨(R u29 Z1468 29),Z4731,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z5690,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,(R (R Z6567 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4394,(R (R Z7740 u64 64) u128 128),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5442,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z5781,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6795 u4 4),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7047,(R u65 Z117 65)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z4556,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z1960,Z5554,Z1960,Z1960⟩,⟨Z2757,(R Z5954 u4 4),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3799,Z7309,(R u65 Z440 65)⟩,⟨Z1386,Z4656,Z1386,Z1386⟩,⟨(R u108 Z2217 108),(R (R Z5629 u39 39) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2882,Z6224,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4175,(R (R Z7577 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),Z5121,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z5706,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3032,(R (R Z6686 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z1114,Z4428,(R (R Z7836 u64 64) u128 128),Z1114⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z5799,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3319,(R (R (R Z6828 u4 4) u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3654,Z7109,(R u65 Z226 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4584,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2045 8),Z5572,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2780,(R Z5998 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z504,Z3850,Z7353,Z504⟩,⟨Z1409,Z4683,Z1409,Z1409⟩,⟨(R u108 Z2273 108),Z5647,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨Z908,Z4330,Z7646,Z908⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5160,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2420 109),Z5735,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,(R (R (R Z6730 u4 4) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z1142 u94 94),Z4458,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1817 u103 103),(R (R Z5487 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z5815,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3412,(R Z6857 u4 4),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R (R Z6931 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1175,Z4502,Z1175,Z1175⟩,⟨Z1860,Z5516,Z1860,Z1860⟩,⟨Z2668,(R (R Z5836 u39 39) u103 103),Z2668,Z2668⟩⟩,⟨⟨(R Z294 u72 72),Z3715,(R (R Z7162 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5595,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),Z6064,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3881,(R (R Z7511 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u20 Z1431 20),Z4714,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2313 109),Z5675,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z6502,Z2985,Z2985⟩⟩,⟨⟨Z988,Z4364,Z7689,Z988⟩,⟨(R (R Z1631 u16 16) u64 64),Z5424,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6761 u4 4),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,Z6993,(R u65 Z68 65)⟩,⟨Z1197,Z4535,Z1197,Z1197⟩,⟨Z1937,Z5541,Z1937,Z1937⟩,⟨Z2731,Z5860,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z356 8),Z3761,(R (R Z7247 u64 64) u128 128),(R u8 Z356 8)⟩,⟨(R Z1359 u94 94),(R (R Z4639 u39 39) u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u108 Z2175 108),Z5616,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4146,(R (R Z7545 u64 64) u128 128),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z5694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3004,(R (R Z6598 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R u93 Z1070 93),Z4400,(R (R Z7775 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z5786,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3234 u64 64),(R Z6807 u4 4),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7060,(R u65 Z127 65)⟩,⟨(R u8 Z1217 8),Z4562,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1969,(R (R Z5560 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2768,(R Z5964 u4 4),Z2768,Z2768⟩⟩,⟨⟨Z455,Z3820,(R (R Z7319 u64 64) u128 128),Z455⟩,⟨Z1392,Z4663,Z1392,Z1392⟩,⟨(R u108 Z2222 108),Z5633,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2889,Z6238,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4182,Z7588,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5132,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z5712,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,(R (R Z6708 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z1119,Z4436,Z1119,Z1119⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z5803,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3331,(R Z6833 u4 4),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3665,Z7115,(R u65 Z239 65)⟩,⟨Z1278,(R (R Z4590 u39 39) u103 103),Z1278,Z1278⟩,⟨(R u8 Z2050 8),Z5576,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2784,(R Z6012 u4 4),Z2784,Z2784⟩⟩,⟨⟨(R Z508 u76 76),Z3858,Z7362,(R Z508 u76 76)⟩,⟨Z1413,Z4688,Z1413,Z1413⟩,⟨(R u108 Z2280 108),Z5651,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2957,(R (R Z6400 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z930 u84 84),Z4336,Z7661,(R Z930 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5165 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5743,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6735 u4 4),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z1147 u94 94),Z4466,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1824,Z5494,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z5820 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3437,(R (R (R Z6862 u4 4) u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R (R Z6883 u4 4) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1154,(R (R Z4481 u39 39) u103 103),Z1154,Z1154⟩,⟨(R u108 Z1846 108),Z5499,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u20 Z2643 20),(R (R Z5825 u39 39) u103 103),(R u20 Z2643 20),(R u20 Z2643 20)⟩⟩,⟨⟨(R u8 Z261 8),Z3675,Z7120,(R u8 Z261 8)⟩,⟨(R u93 Z1293 93),Z4596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,Z5581,Z2073,Z2073⟩,⟨Z2792,(R (R (R Z6028 u4 4) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3864,(R (R Z7387 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1419 12),Z4698,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5656,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2965,Z6432,Z2965,Z2965⟩⟩,⟨⟨Z936,Z4343,Z7673,Z936⟩,⟨(R u93 Z1581 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5750,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3082,(R Z6745 u4 4),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,(R (R Z6958 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1181,Z4511,Z1181,Z1181⟩,⟨Z1867,Z5525,Z1867,Z1867⟩,⟨(R Z2678 u84 84),Z5845,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3724,Z7180,(R Z299 u72 72)⟩,⟨Z1337,(R (R Z4624 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2153,Z5601,Z2153,Z2153⟩,⟨(R Z2839 u103 103),Z6092,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),Z3927,Z7519,(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨Z1446,Z4722,Z1446,Z1446⟩,⟨(R u109 Z2318 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R (R Z6532 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u20 Z996 20),Z4376,(R (R Z7711 u64 64) u128 128),(R u20 Z996 20)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5429,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2514 113),Z5768,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3179 u64 64),(R Z6770 u4 4),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z7015 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z1202 20),Z4546,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1947,Z5546,Z1947,Z1947⟩,⟨Z2748,Z5866,Z2748,Z2748⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z3767,(R (R Z7271 u64 64) u128 128),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1370,(R (R Z4646 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2187,Z5622,Z2187,Z2187⟩,⟨Z2869,Z6170,Z2869,Z2869⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4156,Z7564,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z5699,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3018,(R (R Z6626 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z1091,Z4410,Z7808,Z1091⟩,⟨Z1735,(R (R Z5456 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R Z6819 u4 4),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3642,Z7092,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1229,Z4575,Z1229,Z1229⟩,⟨Z1975,(R (R Z5565 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2773,(R Z5980 u4 4),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z475 12),Z3827,Z7337,(R u12 Z475 12)⟩,⟨Z1400,Z4670,Z1400,Z1400⟩,⟨Z2231,Z5640,Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z6262,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4188,Z7633,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5724,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,(R Z6719 u4 4),Z3044,Z3044⟩⟩,⟨⟨Z1127,Z4444,Z1127,Z1127⟩,⟨Z1800,Z5480,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z5808,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3341,(R Z6842 u4 4),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R (R Z6900 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1160,Z4486,Z1160,Z1160⟩,⟨Z1851,Z5505,Z1851,Z1851⟩,⟨(R u20 Z2648 20),(R (R Z5829 u39 39) u103 103),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z281,Z3690,(R (R Z7127 u64 64) u128 128),Z281⟩,⟨Z1316,Z4604,Z1316,Z1316⟩,⟨(R (R Z2081 u72 72) u103 103),Z5585,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2815,Z6036,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z521 12),Z3874,Z7490,(R u12 Z521 12)⟩,⟨(R u12 Z1423 12),Z4704,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2298 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2975,Z6462,Z2975,Z2975⟩⟩,⟨⟨Z980,Z4352,Z7678,Z980⟩,⟨(R u93 Z1594 93),Z5184,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z5754,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u108 Z3092 108),(R Z6751 u4 4),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,Z6982,(R u1 Z45 1)⟩,⟨Z1187,Z4520,Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),Z5849,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3738,Z7209,(R u15 (R u8 Z305 8) 15)⟩,⟨Z1348,(R (R Z4628 u39 39) u103 103),Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z5608,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2844,Z6118,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4132,Z7526,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4727,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,Z6548,Z2994,Z2994⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4390 u39 39) u103 103),(R (R Z7729 u64 64) u128 128),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5775,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3183,(R (R (R Z6778 u4 4) u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7037,(R u1 Z104 1)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4551,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1954,(R (R Z5551 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2752,Z5870,Z2752,Z2752⟩⟩,⟨⟨Z406,Z3774,(R (R Z7291 u64 64) u128 128),Z406⟩,⟨Z1383,Z4651,Z1383,Z1383⟩,⟨(R Z2211 u44 44),(R (R Z5626 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2876,Z6192,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z819 80),Z4163,Z7572,(R u80 Z819 80)⟩,⟨(R u93 Z1493 93),Z5117,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z5703,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3029,(R (R Z6670 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z1105,Z4418,(R (R Z7816 u64 64) u128 128),Z1105⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z5796,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R Z6824 u4 4),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3651,(R (R Z7106 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4580,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2042,Z5569,Z2042,Z2042⟩,⟨Z2777,(R Z5988 u4 4),Z2777,Z2777⟩⟩,⟨⟨Z492,Z3843,Z7350,Z492⟩,⟨Z1404,Z4676,Z1404,Z1404⟩,⟨(R u108 Z2269 108),Z5644,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2933 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u20 Z894 20),Z4322,Z7638,(R u20 Z894 20)⟩,⟨Z1553,(R (R Z5157 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z5729 u39 39) u103 103),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3048,(R Z6725 u4 4),Z3048,Z3048⟩⟩,⟨⟨Z1134,Z4450,Z1134,Z1134⟩,⟨(R Z1813 u103 103),(R (R Z5484 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z5812,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3395,(R Z6850 u4 4),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R (R Z6916 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1171,Z4494,Z1171,Z1171⟩,⟨(R u108 Z1855 108),Z5511,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2662,(R (R Z5833 u39 39) u103 103),Z2662,Z2662⟩⟩,⟨⟨Z291,Z3708,Z7150,Z291⟩,⟨Z1323,Z4610,Z1323,Z1323⟩,⟨Z2107,(R (R Z5590 u39 39) u103 103),Z2107,Z2107⟩,⟨Z2822,Z6058,Z2822,Z2822⟩⟩,⟨⟨Z558,Z3878,Z7501,Z558⟩,⟨(R u20 Z1428 20),Z4710,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2304 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,Z6480,Z2982,Z2982⟩⟩,⟨⟨(R Z984 u84 84),Z4358,(R (R Z7686 u64 64) u128 128),(R Z984 u84 84)⟩,⟨(R Z1628 u64 64),Z5420,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2506 113),Z5760,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u128 128),(R Z6755 u4 4),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z6987,(R u65 Z65 65)⟩,⟨Z1194,Z4526,Z1194,Z1194⟩,⟨Z1928,(R (R Z5534 u39 39) u103 103),Z1928,Z1928⟩,⟨(R u113 Z2719 113),Z5857,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3758,Z7235,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1355 u94 94),(R (R Z4636 u39 39) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2166 108),Z5612,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2852,Z6126,Z2852,Z2852⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4140,Z7534,(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),Z4732,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z5691,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,(R (R Z6568 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z4396,(R (R Z7747 u64 64) u128 128),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5445,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z5782,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6800 u4 4),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7055,(R u65 Z118 65)⟩,⟨(R u20 Z1214 20),(R (R Z4557 u39 39) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1966,Z5555,Z1966,Z1966⟩,⟨Z2762,(R Z5956 u4 4),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3811,Z7311,(R u65 Z441 65)⟩,⟨Z1388,Z4659,Z1388,Z1388⟩,⟨(R u108 Z2218 108),(R (R Z5630 u39 39) u103 103),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2885,(R (R Z6230 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4178,Z7582,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1497 93),Z5125,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z5707,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3033,(R (R Z6688 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z1116,Z4429,(R (R Z7842 u64 64) u128 128),Z1116⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z5800,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,(R Z6829 u4 4),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3656,Z7110,(R u65 Z227 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4587,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2046 8),Z5573,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2781,(R Z6000 u4 4),Z2781,Z2781⟩⟩,⟨⟨Z505,Z3854,Z7354,Z505⟩,⟨Z1410,Z4684,Z1410,Z1410⟩,⟨(R u108 Z2274 108),Z5648,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2947,Z6360,Z2947,Z2947⟩⟩,⟨⟨Z926,Z4331,(R (R Z7651 u64 64) u128 128),Z926⟩,⟨(R u29 Z1557 29),Z5162,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5736,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3054,(R Z6731 u4 4),Z3054,Z3054⟩⟩,⟨⟨(R Z1143 u94 94),Z4460,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z5816,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3432,(R Z6859 u4 4),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,Z6947,(R u65 Z31 65)⟩,⟨Z1177,Z4503,Z1177,Z1177⟩,⟨(R u108 Z1861 108),Z5519,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2671,(R (R Z5837 u39 39) u103 103),Z2671,Z2671⟩⟩,⟨⟨(R Z295 u72 72),Z3716,(R (R Z7166 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1330,Z4618,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5597,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z6070,Z2835,Z2835⟩⟩,⟨⟨(R Z562 u76 76),Z3882,Z7512,(R Z562 u76 76)⟩,⟨(R u12 Z1432 12),Z4715,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2314 109),Z5677,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,Z6510,Z2986,Z2986⟩⟩,⟨⟨(R u20 Z990 20),Z4366,Z7692,(R u20 Z990 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5425,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6763 u4 4) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7000 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1198,Z4538,Z1198,Z1198⟩,⟨Z1940,Z5542,Z1940,Z1940⟩,⟨Z2734,Z5861,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z357 8),Z3762,(R (R Z7256 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1360,(R (R Z4640 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u108 Z2176 108),(R (R Z5617 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2864 u64 64),Z6152,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z696 u13 13),Z4148,Z7552,(R Z696 u13 13)⟩,⟨(R u29 Z1474 29),Z5097,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z5695,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3005,(R (R Z6599 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u93 Z1076 93),Z4402,(R (R Z7786 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1729,Z5451,Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z5788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3235 u64 64),(R Z6810 u4 4),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7062,(R u65 Z128 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z4563,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1971,(R (R Z5561 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2769,(R Z5966 u4 4),Z2769,Z2769⟩⟩,⟨⟨Z459,Z3821,Z7320,Z459⟩,⟨Z1393,Z4664,Z1393,Z1393⟩,⟨(R u108 Z2223 108),Z5634,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2890 u128 128),Z6242,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4183,(R (R Z7611 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5133,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3038,(R (R Z6712 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z1121,(R (R Z4437 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z5804,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3333,(R Z6837 u4 4),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z244,Z3668,Z7116,Z244⟩,⟨(R u93 Z1281 93),(R (R Z4591 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2051 u39 39),Z5577,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2785,(R Z6016 u4 4),Z2785,Z2785⟩⟩,⟨⟨(R Z509 u76 76),Z3859,Z7364,(R Z509 u76 76)⟩,⟨Z1414,Z4690,Z1414,Z1414⟩,⟨(R u108 Z2282 108),Z5652,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2958,Z6402,Z2958,Z2958⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4338 u39 39) u103 103),Z7662,(R Z931 u84 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5166 u39 39) u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5744,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6736 u4 4),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z1148,Z4467,Z1148,Z1148⟩,⟨Z1830,Z5495,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3439,(R (R (R Z6873 u4 4) u64 64) u128 128),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38574 ok38574)
