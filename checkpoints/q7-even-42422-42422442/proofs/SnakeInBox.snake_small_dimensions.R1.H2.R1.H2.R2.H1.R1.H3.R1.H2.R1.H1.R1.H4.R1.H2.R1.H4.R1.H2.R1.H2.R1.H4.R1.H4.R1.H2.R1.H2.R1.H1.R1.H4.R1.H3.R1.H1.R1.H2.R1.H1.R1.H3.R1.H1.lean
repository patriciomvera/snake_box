import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557613084688) (lf 57349) (lf 57349)) (node (lf 126455045701766) (lf 9371900836136794882072) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486466154191170060422) (lf 1130531058946473992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 7674737322161552801800) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572078723204) (lf 105564055535670) (lf 83572078723204) (lf 83572078723204)) (node (lf 91277957943850287122169894) (lf 9371729702649489375262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 85222217875478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 8560036925811680657422) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 918820090991050768) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 123156845821996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1130534359494672422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 135251071254566) (lf 3326217) (lf 3326217))) (node (node (lf 10330428896601853558792) (lf 702645108377616408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 14227767350) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1071984265065775208) (lf 1843297) (lf 1843297)) (node (lf 3391821) (lf 1098969576328527910) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 7046897701) (lf 7379472334386467536924) (lf 7046897701) (lf 7046897701)) (node (lf 4899512329) (lf 882790748511567884) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 7231763265011608305676) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 918844288233209928) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 9371810767442782191646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 2056240) (lf 5436448785) (lf 5436448785)) (node (lf 13798700558169410289718) (lf 936826796409225230) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190675) (lf 900814488306286608) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 7527172397661583638574) (lf 12953526453) (lf 12953526453)) (node (lf 6510256201) (lf 138004547862576) (lf 6510256201) (lf 6510256201)) (node (lf 3408159) (lf 12349079608) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 86871619387416) (lf 1269899) (lf 1269899)) (node (lf 70922862534705) (lf 9371900858127027437632) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 6051171642093026263048) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 891813885987192880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 878297595452440606) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 954848888547098652) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 85221681004558) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906480301) (lf 6789149493632830849036) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 14228414548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1089970077883973778) (lf 7527055302971760164908) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16309215443) (lf 1269888) (lf 16309215443) (lf 16309215443)) (node (lf 135256306679992) (lf 108861718052886) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7822122132367603810436) (lf 864790088797028368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548467) (lf 12080037940) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1107986673805738040) (lf 2056415) (lf 2056415)) (node (lf 3457327) (lf 135255500439656) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613777399830) (lf 7895990173451506008088) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 117661435084876) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 9127198728) (lf 7047258149) (lf 7047258149)) (node (lf 3162479) (lf 130850474541104) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355786375) (lf 864785697394393132) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 747682760227078164) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906709713) (lf 90169483231246) (lf 15906709713) (lf 15906709713))) (node (node (lf 9346855575561) (lf 774702701744422928) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 1144008871808253996) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 91269867372582) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9408965512754617893054) (lf 91270471270436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532435) (lf 1144019866924613648) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 9371900851529957670964) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1130533262130511942) (lf 6510338135) (lf 6510338135)) (node (lf 3408193) (lf 891802890870849572) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 16845438984) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 7231871349203642138632) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 117653516083216) (lf 1106053) (lf 1106053)) (node (lf 2617548809) (lf 139648178307096) (lf 2617548809) (lf 2617548809)) (node (lf 4899528773) (lf 1130537656016338952) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266164902) (lf 9002902895471056437256) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 109961364447366) (lf 1597494) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943849737030778894) (lf 864777994169139230) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436399631) (lf 1130512368188047382) (lf 5436399631) (lf 5436399631)) (node (lf 1675403389523623988) (lf 891790796242944014) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 14161207443) (lf 774706000279355408) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 864786790262161454) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 91269868027942) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3457297) (lf 13288128560) (lf 3457297) (lf 3457297))) (node (node (lf 101715094446217) (lf 7895909108658213191704) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341879) (lf 15033172022) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 1071986464089030764) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408207) (lf 7674674288259443916838) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 7046832137) (lf 9371720694350722990108) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874249) (lf 1044920335097200652) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 963880284506996808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 9371846796239801221150) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 13288824902) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783959) (lf 114359142055956) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 11543085072) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 109962840309806) (lf 516157) (lf 516157)) (node (lf 1549285556453179416) (lf 138005084799024) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3522847) (lf 130855037943876) (lf 3522847) (lf 3522847))) (node (node (lf 1279055281468424212) (lf 774702702415675416) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11806492703664705601584) (lf 139650862661696) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925351) (lf 7305550239107557474312) (lf 1925351) (lf 1925351)) (node (lf 3490145) (lf 1107986671322202160) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 900806791725080606) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 7822284264148849655836) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747592) (lf 882790748645785614) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503584176538450182190) (lf 936825693676109836) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933445) (lf 747687708499165220) (lf 5704933445) (lf 5704933445)) (node (lf 2089211) (lf 10067378198) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957885309060) (lf 12080021520) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 7822284277342989189172) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 936856485035114564) (lf 1728667) (lf 1728667)) (node (lf 3424565) (lf 135255903092846) (lf 3424565) (lf 3424565))) (node (node (lf 855771350710796430) (lf 7084360455804573614104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 114358336749576) (lf 7852564517) (lf 7852564517)) (node (lf 3277173) (lf 8560226100085774745656) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 7084324430306089467934) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082829) (lf 1130511268542185492) (lf 114912724082829) (lf 114912724082829)) (node (lf 15973843152) (lf 108861181181966) (lf 15973843152) (lf 15973843152))) (node (node (lf 44531361898505) (lf 864774695634010128) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 105564659515436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 882796796832153638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075))) (node (node (lf 963857191877664914) (lf 13422362640) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094074909) (lf 900825483422728246) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 1107994370387132486) (lf 778327) (lf 778327)) (node (lf 3522881) (lf 1107975676205858852) (lf 3522881) (lf 3522881))) (node (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1130494775062216712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 882780298319101960) (lf 7047274567) (lf 7047274567)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1597456) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 7526983236581629083676) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 698139315498287116) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 936823497874341896) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 918841539252813888) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 10603642910) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879407054918) (lf 1071941933532561430) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443547829) (lf 7305739393590442262542) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509587) (lf 918821190502694928) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543159) (lf 11677384750) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 138001863180336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3424537) (lf 16375513136) (lf 3424537) (lf 3424537))) (node (node (lf 828746454143238280) (lf 6420178589958019465240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 15101313232) (lf 5460866824533992112136) (lf 15101313232) (lf 15101313232)) (node (lf 3424599) (lf 8560181054193896308774) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 963856087936163868) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848186376) (lf 7822203199355556839452) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 110514274869385) (lf 1071941932861472780) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 114358605185036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049477) (lf 954875276826345539) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702993) (lf 9371900839435329765406) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 16846028880) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280365782) (lf 6789149498030877360148) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99516071190661) (lf 864786790262095888) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 7896161322331974303790) (lf 516147) (lf 516147)) (node (lf 12765696389844098957338) (lf 891813891691561016) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3457321) (lf 114362497499206) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 7895981166252251250712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 7896161336625625464904) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 81372987424776) (lf 1990891) (lf 1990891)) (node (lf 3195235) (lf 107760730013744) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 1008895937332641822) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 7527172387765978988572) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1044920335231418382) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 7305793435686459179020) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 15033720928) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 7379508371979579588652) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 891802896575283236) (lf 5704818709) (lf 5704818709)) (node (lf 70927023792239) (lf 8560036930209727168534) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 47832447000599) (lf 112155286749200) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 7527172400960118521908) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130533261996294212) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 747687701318516772) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140077751713934) (lf 98966247473176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 139652339056726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 9127854088) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 891820486949388356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 94568603549726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 1130517865612050452) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 963853888912556048) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 109962706092076) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667603) (lf 1130512369261789222) (lf 7986667603) (lf 7986667603)) (node (lf 3318163) (lf 135250937036836) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 14227767312) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 1008911876090232886) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 1130531063778312272) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 882795695508586532) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682161262724) (lf 7822320290746845429784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839069255) (lf 1130504670667014152) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 7231952413996934955016) (lf 7986798631) (lf 7986798631)) (lf 83567380201488)))) (node (node (node (node (lf 1597575) (lf 900809545872900120) (lf 1597575) (lf 1597575)) (node (lf 3825606693) (lf 9371657643955939688476) (lf 3825606693) (lf 3825606693)) (node (lf 57729259986953) (lf 1130494775330652172) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1062924287440945160) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 7822284265248361283614) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879004368910) (lf 11007123492) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2023543) (lf 8560172033800502018062) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 783720896249823248) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 7822284274044454305838) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167513) (lf 138002668585008) (lf 5839167513) (lf 5839167513)) (node (lf 3473693) (lf 108863999754296) (lf 3473693) (lf 3473693))) (node (node (lf 253979) (lf 7379409281792660979736) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 9371864829330008408128) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 8559919828922833928200) (lf 942183) (lf 942183)) (node (lf 3391835) (lf 1044926381605847078) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 774708756708950046) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 10403037198) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 9396289548) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907278172292) (lf 13690830915) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 9371954882630858309662) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 16846258284) (lf 5839167571) (lf 5839167571)) (node (lf 16443580601) (lf 7305739396888977145876) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108525670533) (lf 1008901980485435408) (lf 117108525670533) (lf 117108525670533)) (node (lf 417819) (lf 139649654702126) (lf 417819) (lf 417819)) (node (lf 2056413) (lf 1130531062167699512) (lf 2056413) (lf 2056413)) (node (lf 3457325) (lf 13288603718) (lf 3457325) (lf 3457325))) (node (node (lf 8117414155484147122316) (lf 7084333434206809341976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953551032) (lf 123158724870216) (lf 12953551032) (lf 12953551032)) (node (lf 8929278100447367282850) (lf 7305586267904576503816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178861) (lf 108860241657904) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4765048839) (lf 1144001175226966046) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 7822338307344378200092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1130534357884059662) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 666610813397794830) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667109314694) (lf 17046683715) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 9371756731943835041836) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1062939682415673380) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443678942) (lf 1107967979624464406) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118207768879251) (lf 918839882200645648) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 109963242962996) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1130517868967493702) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 8781397866791225835556) (lf 3473723) (lf 3473723))) (node (node (lf 1351843) (lf 918817891968008216) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 698136016694919176) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 9002749773083725561864) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 9076843028238220197958) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899151881) (lf 864790095440904244) (lf 4899151881) (lf 4899151881)) (node (lf 61026184060943) (lf 7379481342685233922078) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 10403102742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 6789140487533087719438) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750796) (lf 783712100156669968) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633258007) (lf 116559775957036) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667543) (lf 1130531060959739942) (lf 7986667543) (lf 7986667543)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 17046683664) (lf 1677910025) (lf 1677910025)) (node (lf 864795044384964764) (lf 13422362678) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321375) (lf 1107999867945271376) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 1044925282094219300) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 112160387203096) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044231) (lf 1130512367248523272) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863)) (lf 95668450738192))))) (node (node (node (node (node (lf 90117) (lf 109955995164688) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 117657945423896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1130533257969762312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 107215269134390) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 7379508364282998194206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 137998776008726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675403390463279188) (lf 747675612059320334) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12013707411) (lf 954848888546885648) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 139649520484396) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 1098969578946330662) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244301) (lf 11141120038) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 7379400274593406222360) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 1144030862041055286) (lf 8523358271) (lf 8523358271)) (node (lf 8657838175) (lf 1130534363923857512) (lf 8657838175) (lf 8657838175)) (node (lf 3457357) (lf 1107976775717486630) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (node (lf 7046733833) (lf 7527046286976412385308) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 891797947766325260) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 7305550241306580729868) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 954873077803057219) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 7527172388865490616350) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 12349300792) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 82473304375316) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235091) (lf 918828887084204048) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 7822320302841473335342) (lf 12416622745) (lf 12416622745)) (node (lf 6510256153) (lf 130852286480432) (lf 6510256153) (lf 6510256153)) (node (lf 3440927) (lf 108864805060676) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 9371657641756916432920) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 8265105220901695832128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 6124958618387998687240) (lf 1990885) (lf 1990885)) (node (lf 3375457) (lf 936849882931986480) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 107212987351070) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 10469425180) (lf 15771984011) (lf 15771984011)) (node (lf 936859236700815496) (lf 137998239137806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1067481769849749676) (lf 7305658327697637818380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707908) (lf 14227767363) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 7822203208151649861676) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1048699) (lf 14430134419) (lf 14430134419)) (node (lf 16510681272) (lf 114359276273686) (lf 16510681272) (lf 16510681272))) (node (node (lf 7822230220957885309074) (lf 900818886352863248) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548459) (lf 1144013269854765108) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 891820488761327684) (lf 1826971) (lf 1826971)) (node (lf 3506479) (lf 15570305128) (lf 3506479) (lf 3506479))) (node (node (lf 10551960982613777399822) (lf 95667712540696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 101164197019656) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 134149009473584) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 918828892922937388) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 12248998395249496195084) (lf 85222083657748) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857723298000) (lf 91268994875406) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 26939175854093) (lf 783709901133381648) (lf 26939175854093) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 137999849750566) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70927023611969) (lf 11006246948) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 118208171532423) (lf 918844280247222288) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 117659824472116) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1071965573368102982) (lf 794719) (lf 794719)) (node (lf 3440961) (lf 1044925280483147812) (lf 3440961) (lf 3440961))) (node (node (lf 3557138469) (lf 7527136356769936703512) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 738675560167014408) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 117660831105040) (lf 1138821) (lf 1138821)) (node (lf 7046750245) (lf 6346391615862070296604) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 1107970729612066824) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9076689871766028861448) (lf 1908841) (lf 1908841))) (node (node (lf 109961364447364) (lf 900825489529700416) (lf 109961364447364) (lf 109961364447364)) (node (lf 96218744414351) (lf 900806791724974110) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 936833944711200790) (lf 7449747471) (lf 7449747471)) (node (lf 16443662549) (lf 1044913185855242254) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 783713199668314128) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 900815587817996334) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 101165472088112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522833) (lf 13959299120) (lf 3522833) (lf 3522833))) (node (node (lf 828746454143238280) (lf 85772107743256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 17046683702) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1130534364192292972) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 864780749122306076) (lf 4630585349) (lf 4630585349)) (node (lf 7046897673) (lf 783712100693688348) (lf 7046897673) (lf 7046897673)) (node (lf 7047028745) (lf 1130531059214909452) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 9395634188) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 13423108168) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 112160789856286) (lf 3288719377) (lf 3288719377)) (node (lf 44535388905489) (lf 16845946950) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781975) (lf 134150351650836) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 1144008871808172048) (lf 86321931657349) (lf 86321931657349)) (node (lf 499763) (lf 9371846805035894243374) (lf 499763) (lf 499763)) (node (lf 1549291054011318296) (lf 135250333057072) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3195173) (lf 134153572876356) (lf 3195173) (lf 3195173))) (node (node (lf 1279055281468424204) (lf 7084324427007554584600) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11806492703664705568816) (lf 7896125307828606435400) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 101163660148784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 918821190502998046) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 7896071240443822080028) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044949476249731208) (lf 891797947900542990) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718443) (lf 76974404272140) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080514063) (lf 14362894422) (lf 2080514063) (lf 2080514063)) (node (lf 93089501971846011145191444) (lf 9371729710346070769708) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704933397) (lf 90170355744804) (lf 5704933397) (lf 5704933397)) (node (lf 2056435) (lf 738672805482364950) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1144013269854748688) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1044942876092203076) (lf 2056395) (lf 2056395)) (node (lf 3473717) (lf 135256305746036) (lf 3473717) (lf 3473717))) (node (node (lf 999886538786652302) (lf 7379508360984463310872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 139652204838996) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549)) (node (lf 3309941) (lf 1044936277210497080) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 7527046288075924013086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 891797948303196180) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973810384) (lf 114358739402766) (lf 15973810384) (lf 15973810384))) (node (node (lf 44533509398543) (lf 900803493189845008) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 9371810775139363586092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1130511269750145062) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195139) (lf 127554355527716) (lf 3195139) (lf 3195139))) (node (node (lf 963853893275631750) (lf 954875276826345488) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 918839882200645686) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130538759688732742) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 90168543805476) (lf 3547567) (lf 3547567))) (node (node (lf 810742502000967812) (lf 105563317338136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 85221278351368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 891787497708060680) (lf 7047274535) (lf 7047274535)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 139648916504592) (lf 1138823) (lf 1138823)) (node (lf 3825524745) (lf 7822131141761518780444) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453641) (lf 10403020812) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 8781695088973470040072) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 963875884313002048) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 1144001175226859550) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423588385046542) (lf 1130534358420930582) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443416757) (lf 7674674275065304383502) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 954849988058529808) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 1144009971319881774) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 108862053597232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375389) (lf 16509747248) (lf 3375389) (lf 3375389))) (node (node (lf 101165338640520) (lf 6641539518842936737816) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575583) (lf 9371846814931498893376) (lf 12953575583) (lf 12953575583)) (node (lf 15101296848) (lf 76974940848136) (lf 15101296848) (lf 15101296848)) (node (lf 3211609) (lf 891803994274971686) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7895990175650529263644) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 698139315632504846) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639370194860736556) (lf 127552744914956) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 112710479093893) (lf 954875284275494988) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605713) (lf 117658348077086) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206733) (lf 15570526312) (lf 15101206733) (lf 15101206733)) (node (lf 16577896681) (lf 828743699055116308) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108257235077) (lf 900815587817930768) (lf 117108257235077) (lf 117108257235077)) (node (lf 516139) (lf 116559910174766) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130512370469748792) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 127556637229126) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 94568200896536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 116561655005256) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 82472499068936) (lf 1925315) (lf 1925315)) (node (lf 3178857) (lf 936857579513495600) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 7822320292945868685340) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 1130531059349127182) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 8560172032700990390284) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 7527082324569524437036) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433429) (lf 891802894427799588) (lf 7852433429) (lf 7852433429)) (node (lf 115457138711704186634616894) (lf 828744798566744086) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447049751) (lf 116553870131216) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 7822320306140008218676) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 3473719) (lf 6789149506826970382372) (lf 3473719) (lf 3473719))) (node (node (lf 303139) (lf 9371756720948718764056) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 139653010145376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 738665108900970504) (lf 15638241445) (lf 15638241445)) (node (lf 3277175) (lf 8560226106682844512324) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1677860873) (lf 11677491246) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 9371720695450234617886) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1044920335634071572) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679251) (lf 9530507278) (lf 7852679251) (lf 7852679251))) (node (node (lf 44533509398537) (lf 10200743952) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508519) (lf 7822338316140471222316) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151127) (lf 936839992360697894) (lf 5839151127) (lf 5839151127)) (node (lf 3350935) (lf 11006902308) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 1144030862041055248) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 12885426230) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1062963871671484496) (lf 8523603999) (lf 8523603999)) (node (lf 3260741) (lf 8560181053094384680996) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 882790748243132424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 828737106817253384) (lf 6912794663) (lf 6912794663)) (lf 85766403489808)))) (node (node (node (node (lf 1204363) (lf 900803493190197272) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 6420241642551826022428) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874309) (lf 76969035390988) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908937) (lf 1071931486695702536) (lf 1908937) (lf 1908937))) (node (node (lf 24740152582155) (lf 13087801408) (lf 24740152582155) (lf 24740152582155)) (node (lf 1071952929991475342) (lf 7896071241543333707806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 11141341222) (lf 1712209) (lf 1712209)) (node (lf 69826975162423) (lf 7674737325460087685134) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 46732801187861) (lf 810742494416699408) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 6510272585) (lf 127553751547952) (lf 6510272585) (lf 6510272585)) (node (lf 3490077) (lf 114361557975096) (lf 3490077) (lf 3490077))) (node (node (lf 1286299) (lf 7526983234382605828120) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 7896161332227578953792) (lf 17114325151) (lf 17114325151)) (node (lf 876611) (lf 9076428662987640897544) (lf 876611) (lf 876611)) (node (lf 3473755) (lf 1071947979370119206) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 98966515908636) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 16845488142) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 738667307924226060) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918820095354028164) (lf 13691805772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3557187603) (lf 139648580960286) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 15973179502) (lf 14430150867) (lf 14430150867)) (node (lf 16510779624) (lf 8560117993903508357140) (lf 16510779624) (lf 16510779624))) (node (node (lf 117110136348821) (lf 11677319184) (lf 117110136348821) (lf 117110136348821)) (node (lf 352283) (lf 864790088797044788) (lf 352283) (lf 352283)) (node (lf 1810587) (lf 1071957876786708536) (lf 1810587) (lf 1810587)) (node (lf 3359023) (lf 127557308317776) (lf 3359023) (lf 3359023))) (node (node (lf 1302559) (lf 7379481339386699038744) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8559964864919107715080) (lf 7315726437) (lf 7315726437)) (node (lf 3195245) (lf 1044949469739221040) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 90673421184014633310388236) (lf 112160655638556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1107970730014720014) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960233) (lf 82472901722126) (lf 16040960233) (lf 16040960233))) (node (node (lf 95668115988618) (lf 17047249022) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025317) (lf 864785690750533676) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 1071946881670430756) (lf 134705007206597) (lf 134705007206597)) (node (lf 1148555360443678910) (lf 82471962411030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87421443301511) (lf 954868679756480528) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 112162266251316) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1044943975603830854) (lf 14832738461) (lf 14832738461)) (node (lf 3506491) (lf 9002758795676143108132) (lf 3506491) (lf 3506491))) (node (node (lf 1368227) (lf 954846689523843096) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1130481580922486792) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 738665114269679624) (lf 16443547845) (lf 16443547845)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 12080930868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 738675561106538518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 7305649321597894688782) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750792) (lf 810733698323546128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65424633159703) (lf 9371900847131911159852) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1062940781927301158) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 5829873772398985314328) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 1144024264971190326) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1130538760359821392) (lf 17114587351) (lf 17114587351)) (node (lf 3211591) (lf 1098968477622763556) (lf 3211591) (lf 3211591))) (node (node (lf 127005338427527) (lf 9371864807339775852568) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789314) (lf 936833943771676680) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 8781532959386884407304) (lf 15638257831) (lf 15638257831)) (lf 95662008287248))))) (node (node (node (node (node (lf 548871) (lf 112155286855696) (lf 548871) (lf 548871)) (node (lf 3288653861) (lf 9371909843336049639448) (lf 3288653861) (lf 3288653861)) (node (lf 1646665) (lf 1071941932593037320) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 1335350) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 8264952079822667284510) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747531) (lf 1130511268676403222) (lf 7449747531) (lf 7449747531)) (node (lf 1675403390463148084) (lf 828740400520232974) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 14161191059) (lf 10469212176) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7379508373079091216430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 1107976778201088038) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375377) (lf 12348489776) (lf 3375377) (lf 3375377))) (node (node (lf 101715094462613) (lf 7526974227183351070744) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 14362001462) (lf 4228309039) (lf 4228309039)) (node (lf 8657838161) (lf 1130537662458789992) (lf 8657838161) (lf 8657838161)) (node (lf 3539277) (lf 91268055433254) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606665) (lf 7895981168451274506268) (lf 3825606665) (lf 3825606665)) (node (lf 7047094345) (lf 1130512367516958732) (lf 7047094345) (lf 7047094345)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 954873085252239432) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622125) (lf 7896107270340352737310) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436416017) (lf 13154607172) (lf 5436416017) (lf 5436416017)) (node (lf 16577880279) (lf 9932505108) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 954857684640038928) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 7896107279136445759534) (lf 12953526425) (lf 12953526425)) (node (lf 5704851481) (lf 138004682096688) (lf 5704851481) (lf 5704851481)) (node (lf 3473695) (lf 114362363281476) (lf 3473695) (lf 3473695))) (node (node (lf 10478020865789331144716) (lf 6420241640352802766872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 96718788228421268288241712) (lf 117660629778496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 639585917098639368) (lf 1876163) (lf 1876163)) (node (lf 3408225) (lf 1044936275599491120) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 864780749256523806) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 7379562406379015110684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 828747553117241358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 9076545758776975998988) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 14228676692) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 7895990184446622285868) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 2056320) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16376463544) (lf 127553416003606) (lf 16376463544) (lf 16376463544))) (node (node (lf 7822230218758660702340) (lf 918833285130780688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 891820486613844036) (lf 1728715) (lf 1728715)) (node (lf 3522863) (lf 135255768875116) (lf 3522863) (lf 3522863))) (node (node (lf 86441664369572064459407374) (lf 9371729699350954491928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 139651667968076) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 135248521117744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 918841537910636588) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 139648446742556) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386380) (lf 137998641790996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15973843176) (lf 9529851918) (lf 15973843176) (lf 15973843176))) (node (node (lf 44531361898509) (lf 810731499300257808) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 7822284272944942678060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 828753601303609382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 211114890608736) (lf 101166076067876) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 711652314142883974) (lf 954873077803057168) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575901) (lf 123157382692916) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130534361642156102) (lf 8523620447) (lf 8523620447)) (node (lf 3473729) (lf 1071946878650023972) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044026257412) (lf 7822284261949826400280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 747672307484549128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 747672313524437000) (lf 7449944167) (lf 7449944167)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 1335312) (lf 1204357) (lf 1204357)) (node (lf 3825606695) (lf 7084261378811794538524) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 85221279006728) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 891787501600555016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 900827140743299136) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 918821190502891550) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698375) (lf 1044920335768289302) (lf 7449698375) (lf 7449698375)) (node (lf 16443662517) (lf 1062927584633159694) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 864777994168942608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 963865983540707374) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 138001057775664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326229) (lf 15570108464) (lf 3326229) (lf 3326229))) (node (node (lf 84122707067016) (lf 9371648634557661675544) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341871) (lf 7822320312737077985344) (lf 8523341871) (lf 8523341871)) (node (lf 15101313244) (lf 1130537662727225452) (lf 15101313244) (lf 15101313244)) (node (lf 3490127) (lf 828753599491670054) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 900805692213452828) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606016802824) (lf 7084333436405832597532) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 114912455614661) (lf 1062934733606715404) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930162339885) (lf 101164465455116) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112710479093899) (lf 13422362691) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622097) (lf 9371864810638310735902) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 13959299099) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310421719) (lf 135249863294996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339658901) (lf 810743593928343568) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 7822338317239982850094) (lf 499755) (lf 499755)) (node (lf 778267) (lf 10402922544) (lf 778267) (lf 778267)) (node (lf 3375401) (lf 135253084520516) (lf 3375401) (lf 3375401))) (node (node (lf 103914386137229) (lf 7527046284777389129752) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664571351088) (lf 112163608428616) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892547) (lf 8781289765007005958152) (lf 1892547) (lf 1892547)) (node (lf 3539297) (lf 891820483057057840) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 954849988058832926) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 105563585773596) (lf 59926403964965) (lf 59926403964965)) (node (lf 630859) (lf 1130512367651176462) (lf 630859) (lf 630859)) (node (lf 16040943791) (lf 7305739392490930634764) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 1144031966183538774) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 810742494550982700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 828752501791981604) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 8560027923010472411158) (lf 2056427) (lf 2056427))) (node (node (lf 30238650343447) (lf 105557411676176) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130531062973005892) (lf 1663131) (lf 1663131)) (node (lf 3359031) (lf 16375611508) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459926) (lf 7527082313574408159256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 123159664394326) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 134149546344456) (lf 15906709733) (lf 15906709733)) (node (lf 3342709) (lf 7674737355146901635140) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13356032135) (lf 918829992434565166) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 7895981169550786134046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323589) (lf 1130512368053829652) (lf 130306155323589) (lf 130306155323589)) (node (lf 15839592656) (lf 127552879132686) (lf 15839592656) (lf 15839592656))) (node (node (lf 26939175837705) (lf 918817891967762448) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 7527172396562072010796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 891803996086911014) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 129753378816036) (lf 3219847) (lf 3219847))) (node (node (lf 963857191877664902) (lf 13690830864) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953559221) (lf 954868679756480566) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 138001997889606) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 8560118002699601379364) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682631049378) (lf 9371810764144247308312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 137997836484616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 1044909887320358920) (lf 7986864231) (lf 7986864231)) (lf 3178881)))) (node (node (node (node (lf 1204359) (lf 139646432993296) (lf 1204359) (lf 1204359)) (node (lf 7046897703) (lf 7895918118056491204636) (lf 7046897703) (lf 7046897703)) (node (lf 7047028807) (lf 738675560435449868) (lf 7047028807) (lf 7047028807)) (node (lf 1908965) (lf 9076842994153359736840) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 1008911880586788928) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 7379562407478526738462) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879407054862) (lf 1130537656955863062) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 134705544077493) (lf 7305793436785970806798) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 10603446288) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 7379562416274619760686) (lf 3825655833) (lf 3825655833)) (node (lf 6510272597) (lf 138001997414448) (lf 6510272597) (lf 6510272597)) (node (lf 3391773) (lf 1048624) (lf 3391773) (lf 3391773))) (node (node (lf 101165338624136) (lf 711652307632373784) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114341567) (lf 7822338327135587500096) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 7231754255613330292744) (lf 876645) (lf 876645)) (node (lf 3277145) (lf 8560226090190170095654) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 95667980976156) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 698140415144149006) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639370194458083372) (lf 129751768203276) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 112711552835717) (lf 963882476215304259) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 9371909846634584522782) (lf 4362477585) (lf 4362477585)) (node (lf 15101206729) (lf 16846225512) (lf 15101206729) (lf 15101206729)) (node (lf 16577896633) (lf 81372450783252) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136316053) (lf 918829986595848208) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007679) (lf 117659421818926) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 936849887965347896) (lf 1810643) (lf 1810643)) (node (lf 3391789) (lf 129755660517446) (lf 3391789) (lf 3391789))) (node (node (lf 990895282651873428) (lf 9371720692151699734552) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953567420) (lf 8265105225299742343240) (lf 12953567420) (lf 12953567420)) (node (lf 1925283) (lf 675614714117668872) (lf 1925283) (lf 1925283)) (node (lf 3211625) (lf 1044943972181000240) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1130533258372415502) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 9076842996352382992396) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 15033983072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 7896017206044386557996) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1130512369127571492) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186097745982) (lf 891795194289455126) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 84023517546404981246148614) (lf 442384) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 7896107282434980642868) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1130538759554515012) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 864774695634255896) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413)) (node (lf 3342711) (lf 8560226107782356140102) (lf 3342711) (lf 3342711)))) (node (node (node (lf 40133852274697) (lf 13087653934) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189316623) (lf 783713200205316126) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1130531059751780372) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244958226898321416) (lf 1143997876691730448) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424767508503) (lf 112161729380396) (lf 65424767508503) (lf 65424767508503)) (node (lf 7986667591) (lf 1130517866820010022) (lf 7986667591) (lf 7986667591)) (node (lf 3449251) (lf 11140464678) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301653) (lf 14362001424) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 1144019866924613686) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1071971070926241872) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 891802894763343908) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 9371846792941266337816) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1130511267736879112) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 7305793433487435923464) (lf 16040927463) (lf 16040927463)) (lf 89620801110032)))) (node (node (node (node (lf 1335435) (lf 954846689523949592) (lf 1335435) (lf 1335435)) (node (lf 7046832165) (lf 774704901438930972) (lf 7046832165) (lf 7046832165)) (node (lf 44535120437257) (lf 85221546786828) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1098953084459974664) (lf 1925227) (lf 1925227))) (node (node (lf 24740957888523) (lf 918844280247222307) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 8265006123018195828766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448841) (lf 16845684774) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 8560181040999756775438) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 83418980840614172431630340) (lf 94561624227856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 105564793733166) (lf 4362543129) (lf 4362543129)) (node (lf 6510272537) (lf 138004279394352) (lf 6510272537) (lf 6510272537)) (node (lf 3522845) (lf 127555697705016) (lf 3522845) (lf 3522845))) (node (node (lf 1302683) (lf 7822131139562495524888) (lf 1302683) (lf 1302683)) (node (lf 1144019871287591070) (lf 8265096213702441074752) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 106994141370981130044981282) (lf 630578723212591112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490139) (lf 1098969577134391334) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 864776894657511452) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 747682759824424974) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 6789140486433576091660) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 963886874261880899) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 783720896786710572) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 16846274670) (lf 16309199059) (lf 16309199059)) (node (lf 135256306679992) (lf 10066722838) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136283269) (lf 1144009971319816208) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 918833285130797108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 3408175) (lf 135253889826896) (lf 3408175) (lf 3408175))) (node (node (lf 10551816850382935736334) (lf 7527055291976643887128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 581699) (lf 116561923440716) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 90169080578056) (lf 7852597349) (lf 7852597349)) (node (lf 3260781) (lf 114357799878704) (lf 3260781) (lf 3260781)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 9371864809538799108124) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 10403086356) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960209) (lf 6789077437138304417806) (lf 16040960209) (lf 16040960209))) (node (node (lf 95668115988614) (lf 702645106632753168) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025301) (lf 918828887084285996) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1107975678689460260) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555360443547838) (lf 8560181045397803286550) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 118208171548823) (lf 1008911876090232848) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150015983770) (lf 9371864822732938641460) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008927826794610844) (lf 1044943973456347206) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3350935) (lf 747687706687225892) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 10200989720) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 698140414741495816) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 747672308155727880) (lf 16443547813) (lf 16443547813)) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 12080144436) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 747682760361295894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16309182643) (lf 747675606690611214) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090457605734408) (lf 85765531074576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93694038668630720082395158) (lf 117659287601196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 1130533259983028262) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 1677893641) (lf 6346382606463792283672) (lf 1677893641) (lf 1677893641)) (node (lf 4362592311) (lf 13690830902) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1062977065811017832) (lf 14967038111) (lf 14967038111)) (node (lf 3260743) (lf 828753594659766310) (lf 3260743) (lf 3260743))) (node (node (lf 95668720124038) (lf 7896161310237346398232) (lf 95668720124038) (lf 95668720124038)) (node (lf 963880284776317062) (lf 1130517864806744072) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 9076680864566774104072) (lf 16577847527) (lf 16577847527)) (lf 98960543219728))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116553870237712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 123155503644696) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 1130534357481406472) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 8781541966586139164680) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 548918) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122137102) (lf 98966650126366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747527) (lf 891797948437413910) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 882783596853985294) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013723795) (lf 1144000075715018768) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 98967723868206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408145) (lf 13153894448) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462601) (lf 7822122132363240767512) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 1144031961552699446) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088922192) (lf 1130538761970434152) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3359055) (lf 7231952430489609371686) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 711654507528044572) (lf 872488965) (lf 872488965)) (node (lf 7046897713) (lf 94568469331996) (lf 7046897713) (lf 7046897713)) (node (lf 5436416009) (lf 936833944040112140) (lf 5436416009) (lf 5436416009)) (node (lf 16040943787) (lf 90169349013516) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 963880277192015939) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365777) (lf 109961766567966) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510223377) (lf 16845930564) (lf 6510223377) (lf 6510223377)) (node (lf 17114783975) (lf 107762072190996) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670547) (lf 1008900880973791248) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532881048) (lf 8265042160611307880494) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510157849) (lf 134150821412912) (lf 6510157849) (lf 6510157849)) (node (lf 3490079) (lf 127556503011396) (lf 3490079) (lf 3490079))) (node (node (lf 1279038238836817932) (lf 6641602569237720039448) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11806492703664705601592) (lf 123158187999296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 7231763262812585050120) (lf 1876131) (lf 1876131)) (node (lf 3473761) (lf 1098979471933243440) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 878307491057238046) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7527136358968959959068) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1130504671069667342) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735087) (lf 828739301008605196) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973579) (lf 14362632278) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864341) (lf 8264925065921484406828) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 747687700647411739) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 135249997512726) (lf 1040507) (lf 1040507))) (node (node (lf 7822230220957683957892) (lf 954862082686615568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 3391797) (lf 15838740588) (lf 3391797) (lf 3391797))) (node (node (lf 105014031999119) (lf 810731499434704920) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 117661971955796) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549)) (node (lf 3195253) (lf 7305793459875714990136) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 6420241643651337650206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 1130504671472320532) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723298000) (lf 107761669537806) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 26939175854089) (lf 83566507786256) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 8265006130714777223212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1130504672680280102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 211114890608704) (lf 108862657576996) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 7895918115861830975622) (lf 1008916274136809488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 139650057355316) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130537660177088582) (lf 6510338079) (lf 6510338079)) (node (lf 3506497) (lf 1098968476816900132) (lf 3506497) (lf 3506497))) (node (node (lf 99517413499013) (lf 7896071238244798824472) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 747682759421771784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 828737101985349640) (lf 7986815079) (lf 7986815079)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 548880) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 7379409283991684235292) (lf 3288653833) (lf 3288653833)) (node (lf 5436416071) (lf 698136016963354636) (lf 5436416071) (lf 5436416071)) (node (lf 1908967) (lf 8560226073697495678984) (lf 1908967) (lf 1908967))) (node (node (lf 9597722763) (lf 918839888039215168) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 954849988058726430) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449665551) (lf 1130531059885998102) (lf 7449665551) (lf 7449665551)) (node (lf 16443547861) (lf 78073915899918) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 900806791724777488) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1008901980485500974) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 107762541953072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 15838576688) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 6346391613663047041048) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341855) (lf 8265042170506912530496) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095056) (lf 5239505895649074839560) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539279) (lf 882796795020214310) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483134469) (lf 954848888547205148) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786848202760) (lf 7379481341585722294300) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 128106595147973) (lf 1130533258238197772) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860933164) (lf 108861046964236) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 112711552835723) (lf 13423370312) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 116558836432926) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 13959913552) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310323415) (lf 9933160468) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108525703317) (lf 95661135872016) (lf 117108525703317) (lf 117108525703317)) (node (lf 1007677) (lf 112161863598126) (lf 1007677) (lf 1007677)) (node (lf 614427) (lf 1130511270958104632) (lf 614427) (lf 614427)) (node (lf 3408169) (lf 13154385988) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304824) (lf 9371864833728054919240) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 639585922467348488) (lf 1892515) (lf 1892515)) (node (lf 3162467) (lf 1044942872669356080) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 963877533244899358) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 9371810766343270563868) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 936833944174329870) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 8707691942095406694412) (lf 17114718439) (lf 17114718439))) (node (node (lf 3154370575) (lf 15033172003) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 882795697320525860) (lf 7852433477) (lf 7852433477)) (node (lf 2089087) (lf 747680004737122326) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 109955995058192) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 9371810779537410097204) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1062957274601717828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408183) (lf 16509829238) (lf 3408183) (lf 3408183))) (node (node (lf 999903581552459918) (lf 7822230218754297856024) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943860034904130) (lf 9371954913417183887446) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 135249057988616) (lf 16443580645) (lf 16443580645)) (node (lf 3211639) (lf 8560181070686570725444) (lf 3211639) (lf 3211639)))) (node (node (node (lf 7305658333200028598407) (lf 1008901984982138926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 936833944576983060) (lf 114912724033677) (lf 114912724033677)) (node (lf 1990771) (lf 129751902421006) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 954846689523597328) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 8265042159511796252716) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151175) (lf 891803993939427366) (lf 5839151175) (lf 5839151175)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391))) (node (node (lf 963857191810515078) (lf 1144026463994478608) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 963875879145439286) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 1044949473161969744) (lf 1040479) (lf 1040479)) (node (lf 3195205) (lf 828752499980042276) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 7527172385566955733016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 74775381016584) (lf 7986798663) (lf 7986798663)) (lf 3211649)))) (node (node (node (node (lf 1335431) (lf 702645109250031640) (lf 1335431) (lf 1335431)) (node (lf 7046750217) (lf 86871887822876) (lf 7046750217) (lf 7046750217)) (node (lf 4899528713) (lf 747682759690207244) (lf 4899528713) (lf 4899528713)) (node (lf 15638241481) (lf 1044909888931430408) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 7527136360068471586846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879407022094) (lf 1130538756467507222) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1103514964915290292) (lf 7674728318260832927758) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29138736029701) (lf 1144001175226662928) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362543157) (lf 7527136368864564609070) (lf 4362543157) (lf 4362543157)) (node (lf 5839167561) (lf 114359611818032) (lf 5839167561) (lf 5839167561)) (node (lf 3440925) (lf 107764488110136) (lf 3440925) (lf 3440925))) (node (node (lf 237595) (lf 7084261376612771282968) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 112163071557696) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 7305541231908302716936) (lf 942181) (lf 942181)) (node (lf 3359067) (lf 936839990548758566) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 7084360458003596869660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1130485979371716622) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 135249326424076) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 123155906297886) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 15838961772) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577798329) (lf 7231952420594004721684) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339626117) (lf 954858784151683088) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 123156980039726) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1130517868027969592) (lf 1810635) (lf 1810635)) (node (lf 3440941) (lf 135253218738246) (lf 3440941) (lf 3440941))) (node (node (lf 990895282651873420) (lf 783709901670432792) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953567416) (lf 117661166649416) (lf 12953567416) (lf 12953567416)) (node (lf 1990819) (lf 7231799291609604079624) (lf 1990819) (lf 1990819)) (node (lf 3309929) (lf 1107994367903711280) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 9371846795140289593372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1071941932995690510) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 81373390077966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86871016292486) (lf 17046986878) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 1044925283906158628) (lf 134704470319301) (lf 134704470319301)) (node (lf 115457101795695841518534718) (lf 1044917583901753366) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 87421443301523) (lf 900825483422728208) (lf 87421443301523) (lf 87421443301523)) (node (lf 1400987) (lf 8265042163909842763828) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 936857584546742342) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 8560036937906308562980) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 900803493190090776) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 1130480481410842632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 7305649318299359805448) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 936857582734803014) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899086345) (lf 98966985687092) (lf 4899086345) (lf 4899086345)) (node (lf 61026184060967) (lf 7084333437505344225310) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1130537656821645332) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 738668407435853838) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389073414974177288) (lf 711654505045000208) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633258023) (lf 9371864818334892130348) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839052823) (lf 1044926383417786406) (lf 5839052823) (lf 5839052823)) (node (lf 3482023) (lf 101166210285606) (lf 3482023) (lf 3482023))) (node (node (lf 1677910037) (lf 15033171984) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 963880277192015926) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 1130537660848177232) (lf 17114603743) (lf 17114603743)) (node (lf 3342661) (lf 8781695104366632828964) (lf 3342661) (lf 3342661))) (node (node (lf 3691372583) (lf 7896125281440327368728) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497927) (lf 891797947497889800) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375)) (lf 86865915133968)))) (node (node (node (node (lf 1597579) (lf 963853888912908312) (lf 1597579) (lf 1597579)) (node (lf 3825508361) (lf 7084324429206577840156) (lf 3825508361) (lf 3825508361)) (node (lf 7047028805) (lf 137998104920076) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740152582149) (lf 918844280247222339) (lf 24740152582149) (lf 24740152582149)) (node (lf 1071961176664227982) (lf 105563719991326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 1269808) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 8560226076996030562318) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 86321931657363) (lf 864785690750451728) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 9371810776238875213870) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 129752774836272) (lf 5839069209) (lf 5839069209)) (node (lf 3359007) (lf 135252279214136) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 7895918115857467949080) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 78074452492296) (lf 1892581) (lf 1892581)) (node (lf 3539291) (lf 882806686598234160) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 783713201077731358) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 918820090991263772) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 1130494775464869902) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 747674507178983436) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453707914) (lf 963886881576763476) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 16510050422) (lf 14295916691) (lf 14295916691)) (node (lf 16510779576) (lf 101165136543766) (lf 16510779576) (lf 16510779576))) (node (node (lf 6641530511650192507012) (lf 98959670804496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 1008905279020384308) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130537659237564472) (lf 1827019) (lf 1827019)) (node (lf 3440943) (lf 13959692368) (lf 3440943) (lf 3440943))) (node (node (lf 10551960965571011592206) (lf 7822203197156533583896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 9371900864724097204300) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 91268592222216) (lf 7047258181) (lf 7047258181)) (node (lf 3309933) (lf 127551939608624) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208302727) (lf 878297596391964716) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 116558702215196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 738675560972320788) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 7674521152677973508110) (lf 16040927441) (lf 16040927441))) (node (node (lf 783713206178758790) (lf 711652306021711888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 11543167020) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 90170356400164) (lf 134704470204565) (lf 134704470204565)) (node (lf 1148555359906676926) (lf 9076843001849941131286) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118207768879239) (lf 12885426192) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 116560312827956) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130531063107223622) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 828752495148138532) (lf 3375425) (lf 3375425))) (node (node (lf 1466531) (lf 1143997876691976216) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 10402988040) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 6789149491433807593480) (lf 15369543845) (lf 15369543845)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (node (lf 91276186993368266130636814) (lf 95668115193886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 1130494776001740822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 6789149494732342476814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 864776894657298448) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 9371909854331165917228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 6641530511643681980440) (lf 3825410069) (lf 3825410069)) (node (lf 4362592303) (lf 1144026463994478646) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 1130533264412213352) (lf 17114587295) (lf 17114587295)) (node (lf 3293511) (lf 1044926379994775590) (lf 3293511) (lf 3293511))) (node (node (lf 126455515504802) (lf 116558433779736) (lf 126455515504802) (lf 126455515504802)) (node (lf 1035937878814244998) (lf 1044920334828765192) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 882780302345797640) (lf 16040911047) (lf 16040911047)) (lf 4496736272))))))
set_option maxRecDepth 524288 in
private def p30897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445288dc3c500d6141c20051198aae13923edc5f907ff0f1403083fe8f771f6c3dd51178b8e1354343510b84a6171422f910aa22b00ec043458f8aee163a3aac7e10eaa0cf2889c395076944461e285f9086e0ffa3e7c1db0f9d443e0c1808689d700ec04044e789ce14d427543eb87860faa886c559036511de1e1804508ed442e30f8630a21316b42d7802488ef11dc1f4447588ea11ac2a751078d4616e2882c05321f91f563ae87d48de31bc43ba46498da21922881c3bb00560f52847c185211d1de637487208edf1de43b751018056144287fc5fb212143f61de85ef09ea0fca87dc39b0afe073287cd0570ef543de3bf90f58c1a1e843db45118776171c26783d483cb0f1421881e48a1f143c29e8510a0cb01b483250f389761432878c4d107a9403e1e1900ea1df17bc27f83f2a1db00e486b50eb8dba1962874c00d001205920b3c00902cd0fee1e283fa85db019c1ff42e985da0d0417450558aa2162e2ba858a8f9f01b482a47b182ba15f4286469f825e1564272459d8b3a1a7c3d887db0f9d439e5a6816d86c20d8c56b416982da00540b450e583b2010c0f550e386360c3418b89d4a1c3040409f50df896a164280dc01b015a406a39cc7c50e71437611a828483e7177c0f944d989b2153a805c2850d8e402a86dc1010289436604780d8a1af023c05e50d5a06a0d7433d82c0a193049c86450d3878615442a983ec8b270d2c1da45918b2614cc2c850d18afa1422867c301219b1f943a8c7d70ea1432e1e185db07da156426f83aca19315641d650c784d209c411d80ba836f066c0db50c5811e02ea861c7c70ef543063da87c78fb61f1a85fc08f01ad0b4e169813ea17b077411d8024a1770e441d750b9802e16e285bc3bd00b20fca3e4c7c30f911f660ed86010b711de63ed86fe8dfb1de43ec86fc83cb00fc1f5402f83a600bc2e081e4a16b0dfc1d243d387760f4a859c7d90ef142c685890b31dfa081477550b3843a084477050b19dc63c341058ef4a15f14ec2a6847aa15b017404148f191e2239c0a988de8cef1b2c33b50ab877616fc20d83d28cef19dc2a750a9a15203c40718e6aa153387c0758e30a14f113423150a582ba15f40e840c38afe0e6c36f40bf817e002c06150a3895a03e2850c55707b211ea84fc199070e05340e0509d83320e2c06781c2a137186c258866c8deb161c1d486ed8f521eac3b341cd833a07321dcc5770d920e5436f41498dea1c8a0a1c143001a05221dbc1d9007a177416d81f081170ee419f83b68113022c00480888dd701241f340238986008c00a850d0a16180c1ff4007800e1bb437550998c4a1152201c06b0805425e36486a30dba14f433f507b8b0e1b54388c7df0f4500163eb871080030014000907a88070f142838603080542561cc86e0a12717441f2509183b6080226dc4d709b6153a3cac6930d811bbe37787950a51423e080816a8dc31b24370508d878607640258024a11712ec2a75089885e41f2843c23904cd1f063ec87c08de31bc43e54c5798b2315c2a750858e561ed2841c5df00960fa2840c7a10ee91cae3ed872aa0ff10cc83ec5f920e91c3626889f08de71bcc38640978342025a83dc52920960f5283cc7c30f2941de04a80d687fb0f141fe5075878a0ffa837c5ff0c0e0a62832c3c520dd1bee39485870df61eb238fd0650e3d41ce24990718dee1c92804c7a30b0d1e2e804878a84071b2410186010c0a1b82837c60707fd41b63028200a0d7076c1015069820205927f7c5551fdd419e1bb81b4a0cb1f843d150638272049c0124133824604cc012506184720a720dac5590369417e2ab84e2a0bb0f14201505b878a181c20150538336414a82cc1db0c0e080a3e8c37107691dc625d84e88e071dc43e88702a0a3066c82847878fc21e1a82bc7db0edd415630382008f231ba43d246f78dee1e2a39ac7dd0e691bd637a8790a0a7156c828c371036d413e1b79032a09b14a4825c76f0fb61e4a7f8c55b1fe141263a487d70e2d411e0ae81928db71b2436d5045833a068406b504383c62d62820c239053140fe04c862b206540f60398dc0a07704f41f184eaa0730dbc1d74ff7863e3fda81bc0b3036d40d60ee81df06b940ce11c826ca063016c042800b01ad404e1be90128e671bdc38480f88e2b1d84374c7dd0e2908de3748733046d40be1b98266a05b0d8c57841cf81a6073a815c7610e8f1f743a35029816a079c1375027878a17fc03583fea04b0d9452a502384720dcc1ae502186ea407e09683aca03b033c487501b836e06cc1ba8144a0330dfc1be8b0aa02f0a1419b8300a02b07dc77a501385720c02808c1350329403e2ed83ea81bb032473240db81b6004c06e500d8fd60e943b4c6fb0ed11d1637d87448f5f1ba43d7859ca017401436a50098f8a1f9a803c285200b1f9c3a0c7c50e811cee3f0873aa00704040125001833a073a7ffc4bb09c93ff63af8ffb8fc21c7a7fcc7e90e4f1eac39347df8fc21f7a7fbc36d075d3fd61d48ff38fbe1f843af4ff1833602dc7f7c377036d3fb61bf8365032e0a941d480a10ece06ac37cc6f90e353fae0cb80a103563fa607c8fe78e2a1f743834fe58ac6161a0dac19b025e06d21d6c19b03690eae1d6832907553f8e0cb836503513f860cc8567070207027efc44f08f13f76189837d07553f6e31483570a9d) (ReplayFast.packedGroup 6 0x47d61c186d2a3e707ec14c51f18a7e11fa8f7c5d707d547b609a84e4a3d71d4439151e98bb60fa28f3c60103fd479632983990532478e032829ca3c312fc08651df84123dfa8eec26d04ce17640f851db86de46da8ecc4bb0a15475e0fb82fea3ab113424a51d3826a0b9a8e8c0650049473e192808aa39b41c424a4759857207dc3ac87410501472e30183fa89fb033c2b886c70c8e12543c4878f0dee1d6c39487e7038a13f436b51c98ade11348e051c78c8e1b528e2c57102a60fc483981c4a387044c0d451c18daa1e2c24a51bf85d60d4413451bd813206928ddc13b075946e6190808aa36f0e441da51b58d3a1b4a8d9c2b90ea946c62ba858ca35f46a423151ad8aa216328d5c1f505311d163a2878ea3531e0c38c51a78c060ffa8d2c5dd03d9468e22a854ea343139427080492075467e02381eaa33b174c0f6519b8aaa41428ccc06b07f9428e05280c9054e070c85191978e121c928cac8e3019e237a8c9c5d3232300f40f7510d886e4432801c0632005040e08182c0a31f0a143a08758a31b019c8974b7789aa2dda7bbc0651eed462e02181eea307177c8c1517d808e45f28c4c57d20014386034909085bf011c16f81eb06ee43828c3c0470bba0b840f85185808a0f9a313c5df00960fb21e3c091078d09163138244a307012c1f551818ba210e43e244df8092137a3e2c0450f8945fe3c1879a885f1744217517d8ba645ee16c81f0a11301b4844517980d641f28bac5f922e945de2278628a2eb10cc176442f885e0fa237ec6fd00f545ce2ee81f0a2e314cc286516f86e640ca8b6c159021945ae02e8187010d45a602f90fea2cf174c0f7516589a20f528b1c69309cd45862ef81f0a2bf0d2c136515d807e10ec04251258bbe07ba377c3f309ee0236377877c805b03fc046802d2249456e02e8187010144961de912507e5452e01e81eaa223018421b8084a0b70184888500f807e10f40424483825a0dd42ad83ac88fb11f429b84829fb719043334f7785263f6a1f9c05707e51c0e3818e609ecb09042dc4703a2963b9c381805f20b53d861c983b48e071c0c7304f598d261382381d14b1eb102a62e2808d0062094c054870307a53d667748f611eaa01847ac4f61a01e456c7748f6100c2122c7bb905d042217fc7b2515b886e3b9a8acc5bf0c1916ee2dd860ca2af0b7427051558f6a18328a9c5ff20b945461cd914f8afe40027acc48b20ba17fc7ac4f77891641742ff8f76a29b04a408650ab806242aa8a5c4891dd12dde2e383d4954b2a2c552814d16ed2a2e0a8814f1515452627c8f68a28f00fc8a2c5d107d1450e1b883aca2830e4c0e4513f857a04327b6c05f01093d5e7ab8f6d1ea608447af513d89c6151423d500fa01e3982853c5790395403e89b90a71dd1137e26f900ea26f01841fe510d80c21f82878c57f03a143be228809699ab334466a854e9ec33dcc7aa82111ec142ae22d90aa8ceb1b1433a86c2a14f1224773503b8bae0fa281bc5792001404e2aa81b29fd714f42724f579fd63d8c1068f569fd708541138f509fb7180483544018c0e10023f0c5f908011f7602d90748faf0dac7f5420383b6080a3e9c6cd1fb51f161e191368f870ef487742d382060b4a3d5c49f214d1ea62ab903a8353065c0d441bd833206f20e1c19903851e862ad90368357065c0d541a5832e06920d3c197034d0f3e1dd83ce87a30eec1e843d787760f5a3cfc30b202507160cc81c4838306640e041bf833206fa0e7c397039d1b5e36386d68da71b1c36946d58d8e1b523b5c41f21e11ca63b587288e3b1dac38e470b8ed61c2a3ccc7ab0f311e363d587a88ebb1eac3c647018eba1c023bfc7a10efd1e0e3e287828e631f1439847098f8a1c223a4c7d70e911d6e3ee875a8eaf1f743ab47818fba1e023cbc7e10f2d1d363f0874c8f3b1f0c3e945318f3e14c23cdc79b0a611e5e3cb85308f331e74298475b8f3214c219ec75b06791d663ac833c8eaf1d5c19e510583364432852c41722090bb61e282ec83e707640f95099833a42921e3c3c7213142762b8909c8dd70f0c3755039872240e2849c3c321253fbe0cd8fee821b067c086467f8d9619fa122c1dd04891b6636486d88dbb1b2436e46df8d921b7a0ffc1db03fd11561e384548363066c0d841b3833606ca0dcc19b037107c60ec81f083db07640f641ef83b207ba0fec1db03f90f9e1e183e687db0f0c1f646298d9a18a2200c3c508010b060ef82c0898b0f2426241eb83b207aa0e5c19d039507460ce81d0839306740e443e987860fa21f2c3c307c944ee034906ca237180c88d513980d243fa061c6c9018541660369058a1070f0c841513788de0fa23bac157004909c62df877521e109ae135834304e1412e21890748a571444825852aa26b018482e50f1806a43c2899c13f003602e2898c061225f17fc83a44778bae11da38dc71b067a1eac3ad512d80be08060ed8601040144ae02f906ca25314d428450f588a211fa0aac2fb02a91dd687a8774a12b05ac00d80d8a0f716f430647d58af64252387c56520f505560aa86a10faa1c3a893c08100160362892c0070ef5448e0ed860503fd406e2ad901aa0db076c83650f1877616fc87851218e2a0e8a1f9c3bd07e51376036905a89b3137426c43d587760f521f9c4f707e5447e048854ea23b019c82e51158312)) (q (ReplayFast.packedGroup 6 0x11b41f44c0f878a344c1e18d0f0a8614ec2a486b90d6e349c2708d2b0a12133c27a88be97e7067c0d09108907320e46894bd58da22eba432c5a90c8520ee330845c9073345c2448c4088bb117464f447f81e2116c491445d996e20e41a2835704da153429d854910ca117423f8253107600fc01d848109c62f546088bf3181e10fc10e8d4a9823094c22f8af312461344071904518652f562a4853b007e00ec271854d090211fc1298c1108be2bcc2688bd5225e31aa608c03f04a62fcc9328c0f9a9249a4078892297ab153429d83cb08121204576483b88ba2f7a23fc54d0a762f5401f803d007612046168c15043a30a432f92691822308429d854909c61344579445d9826219441c834506ae09b4607845d08fe20ec1148c511a3e0a4c1078cf6907708a441d8d4b0096312610d8cd6907703b420680a888ff11fc1148d5a88ff03b42a6853b0bfe41d4202842d090211fc82282531892117c491447f81da02a441d445d981e11fc22e82291add11fe2a6853b08fe03b4129834506ae09b44914c0f981e01c45f3825310720d141ab826d0a9a067c29d85490342423402385d30902089466c925d09d2083c6748c611a06117c26a8af299b3083c6724c0f981e2192054c45f0151303e2fa909087a71efc84083d290cb06840ce8357069a219406b829c97e72fcc025803f17c52fce5f9803d199d21964328c99181e21945f3821b043a41ac2fd8bfe981f304c29d854d107200fc240834506ae09b44328cbb185a00fc66c8ccf08be2b0413b8c0f1991336601f821d040a362422f8d4b19b233a26c4cac10556248a67dc0df18ad21964328cba99b317ec83548658a7615340d0819f211a120441c803d068a0d5c136886517aa083c60b906b0bf608a4614486583420674129886508be2b0460780df1ae5303e5608543069a41ac30286e10c8e2bda432cbf3041e33a483585fb107708a46a54839868a0d5c1368d4f10720d141ab826d033e0d340d08865181e30b441d829903b621a4012483b985a067c0d092611076362413b8cfb03b600942d6906a907749840d0819d01be067c0d08d7303b600941e1883a985b336492f8c2c981f219441c834506ae09b42a6819f069a14ec0d08481078600940ed82991a3e35cc9308cd9181e30b266cc24f04a633626b9cd7304f209d467f4d738a9a150c29d8549187a09dc62b4d1f8342067406f486590720d141ab826d0a9a067c1a6853b0342067468f8c1d1a46332c432825509020f0c01281db05323384930827d01be310241cc34506ae09b42a6819f0a76068441c8d1f183a35cc665886508fe12041e1802503b63384105865f1a3521966658255033e0684432845d08be345c68783c3004a076c2d38ce107d210ec6bec20917d535ce1a2835704da353a607cc17181e305413a825124c1353e0cf81a124dd20e66b9834506ae09b40cf81a110720944129926f182920e66b9834506ae09b46a7854d0a7635f42409045107149be0f781d90b4a0092936c381074d21960cf81a110c621940125269a4d2117422c8c20a4d3309c22f8d4890730d5c0cf834d0342067414b92611076009441c926910c520ee0ce8865107649a60678c4908be303a6bec34506ae09b46a7819f034242346be9267a4c610f45f3d267040a086c5f352679992083c5f15263a4c608741088cc8a4c7335c1028cf69afb0d141ab826d0342067c1e180250b4e353c2a6853b07d211fc6be821d040a197c67b4d7d8342067c8468c989ae70d141ab826d1a9e067c0d08cfb1ae600940ec8d7c9ae70d141ab826d1a9e33ec6b98d7d840a33626b9c5a503dd353e2a6819f0a7606840ed8025078616942409263185a353c0f78cd89a9f0f0c6a7824f10ca116c6b9821d0cbe35f2931c53b0a9a0f0c240926304a22194933926924d7087461452698a7615341e1848104a221949338c2108b2197c61352678786117c22e8d4924cb087432f8d4aa4c716941e1926304a6219422f81ef199d498e0f78c14a4c3067c0d0885f10ba009292fc2511829023627a808d21f9497616d81eca4b7029c0d552598c6e18f42dc51a9893e029c0d591a908c9495e2eb85d509c149563a88762a4a71b34312854ea4a3156404a808f0a9e0d1c0db5163827a458a927c16102c60092926c5650d8e065c3ad524b8976138a924c2b100e603f2805c235019a402a923c57d02ba072a922c57d02ba0732805c2a7071a191c8055243894e158c920d237247f1e442c3523d856201dc07e523b8c220fd42205239816606e212fc5450a7e143212dc25f065a096a91bc36b014206aa91ac5650ace2a827e9cfd31c1e10347ea523387320a7e354857b0db90a6e14f834b053548c60979104a42f0dd490b522f89721e5a916c653244d48ae09784e2a453057c0c9522787321b7a912c5552041488e3238284a00f191c80386d6a4430e4414c521f823e130c086521d8722480e1929202a42715cc1c7869d2425486e03281fca4330e3c2b986d4a42f04b40d84745850a1d1424a521587223fda909c1530dae3fe40e252118e860a12907c321076548362ec81eca4171b1c5dd47438e4e1d0a904c1f704fd163e25985530b1d481e2a891b0a40b0cdc166520386e20eca900c73b050947fe1c486d2a3fb126c2c551fb8aee163239bc7490e6d11962268464a3f318fc8fbc6390b71) (ReplayFast.packedGroup 6 0x349c33f83bd09fe19c42e4826488bb17ec0ed8c0f24c109962ce88cd0c3a16e2088cbe719c235f466540578de2445a026c183010100b62ec826503dd00a60168c9b00be00a464f802708ba1bf2016c0291946083464f40298a86152401681710312061c2a6802903b641b45ff850d21fe0134200811118f232a462e8ca5197e015c8ab404d80fe2fcc8484029805a061c2a18549009a00a4932910c8053153402683c5005211fa026c54d208a00b443681870a8615242858357069a1adc32d804c8a9b00b40c3805b00be018443685430a92142c1ab834d0fba1adc026c2a1009a30842a68c4b1ad2358c13e82fb09f22c322a6c34d0a861b8465d848f18b613dc17d8b0d0c8e2e1a026cc35009a321a016c02d0e06016c02f806100ba31f46408c35190e08442a64703805a067c0ce816518f11176132845c8a9b32343ee804d891e3242016c02d001200e4013402d809a00b42a6808100b6017c030847f1072052c2a185490a1630cc61882050e0520e63ee806100b620e22a6c04d005a22740438bff03b6153244ec14b0a86152402d805f00c211fc3ee86b70a261c0c41c820519e6227461e48399a2e2274620447fa4c611fa2a6c43d24ce11fe68d8cd919c1013601685d9076e07c40f782d904ca009c02f804d10da14ec2a4843d09ca47ba026c265004e016c030834d06ae017c14b83d105b20edc0cd853b0a9213a402688390fba35cc47c893711c6153423f4839804e017c436404d804e016c0308838805b00ac0a585430a7615240448081080a10fc21a804d00b6017c2858c3309c630c462785d903de09940168d4b18e627f46ad402d83aa17ac1088c41183a344c0168c62989f152429d84e30a86052c2858c4f18ae27f46ad820b19a1315e667820b1a95313e639820b18bd30c62a4853b09c6150c0a5850b19da33a463089fd89ee13440bb89fc985343a48ad4c279236029c4a241a186ae0d140cd81a1017602fc0218268984700e40424029833e06840144c17a27217ec2a1854900da41b4286905c982b0b642724c118ae6070a5fbcd2d041e34225bdcd23041e33fa459cffd074d15362a6889d891612246b1454d8a9a150c29d8549189e315c2438c4a90db327c65982111935217642e8ce1045233da42ec20f042e346a41dcb2b17260aa467081f716f520a61128ce48fbb005c00c85f524c11dbe354850887a3009c64f8c1301c603b461c805b17bd04461e8841f02210f466a184151a9504462048d5a8057175c01f843b1821009e0138111007a00ac1e88c9e822300ac64f821117e6424464d402b996620ec0888201005511fe26381151a0631ba1e8c21d193100ae65780270222076c0cf81a1005600f401283c50edd00ae64f802702220f44015854d0a76076c5ff847b06ae0d14133882908fe352c10e8cce8057091c22e802b0fb9117601e8d4e805700ac3e7845c905349ac60a402b87de00ac127848719b51f76613824f1dd10f461ab834d022217ec013906b053a0f443b7ccaf1952121c65d46fd9932086465143d1886e1f72088c3d1022111762a685430a761524611824f19a904460888c9f08ba1bf464f876f069a0d5c14b889d068a04441338027033622cc2d7885d1052093c0538cd110da412c85748b3993e2274088802717fe2fdc20292630a9a150c29d854920fa22ca5ffc19f03420f0c01f802497ef327c3b78357113a0d140888267004e15342a1853b0a9211ec9318bf7086e22ce4598cec97ef498c2a685430a76152483e8cc91167081466a476f82221dbc64f489d87a232bc2448c388edf305c1028c1487a30d5c088845d193e0d3468f83d105311bf66b983d18cb6498a088ccaf0342067c846854d0a7611ec0138c9f182606840cf81d9007a00948468ca50a76152422d8c9b042208346598ca322fa138c62e84d1116500a60ec803d0049009e1ab834d0342067492f92690222355c3b78d75004e0a6406f848f189d009e92f811117f649a46ab8029193e343c6c4802700a6067c0d0821b044a3ba469a908d22fa44e48368d4918de322c6bc840d0df900ae1e88c228053067c0d08029211a00aa088c11124d22fdc3b7848718091dbe64f845d1b12497c934865b004d0f462438c308223327c92f8d8924d2009c088820f21fe33b2088d25f193e3624934802708ba43fc24384890cb615341ab8543069a14ec2a481a1033a0a6467d409d844a34c2013c54d033e066c29d81a1033a30a45ff8d6f1ab6009c6878413077a014c937876f049e335c0ec908d08f611146a58a51113a228404e8025008e31cc08886ff00f605c40b9925c8223415c003811107a11dbe6148bff1ade356c687926f00a6104c013854d033e066c29d81a10436335c0ec908d08f611146a58a5115da2284012804703ce31cc5a88113023601ec3b783d0a4df067c0d0845b1a96423462452699b1232cc30d907ca4cb1adc28652618b9a0d4c2a486230b721ae435b867e999333cc6748cc908b6093c576525f9b1220ec659525da1d23232610ccff19da123c61e402b804e00ac610515789a20232666c21b044a3332884c4170842350a014c029004e30526c4cc9f04522f7a687c0f301da309a681c19f0336011c0a04cd98416332a635c3c3078a111a619c19f033614ec2a4814122ae04fa3e1c5d718211bf63e181730df930b60f382669823))) (q (q (ReplayFast.packedGroup 6 0x471630c8da4a12f034c84b51c3826e48e28ddc1f71d0a486c7be4cd981920e2c66c51b581b639928d4c1f71ded459639c8718a2af449490b5147a3ae0cdc13f513589623f6a886c1e7218934c6061839b0afe44346985125a002023c68b475d8eba1d9a698c64f0c960dcc1cd857f033a400468b8d31011e445e1b9863f03d209ba886d0012213024c68b5107824a04dc01251018e2a0ea2878c3d908f942e67fe81c2a15f1f743538653073208e46b44203840601948a750a99ff6427265dc23519750f6e1ed8d049aaf0d441a183571aad428e1a8834305c9425e0688024a12b0484012501d857e19fa02bc05716ed406e17282e7008e07ba805c3111e093d9615f868d212d1f5635487d49d030af40124e6188b23cfa6d2c6910d7936861b99023206a0afc2dc4cb38aae0f6465984e09b1307dc73e4d818c2e19b26bed09d071648426bcc55b037135d604c81b89ae704d464d4d6f824a00926b4c2991a960a726b1cf3b1dd2082c77d4d5b9cc639841058e6c9aaf40d47b2835c9a9f0ab41598ac6961f0dfc5874d4b80ca42426a4c61b0cc9350e22f8e869a8342a47158f0b01ca399269dc61b0cd52c3e1be8b0e9a6b03bc7154d318d9215fc1cd90011a2e40d400f80930b7234b615f835c9a570f0c1e284409a4f03240e14d2387ba1a542f04d1f847a16e253ec0db14f933de1b98cf694fb399406680cb14f9346e459909e9a2f0734800806301b1344e7fe83a29a1f15fc1cd89fd039a400435480632129342e00d816a9a1337046818ef49a0b112c89a84409a07017c0fe4cff87b211e267dc0cb0ae2070a67bc26919e70b441ae4ced8afe0e6c3704ce9827606e2672c6570b7133860668cdf894203ea607c559181d1196250846499bb08f48bb4cdb8ed20e9a66cc56d0385335e3b086e9105133561bb80b704d933460629000999f03240a681bc999b19548bb4ccb8ca61992664c23d0c5132ee0668284988b0dd46224cb782a615b40e04cb38a8a11e2657c13509cd32a61898f04994b02640db4ca3863a3c1264dc3d909cd326618e83aa99230a14646c73b0ebd322e63c8664990f0dd41d64c7d86e631f2640c4a118f531f60f4823904d131ee052924898f3193432885b898e70e1c8e24c6f8716428a387c6c70e1d0476019811c98c710fc7b6411188420442630c19b24a1317e1b591a898bb002c80d4beb8ab22faa62dc4bb2455315e24f846498a315bc80540a981c602a2627c369238508de01a916483af075c11b4c4b86d6496a605c573181530161c48c048dfb018437e4c49884244025bbc03516ed31162ac91ba98830e4c81b47a183361e820e7c19d039d30f61b881b4986b012c8924c33887a451a200c06d080107ce02581f298430e3c7fd87df184130c61c99244984315cc60581c10d32052c2864c1da40a095a60bd12124b5304e2bc858c88ef420c23b8266981f0eb40db808f20c5303609c81b898170e3c3694c058ad646d25ffc55317ef12cc2c44bf386c60acc1d14bef8ae63fec3ef81c105ea1b4a5f5c13b17cf1a4c2724be3829a3f825eec65301852f3e18883aa976b070c8cb80fa970f15b40a781c096f71c4436949fd8afe0e6c36e48fb889a14c244ec69323d921b6376858690bb0a6414e808f23a120ee35486be90730e545c84829814606aa3eec3990ca61b6a3e1c5710dba1b641bd8645239a070a386c6a7220d0cc61cd857f01861b743279106860b0e6c87842ef866e0df41d182ef04fd0c0e182833106051c0e2b89073037d047626982c902391bf621a8c228c3b10f43ed45cb806e172c1ea45cd80ba04040c1816a8b3b16742e68229042e39f22e6ce8b041e3a022cecda31b4a08446d5454d9b4608146d0453b9cee39f41048da488ff304c0708c3888bb40744994265803242e20e9c4390f8504460be870c813b0274472811511f5027608d811911b900a62369082804f32dc04e802910ba0444016802700da02740148111005a009c42e806503a608a46288d5b091e12246c0865d1add074e04e802910ba0444016802700ca344c620848f0912348c32e8d168223044468d8223199504461148c48805300a45ef409d8cb600a45ef81d3013a348c1128d3a813b00a4088802d17be074c013826500da0274032848f08b9027604e8d1288bb31141128c4083a71adc088802d004e00a45ef81d31a5608941078d411a0a1f742fd847e86a70c8c0b441d383a60d342a185f50dc204442e6802d004e00240f8802917be17ec13282db22fa17d45bd8357069a0a642fc853b0a92184c19084e523de2fdc88486d11075074e088802d004e00248b385cd03e200640ec83530a92117416d81d288ff0d5c1a68065053a07fa22ec5cd022200b4013800903e200640148bdf03b20d5c1a683530a92099403281ff053a188c2dc868d0cfd0996132882919c1099610782131a15074e33f91f6805b010c0164111805204440e98beb17c644e4014821917de30345ee8543069a14ec2a486b70a1a302c36e84f90cc2196c5fd8589180a16143688bce83a700a408885430a92074c6658ccd227231ec35b850d19ba13e466f85430a76198430d8ee90b12109c2c28bb483a7087c10d8d0b08ba074c1ab834d2246478c83641d3869a150c22e86df1a5a348c89c8c8103a617ec0ed85cd06a615246958c170d7217b43688d130a26) (ReplayFast.packedGroup 6 0x4bee25d855707b2138297ccffb25e90be63ef82f90c8a486217cc6c7070e06647fd87df18220be4062875504660a7297bc20100d20a5a97ac38719f5302e2ab8ffe85f30e242b98c0b05f20702696c6cb1a594bce020804305d1080614e8201052d422e2ab908aa5db372c6df820b1b7934261cd9124958f002406c424581260912137c02f158e09bc68492db80e6281a684d2791a11470e9568039002602e28c5c55b06ea470a137c32304dd35be261854e991b0d8c1d44c5d988a0dd40cd855b09061e8462e8d6f190d2c3e349855925d929f6978918b05c509be045826f20164b6c0178ae714fa030c3228b0f191a281a978c2e30bba0b9a53ec08b005e2b9c53e52db97a62cdc1c6802f01162b9c96d8ba7140e191c646c31d19194bbe1c680cd0c8e15bc250844d0e89353e9758d2695cf353c5738b1aa5db04ec7ff52eb8e4e0cf2974c2e50bb2406a803c56f200d4b9e04c9052a5cb1c8c0028180a5c71fa436b4ae7855a0a9c573425da2ca0972031c06302c94b8611a8256a5bf15f40e852dd8c361b1296dd00b174d488e1c680cd24454b661c9900098fb0e2c7fd873b03860a142af8c7ca5af12843eb46f98df21fa296ad16504ad3dfe1108f7e87670e541d951778c9645da969c5470a72138a802d0051b863bdc10b8f1c958f0aac1588ac6a5a312847b146bd8c0a1af28efc715074d3d8e06680f89bbb37747b191df1bd937766ee821704463d428e0c56f23814b3e1b292cd822a06a2965c05b00be0a5a964c2b505562c6a168cdef1f0a08247b5426386e60b441314ddd9ba6082c6ee52c787da189c962c04504cd08be1b981e7045d4b0e2be816303a14b0600981fc834f028c0d352bf8a7e02ac04b4de1841a378280ec4c10d4a1a3480e5265871e15cc9329218a57b3c0c1798f20a1c343846a581c8a577102c70052b99bde016c74752b7855607dc6ee426384c60d7295ac1511d8d4ace0e68063200104de1b98137016206c2958c081255a00ec0d852af8a7a0732956c03901012fc69558bf1044e3002955cbed1a1a08ac68e52a18072020a8f9c07303ee36fa86cc05b21b1449e874805d010142162b6838f180a054c9325005a00a08541098dcaa00b3bf41158dbe99ef1d343894ccf80b6449a651c38d1945087e7c68de5043e3d72651c6470ade1cac80286d698fb191436f469b80ba05aa017c02f174e0c8434d47ef8e1203ea396d1e722461b6a1d7c393075d1b9602f9090860f47ac183469b805e09be0458ba6805f402c503802f04de0ad418e8a0700e62e24782869b156e37040a68c291d791a6e503807311aa234411c819b06e60e5c34d826704d2026405b862b1786128407e87070f02119234dc2810472079c16890230d961b345f68c790b7247cc04045c1872e408a140c63f18f908be0588266805f402c67b8b37055a0dfc503831d0dca49e45c487ef07460cb41958a0700e60a04396822d045e1c1412382c30e561cfc3a882ff0d36170406692a101ea1834842802e85031cec3a682810da20bfa3f7d279166e0dfc156875f0e761cae3238ca28dcb091c1618bd30dca1fbc3958b37019a281c0399279199e1c1439680f5045e00bc1164cf7a016281c18e8b3706fe0ab41d5875f0fbe333c5e991c7166d333e39d8ffb166e49e467b8ccea55305341804ce98ab233a2953c573213d4a9600481fca547448c82c81fd00d2143a950c0cd1a63129407d4cf781861914651c0cd050d09be15a826e993f0df418983a684df34c41c1900b04de08e46508c9f140e298c5c4836506263c141d187610dd220a45e1864100e645bc67b8dc1016a0e5c8ad8ab7029a3af2137cca3061234c41c1900b06e6281c46888d514c62cdc5c4836507461d7c3b087651ff61d3437487090e62333c4148bc30c8249e4039822d03c24a945e6857d25420d2c1378099015e02d407a924f25454a960a8869d06054a8e06281caa5431d3439d9001039a03140a5827f253f0cdc17e4ca3a016328c5034ca999522e22698cbd3215e34c453e42038afe0e6c1014ccf940e2cdc55b8ccf17114a7615e810105c549e693c8b88a02f15fc06189fd039a400432286990296031480b46358d32302a319d1210349165631a85950c654a6e3228fdaa5330cb41d151778c6e45da94bc693026a0ba294ac7550e2648da805c2b50646402c5c452938bfa1ac2948cbdd156d4a3e3af831117e54a3606287d6a5170c441d152898c8209aa198c0c30c960cc2943ccfb250b032c3995283a20220a2940c779105149fe0508e2aa4fb043c0d44cbb869609ba646cb01197632345f9527b86ca20a265dcb3719762c0293cc1f7166d471e2b791c6a4ef0e6c2bf9156a4eb016c031818ca4e7336c3f552718f9e143a937c15f07ee143a935c75f24d33fec67d447388e61992933c38119f549967fc81c0a4c7460c29a85450901498637482b324bf1d841d4525d83be3a0280fc373072e485c80f80ab016214cc29c81cf23a200928f8c53323e1496e366823d06b949461b981e90d220b92693c5731a4d48e630d86c08eeb056c3ba521180b602126bcc0b71af1478e04c91e29cff07dc73f514f873603148a7520583d21a4417447338e661c928f0c15723c1451e3a6873b03ee0c448a351f780ee12945da51ef89761a7a8f6c38b0385478e1ba812d1af147460cf82bd2045)) (q (ReplayFast.packedGroup 6 0x279428e8b9a93cf148c28a89e6a80350044ff851d178d5006291851514054ffe1b582af182d4f6e46f8523122534d69ed8d34a7fb0dd492e82e705ca07648834909921223dc62589109417028c50553fb8ace1bec0df53f987d2003c2dc514d857a45329fbc5a70b6a190a9fac5d9232145b615e916c90cb167c43253f3986a13a29ecc2d927b14fc634280e701d637229f7c909055e4f32170cc3509c60b8427053eda7da0ad41558b14a7db255c1548932a7d72dcc65b8ba4a12b010484a53e98dd2312a8dfc373237d4f9e2eb83e4a7cb0c241d353e381ce038c6c940ef86ca0d8c51340e181de4f8c71880e11b914f8e07280e91b254f8603093df807a02129eec71f038103be7358e1f01de367a342ce650d0a3c2a508c0a501422842679c03d24210b5616a8cf2a77f4f4c9df53dba7b638c40768dc8a7b703c40798d929a6b3c2c69a8dc0a78f081c7714abfa78e2afa9ecd08305b6139a9ebc37503363a0681a8e8106b94f563c68586a77f29a453b82a712192afe9df8abf056224c29e3c2b5278d242e48582b527a9242e48582a912194f561558a76a7a74f4c53382ad12114f4e15282b312154f462b38381279f161c38f81c2a79b29a4158890ca7970dfc6468a70a79312bc2568b20a3af0e148eb52b780ee4ada9e3c2a9055e24629e2c52312c94f0e1b18928a7830ab415989a49a17004c68553bf85560a8c48f53bd802a00240a341c58ada054c0e253058d164c129ddcc4b0e2a323255cc38307022ae206ac19d01aa07429dccc35241a439423e531d8572044c98e93b904124e5298ec2b906d2044c953931d05954ee61c7814d25fe4a9a9bdc2b926f54ede9358bf2a76b43948cf81b08e6f1cdc165537f825e06e286ac38726fd316e2ac8c5a820f15640db40d5820e0d72031c0d500c5091612290d4a6bb4d745b253b38ab2138a9d8c0b1025606c29d7c39b053e05aa99bc37d266d4eb67158dc101c23992563c00b158d4eae0c381cca753002c00480d6a74f4c6434d53a5807a020206ac01b002a03528f5c387061a0ae48f54107820e4e8e33d82c0a7430ae49bcc38723d54bf62b780cd26f143361c4869d25fa43348eb45d58baa1a5a9c5c55b02564e2a806d00d1809474e34991d2a73f057c02d81929af30ddc6bc4c0d8ab20ddc0588c0ca73b0e2497e539b81922ed2693c38d1a4d4e668389356a3530c348d453978afa43ca9cac3890ae60534972d2e503814e4e0f18ee2a72309f47c2538f86c20b3a9c6c04704cd4e2e05981b28fa7494c3e953818d4a4e029c4c6a5098214229c3cded082a37aa9c2c6810d754e0e35286ab23f14e063559258a6ff1c8c3a892a8a6fb08d415392eea6f708d41b387569ec30dc47b04cd58c823352954c2b9061e4aa29bcc64726ad4dde18782ce85ff0ae41be932924aa0bfa940d28119f54dd61858d12a66f0c2c99b53398d1e4ce29b9c01b002a03629b8c6a921e54dbe18783008a5b0a143a2873d0a5a1d5a9b6c09904cd46ce1c291b2a6d71c6438492d0a0934124627471b85721c6a990c36902264c8462753698cfa130c16053678e263fec9a05365871e49aa98dc38f26354d8e15c82cca4e70e0c93950cf87124bf434e8151219d4d8627184e50d1e0fa2750cea11f7a039c708535f861e0b2a97ec56b25f94a0e1b29282a0570ae4185902aa6bb0c2c5c4535b8e2a4caa9acc31923be313a9abc44d094212529aac15126894d4e1c9935186de0ed29a7c69d0f3d4d3608d8e24a69717e42dc53498c8a1992899c04122650a3e1be8bf2848b0a3c122534780e203da9a2c3890d3a433c6025343846a31f29a0c38f19f54cfe1348043267b174c0f8532781424c9a143c03d03e10a0e1438333050543c625890f0a6774c1c2a290a0a6730f842f05337a65e1e7a99ac1e104d54cce2fd8d4aa663475c997d25507454cb634786c4a6570da408d81a8a6530df41d3532783c6391c8728f5e996f0e1c65b532582ae0b02991c5f70d6145860259160a6431c5c3a482caa63f01dc5da51eb82a615b418091eb038140ae1d1902b05994c763a487229697016c06c4b3f96962cfc18b8b7096970c341888b4aa633003400a8080a60b1a3c2dc52db84da09a40219172a563007400780ba84cb1f4c13246898a7e4002342c0e91b81165e34485970d0909661b1825899cb1954672500ba17e019c02d844499530a7414c8065217d3046009800901792fbe2b9838f03810c7e1c78bee84df0e3c608402f84de0c7c5ee92b117a62e9c80592db005e2c04159831f04de32a41ba8ebd1b8132a6654802f16020d8c18482b307060e8c3b086e9246e298a97cc3e3027a417a958c32119513af61cb8ebc99534c645d3900b140e00bc58082b319513af695880d300ba0722614c31d17e50c7e18f8ba72016281c55b8381005e2c04159836317120c4c75e431f956e00bc5c49319063e281c9828c2894fb04b453e92169d7b0e8c97c875e985305340398ebd1852370298dc3a71ffa4a9a98cc26f06da42ea98bc3151d7d4c5629e81d0a62708546f25311847e02b4877530f86fa0e8a986c0c525bd173e2e985cf05d14c2e32280c505354c2625d930787b2417a982c2b116013ece1f88fb28d7b183c35e5273a4e61b52981c1dd03b60a62980c37519d204ec53e52ffa3d60bf2978c2e325e207ba97ec69d0dad) (ReplayFast.packedGroup 6 0x29d43604c598f0e4bf2623c2271a5130de01e82d90312305698c814497eb2fd41148d1097cf0f4c6154be19a9a34bc1138d10961b011c8bd4a758c36183c2e982750d9a1b2c0ec88af0b7109d613a8e1d1956105c5f044798a9614e423d802d08f1144e29c854717cd09d670e803d04ea4cf48b085131bc2357a289c27522c2102465344ff890e316213ac40501120d3c7c9805b0a8201740e8805f0032387436683590d96076427f8c4d19e232242898d5f0ba616e414b8d150bee09d46b582fb125e032c53a45139f26387402f8cf1042a144a27fc41509fd144e70e84050a72151c6f08e1123060edc60a44ff9f260d3c02d854100ba017c70e83590a8e0a5c7cb8cb50bee17d4289832309fe34942478c4289ff13fc649848f186d13fe27f8c3f041a311a27fcd3d19ce341c68084ff05ea09e45864d3d891e083469e4f97869e0d647c9805b00be0a5c00c86cd0d9607642dc85d303d234747fb8abe9f2710149ef4e1d880a38749f08f929c3b387470c8f971a9a3f5e70c81d90bbe386c7e8ccf9041e34727cbce1d080a08a410b8f9720ca33aa7cbc1d90bbe386c6714f9383b238745fa85df1c67386c5f48e191c6630027c7cbe91c6708445f64e1d883e32d470cc1d90ba6386270dc6cd0d960f14a184e198d9a1b2c1e2934a9c2310546994de58d5614226f0c415083e351a6c9c7c504d933d667a80591ab1170e36686cb03b20f0c2ef85b8879f170c2678459079d347e2df85bd1aa5318e32f8d1f0966318a68fcd1f096602fc6c98de1096602fc71584b3017e08447144de1896a12cc05f8e2b1bb608747134ddb80be4f7a6ced0f707e5347e25980bf1c5608a4259865f18c702fc71947c98bb6510a3e3c6e323e91ef619090ba8d4313d42f786a08f274bb411182171dc119be2b9838d213a191c39392e28c93190433446318702159c37a45058196129c9e845038af20e4c0e6446d8dde13dc2cc85290d0e1f1c3c9426580ba00ec88741d38bee074c0049091289e074c132803f0d6e012c10f446788ce105c2138fd688cf38442078e0c843f087c10982071bb509960e9944f04ca00f423387cf0c920864236446783a60994202803d0012513c2338f8f0c9111b67dc84091f61119e2fb907484cb17dc20281d300123e4c233907508d9074e30a85f7080a318c13286b3289e074c35b846708da1f3c2108de11f6111b62108fd088cf513c7068def20ca08346f24265880a18541f485f70d66513c63181d30c62109c132846d1fae3ef4844820f1f2d099630a83eb07d2155ca27866f0cbe119c13282251f71099630a85f7239641f435285030a0a0992337c2251f7918c670690891bca513c1068dee83a710147c983c307d60fa42638457081e105c70e8e112302074c32f8d9d1c3237bc70d82530b86187c31887bd0f9208646ed81d9267a07bc16183730d0e09b43378d1e9f27102420b8dfe98c7318c7c984091e5d3e3e1038f8e9f2717dc20283ff1e71318e63184051f26513a807c2071f093e4e8888f6d1f2608347dc4c63880a103c6314f9b957e3c52631cc63289e44ac7cb820d1f79318e038944f18c6197c807921125723e6c2478e82a573083495c848f1f81514e02d8082a8a305e427b8528a16f17cc85b544f8d6e3c821e9c45f00620f4c88543a5862e0e92880d1011fc5507ea0f91f4a6b74d6c1d14f8f9f2610247c7544d9bd210246f5544b83c60c6c7af54498a7a1622a23c5851dd150762b2941c9eeb155c270452b899e14aa7b8c55109c214f42c646499eea10247b845ed8bda1922a22c5550371510e2a88ffea883313c3bc8b86a6ab0ae49aa543f87321b6aa1ec1e31dd150ee2fc83faa857033c8e6522b86d206a28f0d42b084610647d651c783d607b4004859f212145b62ac922a999b0d948b641c5870e07121d7c371075d048e09191e0848309046664c1d871a471a1abc55118250d161ab80270c560d141364759870a1d6242ed30310b9305e1b38c1c89fb0e3c27e4b8d86d6305a4f2c375220e497417549e193ca2e3429189e093cb149c29089e4a8730e24584543787060dfc1be8b12a52f0dac0d5516d86d62ba25e3ca89180a2a8245fc8bf176e14545d948bf8a3614845e348a5917e22a428a88a49f0f0c8c94b48bf8a36148445f4df1824245b26f0cde11f0e083c6f84de1844a378255ac5650ace158455a543587022e1a8f6c0c923d950ce009800901714f769ee8586a863181c2dc542f9666145459a542d973e14545d254099566145455753e38ace1c4c3748ffb0f4a070c0758586a75b4eb49f18d9f01da387a9f8c04507d14f16a0493c48d0b1a149f88d9f01e639aa121c2430c5150ae7d7840d1f6950a634881e90bc1509e2b286f4a84b0d9437a542380d6072a6f6cded1bd2102c6f5542186d606a2a0fd3d50fd150765bd8586a8372e4c2908ba0a8330abc15a892aa82f1bb41d55415820a05029f7c1d927dd44361b98269221a09b2a09cddd05aa34745f69411842e338a955c3830e1d2fc65f892aaa5e74bcc8624ce986ea33a28a6c4bf2299503e6e08f0d042e3bd29e2d3c511d52fc65f88225045234e2a06d1070759502e1b281aaa7df077413453cda79a0ad49f754098a4e14844775407a5e6435a8b6c4c322d9501684183e50dd6176c17454039ffa32325cdca4f1732028c4b049e793ce)))) (q (q (q (ReplayFast.packedGroup 6 0x79202cc00100b2177c58685390a8e139411bd18303cb12c43134059800200a421c843b17e100a600083470bbe30d41ac80291b25015e8608596805b08dc00085c300ae00b4302879c805b015c01682370c16116c0004057805a015c00085df0a72151c1db83ce805b08dc3058001186a177c1e186cd0d96460c313802d0fb244d2016c0010c4e460c11b860b186a44d400085df00ae07942e185fd0c4e08dc01685e3186a09d402c83b70f39016602c86411b1901662de860d0c821ecc6b08cfd1e8a42cc02c90fc86ab0164173c67121fa430c343423780ae00b400085df186a14e42a382e7087a35fc11b83b7161a13943208626846f015c00082e7087a34742cc8d5f0bbe0f0c36686cb1a72083467c87d9046d0b9e02b800122c2460c1ad82e7026a0222173c34706aa1a4c173435b8002460c84180570bbe151c13ec3b707e5015e000805704fa0d6c7eb80010b86357c2fd8d15041e33c21adc27d00ae2f84000916104fa07642ef8e1b0c160d6a13ec00100ae177c0ec8e3317f1015e1f7849b0002170c2ef83c30d9a1b2c02b85fb0fb211240008c3509363f6c84140578002170c02b83ef005a126c61a827d0bea35fc3208449210509f60168001186a121c6c58d830c36190484140578c1600048b0835b1f1d00b624d80010b8618ac01684d504fa015c5fc802d09aa09f46008bed0b7e00b413e80010bbe0f0c36686cb0fb211e213ec4d50002170c2cc827d0c0213fc6af8d15042233c227fc27d000230d43158359068e09b428985c30c021354244877c84fb000461a862b06b20d1c136827d09fe144e000916100960f0c1aa854703b2144a13ec59904fa35922ccc00108624f8213ec62b000230d41ac834704da000413e843122c2012c1e183550a8e07642458c4d0a27016c04790bf010242343ba9095021909f69f0827c89ab000401685c322c238642fa84d5087a460c04481350a2513fe24484fe89ab2fe423cc487180d116e3ca916088b31be460e43f3961a44621e7cb0d09c90d6e038835906b60d3c5f88229282508de2438d82805b18ac24d80010b8600b470c80578bfe199a016c02d197a121c655402d8002170c30085f50059000602b849b000201c411b8e19079e112c83243cf800208dc70c802d8bd23f42000c057093611e4000827506b20d1c0ec83cf0ba638646a38bf9007a464c99e802d1ac209b422c845b1aca0fcc26a445b8d9a1b2c2fa877b0b7100b60008e191a8e174c02b849b08f209d436686cb0d920764016865b184a359422d8d6d0ef616e42fb861117aa35aa1e7c3cf046d13562458c4c879f07641e7859909aa300c2ec8e1b1f1d16fe1088be889ab135465c83c50d9a1b2c0ec85d91c3616e42ff8d250422340226ac1d909aa35442ec8e1b0d41135613a85e500ae16fc30687b520ae42ac030803d078a126c23c81d909aa00b42ec8e1b114113561a38539185e13542458c548b330f3c1e28057093611e436683590d960d3c0ec8d7f1a9a00b42ec8c2b1c3616e468e845b19f217fc0788d83053209dc49a43cf80ae18ac24d866c85b30b641e744d5811e43140408025023e0eb216cd05703ab1ed42dd4057800209d4658805705b2075426a8d5f1a9a30042e28ca10dfa2f9c5fa44d59c322fe421f865f04fa35920eac2d91962015c00082750d9a1b2c29c854703b230246a38d5f077617142e98c1922fa166463684e91ace2ddc26a876d03aa23142dc41d58bc617d42fb85fb1aca35ac678861f0ce207543d74c19800234cc00082251a29302616c8e191a3a083c3e78cf8809b01740264bf5886a44c465e45e98452504216cc2d91941166636585e884fb00f4322827506b215041a78ddb242202146788c4d0542017413e893303a2032c53c42d9996208dc2cc8237045208443e78be8846f00046554057800209d411b8d471ac2176468a86611abe2fd45fc803d03e20b0c1138d33076e0b646b3805718d92fd63308d5f17c308a468a423783b2386411b8d7f0bb2386c68e8cf9041e30042ccc43527c108de0ec85991c3617648328435046d166665082111939015e2df8b7700ae415c2cc91549143307c1088c188efb314c6218211187d1dee30d88a087e7016c01e8539218a40849d2408d8c3634aa000ca7507de09d43658001088e0fcc6a68c0100a61dec2ee918725a631d434b811102fa134416d8191011a34e46c38213227633e23bdca7507e635340008c0104ea36142678c490eda1dcc8599079214a51446c38c8f22763f421f9c00117ea29d400086cb17e20fcc2f4c5dd230e0b6c969869687e7151c29c84e114ea00041f7844704ea0fcc60482291a510fce2678bb2846f300c1148d20800329d40009187076e32d41f9823718ce089c63243f394ea00041db8be0846f09d453a8cb50bd209c2000ca75196a151c29c84e1007a09d42f48d1f0002354c11b83f3192a456c000877c846f09d43bd9057046e31dc61b877d988e34fa000cd1f0bd209d46ce80010efa1e763ce8ce7044e338a3cec215042234323bec77d18fe0844641477d807a456a350cceb04223442000c5e904ea017c895800107e61df43ce8c85099e134c6aa8c690ce21a8417a86e51a5e167c5864c85807a09d464986ee8003347c895805f007a09d4644915b192e32142678001192705c4040400189ea00040464c89a256) (ReplayFast.packedGroup 6 0x46016808d002220da046c7c70791004600883c50efa232a008c5130b022fb446d86e30b022fb4313851311b6158400888af091a21fc18b801f011a1d9c24d93d48c87129c37a43c987920f143be886f11aa004432d88db0c861dfc3d187df1196301444447c798020f121e4c4d500590f1600883c510de30ac46a43c5805a0f14008848c878b209426a8513078a0f2428e887f11b6232c1b083190aca0e0c1d3875f0fbe16b43e388570d3243423dbc7df183913fe27f85868b4b0d842d245ad9ff61f7c7f087b70f8d169618c83a68a27004444d43c38aee1b6200fc3650a25006674793911f8100468e780110b4a022c19081f1003202042d6801f20d6228430d83c31bb9007e8ed801e8be715942f94c93a46e0284647c7190e124922644cd49096d321603982b1176923164628ef291073d5c4418219043a08147c548839106081c7bf4c838c361b0a466c43f0109190e2b28561119916ce0cc86c7071e353a244c3950db50f4e2e283d288530e3432380cd2381007e31388af003e10a42d985a50912190c33244298c362282208c411085237d200fc01f005931fe000826698ef3d4c7af820f1ba9220e7be820b1f4900b643788d4803f007c615802c90eb4e6467d402d805a21d444148bb8dc64aaa016c02d093e22ea615c4d50cb5220e26a88da90eb1914955870f0712220a434cf6b1ef208447ae47bd8f4a3f922f4c6992709007e2d685b309aa228432c802d00320044408801f21760c940408c2a803f22ec2d28011003e0dbc1b8836d018207bc434883710fe029c15881e31c750f3e2c084b6878721d4408402d89aa16cc2d685a5078a006400883c318ee00b432f84b10cba196432d88af102202141e782b110d20dbc11c87bd03e209a2016cc770bd2135432d88a10c3619b432080110b4a07bc774886903c600b4190887e98ef17a426a864511b61c3c1c488888bd317a484d84a3115d196e46d86e3113517a632d849b0bd202344574c7586fe0ea2638d23f1895216e2b2856710b531b60008359068e09a2635c733038531561a4820097db135446a48a9a86a3ff4936484f86ca18c2405c395240516fe20c8df689ab13542df8bed0ac63154405884f094e032c1c08627115231ac6154c5589aa006400f80d710ae31541e283f11cd2032c4084c558ac20e044578c55102230ac0658c6b80e20ad45da4c69819a30fe1568e64980f1e0c3d348918732301a435c2af1919217e24f8586908f14cc27448438c8a124202cc39b053d00b602c802c9083031424b44d58b5a006400f881117da035c26a884710be41ac42082ab019a39f40fb8842908f006400f80d70196006442f839526a2211c732485f8ca61f74836829a908f0ac4155885e89ab2fb42b1801f0032035c408884718aa135443586530b5a0064446d0910535135606583c3055642741c58725176a1c24038807701f2223426a8c3f1122350c7464bed803e2fb2633cf7b1f8608147ce4c6586e2444a62ac4a71021314e1c59440989b1adc3364c47862a078c15c932098870e2c9cd4c3f878a0f0c221866118d530de3498cae980304bc6004bed8afe2fb23bec3c5079215f43be4c2f86fe0e8a615c61b18d530961528c1f846a033c6be4c198ef24caa604c61b010d301e329829c98071e740b54be186da2f82600c3c307924eca5fcc39b24892fd62068dca97e33d9c7ad820f1bb12fb65ee8be98736345a5f3c715035121d6155887497c30e4c9074bdfa256111a462cdd104123c0a452d3570f0e1c4a3dbc14b0d32143a3bfc58709fe22922f9c4ad0b0d123631385ad078a00641e188af11362f7c46285230a2a2094191909111120c442468837025a2f8475b8eb91d6217cc85b861b0efe3aec3db915897c3222418883c309a23c5a246c515119616fc46d83830aca1b1c1e2888906220f0c0cb836526521d7c3b087df0dd21b547f184cb09a21e5c2468fc697bf0f141e183c90d263d645f584e70a6620dc08781351fc62094389851d0fbe232c2df850911b61a645eac5650f8d29d606280f69143189c45744fd889a128427e447fa08a11fc5ef486f8c4e164425a88ae90a31a5c36247d98196396a3d7c5750a151e761c991888efb057428543a187423c22313c4050c4e006400880848ef715e43b7c5550b191be61cb92448d4314cc1d6469b86de444a2dfc57b0b7d189e1e18627082e199e2048dc48c4f189c1e283c308423c8a313c3c51b8d17d62b3838727b9121e2438f488bd30f141e185e91e46104479345e9880e106c79945e788464aea2f1c36d0f79133626687968b870e5c0e645bf878a0f243b74599814646ba2cbc36d0769144e1c183a689ff126c04644d5878a0f0c2588442891312c469542718bce107c138447980be445222dc1870d350fce1b891b6879f47846f6435b86b63b0427c8f3686b713dc27a8ec685cf0b9c75384cf1d550b9e26984d11e5509d62448e7080b3087402c41e583ca3cec20a8f3083cb10942078f3280b300b41108fa2805b3f2410c8fba80532144067886e800300b401480011a6e346453a82271ae1000601680290002458416185c30bbe30d413a85390a8e0b6c5868d7709ca31c431384d300b235c42de8fdb0bfe18042fe8d5919ea0b9c6bd40598002458416d85df161a14e42a384e52306184c2e14029805200048b080590d26)) (q (ReplayFast.packedGroup 6 0x2e341288e3c9943204c41048638aea005c010805902ca143428785350b1120361be88848b6b0c244198365110a0df42da83a30b6f0ad440645b5873e206440988d709da20cc1b287610dd216d43498dbe8b6b230496788208b4f16d42d785a70b6e1544313858b096a3282409c8d71c36235c1cf8819064607642ba883303ba16442c68bff1afa14d495885090d321aa470e902f002e007406b92b11c52204c4318d5e90271fd4409866f0ff1218e05080a310c538a60ed829a9c3b076c0ec865f1105386e0ae847e9c330fc477348d7873e206446388d7106638641b98d9310a6386c3898ffb196e221270dc36503ba07649b681aa9c33235c4338e190aee20cc007801d17fe22dc06080a71c5538661528ded10e1235e46b8e118622221246bce11073e206419185af0b6e1ac478f8885118e1a7446b4e118b5e16dc3588021002e05ac44288c711ae208434e92b49bdb15dc9164de78ebe3fec3ef8dd484a74af47a7424f849e38d41298e2704a238aa6f0c567213d376615283a29b2706746c94dd584de4c2c90c4dcd8e26312a6dfc833118e49f4a214da18aca1b526cec6e311ad364e364839b20690bce3b3878d0efd0bc66c982f105e63b4a178c2fb05e23df26c9cfa905e23b626c6c1db03b23dac8078faa9b0f0a8c0fb81e31ea133fe32380cf242509e62b391ec8033191400c827904ee3a0a633c4b119fd2fc60ed81d918cd22ae4558bf090d3076c0ec88689813379c1048f7c843307640ed90b1001e005c6c382191dea355410483250c36021c6e0421983b6003c00b82050432086c6df8ef7064a30226c3c1d903b642c400780171dc23b8c1078dbd0c36473c04348cd83b6076477f8f11040a3bba455ceff0412373205ec0bd001e005c86f80830b4e003c2c884b31afa0fa433388aa9033203405e800f002e437c04185b50b5e169c2db8591096635f465086671032222c15a903c88ff15e400b801d214e07341cb80d8838f3ca4791848f1ccd02f64668325017a1644406800f03ba005c01081df03b2007486f84b31afa021405d847f1b1a14d429985391b0e06346c986610d6e09ac284837902de0d740e393ac9b27076c0ec87929b1b003c2c884b30b4e437c1f48017010a233405e81db0042076460991b102de06340a38f710d721e4a466c0bd0b2220340078017003a233460990df0966035c04280bb275923362c885a7001e005c2db85511b0e1a5c0ca88cd0d8902f64068017003a155460980d70b22076c00781d921be12cc04287930cc24eb405e837727dd1e4e3c992ed1dfa08247754d8b82964d126c3c00f004215442aa81469b0b15448fd4d838d3a4de22c4cd7d0b1135fe25a8d3a9afb16bc00b84b520e935ee34082ce9aef0c6c98e4d71861a0c5c4404d6d86d24d626b5c57b26e1359e156935a85cb003c01081df03b20b9417186930281359679085851e3520f606680cb1079358683a850e9aaf0acc7154d559aaa355a6afc1db03b2389c71482071c5935661c093b681bb0a9c06e42558ca60a62127c2531dda093c787425384aa094c7714d5783b607647728ef7040a3c126aac1db03b24f1c77a4d5385724dba6a8c30b27411b8632986e09a9f02940518a289a9b127c4884967805e259a6a4c29d2606299a6a3c013001202ea459c8b30381350e61b90831f0d34fe1bf82a5277534f61cb9036914b22944144d398ad212941f884969a6f42a43894d3399f6129c9424d2f895a18c2695c2ad1ec52fa62bf8be89a531a9c32b943e99e30e5c6784d25889a128438487830dee03dc231849300e20f2c1f784469a434d0438f877e89fb066427e4d1fa0024acc46d4d1d898605842864d198036005464b4d158d5e1ab42dc425d8142097491b4d1186ca028493092969a1b1b8c2d24d078646063a680c577072a1b725f3c36517ce007a0e7c579039d33f6323870e8f6f1edc3af4cf99ff63f8267ac57b0db133c62bc903700220732675c5552361339ea15909c99cb15548fd42f185ea0bc47c142f39db20bcc7674ce380fe01f40124cbd811e01040084cb9a0020cfc0db4cb580ce0ff2658c67709b61a5a657c0f51fce06aa655c47d03e63ba2653cfeb235900460089002994300449fc4c9d8022503264bc01127f9279600889e4992b004492e4c8b80223a0263cc01127ad3176008910698570044982477580221dd2607c01127013006008938297db00446724ba380223172533c011212d27a60088da093cf00446ab49198022407a198c0110661236e0088c0e90bb004442e470d80221c3246ac01123f1232e0088c78915f004464548a98022493a099c011026522860089258913700448314889802242f22dcc0110b710096008802490ff41d42d4845490df15ec35486d890b70184825466790b6199c6e3485b8842105c7914857807e0f9a41bc769104b0c2c994481186264c6a3e3c9190196299a3bfc4a71fc91df61c0836503561ba49f1925e8cb70c64454462789761382289c35106860b8a12dc1e304b513fe4f384fe82cf00340b344ff973a2e8c28c89e889ab503c26a8dcb041e3bf226ac229042236fa246c317055e0eaa008c86f11aa135400843c98a6640821e2cc1d1ff24272046c2b507550046450808d0f4621bc46a851311b61b8c008885b09fd023646d8ffb011a4d04408408d8022215a016c2b31919) (ReplayFast.packedGroup 6 0x4760ed8f81040e3e9a043c1db03b2021c08e84e70d7222aa273c2c910420c8c43d411d82ee05f46da40878c36003c00b80870d720c8c43d82c9119900ce0ed800f002e076475a8f6b10d2363416880330d721adc5f88fc50592134c2e486710d0e1f343e586f32102139c043916b02e23b6c07f811c89cf101421e85111f61135e1b08818891f19841344487907a1fd406787f888f30d84408446d817a4894128443986c235f2219c34d0a861b7a1e9c1e325a9087e10f8f8d1ede08246f943b790c220ac053888e85cf15d45ff4205840a234216cc4a71e7d0a460a98e5a84eb0fc46e34263829e1f62113c7190e12235a108c57917ed08166ce889682e7076c0ec8c771b7e3022054cc35008e139a03dcf151ba2083c781406d905248dc57a405f978a20a4532405b8dc625e2029d1e722461b62028c66b0c4619b2025c1e7192900de82d8dc91e1600dc036820f1df500de82d8dc91e16083c87f8efa806b00d47a0804b1e5a107c01b404f8d42073201bc04f006e373a027c03508da3d0201bc0351e8201440278f45006e3c0402f80531e9200d47a08cbf0bb200f49fa8f1303e2424411386071e3e3cdc131848f1a060a4473840539e2600d47a082290422373c8968f00809f00d47a0804b1e5a3c4c1148211043a089c6e78f011de23c7c0278e3701520f4c7388f771e91013e1db8f4b00be013c01a8f4100963cb48968f490bca014c79b843505b23cf2029c0351e8217940258f2d255a05c40c384cf0dde3b1a027c0351e82013c2368dce809f00d47a0804f00a3135c778404f809e00dc78080351e82012c01e8f13044e3c7c1db916b08f20d6c27382e70a1e2ec2027c439006f00d47a082111e2500d601a8f01040a00dc6e7905b1e6e00f402780351e02012c796805122fa0edc7568f4b16ee1db485990b722b60d6a028cf1f006a3c041068f12809f00dc6e7804b1e5a101420487db1e6d00de7698035806a45a46e78f1301ce4ccc738403580b645a46e7804b1e5a00dc75680351e260144738804f00a61ddc380842100f5014e0b98f1280a3014402d91691b9e012c79680371d5a00d48ba8f37081a014c03d86ff20ae05ce8b48dcf04ea089478f4051a2d2373c79e817300a2121a0b9cf3d1b9e03cc7894051a2d2373c89c8ec700a2012c796841d00b600dc756803500f61bfc82b8b770a55016e8b48dcf006e3ab40b991391d8d00de2fd80370dca373a01bc03700b616f421985288b7b016c27684011e6e43fc0328eeb1ce114a689c835a80b716f402d85291b9e10fc23c452980963cb489c8ec704ea1dcc83c86b91e9610840bc84cf0a5109d60258f2d0d7231247a5405b9e7a16f401b8dcf08f210dc79b805b04e914ae35c8f4a806f16f48be8ef11e7a012c796841d006e44e47638f4f0d7216147a581790a5516f68b484871b9d135e10e8f12890f3c7c1128f1288db08a47894205840a3bc2025c04b1e2510e68328f00809710e47a086011ce2187442d8f37009610ec79e82111e02016e7bb8486809710e402540578b7a015c306404b8c3a3b9477885df0096460c841805b04fa1e540f8405b9dca3bc48c184c710b63cdc21c8f41082a1804738861d00b6177c02584d71e9616f4360916b03e2021c76382c302e211b242dc61d08723d0442d86071dc1187630e8dce9dcb10e410e8f408c0318746e78ee500be1f3c30090909dcb10e47a08ee184223c0230ec43904523d02300cf370c023b9221ccf1308723cdc30e8dcf21123b8221cc4391ce23bb47758f3c9ddb10e413a4eeb8cbe3b962478f48887310e402d80651b9e3b4e780820f1e2510e678984391de23b4c6e790ff1dc3083c7804ed3809610f4043828723060c8c34986be88733c4c7698f3d0872086c6e7803f24213b4e1028f011e26086c6e7861d1eee121c79b4205840a3c4a218c03f00c210c40424ec18c2a4cb2758c6bf03a61b12755c4b30b213a9e16d91729d1b0034004816a9d071b8c4f54e4f8d264b746a14e4786ca1d7c3b08ffb0dd23f840bb81a885ff0d8417f4d1d86c2393a633c3851c8d21e625388788cb7155c63345e786c2196a2e0c19d0b81106e20d85e69a330c3c9aa4c6f8ace31ba026c03b009933762be8d1c8dc30e643704627801a34622e9c5510c4d0d661a58358850f174c143463b8c763372740c385202d0bbe19582ee85ff0c2c17f4e4f86fa40aa723c2a9228d32761ba8c9c9c7f0d8499b42638002098a395c38d0e5538f61c6900685ab000416a4e358646474a4f3c38725510d661ac89e69a2b15ec68a86dc9c6704bc6bc402d870200b2716c395053d38a689292309c3b08e466a4e1b854e20326f3cf87186a30da6f1d0a90f45377e6f3926c90d3076c4348ddf1f0a082c7df4ddf840a08747cc4dbf83b6076463b82050436377a6bec38126ea32da427c6e90f4a1dfa12ac3650702159c42783a901ca42e20eec1db03ba09526b8c2b324fd357e051880c99430d9488048d7894e3d8a45bc2ad101921e615380cd0fad20661c1881890ef0da441448679ae221e418888769067076c0ec8e3b1c7e081c72348198dc6509a409c65d0535203613c80c90e6516d66f1820b1c0509561cc825485cb077c0ec837305c509462da881311ae15d4419839f001e076400e881905ca0dcc650880d10ce2ffc45b80c127ee029c44283131c9e))) (q (q (ReplayFast.packedGroup 6 0xc023e6c0c122090b961b8839305c91f2e2cc88d28f0b1b8c1d346ffa29e12622e4c4031e710c0e0fb83028b33172446485990dfe437c3c28519239e206a3c2c5170dff1bfc4618d8511b11bfe37f91cf0b311bfe2e490df0f0a1bfc4514785a35a15e442a85910936203c1c787748d430e2c350461da432122e245826e8b9317242ccc599113117262ba876f0b92203c71687cb21be0eec1df861d188230c406292070fb2028c23187850e161c7407b81a70f9a208a3ecc82d105e149440b461d91b21b1c2b787d90c3a209a3ecc3bb07820efc0cb80a30c011f363e680750fe6045440347cd905a0454451461d871e18723b9c0ff004a0f8c27145998f9a3aac2cc90df113e201445a87730aa2145c4584773a1be166444f8c130ee6212a3e6c5990f9715d45ff88b88ee70e04252861c8ce30fec1fe859f00120fa22ccc7730b3201642cc8ce50ce11e461f485d28ce316642bb922d21be19c23bbc06b20e91dce2cc8577245a437c3b9867119ca166237fc6ff0a4a147c45e46ff903a145c40f46718e0219c43bb86ff0956187441347778e021fdc3fd849d0d411dce3b990df0ef61ddc33887910a2e201a3c8c6ff0a2e20ba338c8030ce220b23bbc809114e1bfc41847739b0a16662cc87770b22126c3b988148eef0e0c2c8849b101e1dd630e88548ee721641c0861c8e1b180c17645998af246b486f870d0ee6166440142f186ee3fbc05583ad01620bc23b9c70d0ef6203c37f88348edb1ec428586ab05d9166686f877b0b2220b424d85988e1b2364386884d21be228c1c1876c8e1b1c342aa90df2362232428b88ac8e1b437c3b987750e1a21223bac365032e0e0c36383c1077e15cc3cb81c10e26052c9958fe3259a49ec3fe810f1a0e1fc23b9c6c707820efc41387f3033215cc3ad872126811db640384ab0c3b032c30e470d8dfe1fda380c37f070220fa37fc4ab0b311bce1b283192242313a350c0cf0c391a1e0a88e3e8ce312842cc4623821e026499d42118aa608422ccc3bb077e166493d461d877a0efc2b89073038518367ef80bc8c0f0ef41df84a1092518068bf8462838306641e083bf0a621ca40e045f1855a4a0a2f2c45101fd172624d85908b7b15f48ec45b9819a0dfc25385630dea1dfc19692010f4516de4af82ab163916be0ee81d085c7121c4dc426199d204ec1ba930104c20b8a2d3c02f12ed16267e58e1704263e622a6c5f30a871e4443b453b870a07dc155827e8a570efc1e0875a834b477c0d244bd87b2155c097916d006644f425f84bd01be02b41988611089514a630d84b10895144622681c30e421c943c087090dee118c07b840d0925139e03387e0890f0e342538cfc88ff1904827446d855a1bd221bc363103104fe4b38b56820f009409f81450156041a1dbc377036d0d561aa83b71306046c4f843b78226046452943559472272c08a8b52801f003c68a4353801e32f2198c00f19c50bc60078cf085cb003c68f4011801e0042168c00f19390b2600789e4858f003c62e4251801e30aa10dc00f0ee908660078c0e841f003c6004205801e2fb20efc00f174507760078a6683b7003c48c41d9801e0cc20b9c00f11b505ae007870c82ab003c46a4141801e232a099c00f115d047600788a881ff003c09940df801e2282060c00f113502f600785b8804b003c0124087826a00ce32d8545260d00a60d881b3067e008629981cc803b191c60f40178a9a083c10d8e74801f086444b85b71aaa030401481db03b2003c3548017003a37740c4832705ba1aea00bc6a9017a0c8c431400f801e35540148323006602f4102400f9aaa00a40ed801703b2003c6ee8869222a437c102400f9aaa0304043802903b6003c00b802103b21ae435b861b222a0b44102857517fe169c0b281410a1e15542c440c1918e355404380df017a0d4c01483230182094409d88210a322302060c5af002e41740ed81d9108a22040a98ecb1d9e3b5410580c10c363b5a06fcd5503b60764858801d810e00a40ed801703b2007430d911505a2081442981dd01be14ec06788708183222c1f88892810f00a40ed81d9010e363444180c1040a030c1cd829f0c36197c07f8e1102e6099487d40ff8b5e005c82e88951116224c2518fb2818300a400780210af203048d6877b028103062368896810f00a4043803321f611fc102403383b60764168803303120c9a043c021002e00a40c293af001e423c193857d05ba00cc1028bff0ef6169c0a0403385ba0b0c18481db002e07647b58f8510d20b44a278bf10b92445421e84371f8a10147d88fb9099e0d52014c1db002e00840ec8033010e03041028029067e0a7c0b7816b13fa03fc0c386b71bb903fe0ed81d911061acc17488671ebe0474759402983ba076c00b802103b200746c9816502de21bc06f80ff10ce05544418e850cbe35940144155802e007406f81db03b2061c243853a81ff077c0ec832305c503060438017004202f4060832302ca1dec1288896818302f404380170042077c0ec82e305ca0dd412880c117fe15e42ba816e8183003c00e80c1076e20ca043c1d903b642c475281d9010e3b2c16380ff0d723d9a07fc17701fe1adc0ec81db1ea201548a48f690be219c40aa42c783b23d7c17882e91ece0b1c43d4087810e0bc408ec1d905d20474164887a85e3076c35982f11109) (ReplayFast.packedGroup 6 0xe342b286c70c8e129c06687450a5e1d645c240dd81ba2f32418c3131a35204615982b7894e10da06ec0dd12ea20c45598ba510220adc501443386262e1215bc65307321b241c0856708661f7434c8cfb170a1c8c7fd8313029a1dd43a8875f06022d8c5f982b720462bf2408cab301ba2f445d286e3140620cc4088b84906320c45d2483386ca0d845308b63188a5002418cab312ea2cd4417c0c9055a46d2078c77d04aa038c07893d0905b2acc5d28b3517a21b8c1e240dd81ba2f32400c2a70039037606e880110570e44411c653287e444c1a18821a3ca41b414c4801956625d440080dc902b0ac49c9480187e6476c5308bd115fa0db69b3923681bb25d4400869b01ba267c4e089b107160a9c63788791a6627dc973898881bb200463280db0d3625d440a869b12ea444c1b6882101ba28cc05084a70196387c2938e6b017e12c45924821944a2b1456a8279103b1de4627481794c22cd443c8afc902b285453d887914d920065018bd112ea2acc59a8d270e461d443928741071e022c1848800901f190484d4809894e2012403c2ab1b112016064838b00e60aac5da480195662e140a68975166a03240fb929f0a7507f690d81fd00d2450231ac7df0c691ffe323849f23911fee0fb831105523df2020c3730c2a1a440f4863f04d646fca14866d008211bc86347ed8aca1f8e24f87cb889a4274067864723991dd686a909e8dff0c8c90246a187060d8c60e82a51fe919ee24f8647117517f611c83990ca61f748208ca90cf618140aa90328b93033c739459b87020a94a01909c897b033c06d8e728933320c30d866d0cea19ac2fe8154815307ac8d280a889174ed477143c1824e4c1a1dfcffb0fbe122a1dec6030ee9082e26080bc8293082c0a488d883831e8c42f4149838243ec0a489fc8383070442a414982920ef42e441c18382126425e87ca83830704464882b093107061df832f0f96159c0a481c10a3622b437f87211ff61ba43d181ab0352161c04c810f09364cec2cd43bf8f96159c0e0819707820efc29887290d421bfe65b88868d4307040cb83bf07821f2c2b385310e52126446486a11fc21b9e0a58d6a8d43202424c459b90be22e224cc20b11b10eee2ed83e4841712640b8820b0775126641184990712221a295c69325f512663e58527115a0f041df87cb038249343f181490aca1b5432287a50b0e126c69d43bb8f9605240e083c1077e49343d287610efe20043ff836507060c441d3420ba39e208a0a4c14911b2082c8e783bb0e3a07044118c4f237221f21ddc1c10f96065c1e083bf0d8e1594298420b893222620a4c7cb0ac6052424c880682931264367888704161b9c3f687c1119221543e5859b196e05242c287250d421bdc2f68804841707040cb83bd077e01644fe80c317ba07643538645040618543ba820b0a561e2437f420b87760ef46a28d5d0bbe33bc1058cd28eeb41742018067060905263e5856107820ef40a4449989320df444344998f961b8c24c87cb0eea230c28a88c88eeb1f2c37188d90f961b8c3ba81c106ca2324411888706221f8443e82b90ff61a646a8885517ba21cc15493308ff71f2c4fe87dd10aa21cc2c286a08fc30c8c61b8f870d26177c35f92dd02d6350c325863b18691dd624c87cb0a3a232224cc49911b117c635586a5017916661bf85f0838316640e088d28e030e4c2be88150f3906b69c580ad1036086c3f041738632356209cc1ad027220741a9817300ce16f2303c57d023a0742280c6931ae505260a98cb702921402294c61b0d86086484d442987b214a20e0c83503821c0440788c30a46148428a8823115a23243fd842907060e3c40b442988521b8c44c8c310ee910a624d85650d8e0f041df842910e612c445c86070eb6066441046078f12181c06280cb248e21523fdc5650d8e129c656852b0f1220143fd8647019621cc410c6f910a91c060e087008cef19dc05e481b815a02cc012470191b212f646185150e01070640d88d9038222e44168823187a226424c84bd1192146c45641c1905a208c61e889909322324443851b115a07042c288210afe0e6c5ee8e2890430eec1df8855196e1c843c08463013248c20e0cc3d113220bc443837d093223241dd882110aa054c66181c0905f15842b388c917f22152416c51d0e0120ae24c8808903720ac42a838f103520ae41588c90a3a146c41188ad2462026461e88990dc615941dd84bd1172217c60387aa9057024445685271046209e0da833f248920860ec83dd1e5d207e02290ca897b12c425e4347811e063493a8039004902462be8c45097615640cd881f1ffe0eb427181b30d1e0cfc1a383df19620734048811c903f15f425d812702722074630811d004a0fdc2de481d8afa12ec2ac819b0396400465c811d069e447a245c48b0da9206e3ba880e902f21546188898902b0d4c0e647018e02202646488079c5a2262380c8c909331aa42bd859911a60ef41df922d10de27f443987010c8a21542b180cf093241c40e14805877a0efc2b18490900705740968d06824b130c0b08125227d1ff6327886e8ff70ef41df87f98ac6124a3fbc32519051dd625387748fe304bc0da938b0fe11fd693487a28fe70acc1c0926b19191fc69188341015a048c10d8025067e1f8693a81c88fb70e5c0ee81c88fb30acc21c42ef85de)) (q (ReplayFast.packedGroup 6 0x2fca113cba504aa070c15b822714c109560208afd038625d417a877b14c2095459a85911a7a126c94642f58386010457e897522a2163c0628bc109421f5c6728a60856f33940e1c1bd239e2f340208afd12ea2e940e182b717a1070e4ba804115fa070c5ee8ab307022e1467d8ffb251d084e1be86f4838701044ba881700822bf459a837f12ea223c55982791ff61d7c3778bf2808306f48e781c312ea2e940208bd10706084c59a82f514c20d941d58ab30ae621f45e084b30c8219b430d80cb23ee2eda1d5cbd105ea29842bc83971a7a073406290df23322ffc5db8f091782105c0518cae85eb38741788fef17822acc04c873284272f441c182551566032469387210e4a3fec37487090e821d7c17a8a6106ca49ec1d18bc1096619045ff91f101321cac10980f485eb3fbc7f8809925a22f0212acbd10af22ffc3bd8bc114c249ec62c87128083070c6728a610082089e113858f1781089e5598ba506ca37b459a837f250225d2020c1c3174a33944fe90fb170a1a640a58e3f00822d8a0fcc3690355070e0e191cf0379076e2568d5e83872f340de8975174a07e40ed8ab303862f4437182270be62f0470e8a6104aa1df2113c6e30ace1e8c3d68ffb0fbe1da47f091f507560bd45c241c3979a25d40de8ba503f2076c5598567070208e444880c503861c84374822714c249ec5e0864122ee1f74665861502d5089e1cc86c90472066c1bb85fd06b9076e253856317ba2f44371838310e62f0494186f514c20d840ed8b6283f32f344ba8ba5166a0dfc0fc8ab304f23fec3af822714c20d941d186ef86222e12113c975037a2f345d28b3503f22acc41682271fe22f02113c2791ff61d7c39086e906fe12b493d88b714c202641138b6306c20c5c1d1422786ee04b467483230dfe06e445f92dd0a6e186c34686c30d4e05ac0aa864b199107e659a8bcd12ea07e44228bd083f306f41138bc11fe229841b28bcd166a0dfc4ba8171018619144fe8b850ac6129c066869900822d8c1858e3f07461d7c3b087650e761e1c37487090506125c99580fb03f2105c377404180820762113cb35179a25d44498a610146089c93d4893966a2f344ba884517a2223e0de839b0afe49dc87d86dd16c6052c5c286991c7d21ce7f88a6106ca158c43986f4911701740b74887807e0652442cd47217d22060fb8ca288c70f34231487b82aa32a4819487586ee4ec20d6c1b5025e48c41a08123035921c619283ae90d30dbc433c325217521863298399047232a48b748338fba194c35386a301be09040b587ef8c2a199238fc77f0e3e4bd235ec1ff0b56167c34b86bc8a5f14bc8c7422b8b0e3e547c487a704561fba3bcd1ed08671de491b42ef84564c4a142c2b5174906f606e8eab12ea20cc5d282b5140625d44198ba5178203742198ab3070206f459a828517a215cc25080cb26822ed439280750dee2edc4309356850b15dc9138645019615c443a41bd88662acc501897510662e945e080dd10f603241c08b850626053417781bd0d321c947fd83c30e821d7c322828485df0e04189814d037a1c943918ffb0e821d443af82ee8867280c4ba8833174a2f0406e886910ce29841b2927b0dd21d846f68bd1070610cc1d1486992ea20cc5d28bc1166a219c530927b01464daa433c77b01b920ce5e08a0301ba25d44198867156621a453082ab166a37b45e880a30942032c039885290d325d441983f310e1219e4ba883307260ed41b782b115f920ce5e080dd12ea20cc5598867166a0e444348bd107e6298443ec0a30e671284065873290d331944348a6090cf219c43dcbd11a4e1c9437b92fc90cf0e54632886714c120ce5e080dd12ea3d846208a61018a20cc8ed92d715f920ce06e850310663102439c37d170921c61558b3490d3219c6f68b3490cf028c96880c90e0a1c1c63e86e9065a20a2431c0cb09421442430c6451afd0bc62aa82f0829301d469840078292001a42dc4e70cd521662f1836f0c8208e423f933f0cd921561cb819d0c820dcc11c828122de34b463680b5028247446a4485384de21368cb80f68e671ccc13746038882180c682484ba30a1bac80940dd81ba2f3241fc3851aa508be0ee931083c302dc94440dd81ba25d441f81e1174a280c117884b17a116e615685b90c8a030a425c57f174a280c06189fd245a1914327864b0d4605ac59a8b850c2a0334189884b15fa0554501852728023b045db83dd28520c9a142d2990509212e156837f046a32445f9422f908a2cd4253839707061b8c4248afd047238745e085f325561eb4322876920820a74686806501a22d8c1178c790a720b42424c2b3086d21163718486907f078406e8ba514c225d441e8bd117ba25d441e8bd121f60e6c2bf8d0b1a2d20f61b284a7056a20620f0c1e1179920d615c91d68f174bf43c58c1c8eb30ac4a2543b189620f6433586511a09078606e81e112ea280c2bf922d1ec2205c1b7839307620c247b08a610afe48b459a89fd0d32165c5c28b630572313c67b91d683c325d450180dd0eb207847b08a6083c3129c2f18b63189e1c643c1883506de08e481c8309170a0ae499081e104d2099c31586410132315c5e0483595fa02842f18b63191e313a3accbd101ba25d41c98be10eb22d8a419cb35140625d45c293a7243647ca3acd35115fa0d9c59a82a7046a) (ReplayFast.packedGroup 6 0x40408342d1893e25b20b2c0bd0c2a056634886ba808f09b413580471111041e01b808d0af61aa4370805901b639cc8ca93db0a46033c49b4037811a0ddc01b8559181a35ac080812f114602ac0dc41019ad61aa42bd84bb0a1201ac2ac8b0f181a0ddc0808127020d04061bb83ac809b159c9e74037811a0ddc01b804d02be0402026c08d0d5200dc287804d00ce01840ac85810d0a3fc425b4159811a0446354837724de0134080c159056e06c40ac8bf906ee04ac451888911261ab406d404d8d5215ec562850d09862bf201bc08d0d5215ec1bb858111563fc401b84a7096e013408081b1075a3aa405891850a6a3c94284811100d6020c6e441018af60994080806b20d104062848535076e0d4c342404d8d5200d47f8857b158a14342878ec3076e130c8329185056e3bec792806105f637240bc842113ad00de7f8808d0d5215ec1bb813705a201340d883ad016214d4284806b056e00dc40f842f0d7500de354857b0a12129c01b9319089501362bd86a9026e3fc4026804907da41a430c83f700ba1122026c57b0d5204dc080804d00d60592026c04d08850b462bd86a9026e0ddc30d8cf50dba1aec36190e90cba0d2c7538268826f143416881368b6316c446d90ea9157016404645b18b5616c4875400f873618e431f800e83832224136408d838202347f886ed181a29b4448c9690a4e23ca18fc3830f461eb418f87690f091bb64b8852112d111e64b5852112c50e963768914838302344bc808d1fe20e940e0895f070625b44a4836108f21ffe18b83a68ddb0f1449d44798aca1bb20e0c56508f202347f887ff112249bc45585350a6625b448a8c21038122462b2869917aa1fa43c6888f90be25b23ffc479011a3fc45d1869924de22ac562814b12b10e9623c8ff1011a49140e1924710ea200c047834b06f6031434c87ff26e6223c5ea83a501561fac44888970ed20d849f24479811a25e45bb8b0f181a15640468ff106ee2ed486483ad020e0fdc596850f029625644798915129211e44aa46ed8dda217a4acc90d12b2253424f85f4965b2c3c34c8b2c976b02445bb4bb192b2259c498849f19f92cb65d1838317aa1fac3b48b2c974715944ac894d07122dec42f4b77811a2d0a5abc49f12d52d4e24f88ec968723cc59ac52312e10b462878ac507ee0b441db4b2d91e616944a44afd856e0eda536ca6d18b522ae1bb812d1be222aa562c53522e129ee24f93d094db47a48f74a6783d2428c88b48cd919a0092529c08900dd28ce32c8664944b0e0c6864a1588a203024fbd33d22c2111a177c2ef0b11279615a82ab163d26c60668b1e931315945bd877e93070d2c88b45bf9fa6106c2df8fcc92cf0e34a1c48cb8156232a48cc91913be0c2c4e945af872e16ba496c4c10a19246618983191685236e160925a91b30c9c35f48d5a4a618ea469c4bb04a217c4468c3e11ee9233644490ee919702c408e48c9a0ca463482048c38afa034446181dc918f121c58e48c38986468a460c0ab114522d615a8bce91634bd45ba482586c22092451c15f114522ae0dc82b781560ada3fac505175104de1bb853509860edc1d680b102890236046850517520234282813701191e2e2b387f50b0d04de1c78ff119f63fec3d185f3172d0236455878b026e2aec7f88aab134217cc3d68769011a2a42455c78b153e04de45588b1116a230409b8b66918305845048b8b16721dfc18982ad282d22d61bb88b502c202c40d88047210d22d6a1b8a0905e61692458c8ab02720ddc45a80b1026e06c402388c11fe20ddc84388b0916b22d445548c193a222f62918b5e9173121c59948b59fe2058445a8487165d22d62f987ad0ed2058445a848716220236189808c916b121c4e148b1916222d42438b2c916b0d841c184ad0be620643d682ad0ed216944df48b19162148c24389bc91630d841c184ad0be620643d682ad0ed216944e148af890e2c62456c34b256622220b0c57d072e40040e6816103b922ae09c88a993d6229e2918b9e8f173fc444a878b153e2aac55d84ad150e0e0c2b28361056a1bd23c5c1c30f160ad478a489d9672319c5c5487b8976155c44e46af83ee1caa356c2390af60e6432986e10d5a1abc43d48a382b20092450c43b09c1227e24f896e9137056408f818e912b04dc44a489991120d7244bc025066248a244ac12d1be2485c055802502be341a09cc3770ab20edc09c83ac912702ac04b8537076d0b4605582d080b7016c4af4891855224b2447c37723b90e964bc85650da61f9c3f587410ed20e94496893f03ee191c14143a586c20e923ffc93112c21ffc4ac4881963a2dcc2db8880811f21d4923815d0a1e33743d880670a6a009404783b690fb019c012478b97f22ea47f88b970f162c72439c36925011bee2b386fb04f1193e00a8009028912260b5864f091120de01d8c14905b0504334481789424a1a319c319022618ca37fc70918f51bbe87f829a8bfb033445243c1814a34ca1d5d0f10cb600cca1985e485eb05aca1f42b781620092142c0cd06d2229212ac14b1c7d06f625f83c0808306f48e78041050a25d2113c361106d070e1cb823906ee21d402787db03ba086c95f9000809f055c08f804e808306f48e781c300822bf40de8975174a0954559822717a20adc1b68a60856f0e0457e922516c64d047fd875f062e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e43ca93d90f2521b63628eb1289e0c444a747a98f6213040ae850f158a190419186bf0d861a4430d860f20fa02f4004863b07d6197c7ef46ad847a45da254c94f0952254214acf1519820a043348f3f0c9a194407589e9052a39ca34ac69511a10b6625d850900d643ca0e0c581096e0b62007c57d06e645441cd800f26e62b1c86292b30381186635486bb0c362332306c57d033a1a4c25d91190aae3dd43d48cc509b2235443644cd87be458a197c3f51bc903c630684cd065e040407886410d5a45ba078c0f10efe1e9437486188dab0e0c1be8a928d5b0264427940a8c1b133419780f106ca0bcc4b38a7e834b40741b283730d520a7c67a87fd06920d2c1bd864b017a07a4348911724a20bac04c8309021e0692266c32f0efe1e94374940b0132133411c810106e630b40b044cd865e1dfc3d6876906ca0164a1b82b507510cbe01b8959099a040401b885500b20cba266c0370a0a285c080901d006e1dfc3d2878106e601641978239072e0a040a0829d02c244340f3862b210e026462b8a5a865f29942438a3482030cbc4af832f02021b5426686ad0ac6217c2c3849b12da190497d83d90aae1a3c345923b0c19234e2b1844d093e124a36ac4cd006e0cbc36a8361122a24144b8932b0dd21d8446946d5806e040419784cd120a01644bc861b0daa1e94374932b12e11b561c1856310be161c24d8971265625b438987df25361b52464c0cf27a113364a4832f820200dc472832f130e1334526877f0f461e947fd86e910ee48ac0879309152e4bd45b544cd8202261c25d832f11ca00dc2538563099a1dfc3d187a50fbe1e1c37488772456313c087930913c61ec434c88c916d647fc379498791ca0cbc266877f0f4a1ba49958b9e899b00dc4728a4c865f23945a641a7832e158c41480a3089a069c19784cd0f55259e1568c7491cb129c47248ef8c8215f40ce84bb19660f642ab88d524760942472c101006e2394477895901e21dfc3d287ad0dd21da493d8fe3265620940878a8f26122a324acc505142d23be4728101006e23bc3bf87a50f5a1ba43b4927b1fc62094087895926122df24acc77f0f4a1ba43d68769104a313c99587a30f0e158c4ed88c909ae16ba477c03711ca016453284d7856a135a472c03711ca28ec0788a8691cb23943bf87a50dd23f8c087927b0f461e1c3ef857d0ac6040401b88ef02ba23244ac84bb21e64c1c34c8bd516b925663bf87a50dd249ec5ad85af07061c3c322861b226923268a880c5119123be3bf87ad0ed20d945a08c9f13a1239601b8a3a919305743548ced0a1e19141f78496820304044af81011192128c4b448db91aa074a469c31724d9232608089490ac6161c356c7ad0ed220944aa4101894e1ab401b8101119a22e446688c90a0a15942c387ad0ed2285c00f8a8706162a4245cc8b91751233625d857b0d5235ac67a90270a111ab625386ac9193141455d48bb8a0a2682356c037020222ec3568b91175214846908a988d5b1ab42908505155d22ee2bd86a9053e1b6479f833f0696197432f92db0d7522e66908a9e91571434284815f225d0406253810090db114408e81d38dc24e5a080c1d3097615f40ce8037020205743b687b10b7a1aac8d39075002600244558581096e02ec0704101897615f40ce8101072e4004464850910da22ae2ab88d50dc121b62c084b71e7d040601b8059097615f40ce8cc50202155c46a854f08a2345c19f834b0dc24e5c08e83e3016a4e3427146e18d56234a2d7cb6717964cac532444b8aca507a0e9c4a703a50d568c1826a83a700dc2c0844b096e190402c83550b5e1b845c88ba903a6259c9a4870e8dc3190402c86e103a622aa2d7c15d0c8215f41cb90990eda008c43680b50b5d074e30a860f03a6197c3d8863b041522ae3328645117614845e54355806e27840a180591d5e0d543bf85270a421eb44c389db1402273c3b4830b003d21b6931826a8897112c436844b248a2782436c05917520e5c463444b806e112c37c803700b21b8429088b917951b860ae8bbb204a15941c186e11176161c15686450f461eb43ef87690da61e1434c850f20ca21b41cb904090db2c2c1858b048897050c754844b06a91db60ae857d0ed9207e2d5859f0d561fd634b86ba81d33ef474780e91bdd1bce5cc8b4f10ee293a370c81909ae0d9451c45f58aca17d217fc1f705fd040608086e112ae149c47446e1a86e1b842b289690de60d943fa8d6d11ce23b418584a910da1e123fac52711c91bce29388dc8dc323d44838d6d129504060808b910a4e27aa080d4370202159437084af0b0e1e943d686e90ed21bcc93d836510320ab459746f39316343451d46e1a04a1b8425693c914a227bc5a882ad0de51b862b2858710321e9415686e9137628bc6278b04820350dc08089190dc20e9c376c36514c91b863b086e90a4e27ec4e9887713191ab655380f114a9186693d8aaa8beb161c4b38b7a8b331fd455d444b8a42149c4ff444387be111a1f6c3ed0886102c5fa44439e66108c6e343ed9e463c9c20c8dc4833f067c6b74353970617d4558410197262cac5d7859914ad027646680af0049023604e890311de044c4a3403786ee023408080370ab2303409781b90156228c6b542fb86ee0adc444812b037100de0468101022200dc3764107862e0c4449f4101811a) (ReplayFast.packedGroup 6 0x1594526844d032e0da443b80a30e261c643c387970f064bf43d584650b8a13245b9838905721d54310862f0f721efc0eb90810006031c1ea84090ff1035615c811326ed027609c803700422ea45cf852313d6070c0478699110100de010857b245a016414f886f079e036c01b809d094e117204ec64106960cfc2bd86c90962197c41c826d1cda02d4238846f08d2399c0cf840b0846027473480611b3d00de3fe886f0c96069414f834d06960cfc2bd922d00b2036c01083cf0d52160425380370aba39ac32e865f04da09a435d83c70bba19da01bc7fd10de0a7c1a6834b067e1aa402c857b245a035430a8159006d035632581a50d5215ec36480bd0982036c1e78893006a39ac22a865d0cbe4b1c2a7826d1cda399c0d782711cad00de3fe886f0c96069414f834b067e15ec916805901b60f3c3548037022212dc22e40378c7e185473584b7026e09a435d90e922e5008600786e3006e008432084a70ac60a54532836501aa0bac55d92670e421ba40d581a90132043c8b78b39055a310c023880500e20c240ca8a0885d7003c371803700420a5406a82eb0a5621ec23ccbbb0a4e2822175c00f0dc600dc010829501aa215459c80cd055a50dc5c58a6506ca2f2c2918a090f521a6418882ea81ab29941b2864116ce11e425d80d51576499c39086e90e8e06ac0d48099021e44643408b8b06160ae499a82cc81ab155c25d8b67033a15f446a81d30dc2057406a9049141111e63208bcb0a42426c5dd42959fe2008601b800f0dc62f1425680211576159c1c0829516ce0dcc93380cb0e421c9437486f724f64d5c5328645161e11e45e580990a4614845048bbb064604b430d821503721b0c2f88537041e332214ac00f0dc600dc0108295157511e6065851117760e9630d8d24852b499c7fd875f06c20e0437183a51715011e1c080468043003c01b86e3178a12b4010901d052a299493d80a30e321c243c18d2b08ca2ce43158281034d0a563718b0f112a0a52010c00f0dc600dc5b383610042017c374876117160df41d2c30b05c70ad41d140d596ce12ec5c582b90f62282448c88d902261a049c74021801e1b8c01b8b6706c22f14010837b072e2e2c59c83a506160ab434c83a3011e1d94504870900e63382010c377001e1b8c01b8b670afa06741718699041e0e9411c903304d231b446580210162035446184578b4207c21d2cb8b06160df41b08b39055a0334175c3a3113a1d7a171c139001e1b8c01b808f052b28240b2c523179500de12386c90af648b43fe80590d520a7c43780db06920cfc1a5834d06f6192c01b84570c823fc401a81a502ca407402b822b0c2a260c0f4869124a20756a1482eb0646505423a41a584a218620b2c64502ca159c253926701961c947358e6f0dee197c2ca84971cda1eec2f7841503a905965578a87152229fc50b83610616359a01bc86f0c96191414f837b0d5201643fe857b245a00dc80e8164806f00dc0d284ad089a032c3e14047855a011a0d2c4ad150e2a4453f83610616158c22680cd055a0e8c3ae8494806f2df45978aab16b6499c15680368203113406787c2808f344c13c403786c24dd2007c04712be0694023810106e6003c3208557198a00dc3778295206611bc0e0c4bb1eb100de00781a50c1a0402007c047001e1bbc91988b8801f003c01b8101034a011c80e86930382186c35d8699041e131c0d384a70bea12a2007c57d020200dc916800e834f05041d241a5820240740d28047034e257a115c7fd0d5a02f20d3c0470dde040402387950b920b8c19181a70f521a6489184790c3612c411542e38a460b8a2e4cb19090e2e820d3c047034e17244988059097a24320d3c047006e1e540d38ba8809b033c026479580b21bbe06d83cf1ce518ee45c895e8457129c2fa8b1f13622dd44f2856303ee08aa23cc4790a4222bca0d41a7894e15942c387a30f4a1ba43c08487034d17265d8896089532e645cd89b10ac61dfc69287a685c70b8c4f641a7963228b40d38b1688f32c542438b9288bb036c73583cf8196033453b43a5847245bc88686651a8e1bba023c047020240740d2c28102820694129c6410c76199430780bc834b40741408141034a0f3c07841a59e2a186c7a18665041e087436186bb05b63bca078c66b0cd2183c0aa405786e640a2023c05701e204040d2832310f619040238f2101b639cc84d845d0a420c444a942158d22185436240478c820c8c6f8837302ba491c683939f026200940578046834b03c40d28215074a25e210ac10101e2015c320860d21364f120d2c0f1020200dc02c81a501b623e42e488f680af015c078810106463c84129861b1e864a8c10a8f0284a70c8c2c08d43280a11e47978253041e3d1c25b8e6084a70c8c2c092a3096e094c2548f3e898f07a430b8d2280af03c408082c30f2a234426386931e9a18643d9839d22463c0c43684050c363d0c2f5805690db1ecc89186931982022447285f1047a231416a886c91cb07a446247b38d261afc35d861b254602244724795820203c4276857d0f2a2d0c3498f4d25463c0c4ac84050c363d0c2f5907b0f6642cc85b8f390a0e0fdc0e58217158e02046e8495996864a8c349808910da23969ec88c48f2b03c408087950c361aec3498b4291a303c45a14795820203c42be93c5097643cc28490590112)) (q (ReplayFast.packedGroup 6 0x1da421a409d87ea29c2026c003009a26e453b85670b0e1e8c7fd909f1611013600185630b0e1e8c7fd804d013a427c54f409da13a2a22026c99707160132048cb9717522934574856518e1000e04e81110dc6000c02c8b388007027408886e306fe01645e28a0900062c0c152835314ca149c2918bbb01222f2a1a9c43b171904461a98059165e158c2c387a30fbe04421a9c09d000601641a989c30ac6217c3d6876915922c441b18c9e88770c4c5c5443585523262216c6a1090e248a1a9c5630cf6217c3d6876907ea24ac156835287eb0dfc1528c8c813b2e5c02c800307ea027458e8ba926fa2ba21fac3f512bd1016371805914110fd64638ba886a726d47ee8ae0868b0df41bf8b10865f407434880bc8487114c1214111983a2f12028c0ef006e439a003c0070f69003e00191db001d009e01381110689003e00191cf000646e41a9832f00060dbc716800f0c364a8c02843d59276033c48a43c7927a033c48b400f801e22421a9d35300050cbe19791cf00050cbe0078b428103486c040408381061352029c57b00a502069608080847b0fd4309823c85d74e8c44c423d8d5618220d5d08308ee09a20d0c1ff23ce17ec332419f8ac64752074cea101d203cc0758dae822318ac0d04083a74a42c2040d2a50c0d01be25d806f00ae020a037c03f0076138a02bc05d00c2476200dc3f700dd003e00191db0006003c045401981960334540400f80060dbc7168321064a4a8c007861b0032006c028c3b50696014435583f50d76143c30492db224e1974175405186a6199413682690cb2010c22b401b8976186c1b78e2d033a15f41c9801b065e0d4c028401b803600349b986068033003c001880f0c360c94190836f010238b42c0881f003215740ce857d0726015c636866500a21964312819e80af18e431f820f02aa044435d86cb0cf2153c1ae823b08a9014663686650cb216c42d08056801f000c192832106de160404480510c2a183c35b81ab076a003c06d834b267a123c34241ab86de06742be83930222018e0d5850c80a30c94044832106de38b402886ab103e1aec25d8063096e19042c992da80c71aac33585ff1bca143c2be80630d09014602884b70c82199432c85a1047a09b413480b503e10d4e31c820f069b094435d42ef8a6a14cc6f242858be2094435f41e78d86079c36241e18b120bbc6f982171f1906ae8bc8508827315240d541279a8e4a82040c00323b6000c0f091cf1ec238b41b780db01022c3c19085970932320c1a5837b2546126c34c820f04da026409381391312148c1a98ab1029a2e0a093c9c313420aac40640818006022c0018f6101b6078430d91cf1c5a4a8c00c8559181a0204175812713ee0a140ebc07325d9049e606855909760fdc1fa842d09c2138c128812703ad0bae30d844907ea0142040c4bb0c36456c04080610a1e083c35a88a10cd9006695180db0c361014276881f05d620dc028849b086a10ec1a68019027304e414ac523166504e615585230b060a544028e7d03ee2a3a00cc019027229fa00cc6fb00322aea1a6c9c30556033472c8e8b1d123a1c73e876b21f242da00cc38d0031014633580510cb10bae142859d052b148c0668b32850b167406689c283c3000c0458003239e3d8471691db03c109f629185271765078613e86411af233540f08b0d047a45f42cf8a3284fb036c044858104e312dc342401980321c3a129c67510a108ae35b866483d326fc29089ba83cf17742f841d7847a0094229809683ab09b42ec82668357151c9b4835c812f009415b80968273159c2c387a31ff6427c6908b12826f08ec449411189824da492d80bc80af17c49d1925a801f00248748d608007000c007811106e6407402d809d0d9215ec3fe86a9053e1ab411586411fe20d241a5834d034a18540f486911b4a260c02b81d48223000c007811100b615ec91687fd00b21ab40d28ff1129224ec4b88915120a34dc99541118006003c04ec05b0af648b402c86a912da0b4449d8101122900de1b48a4c8043191c14240038042003c0018111006e04dc295887b1722149c74140378042044425386c7000619045a6813709763fc4526819706d204e44f581d7153e0e3c0659341006e1c8439386e916e648ac0d582b9021e026419e9119046602720ebc557097606742be815d11b504e662785270e262e447fd84b1268223bc54f41378042000c3208b9f0a42426c5c840f1819a0a0a04ec68f0d16027406d814104a5027625d905f07c6446434790ef114606340c786b904fa3db46ad40378962186c87883d9201639aa001c037004216045cb84ad000648d409b8373203a04443638a9f089a066406593410fda1c843928b1d0f021d6c1408141013a03c426484b7173e186c5878d250146293209bc003004200dc5cb8b4d026e04e454f8a4d035f0e3c43941398de62a843898ffb116104de01b8021000648d45cb84ad06ee04443638a9f089a066406593410fda1c843928b1d0f021d6c37b8493013a13242048b9f1722156430d8ca51a49027622687ab207e1182001c00f00422e5c04e800306e6044452681391d06148c5cf8137047205840f392c522c504de051813682b30cb429d41398042293405186f9026f2c7497e85b70f1e1c2c46b4111804200dc5d44003813a008401b8b97095a091c5a68ba90d8e) (ReplayFast.packedGroup 6 0x23d44ef82b30425151e42488f28983003c04889b2893f02444f581110122003c4d98f610ac61302048c091000604443ea864522a203142b1854710bd024624f80910c1217c41b186248be317c4304c6090122212430480910be61eb43b4800f116a2b7a304c091001e4f0c4bc85650b0e1eb43b486088123127c08880911ec219dc5d48f610aca161c4af86ff0f4d19de7b0800f15d1024600780bf012219dc3de86e91896241405282b11c9519de00185f10bc6003c2b285870f4a1ba41d78a268c7f322433446258ac6217c5c587ad06fa0c4c66d41118222268400192330222189447a800f136a02944ef82b1070e34ca317c0771ba51896007811111e618944d946219366312c4c5425b8562096a260c5870f4a0b969f4898a8223000c91982e50222177400182e5001e178c538891515762a44543838906ce0ae418784ad18f6078c29387050e0e2a9c3a687470c360b340bb82ca85cb000c91984c105ca0444310862f095a31ec384876517520e04614462f8c42189605282b10e6518860078b03001e18463718ae88983000c172800f07e60e442cb80bf0c22130471582b11605184630880a50c270ac47154611944e2b5c6bb8ade85cb0444172805a87ab02340a18e2485cb000c1c8859705ca159c4aa909f029a0e1c39087230dd21d1c3a888911896186c482837121760c244a482cd86ce354c15c81e30d324e1416642e5801e24a2088c1112466000a088c11107aa0b947f243d58222003c3d38709122a12b463d8a708223159c42f8111001e000c3d187ad1ff61da41f983d526822c0c0168ba887ab3fec1ea89788b271f7c7fd8bef1baa052c93842e5895a3532088c11105ca3f94256891485cb044400780bf0f4a1ba42c989088223159c42f8003001e0b943d187ad0ed21e943748111098225e45d4877d14c904462b38ffb213e003c1c78bef0c2203bc08883a912aa0acc50e4611a682257a172c5670f463fec84f85e305ca290a263c651098d18363718b8a83f707ec14d4609863a12a22fac3631605177654f86e3157505fe2938b9082f70d940bf8e4724da1c4c0bd8cf882ff3f8c1b28e4702fe49b21d7cc4f18962b5a172c7a527d21e8c3d28ffb0dd2427c6278acc8043159c42f4003800638b40108b2f00422ce4007802100060ebc2ee82e514fd17760108b111276003c56480a50aca270c95387250a4e2ca430d80cb1a490ebe49d84ad001e2b244e18a3518961bfc38c4021800638b4007802100060ebc4fd84610bea2ab42ee82e514b917d64b7856710090ebe0018021075e003c2fa82e5157517d601085dd14c917c60078b028bbb00842ee887912f11776007802116050ebe010800f160631bc4bc4021801e00841c686c7000627e44b68af5046a2df42ee8aab072617c45ad8321075e020405f8a5b062a07dc0508e408be3000c0078af512da0d9c15c85e905ca296a2f4c19725291776010800f15ea20044b645c996fa2bd452d8c4716b516c60a68b7c87ab245495389548043000c007802105ca15942ec85dd07aa16c406d85e90c364a8c2f88b0f0b9117c61b893b51ab517be61a919f09c50f569be83d48bd316c42ec85650a4e1f2c55345dd8f9629c22d6c4ad16a506963e5898e804316b40018565001e00840d245d9895a0b422e4cb430a464df457c40218726165c01041a5944e4df44824021871a1b1c0d2937d00422b5a0d2c197125225544a48235034a312a2d6c0030b5a16c22dbca1714e221e448a45b18aca1f8c4d045ad871a1fb450b8a910c8e16b48dc8a868b5b159462787130e2e149c3ef8749154e1b5c06a861b0bd10c0e18a83028b530e34363937a8b1329444b1924315d90b961b883930afa4b641728ac721ae16222cac87914c9164e2a48e388b132f840e690db0361160e60e89788abb312c4824549814a282a2a3c7a30f0e067a288c9a30a4e2aa20f4c1e90a4e148c59144c78c2219aa260cd4f120e029c49543c786c62bd200cc019078d025e444809688971b8c22544a987061e120cfc49f033d03561b480d4891316a4244426186a2098201bc361006d12661c086d4892b003c020443f887e33ca247c39b1d0111c61c088b2886b15942d6442d872e352212ec551194d01361b5825c80070134001842d09462eb2216c04d086a10b43718470885b01342168b2f078a11c62388bc488ef003c491442d885a013455544718c3615ec35486d90d761b0c3fe864b065e0c9a216c04d086a11c402684350006003c02c842c88e31b8c02c8bc488d30c4c5be4461894e227a216c4a7126a10b444f443b887621ba21ac00306a7127c5cb41a586d61c6a026c49f0007013400183530dc6270c59c886f0ffa192c0d2829486a72c74001c04d000610d43718353178a2aec50486e3213a1c843748523179611845328b0f16ce0c641b0804700b5118693d805a86a715ec1a984610d5221bc3fe864b034a148c0808bbc88c321bc3fe864b034a115e2918aae86a715ec4d0835313f110d60018435153e2e5c229c7ed175110d600184350af61aa44378a9f0202148c3fe864b034a2e5221dc7fd0c96069221ac99713c610d43f689ec886b15ec4cb83538d5204020bac3c5178904461b28fe302ea49b2026c04d0222159c1a985870f463fec4e18be316210d4e08888c9009904460018a7f009a000c4d08fe50f5a))) (q (q (ReplayFast.packedGroup 6 0x4bf42498e67081a26ea00cc101140e00641f980bf006a26b447689850142184a01ac1a50032178c1f980bf0c7e00d44be88e107aa06bc4d3403580320fcc31f81a5017e262c0e783f305ca268462080c50069073e1b5838f250223ca0d2c6f1003100d671c808b18961c643c1836b0ade229423286450da218ac1158034803300644d689bd0e1e23b200cc1a5017e18fc00c81cf07aa0ee44e143d592fa263c2bc8be1235a050c34143b985ca0a9c71542e591be15e45f091ad07a9073e4e1857313660b9447940198c7e28241dc8e2d18c600642a390df1c621bec38d41a58aaa3d848d880410e1615ac0e781a48e3705a406d919511e2396a385c0190e151c3e153870f017e0a9c387927f13091c3e7b08c65133600744fd42e5a3da0b9439041a5934a1c3c0d241cf91e64df44e140198376073c8cd8c65003202643e889b5138a23d4250857106f60a9c63541cf94120e540e7898a8e1f1284470470b9ec231944d141cf936637344798a09138626cc15380c92685040650381cf020227ac4fc86f107061c2c47989a105e20ad44c5836524f61ba43b086ff07451c2e3788573070623cc065926709421c9437b93570c8a35fc4f982b5263d1b5e15a928a8c5b0c4418b89c68b83170465b4101820227e22bbcc670ebe09d61bf82a9251504064f58a07039e270c08088f3094215da080c2751386040406483810dfe1b5c9334577a5fa1e3c385862d1a5504060dd88f50aee4654473810121be23aa080c44d093a040236bc2ad0e4a3fec3a0875f07460cb6196853b13b909d650485471341073e50386d713f227ac4d98ded04ea073c504838313164ffc37fc31113b909d615988f2839f155447980a50dfe1c3c86f91b1039e09d44f9470f8e66268237fcded11e6155437f90df2362073c4fa8275811201041fe807704e91bfe05289a30702205a37dc4ab133119de33b83fa8de70ae46c146f19bda282236bca0713f2270c36b86f1135627b49be88e88de31b5c4d988f3054a08d49778a088daf1b5c4fc4101820231cc35480408daf27ac36b89c28db3113406684a10ad21d1236bc9b3054a339405f863f1c551b56995831722411ab634e8d508d07269c9a689ae8cf718fc71c4677996a17fe2ff9065053518fe31f80a5014625f2339c1f7135118fe46e80a711c118b604c80a31fde262a1e1c6a90785189615483a88c23280c504908513b90c0e18982a9265e0c0a11fc23f0049182618c8361074517c67fe85ef86c60dfc6ec43b386de0eca2ecc3f116d1172e0a8814f1511172615192e08b8f14545cf40dd8a3a03722e0c7270fd24e722dec6930d8916c61bf85a48b5b15fc1cd910922a1162606282828a8f2f74687450782a220fa194c329105113362b38de310bd1326246892a89830df45c5449f86e608e463f85c084b30d8415781e304b20cdc1654477a4ae0d62202c7a30fbe30145b943c78a3a12521d3c51d12e90246001801f8a3a0102001c09113f2024400184c1000648cc048800f080a0f1c00f83a708ee148c5df4477893e0c4c4a8881115b9007e0488405003e0e9e1c1837d16fd007e2028091003e2c3c23b800f078e0e9c3b3878d0efe25b224fc3a70ece148c3c6877f12d511de18c849e875f0e04418401f8122000c202801f075e1b8c9198a5c875f1014048801f1202003c51182b3075e28fc1be85630c85068e3af8ffb24cd007e048800f080a02fc001801f0dc648cc4b78d7115ed007e048800f080a05ec264801f00b2068c4b7401f80060244202817b0992058400f800f070635b42b285870a46149c2c484771a2225142668b5688ef1dfc23b44c9801e24449218a6a898348cc20284698dc62f1200fc7ad0ed211a400f449f86262cf2202c091059e2e5a1d7c36306ca288a167c09113f2000c1c88091059e1f4491985e316ba29740078b7f188e2bda167c0030bc602441678f61001e1722167c00307e6000c2f1809114b62aac2d88b5b103a2fba0d1d24315ed067e4d688ed24822612048c5d90121044628386ba8123024400192330222067c0d18e83080a27b20d1c19f000604447b0800f246613b42f188f314121b1c2b289b3131627444ee80a5089a317c0cb836b18960e2415c862d0e261c642f487970e121e0c12587ab01fa1084264904d2205067e00180912466067c02d800f059a068c29183af179612ec2ac8beb059e2d9a1d7c0a5017e355c5d441a381221b8c0019233033e068c526805b001e0b342918b9f097615645f58b4d059f0c9c2f787588347067c0488565000648cc02d800f059a02942c081110afa0e5c0d18c4b017e1c648008e31018a0e9425b42cd8c222c0a0cfc11100060b3c0cf92331ec2299462587190e1231ec4bc419f859e044400185650d8e3d842f1819f120a290c51d80a5089a0e2418783af018a149c2918a5514be186c692874b0ea60b340a581790b7a03dc1f787050f0e1fe21d7cf611486178c51d82b906ce003c05f839725be058c0528201056231ec1198c1b0eaa1c120cfc58118961c4c3c3879d018a317c0cf862b0c8a18fa167c003001e48cc581811100063d843638565001e289c494844d032e028c2f183af0a462b7c56b87130e321c5c0898369061e0ae43cb87830e920b3c99085270f56171c33986830de2172a048c0910b5a044402c8091093e13041b185630a8e) (ReplayFast.packedGroup 6 0x3e1c349901123261b12109c08714fe0454191893b163a14142c18b330a4250bc59486a9190507a61dc8194835b159c1df4115960e46e404381ad138604540d4c5831639045658e8a7f162202446f087210dd207a451a83650352043c08a86930b72326c35041e9988a07a20d6c1ad138507a631281e90d521ff4437861b0c960cbc35d41ad810e06b453f8b1d02f628d20d6cc45052902c61e78930810f02c40438be1160d021e0588087163902c60588087035a4d4c5a64103833a21d41bb804f1a1222b40d8835d0426040a0d6c617035a02c404391cf1281185e0d680b1010e185c0d688710162021c5a64617a39e185a160c67d05811bc605180a115a5185e5678879146d173656394528b8f173486c914088b7220c8a59004835b021c0588b4d26a6021c0588b4d035a07f422d894915ae21e42e3861703d61e4a30bc00d00122b1c60191408b8f186c7b0897f0a4e28e222dcccf263245043ce845a835b02c4043808b169902c605886fb0359151664a92f087b7185c1ed450189623602241c0c50c0d06b62a380b197c2021c5d48545010e02c4241850100821bc41b981ad0b8d1bc602d887915d1140600782cd10f2016a241c48712bd02c65f08501149a0c8c058805b17520b34241937d172d14063788a4f11fe1c040078a4b147a30143f386f70a024bf45234501947a30143f386f70c8e033428a8d3914921404522470198a2287a378c12d190e14cc1ba83230162455c1a48a7c859f0b3c366c55b22861c040db46038d2614ac1ec86030d75058e2be819d02c61b34227908a8a8b021c39986f08457155c32d83d921e2151411584e88e6702445f0871b8a4614742938b9f172214ac5d2470f980a2752026c2a700991bc65f089ea8dc30fbc28746df8122274236dcc05136d1b561b981ac8d4314742938b24822b2ccc08a89c28c4b189428e8523166104268a6812902124462312c9bf0a2a27022cac4851b41160e3718b388aef02445044509847643ba0b1c57d0d26074c25d852b0dc21aec0b1907d0a1113163718a090122149c28e852317761b545e84493958e435a141d0fb02ae45445fc857f0d9206742ad87f117d202542a784c50427168c0ec41cb8d3a5072026c2350099062e5649243146903765328b03246e25e2043c0dd010e2c1c0e582130dc6062c59c42139276072c19180b1092a062c51a8b39056a0e0c1b292831032328459784af0a2a043c3208b2900662cca0e5c32303961b8c59c893b159207641598691094e454406285950fae28d20e5c93b15920d8c15981cb167201640208b110ac2129c10941cb85660e0c64687610ece1ba43c692370be628d42418b2e810f021c4a482ad0396030c32289fd0d322d04066831103ee15dc141832b09261cfa0e5c6df01df1b8c5b34087810e037407783230162062c1cf805b092a0dfc4bc890506ca072c5ea87eb0ed218920e5c69d12a9021e06e80ef010e1b8c1b98495001e062c36d81ad86461a4c71a86bf0d8a0afc991408781ba03bc19180b1092a021c0c5c57f064607643488d0914cd02c60969217190e02c405585330436072c5a5818a810f0ab41bf8087090e29949418bc4810f1904243851b0a2a2eec0438bca81df03bc4a480ef01ba0c8c1cf81ad0de2016a0d6c0dd06461bc40d682a5125106b61bf93c307521d7c3ef858281df03bc156837f01ba1a843718ad716ce08d41cd80c300b2191402088790db228ec5ad81ad0e1714545af46a1873e439c35040ef81ba03bc37dc3230de308540ec45958906501c90b40ef81ba2114077859510060dd402081b50db714545e54595873e165416640ef908a17d4156837f0db603bc4018375008206d42b086f5095a14545df40ef81de259c3b086e900bd1b6e24180ef0d430bcc4b345b98d26302a06ec0dd0b721b8c2a38a088b7323cc4e185b9090e282206ec0dd073e24ec350854700b51a86350854712f11a8628e84950d4224a206ec0dd160e02442938b290a3a148c020852b1665037636d86e30de216045b3805901b91bc6156837f0a3a1b8c1cf8041092a01641668b8b06c60c4c1d187610dd248dc5328b0f02c91b6e04886db0a3a010402c86df890e2d9a36dc51d0082016429384871776148c36ac52b17951abe2ab877283e743940f946839dd24834655463f82a64bfc0e245898ea61d042c49150821b0d040864635801a00240b741799d4605e46d846139c1e105470045f180920fa22c9ca6f03c62a12272c6df0db614f429986b509c915be2ff9074860f054c1838cb683e707cc90684808ad31d0c86e449d8eda491a0d7c44d035d124e3a891d6891f17c484e446587064032231c6350b250f561b286d4877304840988024865b0334065899085cb25ec0a989808457043c8de41cfa16a1d7c39d874d091d06be2b4922e834b113424e8462820318540a040358ca620843ee4019940e040400c91db26a600d44de899b11da06944fd8d270e4a1d044ec82ab0d5d069601a89bd26a6266c68083b30d320c2484e87230ea227641908835139900d69a98035034a268201ac1af26a6036c1b78555233602649a8808b237246c41a5830900821c6c01a8991132a264c32382b9219906be34d8a08834b15c4479898b138647b406487210e4a1ba43a0832d105100d62b9844d09424d040658e6b0e4a214c25a86f70356)) (q (ReplayFast.packedGroup 6 0x5ac34a9400827b0b0c17b813d02c5078600081df8c2226820bdc99d0a2a267a0b1c0b905860bdc2f18001134226cc4f58a0906c60e042b389dd063e161c0d6875f0dfe49b205cc2c305ee02e428e85230a4e178c0b1813d00d2186c258860282c7178c041865310de0102041c083173d058630d85bc827b0e6432987dd1eca1a9c06f82410fde0bd209dc95505622b7a05cc523017204f4622813b0ace0e0457c836310622e0209ec0b90a4e148c28e813b02f6297c52a852b14c104ee29385230a3a00045578aa70a562aca05cc0b90e3504965ba923316dd00465c592331709000616182f7000200442f18bdd10aa0492034cb910dc62eea008c00105860bdc00880688253178c03d40118002004416182f717ba178c03d8163003d0496048807a8023000416182f700d20b0c17b801101a6077c0008011018a02e42a3807b059a016c25381090fae148c1598b9e821329943718a4c81730b0c2f182f680d32f8403440838dc62f2a03dce831411004600082c305ee0e5c2cb801100d302447418bdd0aed004600082c305ee0e5c2cb806900220dd4092918b26222f74166805b056201ec04182c903f63af46e08ee321c2082477a4083a2ce07bc26686ba80f7156c1ba86910d1a0b740f086b9028211cc0dc406985860bdc1cb801106ea04940208bdd00d2151435f40698d1a14042cd401180020b0c17b83970b2e45440e4900100b615f47468d0b017235049d684b12159000616182f7010600440348003033a0dcc11c8693072e14a406880d300020b54133807b181a0b2203dd0c5027a3a3402281cd0a7a211a000c0d301a200046068c9680030dcc11c92f3185a0002034c2c305ee2154008400186e608e41cb819d0a52034406981dd19164534000929c8023004416182f70bc62f7400180410ac2024410f828a8023020c16182f70d260e5c008806902120772034c55707c604f43b884e91d1a4aba008c2c305ee0e5c0e482c305ee020c349801102520e5c8ad8109047e01a403d41298aae0f8c09e87710451004616182f70106155c3498397002204ec8c58261058e0ba497b8c3508a500462ab8693072e0584008914d039a0efc3ed40118aae0e5c7468d0b025202e41a8834321464bc49748c3500221a2424041618b060582229d31509d104a630b81dd097e04a422945298472185a0cfc00300821584048819e8107020c233c00328010a2e2c387a30f5a1f7c3b486070b720d8c2bb86ff095108a61cb8e8d03910896837911c83c31a4434686b9028219aa074c4a712a9020e16182f710aa020c0448501203a181414540839ba20784041857d0b360102041c2c305ee03a41cb9001039a020c89c807a83c33c5430d82291e8503a616182f710aa08941ba8669011214a416182f710aa08941ba866923160b1c02081e10f9e186407484670c4919a6280909b0d1a0afc97442258a520b0c17b88551e423c54112828b1ba114a629480891e423c541128dd08c4b147447546198962166a302c3751d79166e28e859a88f718141ad428b872e022498c91c3274e12c40e687db0a6614fc23d408381a63c541cb819d1e86020c10e828b05aa3bca30bc39725ee07222a2c4cd20360d4415f929305390b1e1ba80d101a60b1c2a24607935230144da45b98e1e27b22cdc5150a3627c20cfc21f017e19ec0cf45018962131c06f8501105908fe11f820083f719440fd421f894e2d4a0f0c1e122ce087a23dc03f08f5160e25d92f88abb0f8c82f4125872e04948c581dd2622181a266c5a30b3e1ac2196c32d2329131625388f288a74fcc17443bf8a7a04f41f184e8867b2f2c8428b8085ef46e404e8135010e0bdc19e89a113ba32dc7fd875f077e31144c5836504e90efe2769400867b27ac17bc51d01390af60b485cb1d910aa6389855c851329742b3896f0ef22bda13fc2190cc502768dc809c847b19a4335860f01bd05d606f8fde813b04d4043809d02ea2e94559823d06460aa45c280cf062246ea11ec091140505d604e8135010e000c19185b9047a05d43718b8b25461fea0bac23d02ea0efc2dc800f277e4f2c3b3878d122a17cc55d423d82ea16e411e84530bb908f60ba84cd153d05d62dc8b9708d22aac2dc8174813b010404e8135057a09fc2dc8495047a21ec262427f84fe16e424a8a4d059a333411a909d0e4a1d0439380cf071606645d486c70cde191c5b9833d05ee0a22288c2350546482213fcb0f092a144411ec6e3203a0e2c2dc82cd179608d415280cf213a307c39286450e8209fc0fa85211776186c258823d01be198a288cb0f173e148c29089eb17220c8c29442bd857a027409a84950b720f142cd8b02857b04d404e85b9078a2ea204ec087013a2acc2dc85dc813b021c5598087026a0af424a86930c3214ac43d8a9f013a1edc28842bd810e04d454f8583001e4f4c9e5875f0b721f7c60e82bc8b73407435487fd10de192c19780bd0c2a1aea2c1d18b0ab60dd454f800f27a64f2c3af87670fbe1e342c18df1064604b40dc80ad1036228c0c8806100fa143c34c86a917aa2ac42908aa88b071dfc9ed43bf819e29ea1dcca710142245215ec91714323fb4539429582be0ee209acb07022b04548e7813484270c8c3fe883b10de192c1974135822a0c8c043829506e6003c10981351c6a0af40c7888b20210a5608a83230426) (ReplayFast.packedGroup 6 0x1a7c271868f27e1089e124811b00a230f42b0802104c22b641178aeb0b0e1eb41138ae084c3014408d824912f206d41af8c3d0ac211845d482b309821bd2124c11b0fe20142117c92b095a2bda0f0c02112562bdc56c80ff8a86161a028c051094e473c02880ff00422c0c56b84d715d103fe8e78051094e014401080ff03c215849208a4d0516290a0f0c5612482299207fc561248228ea028c051125103a64af828b12a901468e7895f004225e402880ff0042252414580e8839f128c4a740ff92be15842c387ad0ed21e9437487a30fbe1b1c1c18437095203fc0cb9421252e09243ab82c5129103fe60288fc81a707340e4853d01a6034407f86af031a4c1c0068084835b03fc983411b84c2046c0f081ad045e2ccc57c83671ec2073a130c1ad00422d7a0e7caf9173e073c5c041ad83c22fe40d641cf86160a940e7422f97ba078210dc1e905050786179821b023608bc0f0887104c2129c424832e85e707845e5426196323144572422f843607845e586f90082129c5c083890395086e0f08970805300340958347005107ee0fd895483d34e2c0868157045e086a086c3970fb6073408f804f0a7a04320f0c1ad18621be47cd411b85ee2be417b811b03c2490c17b82610237046c02c81e9010e0d8417b811b00821584179892515860dfc156864285e70cf49218a3105e60fd219ec561120624dc1bf82a51a7e50944b5851b093625940ec859f07b50bde0d68059023508165ee808683d32f7408dc205186207a408d835105ee0cf42b2831e86a3046c4b8420583d2046c102924315f10cf69218ae4840b081408d81e0840b0814020432f890e2b0a102c56103d2046c10282f7063f0e0c19742f7a4862bea102c56103d20d940cb811b004224944b989470d8e0e0c2468317055e1d7c3b39273284a1f7c2428bd509e21e620f4ca5f0237081408d81e926561ba43d28515008230c416ec77f12bd07a60f48021186225049218ace83d300840f4851524862b5208dc20505ba0bdc08d831717cd0bde1c18565065e0e0c2b2802112360abc18f942485bb008416e82f70dd21d843d2877f09910cbe25382b528490c7e1c185650d8e0d940cb8ca10752132c3af87970fbe165217bc0211296490c56c42dda656252c91b8ad8840b0b545328205144d0b5637c81ac85931eb43b4848c858f1454530428b980a3fcc4124261a39e292211fc2b9061a4d12102c90518a228d20fdc30b08c907868e7895a83bf078c2e441ad8a2a0102096c5a916e504560f18a1a805b0d64314402185860084043802d0002027428a8de7155d00b6016812d02d6000401087e10586027428a811509da25c466c8ffb0ebe0fd4a16402d8586008404e80011bce00b2096c2c30042000404e812d0fc208fa096c2c3004202740008de7025905ae8e78000825b13b40f04125819a14ea090c43319b100860008de702420084092816b025a01042b081ad0a2a161c2538912835b0e7c3d68769279a32341be8a90825b000409081ad004204940b5812d040a077c3bf891483bf1eb43b481fb122905ae090802114e1049609080210002473c54f4021800206b40928021005a0102092c3c9245900b628a833c804300040d6802d024a00844aa4125864637c4096837504c100860168021024a00040d6812d040a0d8c2b38979063e223a016c1ad00420494000812d005a1d7c7fd8fe10296341a092c00109da473c4af813d071e0e1c092402180020084020816b03c214140ef41e195be42140f0416b8002473c0b54021800206b40968df10646473c102816b06ea0084130d18b0ab64bc40dc834906a202b440d88a325960642010c2610516008457a428b88c61e8a130c5f512562bdca0c8d2e82d705ac48f41e195f6145457f41df924a1454290832312ea078449041ad835a077c4944229996e2dca102c323203a1aa43ea86570caa081419785cf0d8106b60d681df024224520d6c1df120a077c11485e306d6159c4af89790702255418f8587035a1d7c4354241a0ca10d2114c1df246607be4b881e98a2a25d20efc1e903be14140f78229008208fe28a8af8845338b40b541ef8a0a178c6908aea83bf07a40f79233008214540ef41efa48607a42f185051a42293a0f4c1e90bc604840f792431432204450641fb8566126464641ef83d2000419181212486284c28a85210082283c0f0d01d0d5207843ea41e9824229c20f0d1c50409077e09e9243070e29020cfc549142229aa0c7d243147905ae38f8ada82c7499c4aa413d894e1e2a098c15308e104865ee81208253034406981e88243000409e8121072e49141918163025104860908131031d058e0008397248a379c09e816302d604840c7c1830fb505ae0008397248a0c8c09e8de70d2246440b1868d0282063c28981570859058e03f88be827b00041cb8323032a064c090813102b6077411f412985d200f40f79167099a1b02000c1290172000416182f723b642bc03d41298172000416182f7215e003c0f040b9878e000600082c305ee02e40018091025248b429e89a11406058c4ee8cb70e421ba45f5816a825304f405c8091058604a417b413d81720b0c17b8163027a48b429e8beb033d05ae31089f882c702e4233413d8172000c000809103bd02e616182f70172178c09e807b073248cc7b2922d0fba14f435380df0482)))) (q (q (q (ReplayFast.packedGroup 6 0x9d401b8041060a290c4aa8b11056a0dfc0e683d50ec22e04374851b0d1e08ac5bc4305818619144fe8699025e076431e8bdd008215842c2851b060a426c9f64305862e38fc231814b09ee1d7c1828787108109d609780410586156c10d804704ea42bc3ee8653245a34a434c86a305c314fc06f81f305ea185433184b123960b848f5895515b617645b480cb03c601dc73d90311bad0b8654a835f14d109d6097821b008e01045b9813b963a101454f4047825e01044198047121629fc548831708c60dfc0fb82b90ebe1d342338202825f04bc01b80410ac204ec5ee89fd01860ea434c86450a36145413a82d1031e03c451e85fd16d5063e0ec8615073615fc4ab818f12b50b460ec8615073615fc58a8b19031f063c1ee93ab088d03c610181f705561d4c3a080f084eb030c32289fd0d3200dc13a8a4312aa2c442fe8b7c84eb0b4449d827524aa080a168c37d062e0ad41d18e3f0ebe052c3a683050406031451a88a5165d080e186883483ff129c168413b840642bc3ee869903fe04ec8f58b7283ff2a449e6830d03fe2a7a101c203008e00dc19782e1080a2532197c48116110b861c58405147a4a045b540478586011c49d8955020e0cba023c047056a10e2101c037121629fc54f81cd1556245466b8a168277354409d83c112a907fe1be8aab142e2e3453841af866a06ba0e6c361062e30ba097c19b00821b24161812f17ba07642bf839b040607342d186150b5a345c992800b06ba0ddc0f590b0825f14540ff90af07321f74329922d0d3214f4299812f152225545b9813b078104be15c812f061a4de2097d3cd061a119454c8a69025e0b840f184e51ebd11961618a7102da2abc68e86810d3d07fe28a858503fe2a444aa804716d62c245b682ab101a04bc2ac809918de06e41bb8ada808f0d845888317008d07fe2328abf03fe11cc21c848088e72afc80a8a7e88cb0ddc232847309030c341978b1c88e732dc7fd875f06c2419c1bc44658572145428d8561121629fc18681f7070a119454b890d079e2a5454c861b025e15640dc80991a4a1d4c8eb846789f20bf2232c46315562abc48a8aa70eca04bc2ac80cd0c3635d469243c187022df41e08ade88c70d8498741b3a1ca467c0d942f59a5200b417a41ff83fe21940d0445393e614844ff444f9682378454344439146487c012443782120f5404144358a462be2216ca1714861016186832e8763186c1d843f593ba26844e8830d0de62714197c2b9019e07dc19740ef81de2d321e4c3231c9d0efe1a18d68877b13d438143a9877a27f21bcc4ed0a2a50bc13a8b8086eb289c0f18a3a825b2ea40968b1c86d7145404143638a362a9a1afc1e31c3108be117923086b3146c034435186ca1eb43b487fe868f2e146188a9086831aa4455886e867b1f3c26a432f870e18fa17bc57119cd0b8617080a885e70e1428842cf86e20b3a10fc21f00310276276809c85bb0dc436642c98b3e122205cc17101710b06161809c8217042c16040af815e1422048c17101210b1e513887715ad0b16538892926822c0a113c4a7044d0abe256923e85170ac4771411ba39e046a141c2c714bd09863858b6284b34bd45b942498ac2159c54d424586ce078c1224241a1221e4a114c37f14fd04c6098894883a70c5c12c416d83c62a1a08dc11b02da0b7208dc24102da046c3d18ffb03a62a7c4af856723da15ec9168b1c83a701043d18ffb03a605b411441d382da074a120c16d023618ea113c4b11dd1073e28d804082db073c010816d04820e0456b82270ebe1ffa113cffb044e073c08d926714e1089e49481cf844e1fcc1138021039e252412480410d5248cc67a893b0c8a3092124c56706c604c60988954839f089c4bc82af07020d8c6468631039e1d7a113c227094e008408d8a870ac60b242c34245861a4d8a120c11b14e103fe25680fe847f14144a4422782362452112c2b925d632da0f0c2411bbd074e08d8a9e82630c2c09841cf9ff61f7c30e412383c61a0a08dc0430236048c192818e8247010c1cd857f0236048c714804300420de409181d326e6073c4fe41d3a2a2010a0e7c39b0d92067412280c2831f3b040ec412397ba010e02181d30236010c020857d02ba43cc41381cf0246129c34c844b283a0e240c78ada8247048c16881230236010c020857d02ba43cc34c84bb0a160fbc0e78565248e031492286f906f61b4c3f386f7092e191c4698934835b12ec2be815d0a160e5c84c876d00ce03440d641d3986201020e7c1230086010408d8461104e073c2b181e11451073e02180410236209c4bc924314c9048e08d8043008201460ae819d0aae12ec2be81d30c6e113c3e94043844a010c11380510492046c0da834102460cfc0979231187a073c0a58261047e2b6a130c28b15bd092608d8c3d0042129c567844b0d3a2b32112c051044e010c253811b187a158442481fb880a161a021c227023601440da834102460cfc0979231187a0084021891b123e073c112891c8087089c124804300a1073e1a381c88087046c0da833f246230f401085811292257c0fd822f008614f40e781cd044b0ae41858d8a83f748c430d81b506860cfc27681fb092643b486b8225088507ee0da834306be0cfc61e81c903f64bdc55f4043a46206d419f84b7045e14f480090d7008650f2117c12f0ab2) (ReplayFast.packedGroup 6 0x78c6c38dbd00e6277200ec2c3008e0dc42ad804d055200d48e7801d136602042b2880914e1020653985671011007615491cf010200740f1814f80e636f4113808881030aa48e781e303be01cc6de80890962511a00ec2a9054e00744d0404da1ca467c0dc4047834228d4023804d0082068424a82a9006a30c44c5839305860dd418d82ab00e6020452181f7045a087c0a7872e843f2f948a58cc68343011c02680411862125415481a1022a1c643848ac9138602842c2924883bf00d450441a19862045438c87390726014c0898717000a1c64384831b055601cc0c0858502964c3407d405386d226cc05081de809b473c029804d239e14744e1404da39e0aa4026880f0c82068410f851d13b9087e044851d256e27ca026c8790a3a26ca023c2a9008e013424a821f14fe28d41548035022a1c4c7fd93411671087e161821f1316285c1ba85670556201424d93b91dc5087e08a87130e323fec3848279134201cc1558585077203f208ad237189e26ca026c04d14fe28d401a8115071e51044e141158a3a2712026c04d00a714744c5404d806a0b0c10f8c5307e9011e1548035009a010424a805314fe28d408a8acb008e2c4a029c2a9006a014c50b8a43033209e4390814f94ca16a451340538552065c1b48053029e1b1c13687131ff609e454882c914e109b691b932b15f1053e01a814f0e263fec13c8aba829f48dc9958afa80a70da415480530d8e0e341368a9114e20ae40a7426d8aca12ec2ab8369055209e406487210e4a1ba437b923703f248ac56f8099021e0ae498484e30b662bc41f18233095e036c877866f0c8e228c34c86e1092d014e01a8abb055200d413c87210dd20372026c04d146a0134029880f0a362ca2029c035009a29fc1548053022b0db45644053959648dc3898ffb196e2c4a026c2a9009a014c50b8cd90e42146c08a880f14a904560cc803514ca289c2d48a4280a7014c27694090242336460c8af8809b10b4154804d00a70dbc9a8880f0c820d2c136809903f21c4c7fd827906c501361b482a905a21b1c1c6804d14e2336439387e915be4e7408a869d04f6014a026c121009a18ac1d5836285a30aa401a8b030242013431583ab0a362aa2164c23523650aa6154817591e6024429181750aae25c20bac5270a4614744b48971008212c497d83d924761a2c0ba8250855300d48e7805a852325b4154892884c7033c49d404f833a0ddc9598875009e0baa11dc55926fd089613c80c9071615a20f5c0cb01f2465c0df417b9fd207e20a7c2350bd104560cc822481770e1c439404788664bd201ac035008e473c2a340af84d209ac2f0823b008a11bc05d4035808e0e5441180471c5a010401a8915127610144aa405385720e1c1834035808e0b241ca80350ca60efc8894035808e38b4020803500a605a405780470d36036c1ca872d022a098c14841158192398c72d814f05ca048433940af808e014c716821f0081014e023832500a6011c1d980db1c5a010401a80af02f6129c065811514560ac43eb41158586054c65b87210dd248dc08a830d1cf2397431a81ea82f7036c02087c714362af41b4838702a60c348f584a725023a4c72e84f5158212c48cc8e90815f0ecc0578121085902be2028ade80a700d402383b30b6e29fa01ac04706e20e54164817b0ab2014c3ee8653245a42ec35186b70cca14f423b803480a7011c4058e2d02f605a42b1804100a602bc1688a7f0a3a0a4606d832d052226da168c21f0a3a101425389a9054e310c03880770852275a10fc51d134102be2b180410122087c19680af134a26f44c889b7014a0ac41c38c6a815f0b444d04053808e036c0bd8e2d00820e5440582c902d21cb40578091043e0cb402989bd132226dc2268153077a47aa029c09100a60b4620289dc815f02bc4078d7901820fec529417b808e38b4020837110160b2416887dd0ca642ec34c86a30d6e199406f80910a2a05ec8f589da85a3011c716804110160b4428e8515137d0b460238e2d0082202c28e851502f610144ed4053900e2652023c0470a8e014a115c22b008109d60668235054e14bc296422b8a3a27aa101c2ad0d0d014e029895f00a6011c2b18203041748cc3ee804102d21a6410589eb0eea2dca105c2c313422a242e5830f064e3afa101c0db00a60f3c02384a708ba2a7c4f58b73115202440a684b11cb623340b44053808e080c47989150122082c49d92330fba010434c805284170c64247909d12521c847f886e9189e2412101c047040642bc91987dd00821a641058d5113ba05cc56f420b93422a445388151056638fa101c04701b6082c101822b001e233473293c1056610d2115c047041601040b48e5b187e270c0a78a7e8407129c023820b1cd6080c2588002841703340658a7e8407129c023804102d231a44e18a7f0122053c06584b11cbd063e1b0831705c504be35486c280a725546a88914808f011c00792330d52014c09d82c3025d04ee437864b0ffa15ec30d861504160d02097c6bb234a42c2023c12f008e04ec0ec82030082063c28d8b688407167c25883da831f030c32289fd0d320ea45ee851b0a2a0b440c781f704060aac2c4413b80820b0c09d90af0fba194c9168d290d321a8c29982e08277010409d80db12aa0f3c2538e6b0a3612c45b44047808e04bc0ec863d17ba)) (q (ReplayFast.packedGroup 6 0x6740438f6102162b5c81c80331179042e00891cf13a20384054807b094e3d846498a3a81c300448e789d101c20f1c56b40e1837601ec00891cf13a2038409a844f0e421ba491b83f3147503862b38011239e274403d8805094e01ea054c011150d01ee0088948806b00441024029872e043401481c8803b15842b28a04802300d400880a901060074291807a803b00d405480110106007416a85dd0216125407082cc821702a401a801106d503860f18367006a016c02382b9061a4bd43908747048a134c16540b58196213497a40a9803a0e4400882c3239e02a40cd83711686042c02084950006156c02680b50c3612c4280866b0d961a9435d867906ba0a3408a40b585860dc4026827d016902a68e7801d00220b0c054810b00821254001812d0c3612c49dc866b098e038408a412d84fa114a085d1cf021504562538d6281c30a4c372909128660382085c4ed00225002054d1cf02e9011e3068b728023011c01a80a900f60044048808100d2016c03a801d1c3a0b342ac82c30112078c06ec1b31b7902a601a804700220074054800f092a070c1bb8e1d156a177411d80bb0132037402d81990c36032c2268d250e4a33ec0df833509e61e6a06ec03506b102a601a8047059a016c16180a9102902ee2348b96816b02244d989f303c60ac43174047803a0fcc008c01d006a00441b08047092a158411c800f073e042402d86e3016a2f1402f80a30e261c647fd87830a3601a430d8d2524ce315c3d580c50bba18ac1e583970cca0a5c326865109ba2f7c1a640b5873e02d2023c03500220e7c02d86e3059a037415986e90ec204b45c54011806a00440238109006a016c24a8561003a08e405d8b97095a21dc05187130e321e1c3c1851b00d2186c2268c570f56349431583cb018a032c33285dd0c8a1934328839709220d3414b83ef17bd02ee01a8495016b190484d8358808f476c00e403386de0e4411c847f0c82155c42c80b508de31b496d835d02160b4c2744011803a00d4008803300f6024428e80410a4e014c0344033806a0044084805b059a48dc38c87131ff6028400e8033008212ec2b18047172e2ea49a085dd072e426406283a50ed9011e0088035003a00cc020810900b60b3491b87131ff606b412c85dc806700d4008810900b60b3491b87190e721c4c3c3871d0142065c2b0851b00d2186c0198b97095a317c2268047175100ce1d5862b04b5004600e82c3006601040088003017624144c5805306ea02a404480731ba6149c1588a20817700740018175022a1c643848053017626cc2938af081770074001805302ea02842539249247a27ca029c5010d164bea008c041003a30c40298011120a285c0a7856714860e1c52d8a2714aa01b60528862802300d400e804100a602fc61883910b020da44338325068600440ff80bb00da1c4c7fd814f096e04cc162414f8722219c1a183250fee3b0435286ab028235a2099c0a11c921b1c1b49341068e2aac15c838918be092c2f440bb83fe1b1c1b48197017e0074148896d125224544aa8ffb014e0e3c62f82b904de1d54062824b049a0a747248e3b0c9a197c0f3401180820074618803512f200445398af701762b82008d2370e263fec55d92f50021014e1c88867064a0d0c02986150c1e0a143268d6880a71b1436186750d1e08640994033806a15848e78033012227e4479898b136612b443b81970e261c7428d878713e6186c2bb8c5f089a011e363862b0a62199427788428067007428d84ed076214744f9401d806a00740d48035003a00cc03d83c700a500ce0298495003a00d4019906706d500ce1548033055a0dfc00e80350212011c0a78436808f00d408482ad0dc6011c5e2414f803a00d402984950552190425380cd029d00ce029800f003a00cc833942c8067007401a82a9021200cc5cb88770e261e1c97e8ba880670074029800f285a014c320801d006a125428d80690852196c019807d0bc9053e0bd809921e20d62029c01d006a014c0d4412d8616118a029c01d006a014c16640818c3612c421483d9037a1104030881b2142285499d405380a61b8c1548035019a2e2c185828f0ebe1cec179405380a60e34363823505520a9c1b3801d006a129c323922304ea1cf419c812c80a7007401a8ba8808f12b405180cd02f50076023801d0122473c4e14047803a024415482c3008e014c1b89353276a053c4fc89b3014a078c71381fd01023044956414f80a621c40234053808e4d4c00e80910552473c4fc898b10ee45940294047806a007404882c3008e12548e783f4808f007404882c3008e053c4d98325187a1af48d48ade829f007404882a9029e27e463789a0829f011c1b882a9003a0b0c1928c3d276a1af40a78d871521053e01a819904f231bc39081a11789011e00e82a9029e0a9c023804100060aa400e814f054e011c02080bf064a4a8c0dc8a91033e07dc1868e40837300d40cc827918de1c8414481a18b522df20a7ca71058609e439086e9058e2bd2023c367046a011c50b819f07a648da023c12118de296a00ec1a1003a2b24023855b06e20aa4161804d03c6053c16e914310e2414c4e180730b8e36f20a7c1a1003a29fc161804706e2156c02682a903c606e40a789c283730aa415880472406414c1bd80991a6506867f88046803b011c7b0801c8103) (ReplayFast.packedGroup 6 0x3a649d80038022000c24380e9000601ec043810d00220424482410d81d2043403d809105ba0e9a086c0e9000601ec0438011183a1fac3b48a2512bd03a60018011090e23cc8e780030022121c479807b010e000c021c011023603a424a401f98620b3a001c027000601ec00880690086007c53280ff8a3a125407f401f81220b7400f40ffa4862c0a021c00300f6021c013801101fe010c0018091016705c404080b281ff042c2d887610dd2313c53240438006007601381648007010c0138003141201ec04380270022046c24a856101fe0dfc1b0801d00d2259c15687610dd2146c5328bbb284a32840fc849b0c4500761b084950586009c008801d12ce1d8437485ae81ff042c03482ab004e01ec0fe901517150076013851512e5000e03d8087008604340088027000626344fd88f5003a03fa086c011004e01ec043811b092a158423085870f4a1ba40348a6506d2017a021c07b021a009c0088ff100862822086c07b010e009c00880030082158423085870f5a1da4086836112ce25e2086c07b1ec2042e0138ba8821311646274105804e2992077c027141101ee03d8a7f002203bc243807b01e3009c55d40ef80f62452054c38f015102ce01384788163009c59c407b802201ec690802716720e2c054c011027901ee034893b00220f12034c02712f100ce0088e330235009e03d8205002200cc0108495001e1b2403483990ca64744430828104724104320863923ca009c26e89e902de11ea034c0a900d200ca054c01100f612f409a403380f6081403d80a900f600cc5a640a9950e004411f408392922d6c93d8a3a80f701ec0419233003d020e03d81710a8e02c40598033002201ec01b80830b4a1d843748c4f01de285c5308567087602a2058c01100f605c401980b124662f7415e80408163004403d81710066151c05840ef8022179c50b407b80f62f744fe80ef0d3202cc00880f1020a0d141a8877e820b290c17f8a3481e324ec17f895481df2f744fe86990066030c322895f163a03c45b9407b806601ec008811b215e036c73980ef020724540668a7e81df004408d90af01b639cc05dc0cb04c502ce05d80ef01660044082811b020626840488081119a073c55341038022046c2b3810313661fcc479410581660d840088ff1215e12540418561020a24545558a7f095a11b2082c56100220d8416185050261040e1b083190bce11c4373804081df0b0c00880ef0af61aa400780030236156c14f833f0f420eb486d8145020a1432077c01101de046ca0040f98b0e1eb43b4882513b903be05980411fe215848578361002207fc04185870dea1e8c3d68ffb0ed220940b18915055a29fa070c131122902ee05d8546816702cc02c8033016608ac05dc39b0afe0b0c36480110236070c08140b383361b2405d80b30af61aa400184bb21160b6422880c10f9a11d482f40b380660924059820b01dd02ce05d8011023638cc019824900220d4c2c387a31ff602ca05dc033017648cc07040b181b639cc05880cf153d02ee0198581017613fa077c03301c3257c00886ee817702ec06fc0111fe2046a05dc0330006092405d895f172e1e8c0208ffb153e2e7c0cc81af19f502ee0018041002214542c3895b095a2e52059d3eb153d02b604c80b3015a120c07c40038022000c007811a815300442918aaf013b0ebc5c04083870208a203dc01113d622ec479405ba4862b5a023c0110236490c4d94035948621dc5be4033806a00cc2a34035806638b400880411056036c739851d065900ce008869b023500460198035002203bc000805b0792020c02385dd05aa021a02dc033002200d407780010646011c2ee8087072e016c42a81e9059a042491b80a1094e1c6438480df008242640629347025100d601a804700222a1c034c0010fc2084ca044047808e129c0544047815201ec2b38033002203bc000809d01760f2404180e1092a0b3402380a50a4201a430d80cb02164bd204ec07b01520274019801101de000419180e10082407443d8083042a050429080690c3612c413f86c281c300cc008807b01de000419180df80660044077851b0a2a01a40b08082813b00cc00880ef00020b0404e80df059a1b541b540df8066004407782c1026a00040908e1b23c60422054c07b0066016a03dc0e1215e00cc054807b0002084c02087e10ace037c28a942d070222fc5de8af919f6186c05280cb0217349439240df81c248b429f87dd0d4634a432980a900020c8c06f821505e90386054807b00021f84008813504f23fec3af87250e820324019821300821454a168b8102b20de2054c07b002203840208495246621bc09a864501522b5a070c07b094e01ec2b3801101c2043409a90af02162b5c5ad8b41056602940a981ea821b0384276807b0022043408582ad116e1b7c5ad81db013228ec1bb823b04c10436008810d116e2b5c0528b5a821b00cc0088b4718de2b3a070c4ed0022098403d801101c242bc09a8641021622dc04c90f10a362d62085c03300222d32070c4ed0022038409a87dd0ca648b469486a30a6614fc06f82f50c2a07cc99c826081c3004428a8b5f00f6146c064801101c20ab456b8b590fae020451d40e180f600cc0088acf168a04840408a3680f701ec00087e1042607ba054c2a7044900ce0b58011239e274404880e10152))) (q (q (ReplayFast.packedGroup 6 0x12e497e92ef089a1e2419d875a8067000400f8003004e0ab41bf82c30d92086c2bf839b1786030c32286dd0db2013c11a8b00804f00044388ba6803f000c3bd8011800225da001c0030022437c3b78591165214f4259822f0a2e2cca008c001166e000e008800321be1dbc2c88aa70a7a12cc1178517155d000e001882f003d0086156837f1a26336200fc01121be1dbc2c889690a7a12cc117801d8a2e25c2008c001000625dc55b82ad08722e22001d1cf00063aac007c001174d000e0018a9f12be2c7427e8b9680070004001800f10163aac5e940038002003c61e800310162f4c55d8b39178a2f2c5c5919b033215b406484b9038a026439087290f0223ec0d290df2415003e0008ba719ca2ea2001cc6512f100060088003003e00840008373047204542b0800f033a0e5c696828110aa0504820829d00ca0344019801d004e0264a0581ff247d009e11c8373093e012c133401d8066009c00e801f0002045401a84a708961a745214035803a2412019c027003e003c00180110042215400081150ac248541a981fa804f007400f800f000600440108855000204542b0802700661bb402f4033803e00040018027242a2ea2007c0330022007c0108001000648540078115006a2a7c48a80b1095e12b45538aab010e502201ac01f000204540088003242a42145b9850512a900ce008801f0002000c90a80270b3225e200fc033006a007c008805b008500d600f8495006a14744e840358006004408d8869006a00cc00f8043107a2d32021c01f129100d600f80688067007c00e8a3a803f00cc00f80350022010c0268495008e213c627404d808613b428e851b280227cc1ec84290c3612c42208061008e454c89a404391e614742918527189e01044b889690e2e4bec3a4868101aa255201ac01f00660074001898b0a3a148c293804114be014c52a401f803e00cc01a8011012227e42a688f2806b0244026401f8066007c013801112f203fc50440338022046c01a8325006500d601a807b00860274008811b001e045428d856100220c7c008811b285a021c5c8409d822a146c28a80110236003c4b8808712d1010e01a807b0022046c00188690022010c2a68b9703fe135a03dc07b022a146c28a80110236003c0138bcb010e2eea03dc03506d204542b0805f803a009c0088bc512f20abc02f4035822a146c01a807b0022046c007801d14aa021e1ec84290c3612c403e8fdb22a6110201ac115003e00740088a5b120a17cc3d187a50fbe1ba4602803480f7004408d800f003a0a0a026c01d131500ce81c8002803f041400ec087009a00cc04880031c3a007405c801f10222b5a026c04d1ec201ea026c04d003a00cc05c80910a4e02045ac4087803a00cc05c8069804e2d9a026c033003a02e4543804d0152007a026c0270066007405c852316c1007e019801d0172252200ec011003e021c2b28033144a1d7c3ef91f50d32000c048804d00d2007428e8041097615f487982d9023a03042ae408780660244059801c809b00cc0488527003a01340408aa6803b00cc0488003010e0274020801f1c3a00745128b350a4e148c3b28709072e02e457c8bb30566129c25880ad0245027628e8032810f013422b803280d30344988404d809a000c01980910022007c1b0831924da1d7c2f3804100d202040f0406980660244059804d806600442b3801f06c2148c04e401f80f6000c01980911c3a156c05c808701be01a400f804c80d3037c03d803300d200440208d191ec22a42026ca7106e201340b6828a81bf021c0198003012238740348565071e0384293808101be2bc2070c069071e021c0198003012238742b2843501bf129c0658c84810f01ec0438f611229021e03d80330006024470e892906ce0e4403486c7002206641c78955061e0ae46f0814d0e421c8c93287570ea2191411991ab05f901ee019809100f602040bf407b914e00ca034c10b004e2e2c0348f61157501a615c8033061e009c048855b1bc2148c3908bcb0e8e149c5dd851d07b21254020924b16064bec08783671af500ce019800113a200cc262801100f601a42b2803301f101ee01989eb098a00cc0438041003e2684001839113ba01a42b2801100f626cc1b382f92011021e01989dd00d200448428f61134101ee03483890022072c24a406981de00ce019806900f6037c04380030022046c0e18115016212b455540b187060044a0e869d1521021e008811b1fe2000c008811b03860454434802700222a5c5e387110be501ee03480030022046c0e180f080d3037c01980111a42066408a8011004e04f425380cb0efe0cd41c393fb0f4601a42268b7e80d31e1c2b0879709f61fe2019c8f30006004408d81c3122a01a4008800302360454434807b04720ddc0078027210a021c019823b181a24fc19186931a8638d4313923906920afc949885c810f04540088069210a14544a9407b8022000c08d81c3022a257c1b0856105860382001c0110006043403d80e90a3a12540c5407b80f6042408680910022156c8a19051003e171c04380731ba1021e084807b003e01040438011021a02c468c8003125d0436001810d1386045600884950235043600180270022158408491cf138a238c25385870f461f7c36d410981620424074807b010e129c26b410980062c72058c0030161) (ReplayFast.packedGroup 6 0x2b2040c39702e2387432080a9206609ac08981c905be3a92003c02f003e05cc03480810eca1c2464080ab000e04ca040c02f003e0c642f78055826a02b2003c02f003e078c1238073056a05c424d93b9000e02b40668dd3199e39da003c4a5005e007c0b9806903c601cc15a831906c204d43b087650ec61cd43a387090e620014118822d00aa03d412b80c706660cdc08682cb0152045c003405580e600bc00f81e306320ad40b98069026a1d94398822d04621d8c00287610e8e1cd4252809b0142027c05480078bd601940f1831906c202c4040809102320b2c0c081d30576015400385ba826b0ad40178135003d04ce017801f02e601a40f1824700e60ad418c839f01f6033405681330e621d9409ac60907062f74025413380e605c4118822d0c1607d4193845a82631e442e980492885029e0538924825f44a42c640a58146029451340c189a20302096cb9501462922095c83524aa0732094c1291f2208247b941298446085c7aa41238246109c212840f1c05048e309842b082e3f52090c62d21c6272208fc4f509ee3b7a08ec33f1975045608a85bf0836104208dc17902fa05dc6d94015a0fa45e400a8009032606341918146822b16fc08a841d080e380a08acdf908263f3a086c3650c65042e1be86d682131a4ca214105a89a108420b8fac81ff4e1c20b842b1f6903e69f3835481e3494c12840ef896619b2074c367046a0a8c0f1873704ad038634e86471c7a0cdc86740df8572044c9af40d58ba2175c33640d1887a00fc1f540c984d6030e25990828183107c826876a817313dc79940199ec2014a000c001003102d6000813e8167000493c40b18002233a056c001166d02ae0008bc281530004531409d80022e2204bc001173902460008bc8811f00045e640878002281a03ec001164d01ee0008aee80e302d49ca8099021e5112036ca4d01462e5a02fcd471845014e2aa90210069013619f915e809700045e94035800601046758001174e0096001804119d6000c020804b17f2009414f9233067e04ec01a812f06120074026848a8097000c020802500a6491c92286f926e60cfc01a806d0ab606dc40d805f0d32012a036c0250006010402986f900b600045e18bd326fa2cda029c02500a501a60008ab680a7000455c805300b62fcc3af8ffb24ce2ada02dc001160100d601a800115cd01360008592806b00044ae8927054a24e2012d1cf0037000c0208ceb0006010400d81c3047221d47f88377004a1aac008820f206609a40558035189a12dc026844301ae3152026c3f700fa27da01ac00100060104451889b112e064c25b83ff050e2cfc01a82b51e0900d600081e5171d009600180411fe20ddc0128035023e06140c48011158a06dc15b926f00be09c201ac87506ee0eb40d888c1158900960018041003621d411c8377036a226c01280ab076e06c45628183002240cc0ea8d350cc2094a012c8a3004a225c287819307f20ffa00dc0010006010401a86990d52006c3bd80112592012e0008b3717a649e4651401b800601046758003008200d4354839d041e1aac43a8ff106ee036c09b88a300b61adc891801b009a012c1d681b1031a14cc28586fd1899006e1bb80030082066c00a93a324b6196433184b70662006a02dc0010006010445180db0326340c59f80112592013c02d40358006010404780db0006010443a813711462b148d88001000601040478875026e228c2878ac504be0ddc1d6803500c2064c18480112592003c027c001009d01960008bb880bf057c033850e80b7000458d8a9d16e2032473f405380024d72027c01d156d01361bb819b0256047c01a854b05d5012e1bb853509860bec09c40358256047c04b4029999202f200ec00116ca2e240d184628007000c91280268007000c90e80291d5600a4672801d0aaa012c01a8c1321be1dbc2af894916b62d9c56b8a8716b20e0c03640358052339400e800305e23fbc04c90df0ede157c24c8949150e2d6c4318b58803b000c90e802919ca155460990df0ede164429e84b3045e00d4025801d009a013c28b8aaf0d5a2e02027caf1154e1f645bc404b8052437c3b7853d0b2212cc1178046806b00a486f876f0a7a1644259822f008e000c86f84ed0aaa19dc7f78099048e1dbc29e8591096608bc425849b0abe304c672804b0d8e013c35680350a2e2a9a00ec01d12d1013e5be8b7917022a4422683cd09720664300404b9576012c5c5897900e202d2026c97916060acc5c584391575012e3338bba808f2e4428b8b9e806b2abc0e18af8805300045b28003243a000400184ed006a1b3c007836112ee2e2415c830b0d3a1ab455b81c303d20e5c5808bc30566029425081e3008e3ba425b861b0052052c0ad81570f3e1d3c3a887350e8e1f9460b825705964e7434082330c8a4b7435d818720da100c150844709a607741ef8bc8808f07b48a5919d21ca471c2668d9b1c8a085c72a4043a4ce3fec3af818e806b0004001800f17a64a44019c0011712354434c87dc800700cc9128003160e473c019877b006a00cc9128003150e20bc5a64035806648940018948805f000401740338006007c013c0010b4d007e0008b648007000c3bd8001166e000c3bd8001003e000c01382ad00662f4c01a8b01046a033471e869d171100d6000856b0d8e3fc48338bc31792)) (q (ReplayFast.packedGroup 6 0x33620c8010818f105c00840c5882a004205dc413002102de2068010816b102c00840b388120042058c42b002101f608f807c80db01b44af40aba30a03e2054c5d101a102862e885f0813f0044082909301fd026e05d810280d700141e186a9236201ec562806b21be44ba04cc525002102560089185008a11bc1f585d10245023e352892c810f13dc27a8ed881073b5427c8fb680fb3b7427c8fd880f715d4097407580ea004203cd0d30b1501ce02c918d0cd501c615882b515c500ce0c6803280d30fc40084065872e41bc04d867705da4b0a031c0790021016e22481230021016622281150021013e1f68010803b0f34008401b812a21f2008c01123722d64027801d0036313c52a404fa39e27ca00ec01d0e263fec8e7804f13962f844cc80591c5a01a40204059a39e2f84031404f803a2d64027832117c213b48e78a8b00b5013e00e8059009e2d545f08070809f01cc032801d0e321c2400d8a55150646c42c8855309364d4c4a18ad1009e4922039ce2d00ca1c4c3c38be115520b9c2f18aa314f24bf44874059803a1c4c7fd81bb00e238b402c8b7880e3473c5aa8321154a016a031c99913ea4d04475402180c61b0a00ec7130e9a3fec03291cf16f227cc00e835700422a9c02cd2a7177500768e789f30036295408982c300ca2ecc0a18519176e0b9c5d691cf13e6006c52a8e2d177625a495380a3003a2a9a010c3571a0237b471686990082279c2838a788037004400d855b2286043c828809900423fc403d80b507e601f45bc830d057203a2010c5910966006a008c0111721006e0088b911ec20dc48db80db0036008448780cd05563992010c01b00ca2de463285551776008467f91b1175500862268cff0c8e0bdc8fe804080370dc48db8b28802301940088b7900e601c40418001062629541b2801b20320e7c010805913fa010434c815127da0e8c3af87610e761d343748301066e021c1818932810f006c93d81251641020e032801b073e020c01093ed13fa1a640438b588107019400d8323042a076401040738022163c0324071802233940324069996e2de2008c0111775006e008801b1775010e140901d034d006e6f680648023006c5788969205a01941cf804300a6295491b801116f1010e4b4801b15e20e0c4f9831d17e61d8437480730112019491b8a550aaa010c82180dc808701942aa8c45176646c428c8040803701941cf8043154e01a452a801b13e60c74047406986ca01940218aa70af225a45bc8bff02161c54041404392d2010c5948d271ff61d7c034902502162de2034c043165215cc1cf896900ca155400d89f3100a47f4034404380862d641b9839f12d201945bc809f14aa006c70e89f3175a0c4c250807300e1027e5bc896906ca4d94085409d864e370a048c64101dd01565639210808725a41cf80650122014c52a82c30706010c553835704222de418582b500a902460488aa7008725a41c18042812325a41c180650af227cc18c808f14aa02445ff806481232eb405182b50219023e4b480650aaa0bc48d88b2916f2010415680cd01c1021e5bc825521f5020e93d8bac80d30c740208969071e2e1c7fd875f16f2360c195810a80b72de40b4931680ab0d941d187610dd2020c414932b1779014629a9448809f1bc4613404b814a29640508af28067046c000402f862a2cea012c53f0b1900862c78a5506ca40645d68aa7250225a200dd2250035007e1f487c907cd00769a980bf1c49004638a810a800b02740028087002200bc00f830d0042007490e8325072202a49a8805b05624c9a00ec09d004a01a4017801f061a003c15a801c804b00bc00f8bdd00960e248e7800f004a0ad41b0810b01521d7c3b083d50e9a1ba4048927b01560144047934f0296027a010c011000a021c05680b3239e0aac04e8385005e007c18682b9001e00941b080a907aa042c09580910ebe1d3417e814b009e1a649cb808f0d3a27f40254007809a0a5a002c0330042027400780690022009c00f80b1011e15f402c80b7072e33440078011000a001c02d40058022003c0028055015502de025800f0022009c00f8361013a0c4c1be80ad055a0e8c3af873b01661caa058c0b1009627f45ee8699040602b2058c69d056a1a1a019c02100d24d4c02d817117c2007c7b080a900220ac40584021804202748dc801f061e0ae40a683870066012c95387230ea20bf40598d7707e602a2019c01f061e0ae40a6838718ca02a408983690ae24b9484f87210e461d1c3a880df04120bf2010c09d001e00440138313003e0d84010804b254e3fec3af810a8043003c00f8361016e023c0108033015902de91980ad055a0072058c11301423a948998e2a813f0e5c069409ba0de41d2040d1ad0285015603982b500aa1d943848cde80ab0ad4017801f039a0152002c073056a00bc00f81710c82020400280a90226026c05683970472370475292cb09d5026e03982b5005e007c1bf81cd021a0f543b2809901221c2487880fb094a0192002c0810c8201cc15a802f003e0c640b88e1d1af202dc2ad80ad021e07343b287630e1200140a480fb0302019424d814b21e211f48f890f50c9e458406c811d03a102060408e1d013502060628073056a00bc00f80a922a2012c1c1818f021a1d940728709005e007c07d80fd018a0264040809b819a) (q (ReplayFast.packedGroup 6 0x12cc002409d8b1a001204bc5f920ca0bb414d4095800a150429c858c81233afc27b8f18809f111c0274031812200c47d64091806200446f54087a77a41d2041c0cf125d01ce069809912ea15d4903876f120501c60698974808b01147b8406d80c636f46e5821d1b8101ae7d083a11f71019e043808280b7031c06280b31b823c346198f0680b3025c00880c71e4501566e180111e2d014e7cf80b31f41014674380b31d11010e2f884d90b3e010c009907480933b346dd82091da101166c286bb04ba13342f840438b420f8422a4037818a371a015c02b1b9500862998535004100c606380b31bd100be07480dd01c900a60aa8028804f0ad41588ae8803b12d40024007800a437c00e80d9000d007600e82b5172d001e0038019004e007400080751b91009e003801d000200bc0138031064e00d49ec86930aa2042425d8b0f038204c405082d7234202bc0388665014a318a018c2b5004e001c017801d00020264069804100d60c9c80e804900ea00645d082b115ca02ac1408141006e00c405140378cc233ac021403180ce1994368820f012500be0178007003a000403a80191b85009e25b801d805e0064003801d00ee009c04e401d803212cc342801d231a0b9c42d401d803200c455f84b30d0a0074017803700321a142d58d4b000e0c9c15f868d008a016461a82b50562075c4d540458d6e014433f4031803212cc342802f000e00c419382e70122139c01bcf191e3602ec6e1403189661924322800705ce010401882e7006900c615a89d5055626e46f6885513da17044cb401d847a040400e402f808a001c0178005061200c4349803721060ba405086c4806f00042e9803581a60102018c0070002026418a810c805f0ad409090e3005d0076039866b01aa050200cc0070111005e00290df000f005c0038035001e40c46a04017806a34d4003c007001e00148e78053006a006400b84b3006e197c330805b00aa038c00e806d01b609cc6e280b3006238147038e0d08be442c2e2861f0f721efc3e090810bda0f5c70584cf0d66382200ec7cf22ea0a6c6d68da71b4609dc00e405580b602543e79175053601546c7405b81da039c008805b22ea388201bc019067a00da051ce1701ba37fa049ce1501ba37f2033cdfb01ba384a01bc03700b6019a01bc0c5016600da033cdf501ba380a02dc0ed0022031c72840379bf203b4729402b81ba3712003c00f000a473c0298067000a003c81880b9239e014c01a8019000e1974330802b0126340c441402b8cc240c49f08ddb1026015401b4007801e40c413593e11bb6001c02a80f6803300ac259801900b64f3200cc0c3096609ac00c903a8127421c19f9060805700ac0648067a79a12cc02d401780ce00d400b809300db01b407380a28127024c00b916901f9028e03680c701da388a049c01700ce00d400291cf00a6003c07b80e300aa0a6c6318007902608e4003406d812a038c6d480b31b4d005e0338035000a473c00787cf00da015400b84bb226e50ec2ce4017800a473c01a806700da003c02a87cf0aa2138c2709187240e44dc00b406d8f9e15441e886770bfe0a6c2ba84bb01e2174a033c0050aa200d41e8800f00da1f3c8c6806701b60ff406b90770aea12ec049854f069e0a62036c035000a473c029800f096640c415a807700da02566ca80b31b2d016e158807100ee032c5134035800a473c029800f006a2214022ceab000900e62c88004806b00148e78053006a00e40428eab1a8d00de01b8e9501ba3a7201bc0b3018a3a6200ec049003a0ad458b4035806a00148e78053001e00dc6a384b30d0900de02a856f01d6039c01b8bfb17fa016c70080b31bee011404a85d107d211ac0858069008100de25980bf006e025e6e380b31b89015615a83ce806b00148e780531b3e03cc02a84b31a8e00d400880c701623a5483e8e98806b46043e2859f20ea00d202ac011018e02c474b8e9b1d3e011421782e7287500de11c846f0356351c19f82008007000c02040359cd203347364019a7524eb2007c035001e00dc00c80551881006615a8035017200dc0078d030af2025c0208bff00320aac5168b17014602b425a805f226e01a4726820d1c8502b62c8800e812f003c01a803700aa491a024c2b501c100d6024800f21be304c1ab8535006a12740688040809300dc007835721be411c0458041056a0344070401b8aa212ec8ec801b0a9d003e8e78049055a003a024c0370159011e07e8049110d00de8e78005072e491402090df06ae0ad40234035864a0c8c086810f056a03841588ae5064a025c6f68ba1071208e41918035006e164404b8a49093612d42598077172a04b441488730e322abc3848a750c2d043e15a8b48821b0ad45b6410b8aea422a082c04d20c102e6002818703123aac86f80b882072b148d840fd81fa3ccc0598f26817303ec89b804106b61ad435b825d0172215c07e40ff807e007a07ec0c501ba3c8a07dd1b10a6a2b148d387ae81ef39a40598e668197028c06584a101ee1c143838ffb0dd20ca467d40f98aea142c29a858c81eb0a6c55f40ef807e0f9c2a89360804b14dc01240e99f5e02cc7da40e5818a3eb2070cb190556256a02ad0df00a902e605c8ec48023108400840df8846004206ec41f002101de03b801081b312ac00840d38a3e0042068c5170021) (ReplayFast.packedGroup 6 0x1c801d0006028c0008063000a03640034005803a000c051800b0012001c05280a3003a030c002800d10ae03f2006c009000a007401b4005800e029406180cb000600748328005001a003c08886652236175401082db01121e4a007c095000e02940ce80a3003a000c05d85c300461c342e68ac700361434a0a8032801b001c052801d231a508c8974009800e029400480a3003a027401280ab2126003c009807b0bee198400e865f000e029430a800d0021004e003801d22f245d405d4011800602249c4803100522afa007c01d0146000c005c0350001002600380a3003a00244b683930b2e4d4c05f80a50006000404e80ab010202340448d910132029c0394009800e0e4c1da83430146034c06a8003003a002432f9179227248842e68ac7228a0162004c00707260ed41a1859701464d4c069801d000602fc052819d0002027429a80ab0102002c00480990095002e2e680eb00ca03f2004cd9917ae031406e8d97003e3652003c0090016001c00e80110cbe025c02c400d815a007432f80970c2a183c9c4802c8013000c00e80a32106002c000806d01460074001909301424514064806e800f007400180a30002001c0748034800f026c06d80030146000400e8009000e01d461d8c391b3e007c82d8046800f002406d80a3003a000c61d8c39003e399c0068e1f1a8e049c83f800701be39b2006c01d1872028c61d801f1cce25b422f8e6f0cc2011a004c009001a036c00180a3000200740388e69001e031c6cf400f80c2215a006c00d01b6028c00e80031c3e39a47338127016e367a006c0db001a00260058008801b028c4b6801d1cce117c01586611cdd002e001801d0111002600e80030146000403a80db1b3d001e5ec8bdb0146007400f907f1b4e03746d540058b561ddc0474003815e001402080390026028c00191450016424c067800901ae1984841918104d6003461980a1000a50ec003816f03221adc03340078cbe473c003888d157d000e8e78017002a00e4009865f0cc2001400180a3005e017c007802f000a00e400180a300be004ca1d865f0cc225b400c90310151006601c80a3005e0014001805f002a004c32f8661019e03841cb9169087e410412780d11249003e00780272062041200ac02f002a006400bc0050072004ca1d80a300b63c2200ac017005e005400280b90072004ca1d80a312be00ec02d806a8077005400280b90072004ca1d8661157e09ac026843f007a0334042890b00ba024407b8311010500be00280132876016200bc0050072004ca1d80030146017c02c40158172022a009c0050026005436186c52396015c0274015802600140208323002a013c20083fd23960fec8cc80090d7616ac2cf81f10d2e033c00b84f9012601dc4aa81531229005e02180b1009100560098005007201040518671002a005c02283e6802f1aec841800920da01a4094807e802b19c435a85db07760fa4067863500fa031403e8079016213e46dc4013817200e405186c5002600fc8f44013800a44dc07e40078bf603d2002c0ad0186039c057800510ae424c84183e707ca00242cf8240800b001c05780cb000a021c0c94005800a001c02780af02be027a003c005015e00ec1f780fc800b00e400380af015a183c30a86610cbe473c00a905b0172004c012800500f64e2445182650d6600b4014803d157e0ba400b8052802b02b407180af005e1adc00a807a805f02bc02a8039239e197c33086150c1e001c00b901d017a090c0c982950329005e083894d061a2502003c017019602b406180070166057c057802f00a2027e83a911b0b56167c01083230fe9014600380ad015e030c073809e805f02b406180e301ce02bc00a809e800f02cc0ae80ad01ce02bc01d818704ca0fbc0658039004a022c079938905de001c818802f0c2a1984016809b00a100be1f7802e816702bc0028193015e021e19180ad01c6030c07880ef031a1aac04340a980d2071c717845f1e6901fe2da8dd6806f00dc6e540439b6e03746dd401f8ce202b4021801f0016002483a887f0b3e0f9426d80e48087010c375407980f2382c0628e1480f3031c0588fd8805739a405a8e6c802300ac0588011005501be0b38032802300447934037816200da030c0ad015601ba02bc4df0329011e73380dd1cd900b605e8141005900ee023803b0071011e056805d00c203b429a809c8077015c05c817100f201fc01d804701523ae475b905b01ba3aea054c4ed0152030478b40a99e3a416c78c4047817201e401e80470f9e416c4414047807a3b9c0239169040e3be2023c0b900fe011a03cc01d0109015e05680790166015c8ae4079807e02a42ef823700f102a62188ee7015210c405c8f18815302a421882211e65004e00580130109001607d800480e701cc0024045808a0012079c0ff000903c607c800481df040c00240ed8f5e0012075c0ef0009006e00d800481d333ac00240e785ce0012012c025000901ee03d8004803f007c00240e582620012040c081000901e603c800481c71dbc00240e19a7a001206cc77b00090356281800481a7310400240cf86ae0012066d0370009032e8d880048193481c00240c3a35a001205dd0a7000902ce82a8004815f437c00240ad8aea0012055c551000902962bc80048147)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30897 : (runProg 6 (evenMask 217) (s30897,get4 s30897 0) p30897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h72 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4007 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z5041,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6848,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4470 u91 91),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1170,Z5234,Z1170,Z1170⟩,⟨Z1975,(R Z6246 u88 88),Z1975,Z1975⟩,⟨Z2946,Z7101,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4759 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5501 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2215,Z6436,Z2215,Z2215⟩,⟨Z3359,(R (R Z7421 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z586 u16 16),(R Z4909 u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5691 u62 62) u91 91) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6658,Z2435,Z2435⟩,⟨Z3672,(R Z7575 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4114 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1004 20),Z5092,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1833 44),Z6062,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2688 49),Z6891,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z261,Z4556,Z261,Z261⟩,⟨Z1200,Z5267,Z1200,Z1200⟩,⟨(R u39 Z2034 39),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3023 u60 60),(R Z7151 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z488,(R Z4803 u72 72),Z488,Z488⟩,⟨(R u124 Z1452 124),Z5542,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2253 44),(R Z6476 u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3462,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4935 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1624,Z5737,Z1624,Z1624⟩,⟨(R u113 Z2507 113),Z6734,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3756,(R Z7634 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z5131 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),(R Z6122 u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2776 120),Z6960,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z298,(R (R Z4666 u62 62) u126 126),Z298,Z298⟩,⟨(R Z1304 u91 91),Z5422,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2121 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7298 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z507,(R Z4827 u72 72),Z507,Z507⟩,⟨(R u93 Z1485 93),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6526,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3540,(R (R Z7477 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R Z747 u16 16),Z4973,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5805 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3818,(R (R Z7684 u88 88) u128 128),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z5181 u62 62) u126 126),Z1127,Z1127⟩,⟨(R Z1945 u46 46),Z6182,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2878 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z354,(R Z4736 u72 72),Z354,Z354⟩,⟨Z1353,(R Z5453 u91 91),Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R Z6402 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3263,(R (R Z7398 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z551,(R Z4858 u72 72),Z551,Z551⟩,⟨(R u29 Z1501 29),Z5637,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6584,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3615,(R Z7503 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z883,Z5002,Z883,Z883⟩,⟨Z1755,(R (R Z5972 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2574,Z6808,Z2574,Z2574⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4027 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z992 20),(R (R Z5056 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z1820 44),Z6020,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2626,Z6853,Z2626,Z2626⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R Z4508 u62 62) u91 91) u126 126),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1174,(R Z5247 u91 91),Z1174,Z1174⟩,⟨(R u39 Z1984 39),Z6260,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7109 u88 88),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4769 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5521 u91 91),Z1413,Z1413⟩,⟨(R Z2236 u108 108),(R Z6446 u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3395,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z605,Z4915,Z605,Z605⟩,⟨(R u29 Z1566 29),(R (R (R Z5700 u62 62) u91 91) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6674,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3682,Z7580,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1008 20),Z5101,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨Z2731,(R (R Z6933 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z270,Z4568,Z270,Z270⟩,⟨(R u20 Z1206 20),Z5276,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2041,(R (R Z6314 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u124 Z3031 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z495,(R (R (R Z4811 u62 62) u72 72) u126 126),Z495,Z495⟩,⟨(R u29 Z1468 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6484 u88 88),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3467,(R (R Z7449 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4954 u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1630 u16 16),(R (R Z5752 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2511 113),Z6739,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3762,(R Z7641 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,Z5141,Z1098,Z1098⟩,⟨(R Z1869 u108 108),Z6130,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2809 u56 56),(R Z6974 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z308,(R (R Z4687 u62 62) u126 126),Z308,Z308⟩,⟨Z1327,(R (R Z5429 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u44 Z2138 44),Z6350,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z511,(R (R (R Z4836 u62 62) u72 72) u126 126),Z511,Z511⟩,⟨(R u93 Z1489 93),Z5601,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6538,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3566,(R (R Z7484 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z771 u80 80),Z4980,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5845 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3847,Z7706,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4364 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5211,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1954,Z6196,Z1954,Z1954⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7073 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z360,(R Z4740 u72 72),Z360,Z360⟩,⟨Z1357,(R (R Z5462 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2187,Z6410,Z2187,Z2187⟩,⟨Z3318,(R (R Z7403 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z561 u91 91),(R (R (R Z4866 u62 62) u72 72) u126 126),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1506 29),(R Z5653 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6594,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3619,(R Z7510 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z927,Z5007,Z927,Z927⟩,⟨Z1761,Z5980,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z6819 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z996 20),Z5064,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1824,Z6034,Z1824,Z1824⟩,⟨(R u120 Z2660 120),(R Z6862 u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4520,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,(R (R (R Z5256 u62 62) u91 91) u126 126),Z1191,Z1191⟩,⟨(R u39 Z1998 39),Z6278,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2987 124),Z7119,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z466,(R Z4775 u72 72),Z466,Z466⟩,⟨(R u20 Z1418 20),(R (R (R Z5530 u62 62) u91 91) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2240 u108 108),(R Z6456 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3434,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z615 u108 108),Z4923,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1581 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6714,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3719,Z7599,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4167,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1015 20),Z5108,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1848,Z6086,Z1848,Z1848⟩,⟨(R Z2757 u56 56),(R (R Z6938 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z290,Z4595,Z290,Z290⟩,⟨(R u20 Z1213 20),Z5297,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u120 Z2068 120),(R (R Z6320 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3051 u91 91),Z7216,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z499,(R Z4815 u72 72),Z499,Z499⟩,⟨(R u29 Z1473 29),Z5566,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6498,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3512,(R (R Z7453 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z718 u80 80),Z4960,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5768,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3767,(R (R Z7651 u88 88) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4234,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1108,Z5148,Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6146,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),Z6992,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z340,(R (R Z4702 u62 62) u126 126),Z340,Z340⟩,⟨Z1335,Z5433,Z1335,Z1335⟩,⟨(R u44 Z2151 44),Z6366,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3216,Z7326,Z3216,Z3216⟩⟩,⟨⟨Z522,(R (R Z4840 u72 72) u91 91),Z522,Z522⟩,⟨(R u93 Z1493 93),Z5608,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6552,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3575,(R Z7489 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z776,(R (R Z4989 u62 62) u126 126),Z776,Z776⟩,⟨Z1734,(R (R Z5862 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2551 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3854,(R Z7740 u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4414 u62 62) u126 126),Z141,Z141⟩,⟨(R Z1147 u88 88),(R (R Z5220 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1965,Z6204,Z1965,Z1965⟩,⟨(R u49 Z2895 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z369,(R Z4745 u72 72),Z369,Z369⟩,⟨Z1368,(R (R Z5471 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u44 Z2192 44),Z6416,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3326,(R (R Z7409 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z565,(R (R (R Z4887 u62 62) u72 72) u126 126),Z565,Z565⟩,⟨(R u93 Z1529 93),(R Z5658 u91 91),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6608,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3635,(R Z7530 u128 128),Z3635,Z3635⟩⟩,⟨⟨(R Z933 u84 84),Z5014,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1770 39),Z5988,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),Z6829,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3975 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1000 20),Z5072,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1828,Z6052,Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R Z6877 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,(R (R Z4547 u62 62) u126 126),Z247,Z247⟩,⟨(R Z1196 u88 88),Z5261,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2003 39),(R (R Z6294 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2999,Z7131,Z2999,Z2999⟩⟩,⟨⟨Z475,(R Z4799 u72 72),Z475,Z475⟩,⟨Z1425,Z5535,Z1425,Z1425⟩,⟨(R u44 Z2246 44),(R Z6464 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3455,(R (R Z7435 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4927,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5724,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6725,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3735,(R Z7622 u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R (R Z6110 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u120 Z2764 120),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4615 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),Z5306,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3093 124),Z7239,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z503,(R Z4821 u72 72),Z503,Z503⟩,⟨(R u29 Z1478 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2316 109),Z6512,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3531,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z722,Z4968,Z722,Z722⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5781 u62 62) u126 126),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),Z6770,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3810,(R (R Z7659 u88 88) u128 128),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4251,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1117,Z5158,Z1117,Z1117⟩,⟨Z1936,Z6156,Z1936,Z1936⟩,⟨(R Z2839 u103 103),(R Z7041 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4731 u62 62) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,Z5442,Z1347,Z1347⟩,⟨Z2171,Z6382,Z2171,Z2171⟩,⟨(R Z3258 u128 128),(R Z7341 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z542,(R Z4850 u72 72),Z542,Z542⟩,⟨(R u93 Z1497 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6572,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3594,Z7497,Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4993 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5958,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6803,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3866,Z7785,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4426,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1158,Z5225,Z1158,Z1158⟩,⟨Z1971,(R (R Z6234 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u113 Z2928 113),Z7084,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4754 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1376,(R (R Z5492 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u44 Z2199 44),Z6428,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3337,(R (R Z7414 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1552 u126 126),(R (R (R Z5670 u62 62) u91 91) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2412 109),Z6622,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3642,(R Z7556 u128 128),Z3642,Z3642⟩⟩,⟨⟨Z954,(R (R Z5027 u62 62) u126 126),Z954,Z954⟩,⟨Z1811,Z5996,Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4011 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z988 u91 91),(R (R Z5045 u62 62) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1817 u103 103),Z6012,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6850,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4472 u91 91),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1171,Z5237,Z1171,Z1171⟩,⟨Z1976,(R Z6248 u88 88),Z1976,Z1976⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7106 u128 128),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4761 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R (R Z5508 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2229,Z6438,Z2229,Z2229⟩,⟨Z3375,(R (R (R Z7422 u16 16) u80 80) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z593,Z4911,Z593,Z593⟩,⟨(R u29 Z1557 29),(R Z5692 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2441 44),Z6660,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3675,(R Z7576 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4115 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1005 20),Z5093,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,Z6066,Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z6892,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z4563,Z262,Z262⟩,⟨(R u20 Z1202 20),Z5268,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2035 39),(R (R Z6306 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3026 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z489,(R Z4804 u72 72),Z489,Z489⟩,⟨(R u124 Z1455 124),Z5544,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2255 44),(R Z6478 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3463,(R (R Z7444 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z671,Z4936,Z671,Z671⟩,⟨(R Z1627 u16 16),Z5738,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z6735,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3758,(R Z7635 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4208 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5136 u62 62) u91 91) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u108 108),(R Z6124 u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2785 u126 126),Z6962,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4667 u62 62) u126 126),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,Z5424,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z7299 u16 16) u80 80),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z508,(R Z4828 u72 72),Z508,Z508⟩,⟨(R u93 Z1486 93),(R Z5597 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6534,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3542,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4977 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5809 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3823,(R (R Z7686 u88 88) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4334,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R (R Z5185 u62 62) u126 126),Z1128,Z1128⟩,⟨(R Z1946 u46 46),(R Z6186 u88 88),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7069 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z356,(R Z4737 u72 72),Z356,Z356⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨(R Z2184 u108 108),(R Z6404 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3274,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3274,Z3274⟩⟩,⟨⟨Z556,(R Z4859 u72 72),Z556,Z556⟩,⟨(R u29 Z1502 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6586,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3616,(R Z7506 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z894 20),Z5003,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨Z2575,Z6809,Z2575,Z2575⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z5058,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨Z2628,Z6854,Z2628,Z2628⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4514,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1186,(R Z5248 u91 91),Z1186,Z1186⟩,⟨(R u39 Z1987 39),Z6262,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2975 124),(R Z7112 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4770 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,(R Z5522 u91 91),Z1414,Z1414⟩,⟨(R Z2237 u108 108),(R Z6450 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3399,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4919 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5707 u62 62) u91 91) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6676,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3684,Z7582,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),(R Z5103 u91 91),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1838 44),Z6080,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2734,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z281,(R (R Z4582 u62 62) u126 126),Z281,Z281⟩,⟨(R u20 Z1207 20),(R (R Z5283 u62 62) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2043,(R (R Z6316 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u124 Z3033 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z496,(R Z4812 u72 72),Z496,Z496⟩,⟨(R u29 Z1469 29),Z5550,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6486 u88 88),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3489,(R (R Z7450 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4955,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1631 u16 16),Z5755,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3763,(R (R Z7642 u88 88) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4219,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,Z5142,Z1099,Z1099⟩,⟨(R Z1870 u108 108),Z6134,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2815 120),(R (R Z6981 u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4688 u62 62) u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1328,Z5430,Z1328,Z1328⟩,⟨(R u44 Z2140 44),(R Z6354 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7308 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,(R Z4837 u72 72),Z512,Z512⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6546,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3568,(R (R Z7486 u16 16) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z772 u80 80),Z4981,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,(R (R Z5852 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3848,(R Z7722 u128 128),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4380,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z5213,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7074 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z363,(R Z4741 u72 72),Z363,Z363⟩,⟨Z1358,Z5463,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6412,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3319,(R (R Z7405 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z562 u91 91),(R Z4869 u72 72),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1508 29),(R Z5654 u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6596,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3620,(R (R Z7511 u88 88) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5010 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,(R Z5982 u88 88),Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R Z6820 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),Z5066,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1825,(R (R Z6042 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u124 Z2662 124),Z6870,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4530,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R Z5257 u91 91),Z1193,Z1193⟩,⟨(R u39 Z1999 39),Z6280,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2988 124),Z7120,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,(R Z4777 u72 72),Z471,Z471⟩,⟨Z1419,(R Z5531 u91 91),Z1419,Z1419⟩,⟨Z2241,(R Z6458 u88 88),Z2241,Z2241⟩,⟨Z3451,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4924,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z5716,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6716 u16 16) u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3726,(R Z7604 u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4182 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5109,Z1042,Z1042⟩,⟨Z1850,Z6102,Z1850,Z1850⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z6940 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z291,Z4596,Z291,Z291⟩,⟨Z1215,(R (R Z5301 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u120 Z2070 120),(R (R Z6326 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3080 124),(R Z7227 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z500,(R Z4816 u72 72),Z500,Z500⟩,⟨(R u29 Z1474 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6500,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3517,(R (R Z7455 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4964 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5772 u62 62) u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3793,(R Z7652 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4246 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z5150,Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z6148,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2822 120),Z6995,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z343,(R (R Z4703 u62 62) u126 126),Z343,Z343⟩,⟨Z1336,Z5434,Z1336,Z1336⟩,⟨(R u44 Z2152 44),Z6367,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3234,(R Z7332 u88 88),Z3234,Z3234⟩⟩,⟨⟨Z531,(R (R Z4842 u72 72) u91 91),Z531,Z531⟩,⟨(R u93 Z1494 93),Z5610,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3577,Z7490,Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4990,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R (R Z5868 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6794 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3855,Z7742,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4415 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1148,Z5221,Z1148,Z1148⟩,⟨Z1966,Z6210,Z1966,Z1966⟩,⟨(R u49 Z2901 49),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z372,(R (R (R Z4749 u62 62) u72 72) u126 126),Z372,Z372⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨(R u44 Z2193 44),Z6418,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3328,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z567,(R Z4888 u72 72),Z567,Z567⟩,⟨(R u93 Z1531 93),(R (R (R Z5661 u62 62) u91 91) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z6610,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3637,Z7533,Z3637,Z3637⟩⟩,⟨⟨Z934,(R (R Z5019 u62 62) u126 126),Z934,Z934⟩,⟨Z1789,Z5990,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6838 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4083,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),Z5088,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1830,(R Z6053 u88 88),Z1830,Z1830⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6880 u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z250,(R (R Z4548 u62 62) u126 126),Z250,Z250⟩,⟨(R Z1197 u88 88),Z5262,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,(R (R Z6298 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3017,Z7137,Z3017,Z3017⟩⟩,⟨⟨Z478,(R Z4800 u72 72),Z478,Z478⟩,⟨(R u20 Z1427 20),Z5537,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2247 44),(R Z6470 u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3456,(R (R Z7436 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4928,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z5732,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2500 49),Z6729,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3738,(R Z7629 u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,(R (R Z6112 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2770,(R Z6947 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4616 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1260 29),(R (R Z5312 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7242,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z504,(R (R (R Z4824 u62 62) u72 72) u126 126),Z504,Z504⟩,⟨(R u29 Z1480 29),(R Z5587 u91 91),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3536,(R (R Z7462 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨Z724,Z4969,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5788 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6773,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3811,(R Z7661 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1118,(R (R Z5163 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1937,Z6162,Z1937,Z1937⟩,⟨(R u120 Z2867 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4732 u62 62) u126 126),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,(R Z5443 u91 91),Z1348,Z1348⟩,⟨Z2179,Z6386,Z2179,Z2179⟩,⟨(R Z3259 u128 128),(R (R Z7342 u88 88) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z543,(R Z4852 u72 72),Z543,Z543⟩,⟨(R u93 Z1498 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6578,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3595,Z7498,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4995 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5960,Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z6805 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868⟩⟩,⟨⟨⟨Z163,(R (R Z4462 u62 62) u126 126),Z163,Z163⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨Z1972,Z6238,Z1972,Z1972⟩,⟨(R u113 Z2934 113),Z7086,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4755 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1380,Z5493,Z1380,Z1380⟩,⟨Z2204,Z6430,Z2204,Z2204⟩,⟨Z3339,(R (R Z7415 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u44 Z575 44),Z4904,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1553,(R Z5671 u91 91),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6624,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3644,(R Z7565 u128 128),Z3644,Z3644⟩⟩,⟨⟨Z981,Z5028,Z981,Z981⟩,⟨(R Z1812 u103 103),Z5998,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6844,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3995 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4015 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z990 20),Z5046,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4506 u62 62) u91 91) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1172,Z5242,Z1172,Z1172⟩,⟨(R u39 Z1980 39),Z6256,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7107 u88 88),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4766 u62 62) u72 72) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,Z5511,Z1385,Z1385⟩,⟨Z2232,Z6442,Z2232,Z2232⟩,⟨Z3392,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z594,Z4912,Z594,Z594⟩,⟨(R u29 Z1564 29),(R (R (R Z5696 u62 62) u91 91) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2452 44),Z6664,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3679,(R (R Z7577 u88 88) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4116 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1006 20),Z5096,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1835 44),Z6068,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2719 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z4564,Z263,Z263⟩,⟨Z1203,Z5271,Z1203,Z1203⟩,⟨(R u39 Z2037 39),(R (R Z6310 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3028 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,(R Z4806 u72 72),Z491,Z491⟩,⟨(R u124 Z1458 124),Z5545,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2257 44),(R Z6480 u88 88),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3464,(R (R Z7445 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z692 u16 16),Z4952,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1628,(R (R Z5741 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2509 113),(R Z6736 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3759,(R Z7637 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,Z5138,Z1091,Z1091⟩,⟨Z1867,Z6126,Z1867,Z1867⟩,⟨Z2787,Z6969,Z2787,Z2787⟩⟩,⟨⟨Z300,(R (R Z4668 u62 62) u126 126),Z300,Z300⟩,⟨Z1310,Z5425,Z1310,Z1310⟩,⟨Z2133,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2133,Z2133⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z7301 u16 16) u80 80),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z509,(R Z4829 u72 72),Z509,Z509⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6535,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3543,(R (R Z7481 u16 16) u80 80),Z3543,Z3543⟩⟩,⟨⟨Z750,Z4978,Z750,Z750⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5816 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3830,(R (R Z7687 u88 88) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4336,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z5192 u62 62) u126 126),Z1140,Z1140⟩,⟨(R Z1948 u46 46),(R Z6188 u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z357,(R Z4738 u72 72),Z357,Z357⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6406,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R Z7400 u16 16) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4861 u72 72),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1503 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6588,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3617,(R Z7508 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z908,Z5005,Z908,Z908⟩,⟨Z1759,Z5977,Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R Z6817 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z994 20),Z5062,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,(R Z6026 u128 128),Z1822,Z1822⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6855 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4516,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R Z5249 u91 91),Z1187,Z1187⟩,⟨(R u39 Z1989 39),Z6270,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2976 124),(R Z7113 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,(R Z4773 u72 72),Z455,Z455⟩,⟨(R u20 Z1415 20),(R Z5526 u91 91),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2238 u108 108),(R Z6452 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3420,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4920,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z5710,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6680,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3686,(R Z7587 u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4151,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1010 20),Z5104,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1845,Z6082,Z1845,Z1845⟩,⟨Z2753,(R (R Z6935 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z282,(R (R Z4583 u62 62) u126 126),Z282,Z282⟩,⟨Z1209,Z5284,Z1209,Z1209⟩,⟨Z2045,(R (R Z6317 u16 16) u80 80),Z2045,Z2045⟩,⟨Z3037,(R (R Z7200 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z497,(R Z4813 u72 72),Z497,Z497⟩,⟨(R u29 Z1470 29),Z5552,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),(R (R Z6490 u88 88) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3508,(R (R Z7451 u16 16) u80 80),Z3508,Z3508⟩⟩,⟨⟨Z714,Z4957,Z714,Z714⟩,⟨(R Z1632 u16 16),(R (R Z5759 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2513 113),Z6744,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3764,(R Z7643 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,Z4227,Z88,Z88⟩,⟨Z1102,(R (R Z5146 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6136,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2817 120),Z6983,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4692,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1329,(R Z5431 u91 91),Z1329,Z1329⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7314,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z518,(R (R Z4838 u72 72) u91 91),Z518,Z518⟩,⟨(R u93 Z1491 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6548,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3572,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R Z773 u80 80),Z4982,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,(R (R Z5855 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3849,Z7733,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5216,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1962,Z6200,Z1962,Z1962⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7076 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,(R Z4742 u72 72),Z365,Z365⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨Z3320,(R (R Z7406 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z563 u91 91),(R (R (R Z4874 u62 62) u72 72) u126 126),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1527 93),(R Z5656 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z6600 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,Z7516,Z3632,Z3632⟩⟩,⟨⟨(R Z931 u84 84),Z5011,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,(R Z5984 u88 88),Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R Z6823 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4047 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z998 20),Z5067,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1826 44),Z6046,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6872,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,Z5258,Z1194,Z1194⟩,⟨(R u39 Z2001 39),Z6284,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2992,Z7128,Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R (R Z4782 u62 62) u72 72) u126 126),Z472,Z472⟩,⟨(R u20 Z1421 20),Z5532,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2243 44),(R Z6460 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3452,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4925 u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1583 93),Z5718,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2491 49),Z6721,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3729,Z7606,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4183 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6106,Z1851,Z1851⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z6941 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z292,Z4599,Z292,Z292⟩,⟨(R u20 Z1218 20),Z5302,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u120 Z2073 120),(R (R Z6328 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3082 124),(R (R Z7237 u88 88) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z501,(R Z4817 u72 72),Z501,Z501⟩,⟨(R u29 Z1476 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z6502,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3528,(R (R Z7456 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z720 u80 80),Z4965,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5774,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6767 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3794,(R Z7654 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4247 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R (R Z5155 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6152,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,Z7025,Z2828,Z2828⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4704 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1344,Z5437,Z1344,Z1344⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨Z3235,(R Z7334 u88 88),Z3235,Z3235⟩⟩,⟨⟨Z536,(R (R (R (R Z4847 u62 62) u72 72) u91 91) u126 126),Z536,Z536⟩,⟨(R u93 Z1495 93),Z5611,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6564,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4991 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6795,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3857,Z7770,Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4416 u62 62) u126 126),Z159,Z159⟩,⟨Z1154,(R Z5223 u91 91),Z1154,Z1154⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4750 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1370,(R (R Z5479 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u44 Z2197 44),Z6420,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3333,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z568,(R (R (R Z4892 u62 62) u72 72) u126 126),Z568,Z568⟩,⟨(R u93 Z1532 93),(R Z5662 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6614,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3639,(R Z7538 u128 128),Z3639,Z3639⟩⟩,⟨⟨Z936,Z5020,Z936,Z936⟩,⟨Z1799,Z5992,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1002 20),(R Z5090 u91 91),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1831,(R Z6054 u88 88),Z1831,Z1831⟩,⟨Z2681,(R Z6882 u128 128),Z2681,Z2681⟩⟩,⟨⟨Z255,Z4553,Z255,Z255⟩,⟨(R Z1198 u88 88),Z5263,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2031 39),(R (R Z6300 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3018,Z7139,Z3018,Z3018⟩⟩,⟨⟨Z483,(R (R Z4801 u72 72) u91 91),Z483,Z483⟩,⟨(R u20 Z1430 20),(R (R Z5540 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2249 44),(R Z6472 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3458,(R (R Z7438 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4930,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1604 u91 91),Z5733,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2505 49),(R Z6730 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3739,(R Z7631 u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R Z5127 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6118,Z1860,Z1860⟩,⟨(R u120 Z2772 120),Z6948,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4651,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5419 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z505,(R Z4825 u72 72),Z505,Z505⟩,⟨(R u29 Z1483 29),(R Z5589 u91 91),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3538,(R (R Z7466 u16 16) u80 80),Z3538,Z3538⟩⟩,⟨⟨(R Z745 u16 16),Z4970,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5800 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3814,(R (R Z7666 u88 88) u128 128),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,Z5164,Z1119,Z1119⟩,⟨Z1940,(R (R Z6174 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u120 Z2869 120),Z7057,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4733 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1349,(R Z5445 u91 91),Z1349,Z1349⟩,⟨Z2180,Z6394,Z2180,Z2180⟩,⟨(R Z3260 u128 128),Z7364,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z545,(R Z4854 u72 72),Z545,Z545⟩,⟨(R u93 Z1499 93),Z5624,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2381 u126 126),Z6579,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3613,(R Z7500 u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z5966,Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R Z6806 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩⟩,⟨⟨⟨Z176,(R (R Z4463 u62 62) u126 126),Z176,Z176⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z1973,Z6242,Z1973,Z1973⟩,⟨(R u113 Z2939 113),(R Z7095 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4756 u72 72) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1381,(R (R Z5497 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2205,Z6432,Z2205,Z2205⟩,⟨Z3351,(R (R Z7417 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z580 44),Z4906,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1554 29),(R (R (R Z5678 u62 62) u91 91) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6654,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3647,(R Z7567 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5036,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1813 u103 103),Z6000,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6846,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3999 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4023 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z991 20),(R (R Z5049 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,Z6016,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6852,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4507 u62 62) u91 91) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1173,(R (R Z5245 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u39 Z1983 39),Z6258,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),(R Z7108 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4767 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,(R (R Z5519 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨Z3393,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z599,Z4914,Z599,Z599⟩,⟨(R u29 Z1565 29),(R Z5697 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6668,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3680,Z7578,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4123,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),(R (R Z5100 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1836 44),Z6070,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2720 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,Z4567,Z267,Z267⟩,⟨Z1204,(R (R Z5275 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u39 Z2039 39),(R (R Z6312 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3030 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z492,(R Z4808 u72 72),Z492,Z492⟩,⟨(R (R Z1460 u84 84) u91 91),Z5546,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u44 Z2260 44),(R Z6482 u88 88),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3465,(R (R Z7447 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4953,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1629 u16 16),(R (R Z5745 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2510 113),Z6738,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3761,(R Z7640 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4212,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨(R Z1868 u108 108),Z6128,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u39 Z2807 39),(R Z6971 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z4686 u62 62) u126 126),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1323,Z5426,Z1323,Z1323⟩,⟨Z2136,Z6349,Z2136,Z2136⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z510,(R Z4831 u72 72),Z510,Z510⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3564,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z767,(R Z4979 u91 91),Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5841 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3843,Z7688,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4362 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z5208,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,Z6192,Z1951,Z1951⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7072 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z359,(R (R Z4739 u72 72) u91 91),Z359,Z359⟩,⟨Z1356,Z5459,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6408,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7402 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z560,(R Z4863 u72 72),Z560,Z560⟩,⟨(R u29 Z1505 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6592,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3618,(R Z7509 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z926,Z5006,Z926,Z926⟩,⟨Z1760,Z5978,Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R Z6818 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z995 20),Z5063,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u44 Z1823 44),Z6030,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6857,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4518,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R Z5251 u91 91),Z1190,Z1190⟩,⟨(R u39 Z1996 39),Z6272,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2986 124),(R (R Z7117 u88 88) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,(R Z4774 u72 72),Z459,Z459⟩,⟨Z1416,(R Z5527 u91 91),Z1416,Z1416⟩,⟨(R Z2239 u108 108),(R Z6454 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3430,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3430,Z3430⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4922,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1569 29),Z5712,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6713,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3688,(R Z7596 u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4163,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1014 20),Z5105,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1847,Z6084,Z1847,Z1847⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z6937 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z283,(R (R Z4584 u62 62) u126 126),Z283,Z283⟩,⟨(R u20 Z1212 20),(R (R Z5296 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2048,(R (R Z6318 u16 16) u80 80),Z2048,Z2048⟩,⟨Z3042,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z498,(R (R Z4814 u72 72) u91 91),Z498,Z498⟩,⟨(R u29 Z1472 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2310 45),Z6496,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3509,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3509,Z3509⟩⟩,⟨⟨Z715,Z4959,Z715,Z715⟩,⟨(R (R Z1653 u80 80) u88 88),Z5760,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6747 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3765,(R Z7646 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4232,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z5147,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6138,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2818 120),Z6987,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4701 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨(R u44 Z2150 44),Z6362,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3211,(R Z7320 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z519,(R (R Z4839 u72 72) u91 91),Z519,Z519⟩,⟨(R u93 Z1492 93),Z5607,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6550,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3574,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R Z774 u80 80),Z4984,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1733,Z5856,Z1733,Z1733⟩,⟨(R u113 Z2550 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3852,Z7735,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z139,Z4402,Z139,Z139⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨Z2893,(R (R Z7077 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z366,(R Z4744 u72 72),Z366,Z366⟩,⟨Z1362,Z5468,Z1362,Z1362⟩,⟨(R u44 Z2191 44),Z6415,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3324,(R (R Z7408 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z564 u91 91),(R Z4875 u72 72),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1528 93),(R Z5657 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6606,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3633,(R Z7521 u128 128),Z3633,Z3633⟩⟩,⟨⟨(R Z932 u84 84),Z5012,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z999 20),(R (R Z5071 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1827 44),Z6050,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2666 120),(R Z6873 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z244,(R (R Z4546 u62 62) u126 126),Z244,Z244⟩,⟨(R Z1195 u88 88),Z5259,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2002 39),Z6288,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2997 u126 126),Z7129,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z473,(R Z4783 u72 72),Z473,Z473⟩,⟨(R u20 Z1424 20),Z5533,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2244 44),(R Z6462 u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3454,(R (R Z7434 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4926,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z6722,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3733,(R Z7611 u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4184 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5116,Z1065,Z1065⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨(R u120 Z2763 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z293,(R (R Z4614 u62 62) u126 126),Z293,Z293⟩,⟨Z1254,(R (R Z5305 u62 62) u126 126),Z1254,Z1254⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6330 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z3087 124),Z7238,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z502,(R Z4819 u72 72),Z502,Z502⟩,⟨(R u29 Z1477 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3530,(R (R Z7459 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z721 u80 80),(R Z4967 u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5777 u62 62) u126 126),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2519 113),Z6769,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3799,(R Z7658 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4248 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1116,Z5156,Z1116,Z1116⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨Z2831,(R (R Z7038 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4730 u62 62) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1345,(R (R Z5441 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨Z3237,(R Z7337 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z539,(R Z4849 u72 72),Z539,Z539⟩,⟨(R u93 Z1496 93),Z5612,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6570,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3591,Z7495,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4992 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5956,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6797,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3861,(R Z7775 u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4422 u91 91),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R Z7083 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4751 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1375,Z5480,Z1375,Z1375⟩,⟨(R u44 Z2198 44),Z6426,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3335,(R (R Z7412 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1534 93),(R Z5666 u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z6620,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3641,Z7553,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z941 20),Z5023,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1800,Z5994,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3983 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4099,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1003 20),Z5091,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1832 44),(R Z6056 u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2682 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z259,Z4555,Z259,Z259⟩,⟨(R Z1199 u88 88),(R (R Z5266 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2032 39),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3020 u60 60),Z7146,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z486,(R Z4802 u72 72),Z486,Z486⟩,⟨Z1451,Z5541,Z1451,Z1451⟩,⟨(R u44 Z2251 44),(R Z6474 u88 88),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3460,(R (R Z7442 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4931,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z5736 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3741,(R Z7633 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z5129 u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z6120,Z1863,Z1863⟩,⟨(R u120 Z2773 120),(R Z6959 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4652,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z7296 u16 16) u80 80),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z506,(R (R Z4826 u72 72) u91 91),Z506,Z506⟩,⟨(R u93 Z1484 93),(R Z5593 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3539,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R Z746 u16 16),Z4972,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5801,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3816,(R (R Z7677 u88 88) u128 128),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4316,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,(R (R Z5176 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z7060,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4734 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1350,Z1350⟩,⟨Z2182,(R Z6398 u128 128),Z2182,Z2182⟩,⟨(R Z3261 u128 128),Z7386,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z547,(R (R (R Z4857 u62 62) u72 72) u126 126),Z547,Z547⟩,⟨Z1500,(R (R Z5636 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2382,Z6580,Z2382,Z2382⟩,⟨Z3614,(R Z7501 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5001 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R (R Z5970 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z6807,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3880⟩⟩,⟨⟨⟨Z182,(R (R Z4464 u62 62) u126 126),Z182,Z182⟩,⟨Z1169,(R (R Z5233 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1974,Z6244,Z1974,Z1974⟩,⟨Z2942,Z7096,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),(R Z4757 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5498,Z1382,Z1382⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨Z3352,(R (R Z7420 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z581 44),Z4908,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1555 29),(R Z5679 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6656,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3649,(R Z7572 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5040 u62 62) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1814 u103 103),Z6006,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6847 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4003 u72 72) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30897 ok30897)
