import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94562295316515) (lf 57349) (lf 57349)) (node (lf 7449468943) (lf 1144024264971190302) (lf 7449468943) (lf 7449468943)) (node (lf 65426781003847) (lf 1135023662652194900) (lf 65426781003847) (lf 65426781003847)) (node (lf 9408965512754617893054) (lf 1130537662458789992) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 145140366778374) (lf 139646432968739) (lf 145140366778374) (lf 145140366778374)) (node (lf 9076653868811560468630) (lf 16912449614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 1044920335097200652) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 9076861016248450646038) (lf 3178801) (lf 3178801))) (node (node (lf 46732801187861) (lf 918828887084204060) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 918829986595995694) (lf 614467) (lf 614467)) (node (lf 16980484325) (lf 138003206029334) (lf 16980484325) (lf 16980484325)) (lf 3490145)) (node (node (lf 1400995) (lf 12214255646) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 900819987475267638) (lf 1679437) (lf 1679437)) (node (lf 1135041812513980628) (lf 14496784452) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 6442999836))) (node (node (node (lf 1204363) (lf 95661806960675) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 1144052852273938462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076770979996205891734) (lf 698139315229851656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 1130537662861443182) (lf 3514795) (lf 3514795))) (node (node (lf 42333143932939) (lf 112161125564492) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 15638241445) (lf 85221681168398) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 1071975469710950438) (lf 3522875) (lf 3522875))) (node (node (lf 10256632915856606773254) (lf 1135002771930857500) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 56630687948871) (lf 1135002771931119662) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503584176538449985582) (lf 1044925283906158628) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162479)) (node (node (lf 10846928735012479320070) (lf 94563234840606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535523139655) (lf 963880277192015936) (lf 44535523139655) (lf 44535523139655)) (node (lf 135805995245751) (lf 138003206422598) (lf 135805995245751) (lf 135805995245751)) (lf 107214597963806))) (node (node (node (lf 10000343173) (lf 918833285130780707) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740197) (lf 109963242962996) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056415) (lf 138003205914632) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 891787497708224520) (lf 3195157) (lf 3195157))) (node (node (lf 43432789794823) (lf 139651063988320) (lf 43432789794823) (lf 43432789794823)) (node (lf 1548349) (lf 94564442964012) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 140754333843470) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 1044949469739221060) (lf 3342663) (lf 3342663))) (node (node (lf 1220745) (lf 100062001020956) (lf 1220745) (lf 1220745)) (node (lf 40136939708425) (lf 918833285130879028) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248919785) (lf 1044926383417786406) (lf 17248919785) (lf 17248919785)) (lf 3539325)) (node (node (lf 11745468587) (lf 1144009971319816222) (lf 11745468587) (lf 11745468587)) (node (lf 1513254010252525640) (lf 1135023662652096576) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1693418338862825528) (lf 1044949473161969744) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 13087637548))) (node (node (node (lf 4765048839) (lf 107214598307894) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258007) (lf 17046683712) (lf 65424633258007) (lf 65424633258007)) (node (lf 23623114832) (lf 1130484879725854732) (lf 23623114832) (lf 23623114832)) (node (lf 3473695) (lf 972891878117212172) (lf 3473695) (lf 3473695))) (node (node (lf 14026907785) (lf 11677319196) (lf 14026907785) (lf 14026907785)) (node (lf 4362592287) (lf 954857685445673004) (lf 4362592287) (lf 4362592287)) (node (lf 7315742763) (lf 1130533258775068692) (lf 7315742763) (lf 7315742763)) (node (lf 3375445) (lf 9076861048134287851600) (lf 3375445) (lf 3375445))) (node (node (lf 33537050976269) (lf 112156629106716) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107668971721) (lf 1135006070466002996) (lf 128107668971721) (lf 128107668971721)) (node (lf 2007157) (lf 138003206307896) (lf 2007157) (lf 2007157)) (lf 107213926793244)) (node (node (lf 95119232770189) (lf 100062001020958) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 954873078608461896) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345131228) (lf 129756868862060) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1597518)))) (node (node (node (node (lf 90119) (lf 918828892922937388) (lf 90119) (lf 90119)) (node (lf 131403384938639) (lf 112156629106718) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540295949585891398) (lf 1144052852273938528) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3187075) (lf 140754334580840) (lf 3187075) (lf 3187075))) (node (node (lf 1122437) (lf 918844280247222307) (lf 1122437) (lf 1122437)) (node (lf 4362543159) (lf 16912449632) (lf 4362543159) (lf 4362543159)) (node (lf 7315726437) (lf 1071941932861472780) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 7674674287159932289060) (lf 3195187) (lf 3195187))) (node (node (lf 117110136283283) (lf 94564442800156) (lf 117110136283283) (lf 117110136283283)) (node (lf 1728707) (lf 95663954591790) (lf 1728707) (lf 1728707)) (node (lf 16980484269) (lf 1130533258909286422) (lf 16980484269) (lf 16980484269)) (lf 3195235)) (node (node (lf 10773348927598900822020) (lf 639006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 9371864823832450269238) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135041811574325428) (lf 129752774836292) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 139651063988252))) (node (node (node (lf 1089541) (lf 107214061289518) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 11543363628) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 738675560167014408) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 1130538762775740532) (lf 3227913) (lf 3227913))) (node (node (lf 9887652997285959254020) (lf 117660831105102) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 1892455) (lf 936833944174329870) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 1044936275599589432) (lf 3506497) (lf 3506497))) (node (node (lf 12282159239) (lf 918833285130780700) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 1107975678689460260) (lf 17114718439) (lf 17114718439)) (lf 3252619)) (node (node (lf 100617059360903) (lf 1135001672419213342) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 112155421147200) (lf 61028197556295) (lf 61028197556295)) (node (lf 135805189939383) (lf 1130533262130511942) (lf 135805189939383) (lf 135805189939383)) (lf 109964249595934))) (node (node (node (lf 11074183301) (lf 1135014320561684532) (lf 11074183301) (lf 11074183301)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 140746615717896) (lf 3162391) (lf 3162391))) (node (node (lf 9961593105864873598986) (lf 95660598870044) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389140541) (lf 900814488709169196) (lf 8389140541) (lf 8389140541)) (node (lf 16040911047) (lf 1130504671472320532) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 17181638724) (lf 3391821) (lf 3391821))) (node (node (lf 14563844233) (lf 112155286831132) (lf 14563844233) (lf 14563844233)) (node (lf 57729796874309) (lf 98962489475124) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153052362330144976) (lf 1071947981182058534) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3441023)) (node (node (lf 15772016811) (lf 918833285130780702) (lf 15772016811) (lf 15772016811)) (node (lf 1712333) (lf 1144031961552699456) (lf 1712333) (lf 1712333)) (node (lf 1040507) (lf 1071971070926241872) (lf 1040507) (lf 1040507)) (lf 12080144436))) (node (node (node (lf 10134610055) (lf 1144021519950659638) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 747682759690207244) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 972868788506902542) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 13422362652) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 16040943819) (lf 1130537656821645332) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 9076870070726705397868) (lf 3359063) (lf 3359063))) (node (node (lf 10478020865789331144716) (lf 6443089948) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 972891882211819656) (lf 1135006070466150452) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8389566549) (lf 1130533261190987832) (lf 8389566549) (lf 8389566549)) (lf 107214061027356)) (node (node (lf 130303739076749) (lf 112155286831134) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287650685304852) (lf 1135019264605536332) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9335178535360133824700) (lf 134154915373172) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1597536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534184423468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 138546787237918) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 138001057775643) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 1130537662727225452) (lf 3260675) (lf 3260675))) (node (node (lf 1006739467) (lf 954873085252239432) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 783720897457799212) (lf 516157) (lf 516157)) (node (lf 7852630117) (lf 1107970729880502284) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 8560226089090658467876) (lf 3391797) (lf 3391797))) (node (node (lf 117110136283269) (lf 819750793317302300) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115943860034904130) (lf 900815588220796974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9298226494919463764140) (lf 140754333909014) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211625)) (node (node (lf 125905692565637) (lf 16912449566) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124497688531386380) (lf 9298113876334496874550) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800631) (lf 134150821412932) (lf 8523800631) (lf 8523800631)) (lf 107213926793246))) (node (node (node (lf 4630585349) (lf 1135002771930857507) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 109962840309806) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558312546783019034) (lf 1130504670667014152) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3178765) (lf 140754334695542) (lf 3178765) (lf 3178765))) (node (node (lf 11610988677) (lf 963886881576763476) (lf 11610988677) (lf 11610988677)) (node (lf 2056383) (lf 819749696624312364) (lf 2056383) (lf 2056383)) (node (lf 7047274535) (lf 1130531059349127182) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1153049060304551992) (lf 3195205) (lf 3195205))) (node (node (lf 118209782145159) (lf 1135006070465789980) (lf 118209782145159) (lf 118209782145159)) (node (lf 1035945575462789314) (lf 819754092523339828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140203773452463) (lf 91269867536422) (lf 140203773452463) (lf 140203773452463)) (lf 3187075)) (node (node (lf 1035927981531652258) (lf 95661806960670) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322785372643846045710) (lf 1135019264605519936) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1112522164304265398) (lf 1130537660177088582) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 117653516083230))) (node (node (node (lf 1543577607) (lf 107214598045750) (lf 1543577607) (lf 1543577607)) (node (lf 9002839869819446395028) (lf 12214452278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804045) (lf 1130537656016338952) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1153030365385375752) (lf 3391773) (lf 3391773))) (node (node (lf 95667109314694) (lf 109955994861596) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094009373) (lf 918828888426643500) (lf 4094009373) (lf 4094009373)) (node (lf 15503777959) (lf 1130512368053829652) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 9002947965552190685254) (lf 3457359) (lf 3457359))) (node (node (lf 1777849) (lf 6442975260) (lf 1777849) (lf 1777849)) (node (lf 12101532530700077023300) (lf 900818886755680308) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 140753462165712) (lf 1107976778201088038) (lf 140753462165712) (lf 140753462165712)) (lf 1597475)) (node (node (lf 3020251149) (lf 98962489376798) (lf 3020251149) (lf 3020251149)) (node (lf 5704933395) (lf 918844280381472840) (lf 5704933395) (lf 5704933395)) (node (lf 2089211) (lf 1130537660848177232) (lf 2089211) (lf 2089211)) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 13086867520) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 13690847308) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 85221546950668) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1153052356020912142) (lf 3162407) (lf 3162407))) (node (node (lf 5570224147) (lf 786460) (lf 5570224147) (lf 5570224147)) (node (lf 12819292335) (lf 9297969756748374245422) (lf 12819292335) (lf 12819292335)) (node (lf 68726792429645) (lf 738675561106538518) (lf 68726792429645) (lf 68726792429645)) (lf 3391835)) (node (node (lf 1288063580369010702) (lf 117654187327516) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1044953874766045320) (lf 918834384642506806) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68727329169461) (lf 1130537659237564472) (lf 68727329169461) (lf 68727329169461)) (lf 4295254044)) (node (node (lf 1062944631225090188) (lf 6442975262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007206549) (lf 963882476886474828) (lf 134705007206549) (lf 134705007206549)) (node (lf 1720444884832075838) (lf 17181638811) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 17046683683)))) (node (node (node (node (lf 1138823) (lf 1135014320024813612) (lf 1138823) (lf 1138823)) (node (lf 20401471532) (lf 1144030862041055262) (lf 20401471532) (lf 20401471532)) (node (lf 135804116066455) (lf 698134917183275016) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 1130538762238869612) (lf 3350935) (lf 3350935))) (node (node (lf 11476787339) (lf 112161125417036) (lf 11476787339) (lf 11476787339)) (node (lf 516147) (lf 9371729710346070769708) (lf 516147) (lf 516147)) (node (lf 7852564517) (lf 698140415144149006) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 9076734923155465437220) (lf 3359031) (lf 3359031))) (node (node (lf 47832446984211) (lf 95662746484764) (lf 47832446984211) (lf 47832446984211)) (node (lf 97926681115943859833552900) (lf 9371846805035894243374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826438291535) (lf 1130512369127571492) (lf 69826438291535) (lf 69826438291535)) (lf 3178861)) (node (node (lf 1026915284114751620) (lf 819749693805658142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697804) (lf 9372080996614564446262) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 65428660084791) (lf 17181139012) (lf 65428660084791) (lf 65428660084791)) (lf 98959536447518))) (node (node (node (lf 2483200005) (lf 98960341893155) (lf 2483200005) (lf 2483200005)) (node (lf 64325255864341) (lf 11677728814) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 7674584199774221926408) (lf 3162383) (lf 3162383))) (node (node (lf 1171471) (lf 117660831187030) (lf 1171471) (lf 1171471)) (node (lf 1400987) (lf 918828887084367916) (lf 1400987) (lf 1400987)) (node (lf 7986798663) (lf 1130534357884059662) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 118760543928388) (lf 3162439) (lf 3162439))) (node (node (lf 1237129) (lf 918834384642424860) (lf 1237129) (lf 1237129)) (node (lf 1035945575395639430) (lf 819754094670823476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960209) (lf 936839992360697894) (lf 16040960209) (lf 16040960209)) (lf 3416479)) (node (node (lf 1400875) (lf 954858784151683102) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 6443089984) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913337) (lf 140750776918086) (lf 7986913337) (lf 7986913337)) (lf 138551552344094))) (node (node (node (lf 2617368583) (lf 954870335600754742) (lf 2617368583) (lf 2617368583)) (node (lf 31339772796951) (lf 139650191573046) (lf 31339772796951) (lf 31339772796951)) (node (lf 23623114832) (lf 140746616168456) (lf 23623114832) (lf 23623114832)) (node (lf 3522845) (lf 1153035862943596552) (lf 3522845) (lf 3522845))) (node (node (lf 1171593) (lf 117653515780124) (lf 1171593) (lf 1171593)) (node (lf 16980091061) (lf 963864884029276204) (lf 16980091061) (lf 16980091061)) (node (lf 15638241481) (lf 138003206012948) (lf 15638241481) (lf 15638241481)) (node (lf 3162451) (lf 9076861042636729712710) (lf 3162451) (lf 3162451))) (node (node (lf 237595) (lf 109956397858844) (lf 237595) (lf 237595)) (node (lf 114912455614601) (lf 918833286473154612) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577896691) (lf 138001057873976) (lf 16577896691) (lf 16577896691)) (lf 4496539676)) (node (node (lf 7315234853) (lf 900819985864507422) (lf 7315234853) (lf 7315234853)) (node (lf 16309199059) (lf 954873077803106376) (lf 16309199059) (lf 16309199059)) (node (lf 1711436586065756220) (lf 140751448006736) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 1597504))) (node (node (node (lf 145136138895364) (lf 6442975267) (lf 145136138895364) (lf 145136138895364)) (node (lf 9076653869361651925158) (lf 138552156323916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 936833944040112140) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 9076861015148939018260) (lf 3309863) (lf 3309863))) (node (node (lf 29139004465171) (lf 810742494416699420) (lf 29139004465171) (lf 29139004465171)) (node (lf 1441187619047702584) (lf 819750796135940142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906726093) (lf 891797948437413910) (lf 15906726093) (lf 15906726093)) (lf 3318163)) (node (node (lf 352291) (lf 1144052852273938460) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 100062001102902) (lf 5302214667) (lf 5302214667)) (node (lf 139104664461525) (lf 108862053597252) (lf 139104664461525) (lf 139104664461525)) (lf 109964249595932)) (node (node (lf 3154468903) (lf 109956397858846) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109332) (lf 1135024762163740750) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445881521099734106334) (lf 1130533264412213352) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 878297596391964716))))) (node (node (node (node (node (lf 90117) (lf 107213926957100) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 112155421147166) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 1144030862041153620) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067261) (lf 1108013062084804712) (lf 17249067261) (lf 17249067261))) (node (node (lf 145140366778372) (lf 139648916504640) (lf 145140366778372) (lf 145140366778372)) (node (lf 1515577) (lf 17046683726) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 1130531059214909452) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 7674593222366639472676) (lf 3211569) (lf 3211569))) (node (node (lf 10182981059645083369476) (lf 94563234840604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 680003) (lf 95662746632238) (lf 680003) (lf 680003)) (node (lf 15906676941) (lf 1044920335768289302) (lf 15906676941) (lf 15906676941)) (lf 3514795)) (node (node (lf 1466531) (lf 524318) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 9298059833138968330294) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135041812513980596) (lf 16846094404) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 138546787147804))) (node (node (node (lf 1597579) (lf 107214061174830) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 1130484879457419272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 1108016360619688046) (lf 3547567) (lf 3547567))) (node (node (lf 24740957888517) (lf 112163273048140) (lf 24740957888517) (lf 24740957888517)) (node (lf 1548467) (lf 810742496161595436) (lf 1548467) (lf 1548467)) (node (lf 16443613413) (lf 137998239301646) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 9076861025044543668262) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 1144009971319816220) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 47834057990151) (lf 954858784957300782) (lf 47834057990151) (lf 47834057990151)) (node (lf 13503584176538181550126) (lf 1062939682415673380) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3285391)) (node (node (lf 10847144907794593103878) (lf 954857684640038942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028331806791) (lf 109957605818432) (lf 61028331806791) (lf 61028331806791)) (node (lf 140204310323415) (lf 1044943975603830854) (lf 140204310323415) (lf 140204310323415)) (lf 10939269150))) (node (node (node (lf 11074084997) (lf 954862082686738484) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447589) (lf 112162266251316) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 936823494653018120) (lf 3277077) (lf 3277077))) (node (node (lf 43433863667727) (lf 1144052856904466556) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362575925) (lf 1135001672419377196) (lf 4362575925) (lf 4362575925)) (node (lf 15638257863) (lf 738675560972320788) (lf 15638257863) (lf 15638257863)) (node (lf 3457353) (lf 1098992666072973380) (lf 3457353) (lf 3457353))) (node (node (lf 1515669) (lf 1135007169977434140) (lf 1515669) (lf 1515669)) (node (lf 57729796874311) (lf 98961281515572) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709713) (lf 1130531060959739942) (lf 15906709713) (lf 15906709713)) (lf 3359103)) (node (node (lf 11611234443) (lf 819754091852234782) (lf 11611234443) (lf 11611234443)) (node (lf 1513262256791060552) (lf 1144030862041055296) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 206715971502136) (lf 1130531063778312272) (lf 206715971502136) (lf 206715971502136)) (lf 11678277678))) (node (node (node (lf 9597689991) (lf 1135007169977434147) (lf 9597689991) (lf 9597689991)) (node (lf 65424633159703) (lf 112163608428616) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 698140415009931276) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 9076861010750892507148) (lf 3490079) (lf 3490079))) (node (node (lf 1712269) (lf 12080021532) (lf 1712269) (lf 1712269)) (node (lf 8523358271) (lf 963864884700430380) (lf 8523358271) (lf 8523358271)) (node (lf 7449960491) (lf 1071941933398343700) (lf 7449960491) (lf 7449960491)) (node (lf 3391829) (lf 1108015265201700972) (lf 3391829) (lf 3391829))) (node (node (lf 1279038238836817932) (lf 1135019264605519900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119311039013001) (lf 1144013269854961716) (lf 119311039013001) (lf 119311039013001)) (node (lf 8389566579) (lf 1044936279022436408) (lf 8389566579) (lf 8389566579)) (lf 95660598911004)) (node (node (lf 130303739125925) (lf 1135007169977434142) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158293) (lf 963880277863219272) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872513900345131196) (lf 138004548747372) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 14228676692)))) (node (node (node (node (lf 548871) (lf 918841537910636588) (lf 548871) (lf 548871)) (node (lf 855780147877691534) (lf 1135019264605519902) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540278906820018198) (lf 85221278965768) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3195139) (lf 1071986464089030764) (lf 3195139) (lf 3195139))) (node (node (lf 13490004101) (lf 918844288233209928) (lf 13490004101) (lf 13490004101)) (node (lf 4362543157) (lf 17046683744) (lf 4362543157) (lf 4362543157)) (node (lf 7852597349) (lf 1130534357749841932) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 936838887815807012) (lf 3277107) (lf 3277107))) (node (node (lf 12147925125) (lf 1135001672419213340) (lf 12147925125) (lf 12147925125)) (node (lf 46734412161093) (lf 1135002771931004974) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 1071941933532561430) (lf 15906480301) (lf 15906480301)) (lf 3309923)) (node (node (lf 88255274414894044026257412) (lf 14227767326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 100062001217590) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 138004547862596) (lf 2023543) (lf 2023543)) (lf 1335326))) (node (node (node (lf 872488965) (lf 963877534318641198) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 11543511084) (lf 16308953267) (lf 16308953267)) (node (lf 14564384969) (lf 747682759421771784) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 140753864188020) (lf 3260681) (lf 3260681))) (node (node (lf 9887797121270128132100) (lf 13087014990) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564851) (lf 9371756731943835041836) (lf 1564851) (lf 1564851)) (node (lf 7449944167) (lf 118757658837006) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 140749836943416) (lf 3522881) (lf 3522881))) (node (node (lf 14429642887) (lf 98961281417244) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 1135002771931267118) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 140748495478820) (lf 16040911023) (lf 16040911023)) (lf 3408249)) (node (node (lf 127005875364007) (lf 1144008871808172062) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 954875276826345536) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144050111280365782) (lf 1071965573368102982) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 112163272884254))) (node (node (node (lf 738671712145571973) (lf 1144013269854871604) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 7674737322161552801800) (lf 3211543) (lf 3211543))) (node (node (lf 9961593105864873598982) (lf 98959536406556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094074925) (lf 900814489917128748) (lf 4094074925) (lf 4094074925)) (node (lf 16040911015) (lf 85222083821588) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 1108015258624950340) (lf 3457357) (lf 3457357))) (node (node (lf 14564139157) (lf 5235015708) (lf 14564139157) (lf 14564139157)) (node (lf 44535120437257) (lf 1135006070465888308) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753462198504) (lf 1130534359494672422) (lf 140753462198504) (lf 140753462198504)) (lf 3473791)) (node (node (lf 8633859947400709554314) (lf 98961281417246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712329) (lf 138546787385408) (lf 1712329) (lf 1712329)) (node (lf 1007731) (lf 1071971068778758224) (lf 1007731) (lf 1007731)) (lf 13087703092))) (node (node (node (lf 11208351879) (lf 112155286831139) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091751) (lf 13422559304) (lf 105015777091751) (lf 105015777091751)) (node (lf 843843) (lf 1130494775330652172) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 1153012773601722382) (lf 3227941) (lf 3227941))) (node (node (lf 3422724115) (lf 13690830876) (lf 3422724115) (lf 3422724115)) (node (lf 4228243487) (lf 810743594733699118) (lf 4228243487) (lf 4228243487)) (node (lf 9224444023324234301610) (lf 1107970730417373204) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 9076897092324469669996) (lf 3424599) (lf 3424599))) (node (node (lf 34636696838159) (lf 138546787237916) (lf 34636696838159) (lf 34636696838159)) (node (lf 1044949476249747592) (lf 1144013269855109172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389566517) (lf 1071957876786708536) (lf 8389566517) (lf 8389566517)) (lf 98960543219740)) (node (node (lf 130304812884109) (lf 5235015710) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771155) (lf 1144026463994495052) (lf 134704738771155) (lf 134704738771155)) (node (lf 2089087) (lf 138005085618292) (lf 2089087) (lf 2089087)) (lf 16912769148)))) (node (node (node (node (lf 1106053) (lf 94568939520044) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 139646433083422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415255) (lf 138004279394331) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 1108015258624950299) (lf 3293443) (lf 3293443))) (node (node (lf 5033271307) (lf 963880284506996808) (lf 5033271307) (lf 5033271307)) (node (lf 499763) (lf 7527055302971760164908) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 1130538755796418572) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 8707800041680603316260) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 95661806960668) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 7822320302841473335342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 747687708499165220) (lf 1957999) (lf 1957999)) (lf 3228009)) (node (node (lf 125906229436549) (lf 17046683678) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306155323533) (lf 963870382258569270) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 138005084799044) (lf 7986667575) (lf 7986667575)) (lf 95660598911006))) (node (node (node (lf 1409392645) (lf 1135002774548742190) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 112161863598126) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 85221278515208) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 6124958618387998687240) (lf 3195149) (lf 3195149))) (node (node (lf 13758472325) (lf 116561319559252) (lf 13758472325) (lf 13758472325)) (node (lf 1466539) (lf 9297978762848117375020) (lf 1466539) (lf 1466539)) (node (lf 7986864231) (lf 1062934733740933134) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 9076861034940148318264) (lf 3227973) (lf 3227973))) (node (node (lf 963870385950048390) (lf 1144013269854748700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 963880284776317062) (lf 7379517383576880857140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144045712696983726) (lf 137999849914406) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 900815587817930782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758551566) (lf 1144026463994478656) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144050110474928310) (lf 1107994370387132486) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 117660831105054))) (node (node (node (lf 2617319431) (lf 900827140072210486) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 117659958689846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353237) (lf 1107970729612066824) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 972891877848776712) (lf 3440925) (lf 3440925))) (node (node (lf 9597722761) (lf 112155286552604) (lf 9597722761) (lf 9597722761)) (node (lf 8389107757) (lf 9298077842039919706156) (lf 8389107757) (lf 8389107757)) (node (lf 1908841) (lf 936833944576983060) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 1153035867104346182) (lf 3178833) (lf 3178833))) (node (node (lf 14564139145) (lf 138546787123228) (lf 14564139145) (lf 14564139145)) (node (lf 12101532530700077006856) (lf 900818887963639860) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 140753327947984) (lf 1130538757541249062) (lf 140753327947984) (lf 140753327947984)) (lf 107214061027363)) (node (node (lf 7315234859) (lf 1135006070465789982) (lf 7315234859) (lf 7315234859)) (node (lf 5839151123) (lf 7822338331533634011208) (lf 5839151123) (lf 5839151123)) (node (lf 2056435) (lf 1107999867945271376) (lf 2056435) (lf 2056435)) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 116553870237760) (lf 13356032135) (lf 13356032135)) (node (lf 105015642742935) (lf 116561923440716) (lf 105015642742935) (lf 105015642742935)) (node (lf 1925349) (lf 137998105083916) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7674584206371291693076) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 16912449564) (lf 12013707411) (lf 12013707411)) (node (lf 17114325175) (lf 819750793988456494) (lf 17114325175) (lf 17114325175)) (node (lf 68726792233005) (lf 747682760361295894) (lf 68726792233005) (lf 68726792233005)) (lf 3440987)) (node (node (lf 10551816850382935736334) (lf 1135024762163740700) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663051) (lf 100060793143350) (lf 1663051) (lf 1663051)) (node (lf 139104664576213) (lf 1107986673805738040) (lf 139104664576213) (lf 139104664576213)) (lf 10939269148)) (node (node (lf 1062952877763674252) (lf 138546787123230) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854716114) (lf 9371909871923351961676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 14093884496544902529086) (lf 17181638779) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 17046986878)))) (node (node (node (node (lf 1204359) (lf 1144008871808172067) (lf 1204359) (lf 1204359)) (node (lf 167130062766124) (lf 117654187327518) (lf 167130062766124) (lf 167130062766124)) (node (lf 9076798002144061571270) (lf 1130480481410842632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 140753327317100) (lf 3416479) (lf 3416479))) (node (node (lf 7453250302387237781643) (lf 112163272900684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516123) (lf 6715425585324827770924) (lf 516123) (lf 516123)) (node (lf 6778560549) (lf 738675560569667598) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 1153035864822644772) (lf 3424567) (lf 3424567))) (node (node (lf 30238650327047) (lf 954858784151683100) (lf 30238650327047) (lf 30238650327047)) (node (lf 1630279) (lf 918829986730311726) (lf 1630279) (lf 1630279)) (node (lf 69826438094895) (lf 936838892849070116) (lf 69826438094895) (lf 69826438094895)) (lf 3195245)) (node (node (lf 1026919682161262724) (lf 94562295316510) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 918844280247222336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975031351) (lf 17181925444) (lf 69826975031351) (lf 69826975031351)) (lf 98960543219742))) (node (node (node (lf 4630683653) (lf 98960543318068) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 138550143057966) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 936833943771676680) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 7305658325498614562824) (lf 3211535) (lf 3211535))) (node (node (lf 25840603750411) (lf 1135024766928781398) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056363) (lf 94563235004460) (lf 2056363) (lf 2056363)) (node (lf 7986798631) (lf 1098963530759962638) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 1044943972181000260) (lf 3211591) (lf 3211591))) (node (node (lf 1777815) (lf 100060793061404) (lf 1777815) (lf 1777815)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 17248936169) (lf 1130517866820010022) (lf 17248936169) (lf 17248936169)) (lf 3441021)) (node (node (lf 3154485291) (lf 963865983540641822) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 138546787237952) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986815033) (lf 140754334302278) (lf 7986815033) (lf 7986815033)) (lf 139648916504606))) (node (node (node (lf 4764852231) (lf 963870381587324982) (lf 4764852231) (lf 4764852231)) (node (lf 31339772698647) (lf 14227767360) (lf 31339772698647) (lf 31339772698647)) (node (lf 23623114832) (lf 140754333794312) (lf 23623114832) (lf 23623114832)) (node (lf 3359007) (lf 1044953869933412360) (lf 3359007) (lf 3359007))) (node (node (lf 14026924169) (lf 6442696732) (lf 14026924169) (lf 14026924169)) (node (lf 16980091053) (lf 94564443078700) (lf 16980091053) (lf 16980091053)) (node (lf 128108541542600) (lf 1044920335634071572) (lf 128108541542600) (lf 128108541542600)) (node (lf 3195219) (lf 1044953874765250640) (lf 3195219) (lf 3195219))) (node (node (lf 253979) (lf 109957605818396) (lf 253979) (lf 253979)) (node (lf 128107668906183) (lf 9298077846437966217268) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443662515) (lf 1130512370469748792) (lf 16443662515) (lf 16443662515)) (lf 13086474268)) (node (node (lf 7315234829) (lf 918834384642424862) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 109957605867592) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065690684) (lf 140754334384208) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 13422362659))) (node (node (node (lf 1188989884648439812) (lf 138546787123235) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653869361651925142) (lf 139651667968076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 1130517865075179532) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 7674584207470803320854) (lf 3326247) (lf 3326247))) (node (node (lf 46731190509587) (lf 819749693805658140) (lf 46731190509587) (lf 46731190509587)) (node (lf 1597507) (lf 9297978763947629002798) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 1130512368188047382) (lf 15906726061) (lf 15906726061)) (lf 3375457)) (node (node (lf 417827) (lf 11543085086) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1135007169977516086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104664461493) (lf 138001997414468) (lf 139104664461493) (lf 139104664461493)) (lf 5235040284)) (node (node (lf 7449468971) (lf 954873077803057182) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 139646433230926) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099734106302) (lf 1071984265065775208) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 810742494416699427))))) (node (node (node (node (node (lf 155653) (lf 900827139401121836) (lf 155653) (lf 155653)) (node (lf 131403384971431) (lf 954875276826345502) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003799) (lf 9372081013107238862932) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249059068) (lf 1130538761970434152) (lf 17249059068) (lf 17249059068))) (node (node (lf 1122439) (lf 139646432993344) (lf 1122439) (lf 1122439)) (node (lf 35737953558581) (lf 14227865684) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 1062934733606715404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 8781397866791225835556) (lf 3244337) (lf 3244337))) (node (node (lf 12147925139) (lf 954857684640038940) (lf 12147925139) (lf 12147925139)) (node (lf 1630403) (lf 954858784151830574) (lf 1630403) (lf 1630403)) (node (lf 15906676909) (lf 1130531059885998102) (lf 15906676909) (lf 15906676909)) (lf 3539297)) (node (node (lf 1351717) (lf 13422362654) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 9371846809433940754486) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135041812513849524) (lf 127553751547972) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 138551552344092))) (node (node (node (lf 1597587) (lf 918829992434565166) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 698140414741495816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 1130538762373087342) (lf 3178761) (lf 3178761))) (node (node (lf 42333143932933) (lf 1135019264605519907) (lf 42333143932933) (lf 42333143932933)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 15906676901) (lf 891797947900542990) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 1153052357631524902) (lf 3375425) (lf 3375425))) (node (node (lf 12282159251) (lf 819754091852234780) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 9371900848231422787630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718443) (lf 1071946881670430756) (lf 17114718443) (lf 17114718443)) (lf 3342703)) (node (node (lf 10847144912192639614982) (lf 963864884028997662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523106831) (lf 1135017065582231616) (lf 44535523106831) (lf 44535523106831)) (node (lf 140204310323383) (lf 1130531063107223622) (lf 140204310323383) (lf 140204310323383)) (lf 4496818206))) (node (node (node (lf 10000375941) (lf 963869282075697204) (lf 10000375941) (lf 10000375941)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 3293461) (lf 118756383162376) (lf 3293461) (lf 3293461))) (node (node (lf 9961448981879698046982) (lf 245788) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362575917) (lf 1144008871808335916) (lf 4362575917) (lf 4362575917)) (node (lf 15638257831) (lf 747682760227078164) (lf 15638257831) (lf 15638257831)) (node (lf 3162443) (lf 140751447654468) (lf 3162443) (lf 3162443))) (node (node (lf 1777813) (lf 1144014369366392860) (lf 1777813) (lf 1777813)) (node (lf 44535120453641) (lf 954862082686713908) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248919761) (lf 1062940781927301158) (lf 17248919761) (lf 17248919761)) (lf 3383707)) (node (node (lf 15772000427) (lf 98960341893150) (lf 15772000427) (lf 15772000427)) (node (lf 14027432137) (lf 117654187327552) (lf 14027432137) (lf 14027432137)) (node (lf 2056315) (lf 1062963871671484496) (lf 2056315) (lf 2056315)) (lf 12080021539))) (node (node (node (lf 11208302727) (lf 1135014320695902262) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855654) (lf 13422411848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 1130485979237498892) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 6125057700878335901710) (lf 3522847) (lf 3522847))) (node (node (lf 1712265) (lf 12214255644) (lf 1712265) (lf 1712265)) (node (lf 4228309039) (lf 1135001672419639340) (lf 4228309039) (lf 4228309039)) (node (lf 16040960235) (lf 1130534358286712852) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 140753864687732) (lf 3490133) (lf 3490133))) (node (node (lf 1279055281468424212) (lf 1144026463994478620) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 128107668906121) (lf 954862083492184116) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727329415253) (lf 1130531062167699512) (lf 68727329415253) (lf 68727329415253)) (lf 95668450738204)) (node (node (lf 103915460010125) (lf 1144014369366392862) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 1135017065582428232) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345000124) (lf 130856380489838) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 786467)))) (node (node (node (node (lf 155659) (lf 94568939372588) (lf 155659) (lf 155659)) (node (lf 1071961176664260774) (lf 1144026463994478622) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1540295949585891350) (lf 85221547401228) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3219847) (lf 1130534364192292972) (lf 3219847) (lf 3219847))) (node (node (lf 1646729) (lf 109962102161480) (lf 1646729) (lf 1646729)) (node (lf 12416639157) (lf 139654889193596) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 1098963530625744908) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 7674737337554715590692) (lf 3309875) (lf 3309875))) (node (node (lf 14295408773) (lf 1144008871808172060) (lf 14295408773) (lf 14295408773)) (node (lf 55531042086981) (lf 1144009971319963694) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104127590573) (lf 1130534358420930582) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)) (node (node (lf 99517413499013) (lf 14362001438) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531386436) (lf 1135007169977630774) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523800691) (lf 130852286480452) (lf 8523800691) (lf 8523800691)) (lf 94560953065502))) (node (node (node (lf 1409359877) (lf 95663954444323) (lf 1409359877) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564368585) (lf 1130494775062216712) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 140754334679156) (lf 3293449) (lf 3293449))) (node (node (lf 11610988683) (lf 138551552344142) (lf 11610988683) (lf 11610988683)) (node (lf 1564843) (lf 819749694476828716) (lf 1564843) (lf 1564843)) (node (lf 7986815079) (lf 138003205963790) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 1153030368606601272) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 954862082686615580) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 1144009971320225838) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114718383) (lf 140754334023716) (lf 17114718383) (lf 17114718383)) (lf 3424633)) (node (node (lf 127005875298439) (lf 810743593928343582) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028197556239) (lf 963882476215304256) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144050111280365750) (lf 1130534361642156102) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 13086867486))) (node (node (node (lf 1105927) (lf 100059853537315) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 109963377180726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 972886380290555912) (lf 3277079) (lf 3277079))) (node (node (lf 11745222795) (lf 100059182252060) (lf 11745222795) (lf 11745222795)) (node (lf 4094074909) (lf 918828887218683948) (lf 4094074909) (lf 4094074909)) (node (lf 16577781959) (lf 137998641954836) (lf 16577781959) (lf 16577781959)) (node (lf 3490125) (lf 972891882009526342) (lf 3490125) (lf 3490125))) (node (node (lf 1515657) (lf 116553870213148) (lf 1515657) (lf 1515657)) (node (lf 57729259970569) (lf 1144013269854847028) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723298000) (lf 1098969578946330662) (lf 130857723298000) (lf 130857723298000)) (lf 3506559)) (node (node (lf 1417261) (lf 954862082686615582) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 139646433230912) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 1130534362313244752) (lf 1007723) (lf 1007723)) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 112163272884288) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 138551887888456) (lf 101717107859607) (lf 101717107859607)) (node (lf 843811) (lf 828747552983023628) (lf 843811) (lf 843811)) (node (lf 3309861) (lf 1071975468100337678) (lf 3309861) (lf 3309861))) (node (node (lf 5570207763) (lf 639004) (lf 5570207763) (lf 5570207763)) (node (lf 8523341871) (lf 7527082325669036064814) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 1130538756333289492) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 1153056760375722092) (lf 3539287) (lf 3539287))) (node (node (lf 1288046537603203086) (lf 139646433083420) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1044953874296258696) (lf 9372080995515052818484) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852433461) (lf 1130534360702631992) (lf 7852433461) (lf 7852433461)) (lf 100060054863900)) (node (node (lf 846771849111306380) (lf 116553870213150) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007239381) (lf 954875277631717452) (lf 134705007239381) (lf 134705007239381)) (node (lf 1720444884832141422) (lf 135254427000950) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 16912449603)))) (node (node (node (node (lf 1335429) (lf 107213927219244) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 116554675683358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 130852286586990) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 1108015261108060268) (lf 3318163) (lf 3318163))) (node (node (lf 2885804043) (lf 109964249792584) (lf 2885804043) (lf 2885804043)) (node (lf 499739) (lf 783720898397323308) (lf 499739) (lf 499739)) (node (lf 7315693605) (lf 140747891376140) (lf 7315693605) (lf 7315693605)) (node (lf 3506485) (lf 8781587017975575740452) (lf 3506485) (lf 3506485))) (node (node (lf 30238650327059) (lf 900815587817930780) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926681079912863791333380) (lf 900815589428756526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324303) (lf 90170355908644) (lf 69826438324303) (lf 69826438324303)) (lf 3309929)) (node (node (lf 810742502000967812) (lf 783720896249823262) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062970472298815690) (lf 9298122883533751631926) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826975260759) (lf 135250333057092) (lf 69826975260759) (lf 69826975260759)) (lf 95668450738206))) (node (node (node (lf 2483134469) (lf 1135014320159031342) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 11677581358) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 137997836648456) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 6124994647185017716744) (lf 3244301) (lf 3244301))) (node (node (lf 13758734477) (lf 1144030862041055299) (lf 13758734477) (lf 13758734477)) (node (lf 1466523) (lf 9371765739143089799212) (lf 1466523) (lf 1466523)) (node (lf 7449927751) (lf 1130533258372415502) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 1153055657374416952) (lf 3293509) (lf 3293509))) (node (node (lf 1237141) (lf 100059853537308) (lf 1237141) (lf 1237141)) (node (lf 1035937878814244998) (lf 819754093462863924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960233) (lf 891803996086911014) (lf 16040960233) (lf 16040960233)) (lf 3375485)) (node (node (lf 1035927981061849222) (lf 918829986595848222) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920480632667160590) (lf 116553870327872) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9372058511608756486326) (lf 1130538759688732742) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 13087014942))) (node (node (node (lf 4764803079) (lf 107214598160438) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424645268) (lf 12214599734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353229) (lf 1130538755527983112) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 8560226073697495678984) (lf 3473693) (lf 3473693))) (node (node (lf 1171597) (lf 5234737180) (lf 1171597) (lf 1171597)) (node (lf 8389107741) (lf 9371864818334892130348) (lf 8389107741) (lf 8389107741)) (node (lf 1621353597059760200) (lf 1130517865612050452) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211601) (lf 1044953874094161990) (lf 3211601) (lf 3211601))) (node (node (lf 972878684649324680) (lf 139646432968732) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 119311039013063) (lf 9298059832039456702516) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986913395) (lf 140754334040102) (lf 7986913395) (lf 7986913395)) (lf 109964249595939)) (node (node (lf 59926403964941) (lf 1144013269854748702) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 918844281589432392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056427) (lf 1130538760359821392) (lf 2056427) (lf 2056427)) (lf 1335360))) (node (node (node (lf 7305658333200028598407) (lf 117653516058659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968320663) (lf 117661435084876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 891797947766325260) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 17046683676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 819750794927980590) (lf 17114325167) (lf 17114325167)) (node (lf 13429720636300764741676) (lf 1130504671606538262) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473755)) (node (node (lf 303139) (lf 1144031961552699420) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 954863182198341686) (lf 5302231115) (lf 5302231115)) (node (lf 139104664576181) (lf 140749837393976) (lf 139104664576181) (lf 139104664576181)) (lf 4496818204)) (node (node (lf 1062952877763625100) (lf 139646432968734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990910679573217428) (lf 1144026463994642508) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141304358953199) (lf 17181925592) (lf 141304358953199) (lf 141304358953199)) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 1144021519279570988) (lf 1335431) (lf 1335431)) (node (lf 20401618990) (lf 1135024762163740702) (lf 20401618990) (lf 20401618990)) (node (lf 8191327264458147414166) (lf 698136016694919176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 140754334613612) (lf 3449251) (lf 3449251))) (node (node (lf 1155085) (lf 954875284275494988) (lf 1155085) (lf 1155085)) (node (lf 1007679) (lf 810742495222071340) (lf 1007679) (lf 1007679)) (node (lf 15906709733) (lf 747682759824424974) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 47830836371463) (lf 963865983540641820) (lf 47830836371463) (lf 47830836371463)) (node (lf 47834058006599) (lf 918829987938271278) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538450182190) (lf 1130517866685792292) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3244397)) (node (node (lf 8412526040113556504708) (lf 900814488306286622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097464460) (lf 109956397858880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140204310421719) (lf 936857584546742342) (lf 140204310421719) (lf 140204310421719)) (lf 107214463729694))) (node (node (node (lf 4630814725) (lf 107214463828020) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 139649654702126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 1130517864806744072) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 828737102790721544) (lf 3244303) (lf 3244303))) (node (node (lf 43432789794827) (lf 1144031961552699459) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056347) (lf 954857684640202796) (lf 2056347) (lf 2056347)) (node (lf 6912794663) (lf 1107970730014720014) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 140750776483908) (lf 3227975) (lf 3227975))) (node (node (lf 14563860617) (lf 954863182198259740) (lf 14563860617) (lf 14563860617)) (node (lf 44535120453701) (lf 9371765743541136310324) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927441) (lf 118758397141030) (lf 16040927441) (lf 16040927441)) (lf 3473789)) (node (node (lf 3154468875) (lf 95663954444318) (lf 3154468875) (lf 3154468875)) (node (lf 53331750412361) (lf 139646433083456) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852597305) (lf 118761215713360) (lf 7852597305) (lf 7852597305)) (lf 139646432993310))) (node (node (node (lf 2617434119) (lf 963877534855512118) (lf 2617434119) (lf 2617434119)) (node (lf 65424767508519) (lf 786496) (lf 65424767508519) (lf 65424767508519)) (node (lf 2883681) (lf 698136016963354636) (lf 2883681) (lf 2883681)) (node (lf 3408159) (lf 140751984984072) (lf 3408159) (lf 3408159))) (node (node (lf 1712271) (lf 138546786844700) (lf 1712271) (lf 1712271)) (node (lf 4362592311) (lf 1135001672419491884) (lf 4362592311) (lf 4362592311)) (node (lf 7449976939) (lf 1130531059751780372) (lf 7449976939) (lf 7449976939)) (node (lf 3277139) (lf 1071975472529522768) (lf 3277139) (lf 3277139))) (node (node (lf 1269907) (lf 1144024264971190300) (lf 1269907) (lf 1269907)) (node (lf 119310502125705) (lf 9371864822732938641460) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880275) (lf 936849887965347896) (lf 16577880275) (lf 16577880275)) (lf 1335324)) (node (node (lf 59926403915789) (lf 100060793061406) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1135017065582280776) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 127557845606504) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 13423370312))) (node (node (node (lf 1188989884648439812) (lf 138549404860480) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076626847213796245654) (lf 14362001486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892515) (lf 118757658820620) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 7305658333195195957270) (lf 3244331) (lf 3244331))) (node (node (lf 29139004465157) (lf 94562295316508) (lf 29139004465157) (lf 29139004465157)) (node (lf 565315) (lf 9371765740242601426990) (lf 565315) (lf 565315)) (node (lf 139104127639757) (lf 936833944711200790) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)) (node (node (lf 1351843) (lf 11677319198) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 1144014369366474806) (lf 15772262603) (lf 15772262603)) (node (lf 139104664330421) (lf 114359611818052) (lf 139104664330421) (lf 139104664330421)) (lf 13086867484)) (node (node (lf 3154436111) (lf 109957605818398) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269854716052) (lf 1144052852273938510) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9445881521099733975230) (lf 1130534363923857512) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 878300894926897196))))) (node (node (node (node (node (lf 548869) (lf 918828887084204067) (lf 548869) (lf 548869)) (node (lf 131404458746023) (lf 963882476215304222) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 1144031961552781398) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 140753058881640) (lf 3162371) (lf 3162371))) (node (node (lf 13490004103) (lf 139651063988288) (lf 13490004103) (lf 13490004103)) (node (lf 3825655861) (lf 14362083414) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 1130533258238197772) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1153012775078117412) (lf 3309873) (lf 3309873))) (node (node (lf 14295408787) (lf 963864884028997660) (lf 14295408787) (lf 14295408787)) (node (lf 1663171) (lf 963865983540789294) (lf 1663171) (lf 1663171)) (node (lf 16980484301) (lf 1062934734277804054) (lf 16980484301) (lf 16980484301)) (lf 3162467)) (node (node (lf 10773348923200854310916) (lf 13690830878) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 918834385984782390) (lf 44535388872717) (lf 44535388872717)) (node (lf 1103514964915290292) (lf 138004279394372) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 139646432993308))) (node (node (node (lf 7158066364012550996100) (lf 918841538044854318) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 119311441764553) (lf 1130485978969063432) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 140754334629998) (lf 3211529) (lf 3211529))) (node (node (lf 42334217805837) (lf 1144026468625399884) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548443) (lf 810742497369554988) (lf 1548443) (lf 1548443)) (node (lf 16443547813) (lf 1130512367651176462) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 891813885987291192) (lf 3408193) (lf 3408193))) (node (node (lf 14429642899) (lf 98960341893148) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 963865984212058158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 1098968479434702884) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 94564442800158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028331806735) (lf 1144024264971190336) (lf 61028331806735) (lf 61028331806735)) (node (lf 140204310192311) (lf 1062958374113345606) (lf 140204310192311) (lf 140204310192311)) (lf 13086752798))) (node (node (node (lf 11074117765) (lf 107214464090164) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025317) (lf 12080382004) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403)) (node (lf 3326229) (lf 1044909887320522760) (lf 3326229) (lf 3326229))) (node (node (lf 9961593105863866925062) (lf 94560953024540) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 16577847527) (lf 1130494775867523092) (lf 16577847527) (lf 16577847527)) (node (lf 3375437) (lf 127557845188676) (lf 3375437) (lf 3375437))) (node (node (lf 12416360585) (lf 109955995140124) (lf 12416360585) (lf 12416360585)) (node (lf 57729259986953) (lf 963869282075672628) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248886993) (lf 1130533259983028262) (lf 17248886993) (lf 17248886993)) (lf 3408255)) (node (node (lf 11745452171) (lf 900818886352863262) (lf 11745452171) (lf 11745452171)) (node (lf 14027432137) (lf 1135024762163740736) (lf 14027432137) (lf 14027432137)) (node (lf 1024123) (lf 1130533262801600592) (lf 1024123) (lf 1024123)) (lf 12080930868))) (node (node (node (lf 13355786375) (lf 1144014369366499382) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 116561655005256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 827427) (lf 738675560435449868) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 7674584203072756809742) (lf 3178789) (lf 3178789))) (node (node (lf 114358739894408) (lf 524316) (lf 114358739894408) (lf 114358739894408)) (node (lf 4228309023) (lf 1144008871808598060) (lf 4228309023) (lf 4228309023)) (node (lf 15906726091) (lf 1098963531162615828) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 9076861061328427384936) (lf 3539285) (lf 3539285))) (node (node (lf 1279055281468424204) (lf 117653516173340) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1044953874766045382) (lf 963869282746941492) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8389566565) (lf 1062950677531951160) (lf 8389566565) (lf 8389566565)) (lf 95662008287260)) (node (node (lf 130304812884133) (lf 109955995140126) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650685304900) (lf 9372081006510169096264) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445872513899808129212) (lf 138004682965102) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 786499)))) (node (node (node (node (lf 286731) (lf 107213927071788) (lf 286731) (lf 286731)) (node (lf 1071952929991475342) (lf 6443089950) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 90170356359204) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 1099008061853302892) (lf 3227907) (lf 3227907))) (node (node (lf 1138699) (lf 109964249645128) (lf 1138699) (lf 1138699)) (node (lf 12416630964) (lf 6641611587432091074604) (lf 12416630964) (lf 12416630964)) (node (lf 7047258149) (lf 1130537656284774412) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 972891879727824932) (lf 3375413) (lf 3375413))) (node (node (lf 14295670933) (lf 810743593928343580) (lf 14295670933) (lf 14295670933)) (node (lf 46734412128261) (lf 7527172397661583638574) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104127393965) (lf 1107970730551590934) (lf 139104127393965) (lf 139104127393965)) (lf 3178857)) (node (node (lf 125906229502117) (lf 786462) (lf 125906229502117) (lf 125906229502117)) (node (lf 12248998395249496195084) (lf 954863183003811894) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800663) (lf 138004682096708) (lf 8523800663) (lf 8523800663)) (lf 94568939094046))) (node (node (node (lf 2483101701) (lf 107214061436974) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 100067235512366) (lf 1482805) (lf 1482805)) (node (lf 119311374647496) (lf 828747552714588168) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326217) (lf 140753998143606) (lf 3326217) (lf 3326217))) (node (node (lf 13758472331) (lf 963886874261880899) (lf 13758472331) (lf 13758472331)) (node (lf 1564827) (lf 819749695416352812) (lf 1564827) (lf 1564827)) (node (lf 7047274567) (lf 1044920335231418382) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 1153035866164822072) (lf 3178821) (lf 3178821))) (node (node (lf 118209782145171) (lf 98962489376796) (lf 118209782145171) (lf 118209782145171)) (node (lf 127008023044231) (lf 9372080992216517935150) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485231) (lf 1130504672680280102) (lf 140203773485231) (lf 140203773485231)) (lf 3449251)) (node (node (lf 819750800901554310) (lf 819750793317302302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028197523471) (lf 112156629106752) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144050111280234678) (lf 1098987171132375110) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 116561319460894))) (node (node (node (lf 1006706695) (lf 100060054945846) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 1098963530357309448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 8560181037701221892104) (lf 3375389) (lf 3375389))) (node (node (lf 11745222791) (lf 4295213084) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 16577781927) (lf 891797948303196180) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 8560226107782356140102) (lf 3359055) (lf 3359055))) (node (node (lf 1777801) (lf 117653516058652) (lf 1777801) (lf 1777801)) (node (lf 57729796874249) (lf 7527172400960118521908) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462198480) (lf 1130537658029604902) (lf 140753462198480) (lf 140753462198480)) (lf 3539327)) (node (node (lf 3020251173) (lf 963869282075574302) (lf 3020251173) (lf 3020251173)) (node (lf 7718215763) (lf 1144052852273938496) (lf 7718215763) (lf 7718215763)) (node (lf 2072827) (lf 1098992668690514000) (lf 2072827) (lf 2072827)) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 5235015715) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 139651399532616) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 1130504670935449612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 9076861011850404134926) (lf 3326245) (lf 3326245))) (node (node (lf 3422740499) (lf 14227767324) (lf 3422740499) (lf 3422740499)) (node (lf 8523341855) (lf 810743596881182766) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478797) (lf 140754333892628) (lf 68726792478797) (lf 68726792478797)) (lf 3359067)) (node (node (lf 1288063580369010710) (lf 116554675683356) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8560262142083443769480) (lf 900819985864589366) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727329300565) (lf 1098979474550980664) (lf 68727329300565) (lf 68727329300565)) (lf 107214597963804)) (node (node (lf 1062952877763674276) (lf 117653516058654) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 9371900864724097204300) (lf 134704738771093) (lf 134704738771093)) (node (lf 1720444884832141374) (lf 138005219836022) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 1135001672419213347) (lf 1597573) (lf 1597573)) (node (lf 4362461229) (lf 1135023662652096542) (lf 4362461229) (lf 4362461229)) (node (lf 135804653068487) (lf 138005084799003) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326211) (lf 1108015258960576620) (lf 3326211) (lf 3326211))) (node (node (lf 9597722763) (lf 1135017070347386952) (lf 9597722763) (lf 9597722763)) (node (lf 1007677) (lf 783720899605282860) (lf 1007677) (lf 1007677)) (node (lf 7852564549) (lf 140754333827084) (lf 7852564549) (lf 7852564549)) (node (lf 3522869) (lf 9002947946860493013028) (lf 3522869) (lf 3522869))) (node (node (lf 47830836371475) (lf 918829986595848220) (lf 47830836371475) (lf 47830836371475)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030076637231) (lf 891802896575283236) (lf 61030076637231) (lf 61030076637231)) (lf 3342697)) (node (node (lf 1026919682631049378) (lf 810742494416699422) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 990906280989769868) (lf 1144014369366736950) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826975260727) (lf 138005219033156) (lf 69826975260727) (lf 69826975260727)) (lf 107214061027358))) (node (node (node (lf 4630618117) (lf 1144009971319816227) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 7305586267904576503816) (lf 3293453) (lf 3293453))) (node (node (lf 918828891447050372) (lf 1144030866671910996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 900814488306450476) (lf 2056371) (lf 2056371)) (node (lf 7449927719) (lf 1071941932995690510) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 936857579513495620) (lf 3342661) (lf 3342661))) (node (node (lf 14563860629) (lf 900819985864507420) (lf 14563860629) (lf 14563860629)) (node (lf 8486466154191170060422) (lf 7896026217641687826484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248936173) (lf 1130512369261789222) (lf 17248936173) (lf 17248936173)) (lf 3391869)) (node (node (lf 8486322024707295297670) (lf 95662746484766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 117653516173376) (lf 1712209) (lf 1712209)) (node (lf 7986913385) (lf 140750777180230) (lf 7986913385) (lf 7986913385)) (lf 138546787147806))) (node (node (node (lf 1543626759) (lf 954863182198366262) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 140747891343368) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 8781587002582412951560) (lf 3490077) (lf 3490077))) (node (node (lf 14026924173) (lf 116553869934620) (lf 14026924173) (lf 14026924173)) (node (lf 12685058221) (lf 954857684640317484) (lf 12685058221) (lf 12685058221)) (node (lf 15638257865) (lf 118757658886164) (lf 15638257865) (lf 15638257865)) (node (lf 3244369) (lf 140751985492038) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 918844280247222300) (lf 1269787) (lf 1269787)) (node (lf 128107132035271) (lf 7822338320538517733428) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986896979) (lf 101165472186424) (lf 7986896979) (lf 7986896979)) (lf 13086867491)) (node (node (lf 3020201997) (lf 100059853537310) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 9371864833728054919240) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 140751448268880) (lf 2072701) (lf 2072701)) (lf 548928))) (node (node (node (lf 1122313) (lf 117653516083264) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 13690994764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 1130512367516958732) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 140751985082388) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 783720896249823260) (lf 1220629) (lf 1220629)) (node (lf 4362592313) (lf 7896026214343152943150) (lf 4362592313) (lf 4362592313)) (node (lf 16980484331) (lf 85222218039318) (lf 16980484331) (lf 16980484331)) (lf 3539291)) (node (node (lf 319523) (lf 139646433230876) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 963870381587300406) (lf 7181295691) (lf 7181295691)) (node (lf 134706483601589) (lf 140754334187576) (lf 134706483601589) (lf 134706483601589)) (lf 13086752796)) (node (node (lf 1433647) (lf 918844280247222302) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 116554675683406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304358953183) (lf 1062977065811017832) (lf 141304358953183) (lf 141304358953183)) (lf 783720904101576748)))) (node (node (node (node (lf 1597575) (lf 810743593928343587) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 139646433230878) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1130481580922486792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 1099009161364930670) (lf 3482023) (lf 3482023))) (node (node (lf 24740957888523) (lf 963882483530252364) (lf 24740957888523) (lf 24740957888523)) (node (lf 94905178124558540946620442) (lf 7379508371979579588652) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16443580645) (lf 1130494775464869902) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 936839987327434790) (lf 3391803) (lf 3391803))) (node (node (lf 47832447049751) (lf 95663954444316) (lf 47832447049751) (lf 47832447049751)) (node (lf 43435608825863) (lf 9371864819434403758126) (lf 43435608825863) (lf 43435608825863)) (node (lf 13503516619794991923246) (lf 118758262661156) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309933)) (node (node (lf 1368103) (lf 918828887084204062) (lf 1368103) (lf 1368103)) (node (lf 1062970472298815628) (lf 954873077803057216) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140204310421687) (lf 1130517868967493702) (lf 140204310421687) (lf 140204310421687)) (lf 100060054863902))) (node (node (node (lf 9463472261) (lf 900827139937992756) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 12080119860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 118757658787848) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 1153022668803866632) (lf 3178773) (lf 3178773))) (node (node (lf 25840603750407) (lf 1144031966183538774) (lf 25840603750407) (lf 25840603750407)) (node (lf 9224227824150015983770) (lf 963864884029161516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040927463) (lf 140747891392526) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 118761215098948) (lf 3293511) (lf 3293511))) (node (node (lf 14564139159) (lf 963870381587218460) (lf 14564139159) (lf 14564139159)) (node (lf 57729259987013) (lf 900818886352961588) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248936145) (lf 138003206160422) (lf 17248936145) (lf 17248936145)) (lf 3506557)) (node (node (lf 90068884478223274941366282) (lf 1135002771930857502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 116554675683392) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716105818216) (lf 138003206504528) (lf 206716105818216) (lf 206716105818216)) (lf 11544059948))) (node (node (node (lf 4764917767) (lf 100062001020963) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508503) (lf 16912449600) (lf 65424767508503) (lf 65424767508503)) (node (lf 23623114832) (lf 698139315498287116) (lf 23623114832) (lf 23623114832)) (node (lf 3440927) (lf 9076861008551869251592) (lf 3440927) (lf 3440927))) (node (node (lf 1155209) (lf 139646432690204) (lf 1155209) (lf 1155209)) (node (lf 4362592303) (lf 1144008871808450604) (lf 4362592303) (lf 4362592303)) (node (lf 7315742795) (lf 1062934734143586324) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 140751985573968) (lf 3342675) (lf 3342675))) (node (node (lf 1269899) (lf 112155421147164) (lf 1269899) (lf 1269899)) (node (lf 128106595147913) (lf 98962489589812) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056519836713138) (lf 1130517868027969592) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1597468)) (node (node (lf 90673421238057828838834188) (lf 954863182198259742) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 1144024264971239496) (lf 1744981) (lf 1744981)) (node (lf 141304224719085) (lf 138004280311912) (lf 141304224719085) (lf 141304224719085)) (lf 13691805772))) (node (node (node (lf 1188989884648439812) (lf 138551552344128) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653869361651826838) (lf 786510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 138003205947404) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 9002947939163911618582) (lf 3391789) (lf 3391789))) (node (node (lf 46731190509573) (lf 900814488306286620) (lf 46731190509573) (lf 46731190509573)) (node (lf 581699) (lf 900815587818078254) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 1130517865746268182) (lf 139104127639725) (lf 139104127639725)) (lf 3473761)) (node (node (lf 1368227) (lf 12080021534) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 900819986267308086) (lf 13758980235) (lf 13758980235)) (node (lf 134705544077493) (lf 138002668585028) (lf 134705544077493) (lf 134705544077493)) (lf 117653516083228)) (node (node (lf 7449468967) (lf 1135017065582231582) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 963886874932985940) (lf 1761367) (lf 1761367)) (node (lf 9445881521099197104318) (lf 1099005862830047336) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 878301994438541356))))))
set_option maxRecDepth 524288 in
private def p29814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc141ad8fee88fb11ec23e8026a0570bfc1318ff90c16400e80186bea053015403f4415882a113a7bdc30509820d6c7bd46b98d720202384c7330e1211ba0dac17f0369409e313807aa04b3ed403d4fc782ee014c041c4bb1f8d020604080010105408e13781b4a0330bf40188316836f3a4480c81b6a0430f9480fc1451ce540762ac85df0b0140662a08e9a836f3a440db87251d1d3ed67da86b08e4b130c320c30506b60cd20dbce931d223a3417f80551d1e405c03e862f0c5a1a8c37c86c10cf206dc12b860b1d061904744826f04da3a647fc8e7a8c833a4480c80551d22405c03e862f0d461b0417f813b1cf63fe431686f90cf206dc12b860b1d061a1c31387330c820ca41ff8e991d2213140bf81b303ee1c9480e8e9a8e4b3a5c10e828b028a39cc07487250205407624f85591fe616ac21686030b011c961f28e8a8c1705dc25e81a4836f015480b807d0c5a1be433c862f0d461c9436086270e66182c17f813b1cf63fe474c81b71d0605dc25e81a50652068c08c81f703fa0044733808f01a13dfe2628f7ea03704ec73d5019896a4052808c6fd08b506de262817f036e07dc74d901105fe0ca41ff85af0bd617d474a851d89ba147280bc0311d1540360bb825b034a403433850159d2a14ec74d501383fa068a808c4b50a763a52807c1f701a1403639886250101402e35f9003034540260a78e8ea00f054474450058c4a01fa801c6f90cf140067d2870e9fff07fc0d144239d3216bc2fa8e9a8843108421e84229ffb01cc7b14ffb88520f5c20f4fe984c63fa27fcc4b9080e0ca27fbc71500fe3fd637c862c84ff1334033833684fb09f4155827e9fe7127c26d4f9d82ea3e727f4c1771fd13fc633a863d8e5218f27f7c411066d3fb60bb81a31fd73ee403f4fe9896201740d24fe7860a0cc27f2c17701d2096c0d281230cee3f8e391864c84ab01b419a425184aa0a8c1284fe182b6172417785ef1dfa05ba7a4c0731e913f7e20783309fbb3f745a582d315393f7616482c3058a2aa27edc43908660bcc2fe458982fa011c0ca45858b1211d42c24fd98ad615b45e04fd78ab2160a7eac2f104ed07763518716830f05d401a81dd030d3f4e2e885cf0c0916ce2ac85868b5f16bc23c85b29fa31d3c350c29f0d5a1a8234dc72f0d353f3e2d685ab04ea10727e6c3d90abd3f2e0c081c3004d3f2602a8fae9f8f09740d24fc5803a12127e1c4bd064f0bfc1934fc185fe01841944fbf84460afa7dec2a7057207b27ddc17f099612127dcc7070c491cde1a287369f6f01f4334c6691f6b1ccc31346858e521a127d9c4d503463ec6383870e8e871cc434047378e6e1d0c03e4faf85fe0c9c7d6c07d0d731ae43a1c7310c491b863a187450dc13eae2b48ce89f5315a4522455d890a174c2ae844e8e6f0bfc0bb86710d7206942c983288c371cdc30d8fa78dfa1172396c2c705f1187630e872c862b0bf418a4fa58e621ae27d1c43b089a0e5a7d0c175030d3e7e17e848d06920c527cec235091e00e40c44f9b8afa17927ccc375071d3e5e22883969f2b174422b85a70bf93e4e0ad82eb018605c27c8c5790ae612127c7c2d309e6176a7c6c7010e061aa27c5c40d1e7b3cf432f45e788aa179a7c4c5cf0bca179c2ac84a309093e1e0be8043094e091c0cd460d802218343054f8588be17c47c1cefb0df53e0617a86009eff05fc13681b49efb123c0c3466f860a19ba322c2f30bf5185630a86449ef7103c19b4f7984560afa7bbc45107353dd611182788c0317443004333860a0cca390c7310e4132e665c8cb7089d1ad637c86b49ee71ccc3344f718ab216c2199c41106aa0cca7b7c3571e7f130c7b5466f88220d5419b40f381e60afa30cc6190cdd191e30c86468137057c04d465b9e7e196a7b6c30506653dae18283349ed313441064f63860a3d8a7afcf5f0cb53d9e28982109ecb0ec4783c61f0cc11b4678386d09ec7134419a4f6182fe06da7afc7450df50436083810d004d3d760e082109eb711441fa4f59860a0ce27abcf4108bd3d5618284d106713d4e0bf84d1036d3d461eb83fa9e9f1acc31ac7290c691b3e3a286ce8c871c8c321471d8e521c7234bc5590b01188e31186969e9b173c2f34f4b8e661ac27a4c4d103693d1e0058001092613d418a871d0e521aca7a2c6fb0dd31d143744f438ca21bf230fc61f0da119fe39c867e9e833c0c37e4f3f8e8a1cd279ec61d0dd51a4e35a86f90cd9194e349872f0ca517ee2e885fa9e771ac439987109e730b8c1768afe8bb315ac16785d88e771a4c397873a9e6f1d0c3a2868e9e6b07041064f3388e216b2798c6210e7d3cbe04e84ed1e453cb617789d89e573bec39a4f299e063c7e1668f1e9e4f0a0415982149e4b06040c182be9e4707040f94f218b8e176278fc5c70ad6176278ecf0b05f13c6e35386518e721942348c7390d213c661838309089d3c5e1e683e89e2b0f342064f1381ee15841fb4f1180e20cd2787c2231e1b070416b82be82cb05640b24f0b9e061a9a784c6670e0f1cc433846ab8c461aaa304c6090e0e11ba783c7270e953c161eb83f69e071ce439b4f018d4a3bfe3a2865a9dfb1d34331c7030cc53bee3a287429df302740f94ef785ae07ba77ac46f0e1e1cc438346578e861d1435246218c42195a779c159058e0592778c15b05c205ba777c37d0729) (ReplayFast.packedGroup 6 0x1c8e2678fce8e1b014c7f6470b896239ea381c48909a91bce25a86f28e03013c68e46f980a6404a37bc06120551bd617f8ff88de3018481a46ef82ea3df2372c5c71f1d1b7e2e78f9a8d5b0eec7cc417182b605c22eec5c70bb9062e0ba818a831305d40c4416782b2059a0b4c15902d1058e0ac816286230bf4188431385fa0c4a18cc2fd063105ce0ad817282df056c0b7416d82b605b20d3c177034d06860bb81a086530bfc19441a382ee068a2f9c5c90be517be2e485ee8bdb17242f645d98b8e1762192c2ff0649176e2e385da8be317242f846658d5a199232cc6ad0cb11b7638187008d9b1c0c37246a38e061b3230bc6a30c2d18be351862e8c271be430946bf8df21afa31bc6f90c6d1b2e39386ca8d871c9c361469f8e721a7a14fc739053d1b2639c86c88d8b1d1436246998e8a1a62344c7230d1118463918610837f1ca40df46d78e521b5a346c7330d1919f6399867c8c671ccc319468b8e621a2a1bdc73106f5181e398860688df1c3423746db8e1611ba218c6f708611b6637a84308d8b1bbc218469f8de210c21eac6df07a91a3636d83d48d171b641ea46898dba0f521bdc6c506f50a7e34f829e84431a34110467d8d120882308c68b044106fe33e81be80231844008460f8c1e0042303c6070021184e30980108c2f185c0084e9b897a01841d283269d33016c810460b80c2182a12ac30504a93a5e2e98fcc830f12540c34e9580c23f0a2f3c5cf0bcd0cce03883328cdf01c433740f582ba03d22afc5d30abd072e0c081ca8bf317442fc45fd8ba217f22ffc5d10bfd06ce0bf81b2836305fc0d8419d82fa06720cdc17d0335065e0be8196833305f40cc41af82fe06ba275c5d509d517962e785e48bc7173c2f145e18b9e178219bc305066d08b60c1822c832b05f40ca45e98b9e17a2749c2d51e410cc626683309d2301bc7bf4e8f85e63e52746c0731ea5399602d80611cc907d6013847b036507c60f882a503e93a2e0338f6a9d1313247b5427f86ba0c14207827e9d070bc478743eb80ca0faa33dc6a30cf51bae26386ea9cf705dc0ff8fb29ce73ec426a4005800a3a3a316c4310c5a1032733d00109a900160a7800487d705fc1f54e39899a3f7a371c7390dc5346e018807e8e5f133c1378f708e2f0f9418bc2fd062d06960bb81a48de705dc810820320151bae2fa85aa8d63128c80e43ed82fe399a19cc02d00fd06de0bb8ffe800b38e400281b7069a3a2a0dbce39036e346c7398339205e3a2219cce8f000a1c5c747901b000a1ac4016805100fe0c1426683ed1d0601cc19c46b9886218b6375872f0de50fb600284b10c5a1be433c86b907d9399e1368f489a3b12c48094d1b828a3a3a38bc40f0d611ae60368f588bef1234211c4ab09a90fb68098e66836f3a3c0db8e8c87d7133c81141b79c7201540028347095e0bfc0db832907fe17dc317862d0d461be438b867907d63a0c3058257200e05dc0d181ff1d2a020c21143eb800a12bc17f832907fe0fac744813f1cf6101c74c84cf04de3dc426a848b1d2d0fae00284af05fe0ca41ff83eb085a0fb4358c5bb1d3117de02a8005068e01fc016901e87db001426a85bd090e122474b8e931d350fae0bf800509a6347468d87dd0b7a16ec74b8e991d36156426785ab0bee17d42a684a3085e12141f583ed09ce113a20cc0731ea9077631781dd09a90cd60ee862e836f00141a386b8800b3a4435884c3060a06dc19d8005066a38e2002ce910d62130c18281b70676001420c44179f7201e2002c005208a098c74c90491d1d105620b8414a02f01e40ed8fef8c5a086437c86869e2319ec23786a30e1919de0388fee8ce3130c326c305209510667888e7a800b41140bb8053000a3a6425d81a50ce21cc4312901700f100160db833b1d221ac4261904500a605dc1988e7b208e01b473381fd034219c433b87310e461894326800486630c140388419066d00160db904500a63a4435884c3060a0cec03c800502460ffc19850499d221ac42618305209206da822ce910d62130c18281b7067641147414fe580ba3f92826c45107ed0cd60338334a0970cec19a504986763f7a823c6b1036e0cec79f8e90a08b01cc19a471b8e661c6a31cc7310c71410e0ed8493071640c2820c743043140fe068903d83ee086281dc02101a11ac674786b11d1940560ed838b0155048600681208d631ac40a78e388d3b1d1434e829e8d631ac40db462b8c9a1c8c31546b186823a2a0dbce91036e1ac40368e6700ce38e40398e83009a020431686f90cf2404c25b9014a06f05dc0fe80811f720682358ce910d6206da809c177202540262ac85aa8d6340bc80486b0a04312d41d783268d631ac409d8e8e8d633a348108e8f009a3a2471c8e7b206e3a0c26282ff202e10ac216807b1d16189c31787330d461ac43608ff91d320514739903b1d2e125c1f28316a077127c2ac85870b0216c411182d90495408671c8e8920423a3281cc07f1f7240d2810ce8f009a39ec81b8e83098a0bfc80b8ff300f63a5c31387330d62136c2438e8b20420c5a81bc4bd201940d612d860a86bf0c14261835f06690ff60bf8f4887f30fe421a83fc836f06dc8048e38a0670c9c35ec0c70c7a1af2749d01d1d251d0e3a186708c931cc4324408382ee020a818c4dd09e940be0a88e8ea05b03a40914fef8986)) (q (ReplayFast.packedGroup 6 0x3b6403983fd1ed6088c19d81951fde0202090c347095e02043148ff50d0a1c5410c84d5039a121c0cc401ba0be397c00784cb009e386470a8eb3024206c41fe81b5040e081476c801b0026078474e8473057e0904116847503350486759905f1cbe003c265804f1c32385412b826d04d609a474081cb03ee08140d482bf024200a40e78e9d008e01247318ecb1cf2024417e834d091a03a403e86271fea183438a846d09a9073e014905f1cbe123c0f08ed91eb23dac1ff833b00fa189c3128f730c9200d47318045205a39e2090c2c11d66417c72f804f1c26385c2398ed91eb23dac1ff833b04863a74017848f00fa189c31286291ee619243428fa1043a073c090812302d603bc14f86a705f1090e82f8e5f2096090c73181951dd23fbe0e68feea0db1a1410c4473a0be397c02781e11d3a412c2398e6283c312bc1a381e0839709a4135800f0996417c72f804f0366006400980731db20d1c25781cb1d3a0786017848f08d1072e70c8e15039611cc731904b03c111ce257905f1cbe0d1c8368ee8839706540cc824308e6072c15f447f88fe11cc2c3507b891e12ac82880349dd300ac027807c801f3ba47fa8715001d3dbe02980c89dd341ec82f80811cbd003e83d8ee9001e3b9c2558f6ea10700ac2558468a0fb01fc3138f73006941ee82f8e5f001e3b9c1a68ecaa0e30e0418a506d9fea1c547b7cf491d9507860f082be9d231354733c7150a473fd40404521891a11a67fb84d483bf077c03f4231891a06da0efd05f0462397a047c4ab0746399a007d05f1cbe023c76c906b1d963ba40478ed9096a417c72f800f00623f241d180dd1dc106de18b8315079a0e4436586d8811f417c72f808f00a23a0433b8ee2811f003c03686711dd2417c72f808f1cf200b403c86250e0e032475186271ee6003c83b8ee100da386470a8ecb20e2398c0db8e9d008e41220dbd05f1cbe00b4261849b031208ec7718eeb06b63fca047c00f20ee3b8482f8e5f20f608c4774800f20ee3b84036905f1cbe01f431386251e961c1c0648ea3036e023c73141b7836e012474e8f991d9506de70c8e151d963e648248e9c819312dc0db408f81aa003e774905f1cbe39bc0278201001e3acc23485210e0e3e9431c80c91d46131429180c7011e024473181df1db201cc1fe81b304d608440e08e91008a02dc1c080e31dc241ec03e83c10dae18a2748ce6f001e3acc82f8e5f1dd2148438380c91d463e9402781df1db20ff412b84c500e63a4474086491cf203a433fc12307fe3d62291c3a7075e3b8476c80731edd14860078eb308d2417c72f804f0c4a01e2234d05f1cbe00a4017802d1d3a39e4232c4a106af09140cd400fa0be397c007823180623b2a007d05f1cbe3ba4027908f0c4a3e940ef800f1db1077e8368e98819312dc37c4095846e420a007cee91c2e384c100905f1cbe41f4027908f0c4e189439086290d0a0d5c31c80c9018e003c00680951ee6086410e8469058a0bdc2f787470e9a19fc14f866303be08c40b7818904b2119433e44698a4211a429143579dd20e9c84683571dc141f682f8e5f1dd20804027802b0122423c3128639018e0e9c1d7908d20fa3b82847d05f00f2397a846d05f1cbe013c77483af1db23cfc03980791d46189425b87070df1422e7fa8078a11301c479f50878702421624d8314a0ef130c83b5083893206227ccc49b1f314206087824e86fb0df4275507f844609ea83ec3571db141ee82f8e5f06963b2a83cc4c50942136a838d05f1cbe3ebc8388ed8a0ef0d5c12a5075898641ce1ad84daa0e33cfc1ad8ee28e2f1c5c775506f89a206ca7d7c4b500aa00ac1d18faea0db417c72f906b86823b2a7d6c04f1f5941a60a88ee29f5b3eb474c504b8486412a833c34309a9399e7338326806b00d40eb8fa0a0cb00ec11a8188a0c7017412d81a4a0c3129c0cd505f829e3b8a82ec22305e209ea82dc433083d41662388f6aa0af0b5c7915055816a0e62782c10f1e09049e09380f4a0a712840cc50519ee61c4426a412180ae18e432481210189413e35b86190311412e0f28194a09313142509047836a06cc0cd8e830331411615681f286bf019c1af4f7f808606521cfc4b11efd0e661cc8437073d1b0625e806103fe0e8c360473184121cc27c7cf8f0e7140d637d845c8da700dc1c386d29f2b117434f86fc8da70f0436a86d31e963e947ca46bd80b63a6410086bca05f088c125502b899e06ca811c22b1d2d032e0e484848193032c00480c89f873f0c39c4f4f8926024401b81db01563d3c18a5021870a3e7a80fc2f3057d40760a783669eff3dfc68e501b821203d239cc0370e71402e24b831686233cec1885007891a1c2a801c2a1050118f631e80c6a00307f439b4fff8982136a7fcc4c120113fc61f28bd29fbf118c18a463d8c7a183a7e7c4511f9b0fd422283969f871b5c3594fb3812218327d8c0671ed9346668b8d19089d3e6e7f180109e4f0bc47934f99870e0c527cac31508c60c9a7c7cf3b1e913dfe7d88f489efb3d24246803b0e223dc67a583169eab12bc1934d1d80b234727a9c4b103453d2624684d49e1f132419b4e7ba006182a3a2c1d104660a7a39cc3871f3d1b063608e948e6f031c7f881a28e67016c74d84bd03fa1b06360867b03451cc626581b28e53190c008472789a20cda25dc4bb0e6d) (ReplayFast.packedGroup 6 0x43ac64287c10332348a878c055095e1482876c53d1bed1f060eb87c0a1d710ec226839d060a43ac0ec8495101643b46388c75007a43c464084af067e414437750f1887611341ce81d9101643b4638838521df14f463c50ed87160e246be853f1b3143ae23b90eb03b6202c1c581991a2943ae0cc8c66a1d312bc23447f982ba057c3fc87f7004d439e0ec8c66a1cb057c0ae84ab02fe438401390e388ee0662870cc71008630641a68e908dbf114c16c86de832f091c0cb4503814e059a27cc4f90a06121286fc309060a107271bc3bb014e059c71b90a6a1bb128c1f950db89d2113a86cc18102fe082a195c3c50a0e11541eb842706560fcc7778f90a1af17240ac869e84930f5c21383f48427092410950d5838e0842869c3070729434628084f70909433e2ba857b0909433672f8f8308b9432e23c84710b0d43261b8836909863d62863cf4308b943167a1845e8657135c19583669d9f05c4760cf5f08b939567608e5506823b3a109c4a70339083e10982ad041d430e7ab86e4a183141c1ca50bf879a1b1285ec52d217542ce2d390b296670a2c1448b32a1770bd42ff50b9899e06c285bc3dd01e942d6198872704f142ce096827aa1630bbc2f850af894a0662783c0f71e0d3f462e48591043e3f442f74f6781723d9a856c06f035d42ae2528196a1533bec72f50a786ea0e42852c1a91fa9428e30986daa143167c2d2909f8a0a13ec242509d85c640ea84dc2e30bdd42663a08e6ea12f0b3c2b88f208dc30f342c783e90dc217ba84ac0b1015a009a373c43f0735188e31186e69c3311141cd438d9c320e32849c375071942460cf82648e770b3c39d8f208cbf1a6c32f508f899606c2846c52d05ea08340358210a0d73bec2f85069830a39f2832c3db01e9417e32c86e6a0973c0c790503b8b1e17ba805c0c302e53fbe16a8f7189da176a7b2c3d708393c1e2b0824e9ddb01ac0134eeb8a123d32773c6dd08b13b8e2858ee1816a07ca1d9cf0707653b6617785ef1d973bf40b84eb3899a3f9a751c09d09da07ca74ec51b0be13a2e08f831d1eca05ca39dc73b047d3a063a38f030bb11b462f886d1076539f604e81f09cf315a47904e6f8ad23a4a351c6a30e99398e2cd85ee9cbf0ba42c885ee9c770b2c0538169820205a271bc6cb0ca938d62668e8a9c331a8c39f4e1787de1612709c04903291cc6089858b04f51b6625081968a47148c36c806100be38d236cc5231c76017471b452380a2014c02a8e7c890f126c01a44658942100e021819886f3013c03c4269801e4192120c4bd0345073e034903b0265006e0178fb70395003e291866c801b073c82f8e5f001e006c38b8ea300a6003474e802f00fa189c7b982411cc600d424d8eca8483035400d41df8962123c26a41cf8036003c82f8e5f067602a48358ed8815301b4744400d801e417c72f81df001a0cec7448ed9068e0d141348ee6801b077c0068ed9001e13247ac8e8908563b8a006d06920be397c0068e79005a003c00d87171d4612f40ef870d03ee40ec007801b0e2e3a8c25e905f1cbe014c0068e79005a01fc3128fa506520ffc383860b04ae38640ef813280430f94805400d801a3b9c02484651c3204dc771400d8042003473c814b1dc50036010800f00361c5c75184bd05fe417c72f8053005a01fc31386251fea3e9438a8e95065200341238eeb09161352006d05f1cbe00b47a58241001e006c38b8ea300a602e42898e131c2e066c0238ecb1cc6123418b873901520f3400683788043003c00d87171d4612f40ef905f1cbe014c7598e19039e39e4016807f0e1a18940fb87071f4a182c194825707fe100c01081328807034400d41cf845a073a0efc01b00d201b476c905f1cbe1cc477383471c32003c38b8ea303be3b8420181df20be397c00d806d1db21cc477383470026003c38b8ea300a6066c24384a71d960dac7758031148201fc313856d1ee1100e82f8e5f068e12f40298245048e39e4775802d091601fc7fa871520cd077e82f8e5f003601b476c87311dce0d1c00787171d4612f417f80691d02014c05c85131c26385c1db81df0cf2182c04086270c4a3e9474a832908060464765837980a605dc018860d06f20ecc30f86d883bf417c72f8ff503bd3866007801b0e2e3a8c25e8e8120be397c029900d1d651cc6007801b0e2e3a8c0368ed9097a01a4740905f1cbe014c25f84a120d23acc26d833b20191c5e035873080373b8c0a2801a88e718943838700824318bc040401b9cf2048400d8ee688db10447ac401b80363a8c82f8e5f005a39bc02784171a3909a629e8ee082430484007424380921192054cf4b20be397c01582410c66065c0e680a91d960bf42468317020203ec3e2860c8483121c25387171d9508b602484a70492066a102c42b06e1073e2de8eea8397123c01a401b9cde003c00d8ee7024314ec776401ba0be397c00784cb009e006c0e781b303ee048474e802f091e078476c8f6b067601f431386291ee61a140c4828b04390486007905f1cbe04840238e631d960d3404086271dda3d2c29f87391dc1048600784cb0366081c0fb81b50506072c151827b20be397c0908ed91eb2104477141cfa0be397c027800f00e63b641a384af010218947d28327074a3b8429f8eec8397003c70c8e1503ee081c10282bf20be397c00784cb0242))) (q (q (ReplayFast.packedGroup 6 0xad40808aa1029a092a234c09303ba30fa18cc0910155024e15382b903e61e3c0c381dd04a600a4226843b029e0c641cd8c3b01ce024c619437b8a76315a049c1db0712267c4808c0b02ae057c249837b06760c5435986350d0a0344049842d159d0dee56380a9067a30da18cc1dd054e0ae40f9878f030e053c605825303b600a4226815708760edc40682fd09260e2c1ce880701ba2b4460e845b01221d0c37d80ab067618c431a8e890d6630dc18c84690c0e0f4436284df07560dea406c1dd029e30ca234c05b2201094e0148c190086010463890e718ce203464084bf04a631f41b28ff284a7317c6338c71054e10ec15a8449191a094c1fd8468901b124c377866d1ee61ad4388902118f231f41b18e8918ea0cfc25784d483bb061c3c781dd101a31d45498c8100523d1c2648f6b06aa31f27a3cc71069a31e4810812182421ada549c18703ba14ec64a480d83ba061c3c78029202e320425f880d068a43ba406c029202e320402a807d0c4e3d2c7b9880d18ce1254549480d805201246388c5f09260c54010880d18fa3d1c6464a93a1ce3e84633468380aa057c068820918d212f47f641dd830e1e3c0148f4f15261a0c02a81dd202e32bc87b82091a8212f47f6906d8682361280bc05509120d1c87441dd83ba36141a0874283bb12241a384af03ba3ba2341c029202e076c6d1906d0c4e1a0c10c81f721ee0de4652506d89123d2c6bc838b069a0c5280bc4c907963daa80acd851ec234c2549c80d089a10ec1cd82a7057207cc5494f6180a612c47f6400f801e072a7a7c1db030e0a9c15c81f3089a10ec1ce8a270a760e2c6cc4ad582be1f0610480d08e870e2c7a7471b8e3e1ad418a4093817207dc055821b01260b8416381710cba194434f83e102c911a61f2823b1549061e15c874303ee1e3c15381f308d200a43e081871832010c63890e718ce124c56a418783b60864341871b1ee6410c0c38c33008634523e0c44d087632240ed90e088d30ae41578743041a08440fb878f00521f048738469092a2b567d0866ba0da19aa3e0c2b9055e1d0c10682110f1e0a9c0f9844d08760e7402481f700521f0456a8f61202e4052343c21921161a1a80acc710682420a7b0c07d0c4e18a47a586850432076c6388c5f0926008418a8c7d191a20348728c81098a3d1e1b08ff28f8300243e080810c4e18a47a586330d0a3d1c64490151b193d1e02880551e8e08640ed8c7118ea124c268831518fa19bc4064f4789ba318c67b81db07163d1a3e0c0550676420c7b087c11b55420e19d87c118e93d860ed82190d061c6c8218d790f83134412a446980521134221843b0892439c23482190d0e3fd40408079067601548814743854e0ae40f987c121ce43d484190fb18523d843a18d129ec31f0484190fb18520a9c15c81f30f1e43d4873802902be11a47b091050c521a1487e90fea20b0204014844d088610ec224833b00f201540288d1919e204b4393510384aa3462234c4a909a2131468b8d2100aa12241a38468a1ff034464d50fb892a43ec84182a7057207cc3e090f509ba439c0c3866b0e3a1a1427a90fd071243fc61d910181ba307287fd0fb054e0ae40f987c121ea13748738495030e19ac38e84f507121a1487e866d043207fc87f8ff502be44040688ca8a203057c068878f00520f2c03c80551ec6329287fcc9d01ba34e287dc2a7057207cc3e090f521ce0a9c15c81f302be43ec5115083854e0ae40f9878f0f8243d4873908318ce125426e80291f4219ac38e84f5101a036c62e82011445420e21d844d073a0a9c15c81f30f8243d426e90e7210612540c3866b0e3a1a1482184f5101a43f406d8ca0a1fb080410c5083a106345287ad0e7089a10ec64490e1873a3634841c38b144d1f0615382b903e6113421d839d0f822b566c68c8907162a4e0ed8a268f8310ec226839d0f1e010c01482a7057207cc5498c711832124c3e08c69036612a426290e119012a4e0af81db21060e2c5498ad501a243e256aca9308860abc0d984cf0c022b5428d8acca107076c61990f31a6206cc26884c51af2361402a83470912420a879c1ff14451d0e0ff84b700a608643a181a28ff3103c13d47c182be07fc25b8053034619e47fa80d106f231723c7c2a7057207cc871878f054e0ae40f9815d055e057c87e90e710121fe4108820d02fe009c8798c850f82348a3fcd0e702ba057c3fc90f51c1607fc6a281f582fe07d287ac7f902be03440ae815f21f205fc87a8026a1f708040688c5ca1cf43ec8738c84a1fb113421d839ca1f7075c0ed8d22a1f343e410081fd1a9143e622684430876112464e81ff197143de0af80d0a1d734c40fe8ca0a1c705740af90ea8f1f438c15382b903e605740af878f03b2076c8758c669fdb057c06881f71fd943ae0cc817d08ee009a3c7c2a7057207cc87590e3087611341ce878f101243ce06e880c90170b8417c480982ba057c404880b004d20364068389070a31c2406cc79071635f23c7c2b902ba0abc0af820b0ff243d4013880d0f1e43cc40450f5901e202c3c890f3818632841c58c5ca1c70a9c15c81f302ba057c64290e3004e05f469181d70f7d438e15382b903e643ac6a28c8502be0c146c48da7006e12f403090e31a46075c24d8fa10cce1c1c809900f8346403c65950eb82ba057c0bf802708ee) (ReplayFast.packedGroup 6 0x23ac04f867e890f1934099844d087601540288cf9072e298c09d836888db11340ae843b02be32046218dc11b4600ac1a282ff00aa11b424381d71a4205f41cb836b1b0a255c444888b013e009c0248cdb204e19fe7a5860d01f60c4a243cc81188637046d1846d00aa0d14015844d02ba10ec0af84871a4205f41cb836b1b0a255c563888b004e01240c68cdb169e040403d8fb50625121e2368055068a00ac0af8faf00fa41f46fd862708c618cc18c8caf1fda03441048d4088db0e1c6c24133801e19346f88dc1188632040af815d060a04cc0bf8027005213446c2834b090e34840248cdb08da340c33f825707f911b6268846d1bb919fe02880e900f61894324867e8d2705446b1448786961a4c2434e078a6e381a6decd81069636f26f8c0931e7e0d6c2a08df09ed319c40494f63825a0552338c54118ad04ce33881330126335e24e9075187d19c609980930ce231a40298cd71b9e01f4312870701923d8629a8c889e9f01f47dc80c899af19c43268c79069631c2338c1330ce2335a7a3cd39069634c270ac053082e032269ecdc90696363266bc133012614d4015864100a601f4312870701921c946f246418986190469e46938d263e62099c64d001e32046218dc11a823614029802b070e0d2c03e86270c4a3d2c383831508c61be40d18133195d19360078cd71c2a32046fd8c4300563d3c7b08f471a82014c06486730cf23dcc7fa807d0676201c657864d032e01246c284871a413d1e182815d02be05fc26880270092361469084870cda3fd47a3864d8c9a3ba27b0c00f1c2a310c7a78cd71ec2201c6408caf1bf6336c6c28f691ec635027b4c2fd0122013c0158177019219cc6ee860d066603a46814f6186aa37727a7c00f1c2a368c0078e151886335c6fd8c811b0a0d0435e8f4781ba32ba70ac5430125383e6348d491a6a1af464e4dd3841a43da6e7c02b006231c26cccd251a2e34ae25a8fc899af14e40494cab805e00ac6334c8d8092084a567c7070df232ba129c33b1d121e3c1a6834704a51e3e61b833f1865003e007878f101b203461d8349186520361a6834f1af91e3e00780930f1e024c1a685451b31201e15c82af02be03447b482548f83189c03c472f8bee3a6465043c39bca17dc6c042539b02094c6bc413383ee43da007c72f0126201c1e1800f026518c66bc81e11a2904ce01584d302be04cc6bc8d7d095e3f247d783a51b1a32843e09014826700ac09990f11b39003e3978093100e0f0c0078dbd1b0204ce0908738801f134c40380930e5e0f0c0078551005618c46c684ab1cce13542458d91026633dc02881870c4a1c1c0648d31012620346ca85bb02a2355a406c40f0d6210b4393413382ba0abc15a813f082204cc6ab90b50b7610b43588d948c63399c2fb8f49095212b43188e22801f003c182802b09ca14dc26480810c4e3fd47a587151a5605f4252880d090a366439c8f49004212b46e785591ba520360ae815f02fa009c0248cd30e72332a1e1c80d060a2b3c633848f005e02043138ff51e963dcc38a818903be31a40bf8c71045e319c017848f054e10ec18b85f71e920f7c2b68c89095212b464684e50a6e0f0c7c48584959f2034182815d02be05f4252802718e200a40248c5f0102189c7fa8f4b0e2a00842fb8f49191a322425684b109ca324463485591f75203663a84af00aa31c40188520900f1cbc403880c9527319c63a81e180aa0782406c0930a7220346388c8918ea00c42fb80551fed20365498d8d1b5612bc4064a93895620346bc86bd01ba3282406c02b1e921c547fa8ee900fa015406e8ca4900f024c29c872f100e31f46f284ab1b023d2438a8ff51dd203746554807812614e41aa82b9055e057c7b584d1041a034487c8a308e5f024c397878f8a8a315a397c72f189612ac6198c191f1e30ea35ec091075e1af2397c469012518c62078f5888fb103c39744698a6e315a1e1cc911a52006c83d8053009e388c6a88ad519790d8602a832885ef13947dd421d831a07b20cbc15d02be11f2049c093032e311c0eec14f1bc1065e04982a7057207cc3c78d89087611341ce8c85005207746918049032e37dc1a6821d05ee369c1e18e0b0bee0d8438784d10e0e3dbc6a243c3a1ee08247b08d4486c312ac7c78dc504aa0d546f042f7869a057c02a84af00fa3fd40688fed0e2a35142fb82091c15087604982a7057207cc3c78d890052321421d844d073a07746918049032e37dc1a6848d19663ba431386251fea37847a587070e2a1ce468e8dc51a8a087426a425386aa3a2210ec4ad095e38546d3840f06aa1c9a0cbcd89032e0cec1a08f3f1b4d065e6c481dd1a46128466f807704a6189c31286291e961c1c34286d70042383c23484df1b4e18c46a284c50366065c0fb8d67043a136c70d854706d108767f983611b8a08743698387074a0f0c17b8ecf130d18c60af84bd0df2403a26fc4a1098641cc6f0446980aa01446d38d070cee3782129c18700fa378468380550cee369a0eec4870cda3fd41298df703ba369c02a834100f9094e243866d1fea0d34774807d20f632cc0298e0b21ee08246a241dd890e19b435a8ff50ce23ba47cc8cb320ee37120c3c05100f1024e3c782a7057207cc0c381dd012611a4224843b00820fd4226839d0086094c0ed8d8107162b3c66b8901054e)) (q (ReplayFast.packedGroup 6 0x76c1bd8c2b05720abc625820d21e5119e3388196839707fc82080c8832f003c0638c1d00da30dc0358c2b097a3064621819718760d0c7c78c32832f4404063cc19001e004c0638c3700e630ac0fe84671886347433a86850396311c0cb821888cf031c61b8cd708cd121e394810288cf003c0638c3700e630ac0fe82af01720ae41058c19054e07cc62381db1445072e0ed821882c325ec0618a28818f02e407380c70402312c18d81cb1831031e60c80c7057202e4157821102c20c6c0e5cc330a7214f46238c430f1e1d0a0cbc1cd032d058605c80e6818f02e407383b7001e072c0378c25187e0bfc60c8091181601340a28c2101d200cc0b0860d0c76031c1d78c4b0a7e315a0b0c15702f205ec3b1882d0f26058422d816b0d3a1bea0e5cc3f063602e4007813b00e9065e0eb90af1851022e016814318bd003e04580e5001d022e045819708ce024a099c4af1e91022e341876501160d0c1a48d7881171d943418133032e132c0d981f7090e144c0cf808b1af22d3c257805b01220e94819408b82be0574099817f0116009c243844d0876003c1cb8387011a222a045c7650d0604cc00781970e2e121c15c82a7008607b404583870e721acc35b86d70c320f040e58c9b074a345a3b2c133001e05fc0cb84cb02ba057c1828809004d022e021864d01162892341c093001e065c29a814f1bb9121e0cb8093090e14d464044878266065c38b8c5d001e05fc638815d02be0d242438043004e0c1463a83a5011a223a243c17f18e20d2462e815d02be121c013830518ea19ae1d287e0890f121c0a98c7c890f010462f8c67054e0ad4636824b046a022c5204197904a003c099817f02ba057c243819718f23704341830520de009c0fb8043000a19ac0e54683904a065c6e08dc9001e35f463c8d9d067e1af406c8ca8832f003c09982b9055e1a0c02181970fed1a0e0078133104a121c226843b02fe0e5c15c82a703da1d9434184d11013022c7b54683889a10ec1cb8a290d0620241c3808b158e0cf41a48da2901335e41d18d8c8ecb05740af80271012203c1dd8814890f073444c84870ec9226602190e2890f19342438349105332040eb8d20890f05fc326815d02be121c2368305004e00a4020882903ae348469284ab1f1d20a66338c811912317c24d84ab1efa17dc3888c7d1ee60d740c4810111d1121e326815d02be0c6c24386830fc229940458026890f075c1c38d211a4a3f0c2434825801e04cc15c82af098a1fde0d980d904211d9663c86d583ae0012326c82918e100261d18387001104ce326813288db1134221843b089231d40eb8d1882671b540998093146a11b487c85350da61d940e5866d0d6a1ce48754765995e07f46a046d39a2607f464d446d946a0abc15c820b054e1b540f6846d0fee1d940538fa3104911b609982af0572082c369800f089a057421d815f072e11b444c8026946b0abc15c820b0da604cc0078c7518d231740fe830502ba057c44c87c3004d2266226843b072e022c51a8a31077228ca369c13305720abc326820b0da631a462e83a503fa28d2369c2af05721934105844d0da60a9c36a81ed0266003c21d8dd3072e32341c388991bae075c0458ac69baf344c7328c9b097a0e9404881fd206522660ae815f004e202444c81d7074a326a6e9c33d191b34546508d3103ae0e940fe8a94944f0ae41578dd28da71934369482983ae3452369c2b90126113421d839702660abc3694827895e0d0c7c746d58266003c049844d05720574157843b02be05f40218397004e11b432686d384161b5441390f90a6a20a46a08c9d1a620d0c1d2805b0da520a625e81fd19420cf47c78cae904f209c414838711130e9465046d598d2317433fc3a503fa20a2326c0d9001d11b6182800f18ea35e41c380d9060a34d415c82af041632940fe88268267003c0ae815f02663674182846d0c6705f4021802688db34e463c800f05720a9c15781ed000a075c06c820b195207f451141339a72003c0998c79012612f4030815f01a232a40489001075e3724233c5371bad04ce15c82af01b2082a007c64d001e04cc2368467012615046eb4467944e373c233800f0c9a04cc23680930c660ee436a838718ea19fc34146d59af20e8c29a8d8c8d071a0c63a4633944e04cc3198c75068a1934049800f08da3f2425a8f608c67003c326813308da119c1c38a271af20d1404985351111002619e803707821b4c36a80090c6602aa233c467144f04cc007864d1ed211b2233c13308ce0d141a58d788c5314d46d544678266119c3148c748d070e8c644462980aa373c638807d0c4e18a47a586d7062a121c2318c891f9219fe1d2868318b9119e32684670cfe0a9c15c818503da3e8c513467f8c9a003c099846d01261134221843b0892323468c8faf0cfd3236233864d0266113421d8397191a057c0ae817d144e298c47587df06d2009c024818d199e290c080842d14e52d3e6c68b4f1941323602a8467005601f431486850c9a057c81f80e6969f1c5c69848899f5e3632243c3a30781119e040862703ae00ac3268093001e04cc236848711123ebc233867f8a6a3492233cfaf05fe3d2c0e6802b089a10ec1cb85351b1a0c5423384971c3e323433f8ce291133d2c0eb81cd089a10ec68b83971af20bf418a8467092e36bc6468ccf0cff) (ReplayFast.packedGroup 6 0xac1a78feb1fd10316062802b046207746a08d030dee380a118c4a9068e01f43128ff51f4a1c547a4823119e633f425d8d0e84631bd46ca40c59902318c6348c91068e1bda045c0350a6e003c00d806900d6065c0268db7018a00ac6408c6318d20d1c257900d011631b2062c00f009a065c00d806b00d200d429b8db7018a07746a08d03097a40340b0c6931bb9031623c80350a6e1394007804d08860abc1a384af00fa3fd438a853309aa17f424585591c55006e0cb801b1b46031401a85371b6d031663a8ca51b5605847748ff50e2a17dc6bc401b8036065c007804d018a0d1c25786f3046200ac03e8fc90c4a3fd47d28715101e096c3978cb684b701340378c990dea32f42578035094a007c28984e50f9a3eec12d9066901f0e941d787cd826635f401a85391b1908c6257834702ae303462e80810c4e18947a58fa5064e0ca41d583a51b9e08c463846f3868e003c02680350f9a00ac62e8c690de61ccc644853918f11f360078347009a00d422684430876112403e86250e0e1f3464e80c9197214dc65f47cd868e003c026807d0c4a1c1c25783471f920e9401a8d1d1c1e14e469c4639870211b62468314818b00d46578c8103ba1af47038dfa8037065c007804d05720abc7de8cab0cd601f431386251ee63e9423682ff003607dc10581a900de03146908c81195e340c0ba907d03ae0244306846312f6045c19440c585fe003c0268cab00fa189431c8fa5095e0ca40f08c9b18ce33c404880c5022e047c3e6860688db368c23686ef1a2d19ae0ee8da302c30d346bc401b9f7a065c00d81dd08da32940b08a2283bb0d1c836401b832e32ac0ee844d088601dc0738fbd001e013421d844900fa18947d2866b101e006c33f8d18901f23845118a31078e0b4451c8e371465006e7de800f009a119c00d81d702c232ba33fcc9b1d323492335ccab145236640eb84668c9b0ebc7e441dd80ee0772235c53900690de62d38424832f003c03b806d01ce003c0398197055e01b415c820b009a00d429c83791a82344c634846b1a610de6007804d06f237ec6928c891b1a11ae1a6801a86f332ac7de800f009a032433c8ff500fa0de41018a230c9a0d34414439b9a8235242fb8d3086f332bc1a68ca084b7122c2ac8cba832f003c0098035094a06640e6806d00ee065c07341dd806a14e40734093808e12940f48198807f037c042800e806b362404981dd00ca311c018806b196601cc6d38035009a00fc6e2807d0c4a3e9474c8e0b04b612bc876425b812607740398da700d632cc01a8065188e00c4026807d0c4a3e9474c8e0b1fea1c5401f8dc50a7a3d246fb41dd806a024c0268d4503ba311c01883791b4e12f412d8d45188e369c6f0804d02a240e46b343799a8a07746238031006a024c026803f1b8a01b40388cb31a0e07f403e862501c611ac0488c8484b7341c0348cb31fd61be201ac1dd188e0d341a080311bee369c6f0880f1a46126c049801f002601d46a28d2300e2341c0368cb3009a07f41cd8c85012200d42358666834307f412d83791f720682049c093073700fc0718dc482330d04193407582ba057c0bf8073004d00fe03a8d231b12126c1db843b089a0e541cd8cb3023232140af803f188e0d2c0278633039a02dc0228cdf04d2359c0a88de0807f0ae4153815f007e07bc05b4633893600f426fcfb71f4101d608c8c8502ba057c0be80470c66351426f8075004e36241828da700c212f433580d3188e00c47f6466b823232140af804702ba01d40be8027060a369c3198d4505720abc659820b0cfd01d603a88251a0d01d63358da709be18cc6a28113073601d465948258cd6369c26f86331a8a01a43998cb280eb0ae415780b9074a07f403a820b010e2c42335c0711a0e01b46598067188e013426f86331a8a0ae4157820b03fa25f4518832d146e047c81b44df8cd6311c1a2834f1b4e137c6fb480f894241d2335c66b00ce203a39bc153049d19ae08c8c85008e05f40ae815f104a009a319c66b0e6e311c0328633104b0c14407cd89067a369a39bc7370cd719ac035806500e632cc4078cb3188e369c6c480311f5a382c29d8e1a901f369c6fb84af188e0e941db8a651f920dbc016814519bd19ae1cd815f02ba05f408c8c85008e009c1828da70cd632ca1cdc11901aa321208cc09d101e32cc4168899104a311c4078cb3076e0274049802b00a601f43128fa50e0e189c0bb844d087602741cd806d00d2369c68382ff097a182c194811f0232261c46280a10c1922666a2806b001d20b64128737188d20964078cb3013a018c049463382ba057c319480f813a203c6238825074a369c0338092904b20946a280b9076e113421d809d07360ae415382af03e6082c0fe89191636029c54a4825901e311c04e80650125203e05c83b7013a01dc07347378696362225bc203096e0e9c39b446b82ee18e438381a30342031423581150c0d202603690f68a4320342908d7c8fef37240648d388f270b542ed47659f261d8e78082f88e530d346c046878c760e9c1d28daa8d0701cc837463b889a110c21d8449195232e41d18ca48c33003c04280e6832f0a9c15c81f3001e01cc036804d0a72065c87c802b0d0d119e5498c8086f70d147d74197801e013463481cb1911031e00782b9054e30640638c1d00d6065c23381f3188e)))) (q (q (q (ReplayFast.packedGroup 6 0x36aa045c54301160d041a58d9c811735e41a28d7c8037004c0078015006a006c2a1872500a6011401480351b7a022c03e86250e0e032429a8ce2811736f402980350672189438380c90a6a379200dc0150036130c00a80350a6a004c00782b9055e035403cc211036500b60098f3e803700540098640802b01dc01a82b9055e006c00a833b005a0d1c1a7834d101a1ca41188d790116004c0148045008e094c6658d151b1a201c108848f1942013c10088e100f2385431386251a623dcc32484d10e4e3a340c4866f07fe095c07c812319ed022e182803502be01d405b8d3101ae07340f484b11942345437c802f1e121bba016c015003636141a580e31b81005600a8d85006204846a081571b4600b425e805300fa022c5678624805b00540908d4100a6006c01a802d012634820abc01502423504029801b1b0a00c401a815f02ae004c036802d195e01f469086270c4a07a47a58707016e404c1c08fde82af0c1400a801b02ba057c0ab8d2102c305f4023802682af006c09080151a82014c6c2849b02ae00b2090c01500363614090830500ea011c690849b02af011466d826902c104866c28031006a057c6d18055024234840f48047016e0e041c9807d1b82189c7a5831501aa118c65783a51f91048602a8d85005a011466d849b00aa00c401a807d04d2189c3128d631e963dcc7d28317004206241ef8dff1bba08bc25185870ab2380c37a813f1a0500b66c2801d893600c40af807d0c66189c0e68f4b20e202da00ac01b006a055c00a801d005a00d429c8d7c805b006c016801d060a048403a804703c1048600d8015003a34c40ee805300fa43e41cd401d802a00b400d803502be06740908013009a01b400e83930a7202dc0e681e900fa18cc369839a803b007469c4121833a005401a81210a7234e402984b108d63fb400ec01d195104860ce848d002a006c0ee90f90242013c03e839b8c4a3fd438387151ea60e6a090cc9d0242077e029870a83bb01dc05c812101ae12ac69c80530a41067600d802d060a01d40228015006a399c0ce8cd30bee14e4671419d805a0c1403a801b008e399c0bf80810c4e3d2c2334121889a110c21d84491972035c6e44015805a006c0ee819d0026011402381df002a2b540f0848d1cce17dc7a48d2519c612b41348e231ad604842fb80211c3e11f41e141e19a2a123c6c684ab1d2100560238045060a00d400a8d1519963284247804f00fa189c7fa8f730e2a062426a823b095a12ac6c88d950976363200ac047008a005409081e11cce3dcc246831707be00d47a484ad08ce330c6758189045e15b467384a30b65119e7a484ad0bee3dcc246831707be134418280350042172c0c4822f08e600d4153843b1bd20f0c2338dec8b9734946948d27097713942ac84a31f7511ce7b983df091a13441828035054e10ec0c48269045e05446b58d6f1ae6119e27285850d623e220efc081003606740238045002a07740168ff50e2a119c0ef8ff50e2a189c7a58305006a34c41cd8cc509ca13240108f491a9a12b42518d510ab212120efcff50e2a077a233cd151a26084e24684b109a906760ee802d060a05740af8075033a0e04109846700fa189c3128f4b0e0e3e7c68a8d3102fa1c04013806d1941119e0ae815f009a014c013817d1a25084e00d81dd033a00b4182807504260e043138ff51e961c547cf81df1a610676016830500ea077400d815f016e07340ce86ef0cda3fd4109c07d00a6013c06a8c9c833b00d40af80b703d20c1403a8d1300a612c403e86251fea1c1c38a87011ea63d240ce41dd803606de01a8157806200bc0ab419d994207dc404415781263452016c01b006a07740ab8029006200b43188ccb094a07a40ce8213048a36442de8d5682af055c0db803508ce015403e86271e9611cc1c0846d046111ce02a807d0c4e3dcc01a815f016e07340f486ef0a720012233c03502be36741c980d7016e32940e681e9009e345c03e86690ddd055e0db81570c4e01f402a825b809e03546524157813a00d42268443087611240af8f4b1ee6096c7cf8381016e07340f486ef02ae346212dcd79095e3f2406a8888836f011c022809d036e07863138080836f18c47b98f4b006a123418b83df02ae333c68b8021031236bc11784a30102161c7fa85590e2a36cc2568f4882af123417e815700aa12bc03e8fc90c4a3fd47d28715065206dc2e585cd181e05d430441dd803607740f08dab1af2399c2fb41e1813a055c02a84af1f9201f431386251fea3d2c7d287150652078460a8d8d036f12bc2469067062a0dd40db41e1806a0ebc1d185f703c2096c023863084b708c40af8ca1016e035c0f4800484630e4c6be41dd806a057c0008029006200b46c68d790c62332c0f48213016e36441c9848b011e35f20cbc1e9016d022e029801300523fb200ec47300f9006e007804d032e006c035801d0cd6022c634802b00fa3fd438a839a8117003c00d806b003a065c335808b1b9e003c026807d0c4a1c1c7a981ff001e013425880691a16379480680c582a235aa045c00f009a32046a08dfb00563d3a00ec03509ca003c00d806900d6065c0268539018a0074067808a803b003c0cb801d003e01dc01a84f9090a1294282836b0cd6119c4748a25014e298a062c0350a72131c0628da318ea34d467c8d9d1b66) (ReplayFast.packedGroup 6 0x3dc2369c5db1e6208ea358cf030ca208ec2ed809d09da415a349c4330dcd1a36781865105ae048411d85db05663a8a345c0c7096d1a2604e8f768d0f05741128f0c8cff0b540b28f311d2519f62b187088cef0a244a0467580de06ca338c581049d19b61448a548cd73c040b8466987ca3df2326c2df05c226f2324c09d0475190615982a50572032a31dc2b3054a0932319c105004d157e113855e8c63204c40a84848c5308940134619a03a0daa308c2d71e1a3c94113848488d3114423483f28977169425d45df85ea17442d2859f01973c9406582be8b9b0b8416e89e08a570b7c29545cb9e060172295c2dd15f1148611382be82e7047c0b941c5857e3c940e284848a0714c424244bb8b3e121225bc6ab05f112b674980f7093715841fc448785c205c223ec52f06f911ce0e284ea88d7047c0b74469888a0e52233c1c103dd118e293852b090911261738e8a888717247c2401d86860072218c4b10e05023e1a1808e87ab12bc83343c386923e3a08cc05502310f0617990b2873f0eec853439b86061a2a1c9c3030d110d6e181868c864f0c0c1ea422182f60882134c17b0c21096e0bd867c837f05e40df425385a2140a120c2e91cc508ee16a816683d301841204021807600820f0c4a10335077602f86f4836f01cc39341a385de3bfc77d816102de162c089841e83430be478d8502832f0804858416185de17ba090c2d50ca23c0c0b28f071d25031e77f8efb02de097c2f740c59f1605ba04bc0910066121a045c2e91e59021e22e80799f0617ba03ac3750861018e1068211012e3bb202ec2c91cf100fe17a852d0bf500d625182f6805b014c7a9402b82ba057c0b0401d80c2023a00dce730345005603480d08007000c00a803f187d00560a780350006006c19d801518660d6c621848d060a00ac03a8029018e01146108047185200746278355005a312c25585f71efa1c441ef8f73031208bc2c285df0aa100b60018469006900ae619835b18860cec61584b1073e3d2460e870f00da1c1c01584c910123d640fb841103460174612402b80da289a00dc003018e03540018035002a006c6218063187619dc612830505720abc15a8c1d0a6a312c10883a704023cfc71c807318a60a040628c2a8037000c063801b01c6203200dc003018e005401a801b188603540168c1d018e038c61d830505720abc03a8c2b041607f429a8c4b074e2c4200dc003018e30cc00a8305003601d461580d5073e307200dc48d002601e438885f709aa312c2568f0f081e314a00ac003029e031c071814f0006006c00a80c70f1e30cc2468c37095e30ec83387110e1e3e9401580799ee601140238c2118523e740a88c2e8057000c0638079009a00ac193407980f200ae1d2802a80f305740af888d111e009a00ac0150006053c621406381c6031a00ec0210476413a00dc33b002a000c01a801b003a30dc6218c2b00c2018c29c8c33200e312a031c01d002a0daa015c0d51839007606f8087001d006e00d806501be003a00dc01507960daa00ac003006a00541b28670802b005426280350a6a150c001801a802b00d429a85410a86000c00a801d0037053c00d401d98ae003c15c82af01a601e200ac0350a6a150c00182b9055e005400e806500d630dc61d8c4b186630741088687067a0804588401d81be006e61b8c3b189630cc615833d0d81005601a85430006031c0318618800700d400a801d011601dc001800f00da07740734003803a0cec00a8003009a3cfa001c0d5006a005429a8305003601d400e833b002a000c844802a800700d40018031024234c46be8ca1096e3632015c305003601d487c82af0572082c00e833b056a038c7a38dbd1a7a38e4140802b0696328467b8d95074e03161318af4805732a467e81a102a2357200ec035002a150c062801b006a00ac0cb80931a2e35e412d801c832f00ac06a8305003601d40cb8053009e32720cbc305003601d40af815d036e009c0be802b002a00d429a8196836f00ac00a8035060a006c03a804d00da14d40498197836e065c6be87f700623faa0dbc15f1a4a3634017863300fa073431380b71e96421a0cbc15f032e073405b8381036e032433a86790dae3fd41e0807d074e00c465041b79a2634c401790252109065e0e58d130c6634c2015c197018a003c0268035002a01dc63a802b00fa189438380e700d634d40648628832f003c03b806d01cd031600a8197018a00ac01a85411929065e0db80c4824300bc018815f1b9e34541c98196818b015400d803502be031409081e10726035c05b81cd03d201f43128fa50cfe18cc6508e991b19078609080c500aa0c6c00d80350126035403e86251f4a19fc0f0863b0d0e3a646e441e180aa01f43138f4b02be3f240f084b5039a02dc1c090851b1908c600f8fc4818b015403e86250e0e003c00a8077006a14d40ee80e700d601a43fb81570e0e35246f28d0b097a418c06241dd806a150c00a401b8026005415c82af0036131409081dd00f1078631386251ee63e941938463096a3e8469241dd8026067606a800e82af0e8c6954121802a14d401a401b8242006c01a80150a6a004c6988d35068200a46a48a27096a193464e4121803600d400a808b0a8614d40cf80290026289c0908ca519521b0465b412180a6067c03e86250e0e3e9406487f71d36)) (q (ReplayFast.packedGroup 6 0x1944781823b0f26322604e8c889c730b2422e80870dfa1c1478186ab0fee16e417c4e3784460a348404e2b858613f2711c5070c06178270fcee70d51386e17a85fa89fb11847c68cb686fb13f41be4e1585de40ea707c2c31965382e06183b29c0f0b340b24e0385da021a05bc2c7016d05ce173817288fb072423e4dff85da3a72615c2b9000613b415381f280c730ac0314dbd85d23f42446c2c7111910466de845c866f104419b46339b2a18cc6fdce450692396a69acd351cd207fc7364979928643344bc4df785a63c826f8c2d102cd37b611181450276093c150827a9b671b9447e40b785a236ca00cc019002602da6f4cac5219a2ab2446c88d02cd049e08281269bcb3cc43724de18ca208ec04e82d703e60acc0904ddd824208ec1598ef88e5b0b84396433780e20cda6a4cd4908bd375e26884849ba70bbc2214dcf9b2a36667228d991cb5372623883369b8b0b440b24dc19dce1d3203cc07908bd36f683586fa9b3b05f46ce4db785c6110a6d9c2d5158508961ed82249acf089c6b34daf869a3afa0d0c2d1034136ae2848c4e9b4f02746d1c2c702cd36566ca8ec706823b526cec18103dd366619f8e4c9b2b0d1c1a68eb89b1b129428843dd82261082093c3dd024d36261778ece9b0b127c250824c883b044c20e493f8b2224fa6c0c2d9219e17a26bcc455072935ce4f48d6f9336094c46740b38166009a6b5c22305e609da112c2252035100e2528402824f0894093416d9d8205b26b3c5771d2d358e1558e96838b0b5c0e24d5d8dc60f9a6abc65104a518ce7668edb068e394a020c0410c6535464c18981851226026a6c2c7058a0b244854d499ebe05ba6a2cec102dd19ae170866a9a831744111901e9a7b01a403588289a7305441fa46299e4a18a415f4d35840207f47504d3188f211c42c04d2b80ba0b2478e4d2985c2349e22f8f5f02e1349616e82649a471d8c0b84d2185d63b3a68ec7ab0f221b943dc4d198512266268bc97d042e25ea68ac2e11d9d344e12785590ce32a5433845b1890611ec2d846e79df63bfc0e082f10dcd161e24184770b0d343e17182e1143d162685585890731339e16a86511e0608ec2ed809d19cd33ae2b68cea9a173cac2ed4cfd894e160a600ccfd18022da267ec56b19f916ce2d985fc84cf0b9c1334d0788a63d320b4c2cd02d1340e0ac815b11b53216642874699530b346544c9185e2324267ec56916c933e610f8cea99ef0b0c11f4cf38592176a2aec4cd0ab933c617382ef172d32ae05c8caa99d70b346348c80980315b46004ce789da07c22adc55b0b05338e094827a99bf169c7fd4cdb98ea1a9a66bcb39058e334e63e8ccf8b22317a665cccb16920a2459c4ccb85160a1c5bc423d843e08f2619c2e3186520b62c8882c998b3bfc77d86e699870b0c65b4cbf8ca2320265ecc811e62425a65dc2d50e8e1d3c32f84b698d304046344cb9845209ea65bc2e319670a2c17c4caf8d4a3bec81d4ca98b2232a20eac1d50d3932ae089858b0a263c9a654c2e9050e087c0ad81611db23f443a480b903721a6c848820a994b163c05c8ed88f9b0bcc3e64ca1820215b411f44c389861212646c561191932767c98ada8cbf0b5432f461781f203f430b4c9b8352082a64cc229057d325637787351e3d324677f8efb0dde0acc3734c8d830a08f2644c4ed07310f161e28398990b1a4411e4c0f981e3c7a640c2cd0202059263ec2dd05f131d616a86511e0631d2373c2ef0dcd11ae173846a98f311c42c14c7584763cbc2ed4c719d02397a32fc6511e06059411c8e9284cf047c133865f02dd31b624f858298d3194c11f4c6783e607bc0239060808b011c022824a98c7318c4168b9698c716442c98c0698bf28d435245038a5e140a62ec48f0311315e12780490499031e17480c70c9d314e177816e989f0b642be84530bd1312e17780c6988f0bbc0b8439d88a20e7422283fa98873084021824a987f1bbc3524c3b8a2602e41074c37884e0f5c7ad419383260942619c6f90be130be825865c985706040bf820c98533bf42f74c25a1620bbc7654c2184962a540cc4c1d88a20fca130c2e902c209840b74c19a0d6193a60ac8131165303e85487348a43174c2904c0d8422082c26581b49817158c3044b4f9f262ee256ac5591e661602450c8a11146009a567cf031cf11bbe1778eff1df61bba54ac24b094e093a549c4550a0e17a251acefb02c128a67858e92944f13342d6440d8b260f3408f840c9447133c2d648e98c421d3244cc44708720fd2233c50908cd223678d82f8818b164c1e680c4911304a4852460f85aa05920dfc1bf0c1d1bce17786f3216120b62c78b92900f0bbc40346b185aa1ac2414c22304ed203604e880c8da70b5436948258b223b6240ac4c10b59204e16a81650cb24262407c2ed20752036310823a8d1b0b5434648078382082c79a80b90a26201c0b848098422082c265806580ca06d2403cefd2161184617a861087130e242ed47f785923c823e6c5a70c011e3e0e082d90a1217a412381ee8e63162c0b0472f858e0b144844729886642f2308c5310a5e1842393c50b03e11c963528eff1f262fea380cf191f11179e28385e68b83134c2e046f9896e1d3a37bcffd08411bd61fe8420825704ac19684208de73bf40b746ef82c21cc40b746e7a1623d9c0b846d79e06) (ReplayFast.packedGroup 6 0x37ac6c18ddf00b2051c3348cd900b210e42e78447045a09141f98deb04db29b453385711481051e6c18ddf00b20db47c38deb028e19a466c41cb8cf60c6c200826d0396377c60f836c839709b4200867b19fa0d8c25c81cb188912e6200814b080232b467e867b00b212e47008cdd00421abc7d281dd027e341225cc0550972123423687151fea346a136c40102a209b2236c05909a909b62c5831b00b21104223841b04da34042038a6884db360c33d8ddf08020164220831b0b16111c20d84b90ba23d245378a690e1e166c383860b149a09b469f44018cf610047658dde880319ec2368f6908da19ec6568cb1027a311402c8dfd1c1215146fc8493182213746588c1309720edc17f85c507961f6c53584590df610041b08cf50d7629342cb8708880312e417f84010b2a1b1436d83a90d7e046267ac12d14d132c66b2858b0636110415882b7088e3414212827b14a7101c12f8a529823174454183af01ba32c2236ccad091a12e41db82ff00b217142e88f490e221c3c7a58fa503ba16ec6088cf5027a30c40188361023211b420083750d8a1bec22d8a8b0b2a35dc2a2853f1ad235b43f284dd0e1132b633d8c27865e361a60fcf870b6e37aa57ece2d1b363d3c677435780920d5a09bc1371a0919ee1e5867a8e6f174c2e7822d1132160233dc737094214f402c85d50576174c158817d0a8e1f7424284c5041a19ec6aa47378a7a151c713467b83fe28c2237c2bb055219ea02cc46f0e6e016457e854710d12bf657e8345068235fa57ecc3d067a30d202cc46f00b21cdc61c8f311af52bde2258439072e024c1ca41e18092043c0f047378e6e11bc02c8e908e6f11bc02c8f0918720cfc61a467b81c207ca237c085008601642378477033611ec072833b05520adc39b8eed0cf63fcc6d28d87067a370a237c05908960aec2378af7029e1cda57bc0e101b6026a237c043056e111c0be802708de039402c87379b06368419e8dbe88df04f40a480f480b301642618d8700b2174c2e88d83065e3d1c6cb432f8b7616dc6ac8cfd1b25098e2db8e20842b362c2a28d9a839716dc6284059860a175415d844b0ba60af422082b10872174415b817d05fa3e0c246834d08de375c2ae84850952132402c804d00e201b4033832f184e0a0410a8c1f185a31546268263040605dc57b8af515fa069c28a85951e2101667c1834d02fa11bc6eb833b0692016461685d30baa0c1424284c9088210e422582bd0aba315461e8c4105620adc1998c270502098c6268c2d05760ac47c2405982fa174c2ea8305090a13242548dd70576112c15b8447008606640e68059027a05240a980f5004e425404d80db1f6234ec67f8cd51abe0ffc7f240599b7e379c06d8cad1a7e01640e5467b82921cda237cf83069a0cec12ac4a7094a11c424682fd04aa4164026807100e6019c6138c2d188231246288c1f096202a462684dd040611bc7a98c5488df05dc2aa826308de19ec0d34195860a0aec22582a902fa038404d81f3004e049c0ca4f8389863e0c7738c4480830aec22582b7088e036c070809b004e010407a813d1bbd130e0be84a109853e0e1a5833b05760ac46e18ddf1ea638141998d051f060ff46a18263015237f47c2c20d03fe28ba7c1cf5305620adc7fe82809e1f174c2e884cd1e1d1fe61fe87f9036d334629f8dba826b04d46684f7780a2346a664cd651ab235c43348cc89ee300c48104dd78baa174c1828dd69edf3a6c6b44f618a7e316a265c4131ec108262ea85d1099614cc1048cb1074a370c7b4c53f1c113d9e79d8f3e9ec3174c2e884cf04ea16d27afc5d30ba2133c2d54d539a7e33f46a78f530b6e354a7a9c5d30ba23d1a513c5d30ba2289a7a7c33f00413d1e266840f0b553cfe246834d203133f62e985cf19f90cd626a83351cd933f61238cfc8e67350c2ea82bb056217441058cb10a661ccc2648da48153175415d82b10ba21324054820b0a653cce6a180531e9e37f273dc5d30ba216ac2d683ff04ae39ea599cb3316de0a1c59f4f318696367c797c5471b7539ee73d8e68898717542e9830509853cb62ea844b057a110421c8d971af60c142ae4f25a04a406268dc34d1a353c6618285d50ba617440be8485094e3c6479685b5081e3c92796c5bd1c513c962e984410ba2111c2d6841e9e33174c2e88e050b6a103c6ef4f0f881e16d2784c347069a35ea434cd9b0682316a42ec8690b1e217240ac5d30ba22052783c3ef0b013be66bb85bb1c613bb67768343069235ea776cd9f067e35fa774c4a70b013b9e0a78dde9daf17542e884c90a653b2e2dd8d609d3b131c2994d2f83ee14ca109ce9d1a5e084c6ac4e9d860a175422585d3057a110421c817d1d3a157424284c91d9616ec6cb4ecb8bee3a8e2dd8e249d4338342fb8d8a9d3b12942538e9d096216f46a74e9d8e063a6e2de8e109d3312bc2588d369d2f14dc6cd4e919b4a361c1a08c449d1b12342458d92803712c400d4e3985c638e2308c5d10c213a0636e845c89330a2463e418b8062124c18b4039807212640c544df83b2137a15ace811dad0abe15a82af04ed3a2e12b860a9ce739cc76b4e819cba0d047644e739d920cf476f40ab83b602aa736c05300fd39a625e8fc08e370e2c01b871b20851be637c909a9ccf370484d4e65888a10dc1f94e6388b23d047494e5b8dfa))) (q (q (ReplayFast.packedGroup 6 0x7cc06987328013011c02f80590ba6173c0048dc7094a04dc6e184af1efa0f7c1f281198b023742004c0090802011c07b80091132017c18d80590232134c1b38a6707ca37aa08cc04701ee002444c805f15ee0c6c02c8147064a0f9453387e306d20d9c0ab81ca8013011c02f8af700b200240478119028e0c9424b83e514ce1f8c0ab8df90396069a0abc5d50ba605f404984a50412320a0a3c38714e60f9470881470a6a380208cc4af0786011c004808f095e01643348324811f174c2e78ee88013011c07b805f15ee016421c844707f6023c004842714c629ac1dd8a6480131744004811902ae2a1c1dd8a7c82af17442c78a8b07762a0a08cca7b0b1e29d2004c4a700b217542e78119012614440e681571c0a324c29a80091c49055e2e985d11ff23d7c2d58d43098e1b046fe41198ba237e47fc800c811f0f7c2578f7c808f017c57b8059087217442238047045a04641ef83f30622023c01b838714c61f7c53d8313084e1abc53a87070b1e0784413815683c317542e9817d094208220abc5d11c0a3d7c2d78e8b1a85023e1888047045a111c21c811907e6017c57b8059011e0e142168a62811f08b40f0825d07be01642ea85d102ae0d5c1228471094a384c6fc81cd07aa1c443898f4b0d0a0c5c000808f1c1a40f42994157845a0c940f083df0292055c6b485bd1bf1055e02c80931836055c64143259c22024c647425d891a125c70041a780b2069c049825d189108e61c282388623011c1168447087204641f983df00be01646e88497029230f412ec05500623c9211cca630fbe082626b848482af3d9c0994119808e08b402f8af7063601642e781191ba2055c1048c7b04ba0dac11c425d845a37442e781371b8e0e2c53c856914e50826116805f1ba2125c57b80590baa0aec2e982b10b9e05f40498dc704121284121825d0fde121426284bf1a7608346e681ff147509762ea85d309ae12142b487e28487173c11cca67042b15a4536420986360bfc2e78dc306d612bc53387db14da298c26a856509de3bd20abc119008e017c0a48dbe826f15046ed4119808e04641c28387026e055c0e580930a82325a0e5c4a100b217542e9817d0396121426284bf1a8e1b0470641cb8fba0d946f14157894208b402c85d50ba6173c0be81a701263844624849700aa00c403e86271e960c5c0ab8e0d097e12142b487ee834f016460d8c87006214d40ab8c8a826f0e1c1c2822d026e069c6378c8f0b7a320a0d3c22d012635a474d8df8826f08b402f831b00b2173c1ab8245094a3844136814b06cd0466023805f15ee29cc08c814b00be2bdc2e78a790ad2011c08c805f15ee0164531822d063604dc0a4836a828f38841d18a70826f35c43ef85d50ba60ac415b817d0942121426284c104f2353c714825d149d046602f8af70b9e29e42e88a7b0fbe0164531831b0baa174c22082b1056e111c0be83670942090c24284c5098209e420d8a4f0ad229d417486e0808f017c57b8cd5028e04640238a730b9e29e467e8faa8233017c66a814715ee016421c844707be0fec44c8137023233720a3c385070e33840498c60826f17445318a7b084e29d47fc858f19d9046625781190786318208cc48d00b2024c670838506221c0a023c05f15ee335408c85d30b9e160402f8cd5063601642ea85d30552173c15b817d19d2093c136819b002e010c023848518460dac630837b097e339208cc2a90872173c15b8447094a129c54a8ce119d20fec1c28a7314f215c4521405f828e046402f81370b7a358209bc13706c6046402f814700b2122c25784d50e2a3fd42de8d59034e30c209bc5d10b9e016417f83b70396046402f84af09161f6c5368a6f14d6116437d86fd1df63c0c2f785ed0522176c26e84d50cfa1c4202fc1cb0cf638146ef8d87028e174c15885d1056e04dc23885ab0b5a0ffc2098d0504ee017c0a78c4480bf017c02c803100fe18947d28329064a12d41048dfc826f072c33d8e05028e377c6c3811900b217542e9817d042a04dc2678f5f090a10ac3ee41379aca01646a181370292311209bc0610062401438386f1026d08566b28d870ac20aa421c82b7088e093c1fd8cdd04720f945224119823219ec7e98e08823304642468489042904660e580590b8a0db4388870f0e2a3d2c7d28ff508da0ce460b8d930232053c6284119895e00c480c8f7706c2046418a83cd06ea18b219cc1cb00b205f4253822d0972365c666851706c630d402a83388a2f3e9438385d50ba617443ee8a6f090a133c2638d331b1e3a5428d81e8897308b425380590ba6173c2c083df062e3cfc01d803718460384630446d9bd61006253873686db12bc23641a780aa346a0a3c1cb0cf6016467e81471c0238a42578e8d034e1c3c26a41a78972353c03084af0ba21c1c7d2832907fe3a2c2d741478396051c7e98e30828f051c67e867b00b210040d3814b19b9069e6c384970972350c03084bd02ee0bfc21c85cf0ba2111c07b83e500420fec35787071f4a0db47348e95098e0ffc6fe85af04ae069c28d851718163012200c4b900b212bc2008d33029619a466344b98ba61744267826f0b5910067e98cfd00b217440a584011cd20ffc2d782570972182a200c4010d7512e633984019e962bf21b6c5d30ba216ac2d683ff04de39a46a141478cf60c6c6ef84af19fa) (ReplayFast.packedGroup 6 0x41828029076e2bdc02c85d50576174c158817d1bf2361c6228093094a320c6eb8485070e350c2648dfd041a07fc0468b0e800300ec7738001029e360a000c2b1056e00041fe801b04fe04f40a9827a803705f40008dd7094e37ac0be80011bae129c223843907e600a41c283b715ee29cc1f2814119b10006014838509da0c141db8af700b217542e9817d0a9a132424284a7000234fc6a78439088e0d740a48cc707f63fc2000c4b1099212242ea85d109aa1c447a59021000234bc00d403b80760c142ea85d302fa311462684c9090a129c62885b718aa3d4c620403b89da00b62898029076e1532014c009007600a4276802d0086017c0728c4480bf130c61c846f08c9010e016803b0012010c02f8da4810312a425f84c1098a36b46da8d3709ba15540bb860880bf00247974043898600b40218d87006200ec02c8f3309a201cc02f8f6a80cf07fc386405f86aa377a021c02d09863da401d402d807600b40218d8f0a7e366a021c02d0076010c0728f611899010e016803b008600246688dac808700b401d8029091201640218cfd00be38842e780671a9610c43888de71e960d5410a818a80cf0ff413785b71c49017e2ea85d1099214cc0fb808f00b2354c024c0530035010e016803b00860d54024835509a6016415882b71ada017c33787f904ee3434526825f1e31017e2668ea2808735842de846c805b00ec01484ed00be00b4021806706b2036c23781951b920662016c03b00be12ac014848900b2020461a84d50e1e1c1c0168d3309a201cc7b583551b0500b60ff802c811f110422384d107fa01cc1f6826f1ed63d641aa841e810300ec014805909121c6c02f85f70e2a3fd40408c1b1eee31941998c7e810301642fb870f0e4200ec02f84ab0052137415d82b1010202a428e851f011e0d5462040a983ee07fc3418c2c810301642fb87151fea00ec02f851300620202047c5130a363ff41068a3081030aec15880d71cda01f4108804f0d06327a02fc0290912002402c8d7b0e3631dc2fb87110e2a3d2c7fa80e11872062c1ef80591eee33ec0478db1004204d2014c009005236a42a28dba80833ed4736402980b217542e9817d060a130c0148d871bf2024c2528c831bae121401b8d43095213246fe81ff0e1a311402180670082066a014c3050baa174c0be802909921214252853f1c3901267fe80a88053017c02480291c1a0f24023402980b217dc38887151e963fd40148081033211c46f183550cde095408ccf771a11020602c804301023122014c059215e011c014863880bf00240be8d8b094a016e1978f2c80930c1402c85d508960af4220843902fa012475085f7094a375c2ae82131c4a33f413140498e1e1c1c18285d508960af4220843902fa012470684a51bae15746a58e251fd234341998de680931c447a5848d060a01642ea82bb0896174c15e82a9088210e42e7817d009213342ae909f094e063c0f98e1101c2312480c8de307be0d5413640498e1e1c1c02483050576174c15484410562111c0be868309a20ff40398dd7213e06447fe8f5903e6018c1aa812f083d012615d82a905620834024854503e6351c07081ff005a3122024c0591aaa07fc0168a3106b2316a01dc0091b3e130c6e1803b0012367c2618dc3060a175422582bd088210e40be84a70aba33f46ea85bb1abd011e2ea85cf1b1900ee6e885b71baa3d4c6df401d97a2226c104400980be01640048d7f003a333411681191b0e12bc746803b18e613543878fa5008e0354651404780b60e947aa403b813a0464004801d199a012402f8059007607340ed90af1b1500ee15d82a91b3600ec0238a250a6e07ca01dc31b0c31007602f8009063601640be801d1b16024c2528c73026600ec1b58e971b1e1af406c8ca282673a5c023c0471afd007607b805f00122bdc02c85d50ba6173c2e8817d09da04646c384af09121354387801d0fba29b453184f3144a153409b85171f76365c0998d32826f016421c85cf088e129c0c783fb04da364a00ec0090232361c257805900be0c6c1b5801d08e2129c09b8d97028e39ec69941479b26361c07b83eb0b7a332209bc0090232309a00ec1190012361c00e832f1b2d04ce7d2870705fe05dc3058e690b32166c3048a8d09de29ea00ec0090232361c244805f1afe17542e9817d0266121426784c71a6600746c741338636017c08c83670012361c24484af00b2135438784ed15ee0bfc2e985cf0fde1d443ef84ef0c12154c2a686eb084e158c2c08d928233002402f805902fa128401d8d7f0baa174c3ee8485097e011e6c783a314c900ee6bf85d50ba6135c6cd84850a76363c1d187e08013017c57b80590baa174c0be80090232128411c8119094200242498047007603dc02f805902fa04cc09b83df11320c5c35786b71f4a18bc8148c3d06ca04f47ff8cff03ba375209bc5d30b9e1602099c0f70baa174c21c844707f6374412183e50fc6082208cc009008e00ec07b805f15ee016421c84470232129c1fd8137095e04cc3348dd08267408479d8132826f370c700838507ca29ca08cc0090926011c01d805f00b2174c2e78137095e13547be871107be0f947a59021023104de004849309da011c01d805f15ee0c6c02c85d50576174c1548dc3070a298c3ef831506d61acc021871d033207348188dfd1f76)) (q (ReplayFast.packedGroup 6 0xf2c00d8043007222cc023872b006200dc2eb8477060a120c02483e5085604ec30c8581117239fc2698ed1080e16fa024c039182a010e01c80491182009400f80170046010c21c843b08a2228400d804f0e8e00e4240847b08ee120c72f886100ce20bc03087350e7e18843da82530dce18c2033cdff1155010e01b842d0085012601b842d00910186240847b08ee120c37285d90c623a0c423404980720c1418480530cba010c21980491172106c86f85a7022621843da82e702dd010e184804280930ffc01b801f0796023486440398062117c0248039006e1bf43288f0304761e4c04e84ed0789012600d80490dfa013e3288f0304760e2c3c940498062117a01cc03108c2006c01b86fd008e00e200dc0310092019c018804900ee027400d803705aa117c37e8f030f2639e427683990073013c44e401b8062012422f80a1014e029416a86fb0dfa3c0c74987931cf217642b1838309de3c0c3c98e9309221944307803100ee05642e387e1060a3adc6be8d7f090211ec23b82fb09061b140768039000a006c74f817700c212f4851403981da05d401c86670c0e0c8c1cd4077879600da033d0c50475017e2b48e62809f10b40294049809200dc01dc305079600ea024c037079600dc018842d0bae11dc24188b30b0215a47614031806e012416a805f009e0edc0188acf00cd013e02c805f00ce22cc216804e80cf013c21585d708ee120c1ef85810e561bf42b48d931b22019a02fc05f00b23e9a02fcfa7009e0edc3288f0304761e4c04e84ed073239bc03b4049806e013c02483b700be00c422e86fd1e061e4c328823b013a13b41cc8077885a2272018c8b311461144018405f809200dc02386fd0e560f7c2eb84770906160402783b705aa39e439f86210476027402f80311f4610e42158067902603dc2b48cbd076e0c1400f801708ba023442388b906d6134c2e185bf0506162c2c7859304a22304430904905e63dd202fc025003e005c011845d1141016e17182f8809f0edc027405985aa194478183890475014e3288f03095a183a027c305007702341b44037912a013c22f803705aa1bf43288f030c1e3a4c07b856107f200ea027c8951f4e0edc16a86511e0608ec3c9809d071213b41cc888a8087010c1f94049870e0e1436940478ca23c0c30783e51d25010e1fa80418ac203dc33f403b9cf2224201bc03b006e222c3aa81590b8e0c1417d8025003e005c011889508ba1bf43288f030c1e08ec1298e930f2600cc04e838301422014276869f079a0f4c2b5883f0206378482b863f03ea054c09f85230c0d00ee01b888b02b2171c449889508ba1bf43288f030c1e08ec749879307061a7c1f18429112100de01b88951cb6117201bc895076e118473186fd0ac21944781860f04761e4c07b809d09da0e742b4889080630c1c869839709da00b604e86d28053125426f40218daa398200ec051005e01fa00dc17f090a08c400b9046801b15f471b400985aa3c743c940018036002403984d10986000403b8029076e3ff41028f588013002400d84c3000200a402c800d09120074699805300921c2c0fb8ed71b1d0076014800900b2000400d84c3001a3dc47a587110862354c109400d9b0e350c0188493070a010418a40098036130c00080590012362c6fc8031091a00346a384b106690036004817d0ba6175400d8305001a38342648485094e38440008d8b0062130c6fc80590e2e32d4027807d0c4e3d2c0108de319c2052c7b7400d8012006c261802c8013003400d84c3060a000401483b715ee01642e9817d01261294023909f1bae132400483871906322c635848d03bd00260be801b094a130c004805b1b0d003600d8029076e2bdc15d82b102fa00346c58043094a144c6eb820d1a6607fc519400d8036130c182800100520edc57b80590ba605f4018800d1bf21294023909f1bae12a42648d4300ce37f2006c001006201dc00d84c300520edc00e837115ee01642e8848d1f3e1abc35b8f4b0e0e18bc3888a7b001a108c02f400d8036000401b8d470962014c0d282570b223c3c0064037803600040be8dd7094e38442db800d0996046200ec029076e2bdc02c8a628037000403b8029076e2bdc00480591af6006c1b5801d1b52024c63b838714c500760048d7b003600a41db800100ee0dac57b8059070a298a00dc001001235ec018802900b2006c6d48493070a0c54359871d003a0734818803b1b5900760048d7b0052006c6d48385000200c402c8493062a1abc38384a105fa17542e9817d0db2414c00b8485098213140408db51a6e36c47e382471ab5000601483b715ee002402c85d50576174c154817d000212842618d7b1872119400d8da903e60e1401d8dad003a034c01b403b8a7636ea00dc009098615046dd40018012000400d8c38806f0e9c653401b801201640148d7b1b4a00dc6d4801b01be31da00dc48d0e361d0c00d8dad0e2e329a01bc0091af600a41db8af700b2024c0238c77039a00dc1c387390d663d2c31a87110632329c00d87170bee36b200dce99078500060148001003600ec6248c350126017c60d84ab0785017e18280290baa174c0be8093094a121425484c90786322a021c3050baa174c0be8d8b1b1e129426484848077053c20083050baa112c15e8441087205f46f18deb094a16dc2ae8dee8037) (q (ReplayFast.packedGroup 6 0x351422e86fd0ca21bec77d805708220ffc17d81a5058e3bcc0b380e90066024410081230ea63e6a011c01b007610a40878023010200da0d3cdff1dfa3e4a099c19100761f643fa82e30fd204cc447883f0586104468a83a709f904ce3e587e90fb21fd4161828b09fa04cc1de877c8323006c01d87d90fea0b8c3f487a908ba021c37d858b04ba3bec09687ad077a37fc3cb80a91c561e72054c28d20b9006e01d87f50fd21f6400d87a90f66024c71c80230f3a1ee4054842e8037006c023c7f50fd201843ec401b83221fa43fa87d91c7222ec0d382e308ba34546a286fb0172044c77d804705e2006a0c8c58f0fe905161418c9080771f643fa82e30fd2172418283cb032200ec216808708ba104412a86fb02b6351468a8263075a0e9c1d781450d8a3adc73a840507c222c2131c7f50b1e22a20c8c3cb0fb21fd4182842b06d2098c84d874d0dba0642131c3050b1604e4210425d8fea16443d042558fea163c3d942478d56077e1638498832311743f4413388ba3e3411c401b8e0a1aac37e86510df63bec00d8f5d08f6120c2d5813303be064410882e321360acc0d3827b05060be411c82c50ec10916021880a80a73bfc77d8ef100a6426a121cd150402104211cc2c700b508b617985fe842b370472f41f5916e397c42c41e18ad6398a0d2c77d0f1237fc3b441918f12229c129881c82ef0aec0d240499e561b9200dc7e9003601242898db71ba61e9a00dc0490036144c0f087ad07761eaa09fcf070495012600b87f4803704cc00b81910092144c00d844305c61dda00dc01b02ed01261db804903ea0e6482a813f0ebd084e05c8c24827f027400b8513027d07d60fa850b09da0edc02480170a261e243c287610eb60b4c104cd0b2161081630d85da83eb0edc02480170a26006c46187b903c30bbc208413f827e0644858801b0e8e20643288df083bf1ddc401825310d9077605c81cb813a039a0d3c85d0b22164c45f41a5800207ba0cdc09d02c5065616881db02cd0646461801b0f1105de43f8db71185055e00082bb055207ba0a9c2231841036e0e0803985ea036a00fc0b9076e34a200bc017007204cc3ef40178fb21d7c163801b002e007c0ab84990d521b740ba8152803f1f643af82c70086007c0c58190803f010c301801707021f643af82c71d82007c0ca8e8f02ee20446ab86fc832b1f64760875f058e005c021801f09321ffc0c5d0c704a5007e16c86030a123d34219801f0c0642f474788a910563e4c3d9401f89321f4a00bc7d90ebe0b1c76083ff08ba1bec37e87050dd219443558ef302ce094c24c80f7013a062c30181910dbe0b6400b85091e9a415c219801f0b6241142fe401f88f6007c0d982f304460a347ed82770b16044c7788f150f5d005e00b87ff04460a3461041918c0606443fe828b10161e420c8c2db026e1424683858683171f643af82c70932006c760801f103221940a9800f03162124145880b027d062e2e88e83106a3e4c09f41779d1e22a444f81758776117a0abc305061222ec4328457025a0de20a9c77d003622b209fc13f0eb5052e77f846a828f15ac1678f571e4104fe00d87b8827b02746f8413b8ada3c5a09bc2db0a12178a09ac2db1dd504ce1e4804988aa0122054c10f01510466640905f07d1038616485d90e761d0414c84b681b714b410840d79e16202a049c2e30125034e16c824e81530c242be845307f5024e1618caf196d023e10f82870b26099a040c30900ff114c1fa407d9e36059203bc3bb2185019e176841080c30b8c04340538226013e2c5842080930c1c8604047a07617c4415851b115100e63af801b0fdd00de44b801b0ef1008e19d847708f60c1401b8047060a00dc75c8023069203947664037804600dc07280391d7e0cfc76d403986860cf47634037867611ec23b84da80470c1401b8d950046151c15a4037804600e42a3803680730c1415a4037860a3662011c30500463914726833d1ca5008e1828023068a0d2c75c4023860a3afc1a08ecc8037008c00d833b08f611dc1828037029e00e475f8eb90686136c7634039867611ec23b830500720cf41a4804789b63b5201cc33b08f611dc1828ecd067e136c76d40378046006c01c833b08f611dc18280471c86392c19f8036808f0cec23d8477060a011c19e834909b6393a023c33b08f611dc1828e410686136c72340398046006c19d847b08ee0c143f480390dfa11841a58345069e136c75d40398ca23c0c01c823b0f26027427683990fbd010e74086a88073006c19d847b08ee0c1402c804f1d6e0d1c01bc4db1ca9008e01187e8804b379412940238792038c01183b7003e003c012845f0df61bf477f8f030bb23c0c3c984ed0ca208ec30782d50bae171c01b87af0f3a347402981511bc100de328815905f63e4c01c8171018200da01cc2ef05ce0b84443885110da20f441185d11d06094c401403782de03a404b803182f205ec14f402585aa0bec3ab87ad10e234a4170845f0df61bf43828eff0ca21aac778860f04760be402b80e90cbe025a011c3b705aa008c2308acf0df9008e0188cbd076e0b54240847b08ee009400f80170906008c42380e3079222844558375006e13b4279863120ae20bc01c87351cf100e677f8f930f6900de1c6879280630edc00d830b008e1bf423083c91145006e01b803b006e) (ReplayFast.packedGroup 6 0x1cc0ae8c9886870b6c2e782f1038230ac7bc8022806b0b5c01a433b85160c22197c457065d078e00081e282ef10a40bb40c585ce031209dc10102750cbe0968cde85ef180c17b42a985ea0aa2006c2d900190c1624f8fd6834b0ab40d242bb8b9e1c02125c1511bd9069615d81a483ff115c13385fc83fb180c2f341eb85b6143c7704183816a1c9a0c0c1ff1ce207f4752417d83d61efc0c0817d030636740f88ef705b602743e3824b065e21f2125c7c7013a092c16f875d05162232125c75d060a20ca0c1c1eb0f7e1f54276818102fa14243ae818310661b4c04e81ed05ae1f1c06b8794830714243f582df0eba0b1c0ac84ed02fe05f42e3879300121cd439f82830c42060c30787c7046608d434e81f903f63a1c29b8e8483d71efc12587a302fe06040be81eb067607b20f5c17d0ee60d0c276809d03d61b4c233887c86871e8c0bf8d9d06770a84403830711050cbe3b98305847619643a085d884971efc0bf817d0eba0ccc183830506760a0c3f5878b04961fcc1978cbb06290cee163817d05f21a9c67387ea86730bd415f433781aa07b2194c3291015084e0bf8181041a082c2898212832f065c6234335850a087c67b430782fe0604183433385b6119a0a1c1431a710cc629c820e860f0bd4183432f99ce1972125c7c70f7e060e16b818302fa0934020824a86570a243e743298d4a3bfc77d8314864b1aac24c40d785920a2c06b85d8863328a417c40c5823e031218bc2c706210c566238c3b21610c4e22a8e2286230be444686a50d52027477f86dd02e2117c05c83b701cd0c2602182f8860f14b4106420198be08e20ffc20103fe39aa182c2e105c61eea17dc2a104ed0bde27b82f70bfe10cc21f8f4d054a13aa17bc2a1055a3d3421b84ea856f064432242b58b460962158c28519f10aa6296860082ef15f4782413f842204fc1054035844600dc2e9800102ee00d412642998ec605ba149c223051a093a13fc5c70d3d08de11b864e84eb07241be426f9e023e4a136c49f0d2d099e2d1859d0089008e0e08f5d04163c8c01181ec80fb0b1c03e823884c7044c12eceff1de1096622b85f884ab1944781860f1e263c8211bceff1f25079e7058f928233040408c41e383c6079c15f420388060e620fac0ef04b2096c3258122838b1d1c3a686510cc605c404bc60f012e08ea094c125025200aa00bc017038907a600b8d8083b3005c31441b7802e140a0d7c0170c21032e00b80ca834b005c3204191802e12ea0c4c0172141052600b85de80c7005c031413f802e0bda01ac017006904ce00b909e8263005c231410d802e0432059c01721a1025600b832a8107005c27c4081802e433a039c017212901be00b8fca80a3005c7dd404d802e3e42023c0171f11011600b8484804f005c013403d951e2a8c0618996807740ac13d81ae805f0a1463e4029954a24b40538b56803b3f4c6fa8151003a35dc01488151c6216e471680471be900a66bb80010ba60aa42e785d1056e38242de8ef91bea38b42d68ad508e2011200ec03b18b600f4704806f02fe00746dd8dd7000234b46bb802f0b7a38b46cd834d094638740db812d1a220144014403d80de00746dd84d1009a0ac415b8df51ef60cdc13d401d802e01bc0bf803b1aee000469685d50576174c15482b7003a38242628485093e12746c28e2d10d238740f7823703b22a7a00ec31b00de35dc0008d2d0076316c01785d308820ac42e882b7088e0d1c24780731a2209ec00e86271ee61c8c01e818880e701bc13a8ef880df095c6bb80011a5a00ec62d802f0562174415b8d5504f209dc1988dbb0c1619cc7b980951c5a37d401e841303123fe42478e08809b35dc0008d2d0076316c01782b10ba20adc026825700de01cc6aa8277026201c46dd860b0ce63dcc04a8e2d1bea3fe401e8c5d1c1101ce02680011a5a00ec62d802f0baa174c2e88073035a06a46dd8231010238241a384af14de28c44c281a71f9102066bb80011a5a00ec15482b7093e36147168869046e2902037c2b1056e338a026cd770882111c026807300de36ec68880811c62109452940818ba61744511404d809a38c40408a271b7502060268e311aaa35dc2ea85d1097a020433c81e920c607dc68880691982080c74e8e268103355425e804d1c6235dc0008d2d0076316c01785d30ba21ad46fa80811c5a0254333870703d2418c6888069082633042da8203098e389a040c5cf0ba22b5440a83df1b363cfc704404d9aee0004696803b18b600bc6aa804d082e020a01dcd771bea00ec0408001055210e42e782b7088e011c716824d029229241fd8fa8808f00042e982a90b9e0adc0234081800234b42e985cf045e08dc6368e2c808f127c09f8c6c807735dc6fa803d007501167eb83ef049500f60008d2d0b9e08bc11b82351c5a385c677403b9c1237d401d827f1b7612bc0008d2d091e366c01e833f20a2062201dcef91c1100de00b82f10382088c741868702be30ac02280271a7a326a015c017015e02ca011c017094a0bda007c0170056003a00dc29305f1005e3f48017008e162c0c887d90fd21fd409980231a2a0b8c6a2811308ba1c1435586ff0d861bf432886fb1df610440ad803b0b92164400d80a90ede214c0fa88551de608e41de83ad075e16ec36283e106a1006e00d81910fb21fa43fa8d1505c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4a21cc5d31ef106fe4ba8dff12cd001e00381be869b001c1a64349800e0d2204bc007012d10c600386168023001c0084427800e181a212c0070db5106e00387088827001c30943eb800e18321f3c225004d0f1628583c48787144c61943c19df61cc21d9c3bb06ea3e4c061851b0765093635381de8083010412643a38c3639e21c6c3bb0a3636da17ec6fd0ca23c0c17e438981723b3a1c2cec11f250d76144830886073d0c0ba426185de17240ad8eff1df6098434e43018592055e72f8657093104ce0e082f11d06201c2908157035604ca07ecc5301fa311a17fc64f0e6a0bf60ca8792818f0bbc44680c71b450a9e15686ee81fb001c2b580571e3e19fc39f80e901fa1884091823b1f66192a14dc60302690a5e04e888c852b3e3424c42478c9e1bec39a823b0712117a003c3c1000e1f9c0ac830306020a543d8824707461eda14ac3c1000e1e9416384250f7a1f9c0ac830305fe0c0422e8f95052a1bec382829d05061ba4355840b0812044c2c5825f0f3e0bcc83f8cb30f35091e00384250f7a180c3f3845d000e1e9421287bd1d1e1e7c1e080d3848e1c12003c7e70536001c2e387ec800f034c0038429000e034c1e087e705360a5c22e86fd0ca2059407b8425054e1c14355829d07ae114c1fb857d109632cc44242a7800e034c3f3829b0c0610a46f9400b88ae0f5c22985cf0bc23d342bc82a1054e07fc86d85fe800f1f9c00382970535001e1e087e708ba1bf4328816501ee001c30187e70782117438286ab0dfa1b8c21282fd0606221445a841307ce212c2b082d90526077c433400781a60ffc3f383c105fe0a6c22e8df307860a7414b86fd1c5e351432881650016001c0a8814f1aea31640e2862b030d034e3f383c105fa0c0c1f5829b08ba0a5c37e87050ca21b8c355816501ee0e341ae841b10ee22bc14a849907ce0a0c42d856101a50d761e087e705360a5c22e86fd0ca2059407b829d1a8a044c38286ab0dc61bec374830305fe0d74204858b070a21cc42b829519660bcc141907f10850e163f382fd06060e1420983e7109e20ec2b082d905250e363f38425110a0e3445e43eb8fce109c43b83eb0529109e1ae87d10fce0a6c14e829708ba1c14355800d0f9232cc3eb4361885a0d82212c7e707820c0c18085c902b23e52211c453009a178220fc3bd08b5106e45784131089105e79380951ff9104e1e083030231101e163811f0531100605382e111190fce2738f4c850f087c1438cea85ef149417b43ef878e3f3a15ac52905690fb63018e8e87d70a24145885b001a21121eac5a705510f063c083c107aa1d621e0c3c10ee90f0e6dc840f1be50f063c087870eb20f0c3bf845707821e0c30190bd0ece1dec3c083e9818634521f2c2c909310f0e3ba87810eb20d743b683d50f0e0bcc170830305fe351422e829502261bec14186e90812162c1e143d58b920a6a1e1d07f05161daa1e0c15b06020c0c1d1c5c71f290e3645a838585fa0c0c22e8385052a1bf42dc8d5c85370c0c180815b1f290a56181830108ba0a6c37d8297052a1b121c3c61b0bb10a6e181830106120a6c14e8f94870b0c0c17f84091e8a11721bed0b1074e311a1bdc10d07e904662b68118860f088c14683c0805b0c1c2b084691cca13b40168f9686f30a24695436d8d3e1d1c81d436b9dde01321b3c2c910150d8e2d3842086c302340aa435d86060bfc08f840b0dda199423543598cba3e4a1a1c5770089036e06d88ca832f3bfc77d819681a7088c06941bf82f207440df432b89ae0dc2183c4510cfe3a4c07b873f101a3f3215dc2f51e6905f60be8342806b05f401a41ff82fa07fa15bc17d056d04a60be812884cf05f4133403782fa00da015c17d005507a60be81e8836f05f40db419182fa06420c4c17d0311078e0be82ba826705f4099413182fa04c2086c17d021902ce0be80b2812b05f404a408382fa020a040c17d010101ce0be8072809b05f4026404782fa011a022c17d0089009e0be80268333078c0cc4213877a051a0bfc62102cd05f63ea878b02fe0d6418387f302fa085c3e1832904260bc4195430782fa085c18387c286b30b1c3ae435785ae35021aace5f0cae077a15fd08f217217e2139c55109ca154a138c27304e20afa1a6c0e900ae181a1a4c057012218f2160c229216d079624f849d0bc10716074825f0245036e46e909711ad00d60ae80731855008e17890d90382082c0d4802300a2079461582bf05823d7401a83430692036c4c888c512fe15ac145831905c600e44c940db85e243640e0820b0352008c02881e518560afc1608f5d006a144c1a182e101b60d341aa8a4b0f8a1f2447185f10de61bbc3a6864f0e6a0594331805d01d2311c02b81c486ab0b842b5828b10160c643528c9111e90d365248a8d187e330a1a4c2f121b2070410581a900463d7401a83431306297c51f88e7192a00e453041e585e23d740e08039016a144c0f288e711d623d447682e30be21d3436e817511e107960e082f121b20d0c7ae8513041606a4028809d016a008c039815d057e0b0401c834903ca08ec673864f0e8e1bf41a68a7b069a2a0c0ba8a8a869b32442f882e313050d2652f88f3151a059c1718c1880a30bc42e98f5d0baa070410580510a0a055a011c2f1054608a4115807300450d0e17881c1041606a42e782db0686) (ReplayFast.packedGroup 6 0xa4a0a2c145131d09360f28a8a816728e4059821715ce09340d38ada83eb17240ad8efb0d3a05842c681f48167180c05983c115f22a5c21d8aef0dbe0a9c5918b27018a26f221dc91f15f226f405382530c9e3bfc2358b2700160cd459143c18166085c5588909134e180c1e08aa70dbe0a9c57080c515c50f060478ae300162b84640864f1dfe3272005c2f70c06002a15ac60305b20bdc7a685e30866020412cc54b0bf1002e005825903fe099c2b98d6281670bdc3018e8f03de11c402680b3042e2c9c5778b230cd2247a059c909154e2b8c08c8ae0809b0bdc3018423009a140433d80b2854f180c15a855e849b085c4d341ef85ee180c2788fdb0b4a14ca0f4c3c10be106be163817902f6217c14f824c831f0acc153406385b607040f78f2305ea1744343818f00c614c429781af087607a223dc2cd194105a616681690ada31a221ccbc5082705a482f813a86a302140134335833a194c0b441b785b6104a0cec101033901561a8805502170fac3e04105820a042c013419d8ada0cd20bec1c105ea0b6c0be80d5019e067479184f7087211ec0db81ab0575002e21483d700151a2e1458d228083063c0208a9483430a240d0418787d6189c0c346859582029c4a846838512101a33ec80b05f20b7c4de467b8322408a08cc3cd023115c62b881028cf305e40bd869c8cdf2ffc6408b668cd304ec82f8e3a84d31a8c231401184d20042333c37506d9118e1ba83b908c510c634d8d24864f10c4193454b8982152a132ccdb06cd04ce16b813280370b842c882891db2426c05c87490e9e083c34d86ab033e006c132425585aa0952332c1970c9d197e171888d014a028411c807d0d4a3bfc77d8643901e190a0a2c2530c9e0b8c0a281a08caf02cc7a6436d8b920f341b646478a2a14641d383cf061a0e3a322cccf1985079630181e48c87314c623816101d202fc2c8848288ef164423b464185b617a46278c668c7b02e4412409781d2025a31cc28306cd18de2b5828b063118d60628baa8c630b742c944f18c060bdc278847188e218c2299c59f032202cc29946318a520ada317cb011bfe2ea2316c917042e2402315cab704a6251a2c0c5811295079617b852d217a1224219850103ca152a191cfdb064606422dacf8d02e9104e0f78c8d0bd10c8e253849f0b690c861918321082518a62358aac83b3174417a868703820b5c01c908d019a00d4039821d03b113ae1dd84ea8c4b030c5db45ed838e17b230dc9ab042e270230ccc2b1d05185e15982a5049d184e2e78e83006e10ec3c746118482203c4d7460d877624620dfc80f037d182e2c78e028c130b8c1708a0c81fb3c7c39a8eff01f9002e22990dd0015181e48181df155d180637e81748bef01cc24b45f19df63bfc629831502261bd22f6c2f11f7d179606680cf004d178601788cc8bbf180c27245c582ea170e46a8a11004a2682277c2e3034104be277895481e7173c17881c105b6125c0be80b1015a033c01380f3025d16fe0be80d5092d091e16a82468b773e4c5b145b785a60e8a1eecffd07b916d60f8839b81c6154a10dc0ed04360e6c34041938afe04440c945b181ba34d2252c96d1f26237a1c9c3930021101e1738406833312940cc42598c060962268c2e109a1125e16d849686330b1c18c429985c20a6201bc2d7006d16be16d85090bd116b616f82e1136916ae16f82e305c227022ccc0c31d9d157e30182f705b213c404084350bc6140405982670abd165e16482c712c5164e16383088b0f161c5d483bd1735161e1df83bb173916061298aba89e30b6404085e489df094c562441384761e4c05280a109de13c4209430f9766069c5d4430d861e0c34209457996f61b9455645718c860042275c2eb09d515962c880788abb0b740d045558506112a2a3c911005e243a29acdb312a514ce16c857b0bc5148e74980a501da040c2b18647064d148602e851f9e8205d2167cd4d059e3f7228ec0b702cd145e37e844b9e063fbc22541b18362423c262854a8a233d342f18453219513f60d584fc86c704b41b1450385ce349a03fc3d700fd13fe22b87cc89fb16a413e42c19ffa38d413e412f825e0b020aec5d9142d03ce0ae80f289f31544139853289ef07cc25281ec84b30bdc13380450a520962167c2cf059a254a279c31b06d113ae0618d2689cf0b541d1417788a605da272c4572179137e163835c89bb0b2418444d587ae043c2148f5a89a70c1c4ed44d185c60b744f244cd85ba0b7c57a445588aa07a2265d0c7190113261ba83bb0761131e31b871f09e90fce144888c83c70fcc0f1449585c21252261c50b07310f5622b83d4897f27b44e28c81119d12f65e18b4d1902255225dcb9f128e320459f446d8cba3bfc352846c89730a8482243398ba2070419c44b785c2383a25acfd9169615a45a244b1813a1ab2257c2e30df61a2c38244ab886a416a118c5a90b4208c2254ce5f16e5128609680a8805f0b0c017449d8e0a1aac70744978a123c8a24ac2c30675124e8668b7a825710ac095448f865a0da2246c3bb091737046ff4489832200fa242c1a91e4d120e09184819fc6004223dc50d09fe011223bcc5f03bd11be5e4859116ed11b6164865f1015119e166816688c70c2c1c744259f262eda209c4130849116e216802c889719446ee4447927e25d2220cf1f0cb6)) (q (ReplayFast.packedGroup 6 0x5dc5df8bb906ea02f43238074840f046416c8603054e1b7c5e28bbf02e602e45dc80c3161200fc29681ff808e133c107413b880227c45d7895102320a340f78bcd05de088c16c82530c9e3bfc77d816f188e044c05c823f16120bc41e040ef81de0bbc70a85ef0246163412d864a823304ec059890907922a9c560828b0586269c08c8ae70c8a330c130820118662ac435286a7025a162c2898eff0ca2311c64080b915c210a456d8421034e105c54b41198c060c4c211856115c20ac408c8ab11d1e2b8a059cac101662b4209dc20713a2081c5a4813b04720f242118b6b125e07fc6658cd683ff081c09d8b4904720f24211892f03fe2bbc5b582d1035e0a6419481130352041c1dc4239969202cc5ac420794ba04ec11c83c30792108c20983911996263c52a82071515104e09d823907860f2420984238a0e180c17b81fd08460a8429485fb09821522209c217082608e457c86451379104e21d8b2c8787104c0598a090c8a023c1e1800b17e108e611c8a5c887300641bd42fb819a435203fc42900fd08e621c82fb11e204ec2008507131e0f2414582cb0472080414c8c330d4a162c08985131dfe041c623826f0172121451c44398276013454542fb842e2972114c2a305f5041e114810720c908fe77f8b4e82d3087c0b4413b8872332c09d8b49167224bc5b2823f15de11245b5859104022742224c60309ca27440628b66847f085c5a4413b859610e4665813b08922efc5e689f112a22de42b68101043e164411f8a350d1d112609d84390722112423dc47b198619143538cbf171d11ee5cb828718050e464a088db0c8a25da09dc4391996180c23d8391177e2c244a88b7909ca087c09d8bc4872311ec21c88f10c06332c1c889e1137a285410f84e50276286a1c8c47f0bbe0e4457c447f88fe141c1e48399013a13bc5c7808f17fd13be19a8119172511fe059843088f710e46658217177e25445bc821f02d202743428baf08e3141c234c3c9073111264f08287142910e6523843908922974545828b11e208e4353865119022a12224c60303ca3a3c48f8b2302322c9a21cc4390876085c12c443b842e2f3221cc1f70c063a3c21d850707920e6404e8217177e10e44a8443b886205ec5df89510d0a10e2218c96117da04645f8441396f202cc5c34401816629da1e1cbcd01662fd21dcc507079209ba1c8c91f050e2c8a026c60305ee11c40264323842e28e2137c02b07310986553809315c509664f881a7177109361e3842d08d108de2148417084108361e3842d219104ee09d862308f506e607d8482835f0a2c523419f816605ec0cf81b9035e2be45778dab1646031459382a708ee2cb20d7c20d151617241708159034e06bc5c582890cbd0836284860305ee04d409b8433148e02042948258837306e451c8a8b034e29fa0ffcb6b034e2d7a0dcc5090c060bdc17981ef026a04dc5778b5f08663f6c1ba85ff0322144c126419f925e247c46d8dab12de0b7c284815b033e04dc2b0896906ea030c0dc89410cee05cc4b882a712ee146c2c88dff0da21d241db861d0b82154a0b9c40d1e7a05ca0dcc3751b5625bc16f81ef12ee146c6ff836d0da21d2c4b883b70772187c4ad83b5011a10ac279417b845e02cc0bd8ccb037204d422988f1046e06741068a1e833b04d4229822f026e11fc16d850913c228540ce83350d2a027436681f103e604ec25382ad03fe286a11bc1370ac204d42298509046e2c8c1438af8846f0b0c11b8b8f17ee3e4c32e86510d22368c834823c846f0a1c64082371715093624f8553076e079a0fcc26f0cf906e6117817b199602cc0fc81b8836f1a440db829e837308bc66581b90586278485486a50cf908364f08a1521521a3c0ce41b98c06287a0dbc1b9036d07e6301852b05860b6c284815b03f2223433e809d0d4a1a9c0f881f30ca21a440c281b9190208342e48261035e197c57c420d972e300c11e84530ac216ba0fcc15b0586250448f8977043e164484d8dbd0e9207e4218417b816623c40bd820d131d089e0c88413094e39f2106c1350866114c21a850905b60b0c1068a8b0516330c12686a5044e05440d1424d845e024c59386650cdd083609a8453045e04dc23f8509064505ee05988f1131e056412b82c305b61424170820d0b920a2c446867d00fa0a6404e80a1014a1a9407c81f31dfe06e4623869d00ae05ec1f5864b0126048a113c2e1111a19f404e86a5031e07ca106c60305862cb414587250cf9067e3018977034e25a20a2c2ab027f0acc113813e81670514059819f041a2ac4553872f134e0a241268ae70786006a126c5df0c062b8c36f80c515c108360598145033e083412689e1051215744f040c7818e2ce2126c20d14aa0a24200420d91b6250410682c50cee334a106c92f05b225dc2ef86030a5a00fc023897112d2130426783750aa2083c1db83cb0172256c22488da833f08bc665819f156224241068ae7134e081e1618ca90036081c194420d8bbe269c0478ae2833f08bc66588f109de23c41178ccb0802287c053822f19962784507821f06ea094c30190bd086600fc2c582f50a5a193c32a86990d9634940cf820d054a011c7a684c109da15441db8390808f0bdc01f90bd0866011a0a2c0b311e209340a28a2a878302a441490a50b1606ac2f98513042243540e481050102) (ReplayFast.packedGroup 6 0x117219ac2e10df61bf477f86511de205c47798da301fe03ec1a44007800e0cd41b9800705920b8481a8eff1de205c41d1815b0b8e117437e86510062025c47043739042001c19a845d0dfa1944781891305aa059c7498e6f0ac22c141b982d71c6e2bcc1738d45012e3b3a1b9c79303b62a4219ac9b1066a117446482c90dfa0dcc3288f0305ae059c67981db13290dce16486fd0e0a3c0c35587f70932158471b89ae866b0b241d189b886670b5c170845d0b26155437e427ba06a0e8c77f8ef102e203be863809780ae025c0b24007800e03bc1998b0b16520b8413d81f9165d09ee170883102b6117468a8d450df61bf40898057022e047c374865115f6088c14682f304f62c8405e8335079a24847798da306db00cc2b843358b1610241d283af07560c7434f8b17079637642fa8dca86670ccc1708335146e07e451e433586660b846a281ef146e047c5174333960e40d477f8efb08d6385457981ef161903be4d889bf137603bc22e81f90e0a270435581ef135e077c46440ef85ba16ac0f789ae800f0ffc4be80ef16160b8449082c70b26117468a8d4505121bec37e805715f619441838ef31b462cbc07480330122104400381f481df0a9c0ad833305c2117468a8d450df61bf438280571df6194436486ab066a0db451e85c9082203bc1b9850902ee0b64093891b12220a340c78ee303e6245c04e8073123204d4231891486db0a9c0bb845d0e0a1aac19a86fd0ca21bec77d8d1505c2351402b815b07fe0db42e4841101de23841b9c2c71de6368c35080e900660244003436d9532248c41b832916490cd686681df12450cce153817705b2049c1ff8821160a2c3422e82ef219a3b3c6a286fb0dfa2bcc02b86510d920a340c7891306522a442848ee303e62c0404e8073160604d42318afe86530b446f8809f0373059401981b8800f138c0034323875a42fa174c47918f10ad630186de85630bf422e42a392a623f42db894c8223044481742698b1e11ba130c94b077a251a12dc57916e109662b488ee847f3c0c32882d50476183c2ed809d01ee13b41ce422785b2089a11ece1f03bd08e610b8902805b0f1c01642278afa2a4a103c6511e0606546794201842e2a8a0fcc58f010d07561e481b7816a130a0cfc5a50b3e020c1cc419d85d6402a0c2c5c705fe00240ea888c825311441bd402b8252041c015417b879216220b9c125197105a6276826e827713b4344411b8546400a08ccdfb1ca5031e6008eb4816700ec13b407580ea142405983c920a902ce03a80b30b92031c6d58119092e184c04e8d0302362ebc5df8b7913e22ee42c8837502762f1409385f7026a2e8c2318a350d8d04ee1e686b90819046e03a81191a06125c04e80c71b56184c05982e30236283c4f08a09142a0dd42c8836d2136286c3a381270d9217dc231813513f9046e03a80c70232184c3368497013a36ac059811b024e17dc09a82e302e6164423b816112c225bc4b4826912b504d604283cb0856123a08dc0b300ea031c08c86130cda340c6d5882d05c608044b0896f12e2199c4b44119823202cc12c8b08823304ec4c740c780ea142405985c902360ccc24b8185013a16fc6658d030232114c0638b4912a22de44f88591059a0ba410f813502c1031e03a85af0ac202cc06389e102d22742063c0b305c605cc06380b300ea16bc2b0816882e722344a041698586164411e8f372135046603a811b0b7e332c24b809d0666061408c816911b627444f08335142905a60598169018f031c497416981660b0c2f5847b128225bc2c8821f0ada321484d411b8236297409dc19f14ed04d60db8746823727c4504817b13a103ce2298640816703cc0598bcd00ea142416d8603026e04d42198453217a27c45bc8bb9177e2c240618173178a0a9c08a809d023325445bc8bbf199605a45a4411583e207cc25382ad0b6503ce03a80b3179a254402682f703de14243018bbf169204dc09a8e8f1fb6089c5e240b3816601d416d80f3016a143c79181fd143e2e5c5fd8b2d051225dc16381f881e702cc2e6807501e6045450f8bf5172e067c1448297092d045603a8603026e04d42b0843308a642f408a819f170e2fb406282b117e20a9c5ac411580ea180c09b82f70a1206744e880810a520ad2079c07511b625dc4b08603033e1ca409a40b380ea02cc07980b50a1e11a2079c07501e6046c1f68bf4816701d416d80b3022a046408dc19f131d04662df8074822b2fd402681ef08622d6203ac11905b201d40fe811515822b9c484811b156211dc4d3411b822a01d408c82d90a0e0f240fe8ae7121205646278ae115820b8c08d8ae315b60a3409689a7040e069c54b4115822a046416c8075152615d42bd8507189e0f244788159027627c45df82ef02362f145dc81a7161204c413a854d08aa130426284a1041e18f45bc413b91e20b4408a811900ea04ec11c823f02ae278211fc28d025a081c10b89bc847308e408a847714a908e608c8075051a04b4191820785b22a4c2ba857b0a0e04c427e827508a904ee478811900ea141c6278a85022a0b8c0ac80750792141c543811b86da0dcc6bc411582320b6403a80b383fa2a2a03ac0b3080204ec5bc89f1040e2f342c88baf0b920b9c0ad88790232254434282530c9e195432c8eff1df61b2c235816f188e17cc5e2811b022a))) (q (q (ReplayFast.packedGroup 6 0x1ee2e4803080cb01ec0328bc080f7117437e86511b8a03dc6f882d10df63bfc11782e11a2a164c77881d101720a0c02b807b052a05ac6488a8c82d73bec5cc903b03e901ee29684e50072083c15982a5091d019622e86fd0ca21bec77d8eff10f601945e782ef219a314c623903b0721019622e86fd0ca2094c5d883c910f6371407d80f71be2027c05186fb0dd2056c17a852d1776019411184ff051a2f1c1e684e5053a42fc0b5816d0226047482e827707d6162c2cf84cf0c4e1024041831d07420ea42a68ba500f6395c1b28edc82d705ac1d5840a89cb0a341118d451d9e044c05c905d00720a9468940658a5a0bd422e86fd0ca2094c5d883c91be202745bd82e71d9e02e4073820f029a019223fcfe11db211fc0b043dd82c2314c18a858b07b9138e22e86fd02b6171c16a83a3006203ba26ac223051a135226fc2e701dd136e7d384c59e0608fc2b084c489ab129c62144d393da16dc4cd44c59d2637dc46343fd85ce047c6a2401f841e007c2a841b587fa06d4262836e894f088c44484a70209123e610848f049d130e6c284da894f057c2f6448f9a62004c0da447d801e032a12dc2e704b510d6472828911cd0fee21983f684832ecc1208b70867304bc5d9413f8ba20bd434382d7016a04fc6158338827f0b5c0e080b5015e08740f984f7027e009a133c411010e3b3c6558d44840714b422884571f0216742d1808308fa099c2bf8f50838f24d46e28aac82c7431c0b140af838e03341bf80af013504fe067813e80cb036406f880900ca080c698863a821311441ed810907f50e562288c1d1cca0e541ec8082868710d470c419398ae064c1a1448d8356402213ac3c905b2141c549857b0aea04c413a820f0a9a1314040421d83820b5c10e44858a52136a23fc8e9012d11c630589f4878b02d41e2444ba19a24ea1f6d0cd11f50f964b290cd12710d460448350861f288486689e2831f0ef42454067831e0864033830f13190d7623f8972861f13ac53e4067831e019c53a427b91be0e3446a419b861e2eea0c7c35d031e08640cd83ed04f6112a199cb9108ee301213dc4eb06660c1c13d433388ba1c14355833312760f944b543338666077c5c6444b89d6085c56e844b1c720c1c56f444b88ba1c1410b86ab0c0d0fb615384eb04f70bac1218a8283370d740c7821900ce066c13d8219206a3bfc7c983c3842e2b3213dc2d70b2e0bac767845d0612030c37e828317d2112c4af419b854e0bac767845d01861bec0cb8bea831f019c0c7835d0432066c10c827b09d60f7c175894b10de03ba187c94b004a2aea13dc4eb02ee2eea0cdc17707be0bac5d8886b129203be16a8ecf01de35120c7c06704320d740c785c705d6056c7678d4508ba030c37e865112960b542738031012d063e18783c3031e117437d8eff1f262eea0c7c509054e0bac76780c3176a117437e86510df63bec77f82eb1d9e030c05d82d7129621bc5de84a904f60a340c78643033607ca1e1c2eb1d9e117406186fd0ca21602187cbb1054e0c3a1aec21900ce0f0c23883ed090a123471c82c905be0d2446f830706ba2332246c217059238e44d583071332126435486dd0b891216033821907861214087842908e20b7c4698e39141a0c1c4ed828909360c62242c47105be123424243498b260a0c1a4448d9c72123450c84e711bd1236183848d09ce137c4ef448d91ae148446a4485940a38e46958a0d0512134a23dc217133d11c61f68a0b11ba0b7c2388a21071a2842238c30709be278a1f6c2a708ba1bec77d89931bfe26221e1c06713d208641f689f307860f7c4f988cf05aa05642e389eb06ea05d412386c50dfa194478181670a4605921e1c3c3119d0fb64f482a713ea06de24689ea80cf0fb4033821908e206dc23d447f9c7225d223dc47b05d63b3c26e821701860a0c56c834912cd11ee175859917f106de1e482d903fa06da238c3ed00ce086417586251d9d11be20f8ba48893069c5ce43ed8432019c1f6844903aa11541eb84510852345422e80c30dfa085c481825515b9115668a845d042e030c37e8add0b962b5a224c2a7079206de0db8413842e345406182eb04862b7a1f6c0670432104c1f684d5079206dc21d840d0546069c05b83a3179d0fb61758227087611747678d450df61bf405f80c302263bec328886f177a397c0b084a90b16252c146832920fe0fb455d443b976a069c5e1441380ce0864153841303aa0f7c218c2eb1d9e11746a280c30dfa252c5dd886f0ca202dc04b4413854e07541c2840d97762ed42db8aba87db0ab41508ee280cf08644c6806707da0f240db83c1081a085c18389aa881b353416f8309042e3462200c3bd1cc50fb603389f3119e0f0c1eb842908a209547d343c385aa0e8c4f6406780ce0a9c1e48993036e0f0616f84110a36085c4d04067854e27d403382a713ea146c4f543a59296069c4aa427b814a03fc0b14219800e2bac4d682e104f6073440f890f058e117468a8d450dfa19440b38165012200cc1a68681043106e616382e108ba0cd468a83091a8a1bf406080bd051219440dc816684f7001c13d8aea8723015c194427b800e2a3c48782d1135a207c170839104f62bc21c8c007121e2a3c22e86fd0ca2094c6f88aed06f70274238437385c2117468a85931a8a1bf402b82890ca20ca21a4c2d70a2e) (ReplayFast.packedGroup 6 0x2241f34225845e0364146803f001a007c04183df085a117468a80df003a1bec05c84d519220a9401c8a8c81b3007c04182c705c208bc01f815b07be036412e83df045e08fc12086a504c6089206cc03f0106036400f8227056a0b8422e85931a8a09a437e825f0ca2094c527425d8b8e0bfc33c80ee81bf0b8422e8d151a8a1bf405c80570ca23bcc6d1825301d200cc04e809f0206039c31f83c9114a109a00fc083007e007c19440d981060b1c117803f07be10a409381770136036406f824185c208fc35286a70d523bfc32886dd1de205c47798da304a6117c05c805701d20274051809f076e040c073863f011202142138027015e229211fc1df14ad0366117803f0852020c16383df1d823bc411f80d904fd08fe117803f010605dc1ef8323021e2acc56e847702ea2ba41018ad2810700fc1208223001a0a34444808311fa254c169845d0dfa3c0c3728f210bb625242b084ed07920426084826e810700fc120800d016e08fc041845d007e003405b829481070034178828d0446117437d86fd192219445e7816704a602745d883c9033e0aa46b382790d2606ac041423f807e090400680b701360a34111810f15862afc13a845d0df61bf455d86cf0ca23c0c0908f21054a158401c823f07f202e455c842d0c56096e18e84c8848300fc087824111fa0974214817712a6117437d86fd03d23c0c4aa86e504062522120c03f04b602a4120836508ba0bf40544241844e0ad422e86fb0dfa3bec328825304822eb212dc22f007e043c21483d702ee0ddc1bd8025066a096c22e42778e6a1cfc77f862104ed096e05b83df04b61bea1bdc1770852043c22e86fb0dfa07a43288bcf04a6080c5d8437787be2ab440084df1585096e37e825b06e719440e94365978e0ff45bd433585de0b9c5be820316e1096e37d86fd1dfe3c0c12a816f08a2096a06fc0d901bd0ca611783df08ba0c8e6a686fb0dfa3bfc3288ef1145a09fe17081d32069097649a83fd129d06960b8816f00ae03a4081863f084e213408f887481bf0b8417f81d304b9036608786590e82126c3fb409b824e10a40878223051a0bc4444812d094213f41fc81550b4215fc06f808901b206940228027042213a404d427782de074e77f85c702b605c433c809681532ab41fe8abe80f70ff45be406589522ef201fc06500f600fc46380a9034326ac0f7818b933605e64cc8d190c6102a603d803f00ca266c17190cd03f226640d089a4807f01ec032801f031624342ef81ef120e0ff447d401f85b2117437d8eff015214b430185df03de011c01f84c1099e007c13f40a988ba1c1435586fd0ca21bec77f822f05b2074c13a82e1058e34547788ef31b461cb40698057022603dc074803301220a0c0bc80a903f22ad213acac5157e0bbc0fc41d388ba1c1435586fd0ca21bec77f822f07fe06846f482e1058e34547788ef31b461cb4069805701d200cc0488178831701ec177808703f20fb42c584a1120d05e6091864b07d605e40fa881a80f701ec462807b00ca003c065c0cb02d6062c0d0845d0dfa19441298609141a07e450341a185b20a342e784a7052615d41118a95205e2224178812d09fa11f20c5c2d10316117437e865104a6055c4ed418b89a227940d08a0c82d7141c22e86fd0ca237c404e846881970b4416c81fd03de117437e87050ca21aac129849913b5003e0b589f508ba1bf4328825313d2141c1e4800f219a275a007c2d90b9e088c14682f11112129c149902f152a15d400780cb026206ac13c84c10a9905ae16c81fd0297062c4f440c588ba018437d89750296251203dc07b018a0b84162806505b208bc22e8d150612351437d86fd01720a0c02b86c903fe09d447a84af192224e40fc81f503a2074c1cf844a818b01944a6816b0bbe07bc4a780c5126901ee03d827700ca0b8416882d9045e117468a83091a8a1bec37e80b900ae3bec32881ff1be2094c0e8827517de42740fa426988ba345403086fb0dfa02e477f865104a609a42358bf284ef01ec03281f704ee00c62e482e105a2056c22e8d150822351437d86fd095e015c328803106520c8c19a427785c20b4416c845d1a2a0c246a286fd01720a0c08986511b8a094c07b81ff05121fc41b983ff04d202a611182f1052602a4246827684d309d45c441ff8a5a180c0ff8e1a80f7019403d836517860bbc0438d45219a162c08980a916e901ee1bb806506ca0bbc22e80871a8a1bec2c581131df602a413483ff1cbe01ea1bbc06506ca117437e86511be20dec19c436585b207f42ef81ef08ba1bf4328825316e218d45d6416b92aa0bbc04390cd1a8a162c49a8113015101ee22e86fd0ca20b440ad8ecf1a8a015c194807b11010196032816b1352231c16a83a313450d360ba890082d705ac032834d120a23f46a683a2869b08bc0fb825905aa0e8c55e427f8c522afa12cc2e105aa171c0ad845d1a2a351437e86511e0600c40b28167012e3c842ed833501fe024424883e3069a09fc38c837706ea13d20b5ca2d00cb01940b588d70b6e23720b5c16b00ca00941688259140a0f2422e829d8dfa19447818df11912176a12cc2d1074505ae4c8806580ca23cc22e86fd1e0609646fb406588ba1bf4781865105a205ac032401188ba1bf437d815b1a8a3b3c018869d00ae004214ac6fd0ca23c0c0b5c1950bb5)) (q (ReplayFast.packedGroup 6 0x340d588ce817f244c275894a812302440804031805202fc0c980310212072616381c4838f11b47c94109801a042455581c70432069c55141c7801a04240cacaab058e0b84006859308ba0a0c37d84af19222a6a084c00d021200f468a40318326065401840b7858e087c05b4195858e0b840ad800d0b26351422e828302261bec37e865102ca059c07b8233046a07440aa869d1efe347a018c193001a291400682c708ba085c01886fd0432194478181950bb6292c0948a48838b0b8419d41bb842e08620c9c45d0196036e170849c817f02fc0c980de817f02fc06d417782ea2352098c08d039637c205fc0df0262026a014c00d017e00a40bb811788ba1bf43288116835727140d0c4cb13d905de01488e6822f024455e810199022a72048c2531b8a2eac0808b4080c3397c49a4029817e045c170845d0e0a1aac707845d0dfa3c0c68a800d00520184048803d021300340fb812904b22aa2048c2c708ba1bf47818651042e094c0ca82190bb604a45ad4061801a24a447c86e5042e24c409482188053117437e86511a2a0b846a280570df6056c0068109058e164c0b28167082603a40198029012205dc3fd8aa115562a8c1f585c900c20dd432590bf038905de129803116b9045e06f8193017e036e06f8177001a117446386fd001e3c0c4648039022e036a0bbc1850996281422e87050cb2094c4d141298072045e15281fe817f003405f81170792117437d86fd1dfe194478184bf02ee04a41e4894d1296425c7c989531226141c301852d0a9d045e08b8495034106961798280834302fc08b81318262064e22e86fd0ca232044c5413187920034463845d0dfa1c1478186ab01b600bc10b850705ee180c18988cd1192154c24f8488822f0f2408b80cb801a238a05fc00d017e04c422e86fb0dfa3bfc77d8651097a064c06590b1188e0e9c4a58c811769064e77d8eff001a27148588c47074e2d0a098c0bf076e04c424a809b830a026c0c5c4cb1431061616188df05c60cea098c0df022e0426170800d11f224cc22e82c5095e090c18481090df5045e22e86fd0ca204c205fc4610dfa194408b80bf11ce320452d41298252119a05fc4610e0a1aac25b84610e0a1aac37e80bf1189045e00684610dfa19441e4811702ef249c54e81291be1045e23086fd0ca2037c08b81319b4604a604e814f01cd045e17084610df6003447c8933058a085c18484af021308641418c911249037e006897e8197233c64089ec818b072c6d140bf8ca2056464084671c0e268c02d8a1881771144227837f0251016e16585c905c61d1402d40b7850a061204dc2e301070a2c2c9403f877601e200fc94f123a085c483401b8c1a245a008c2b5054e10ba007c6fd0ca2085c6b9400d803e08bc007800d00360044087800708ba1bf43288f03042e27cc4678d6f05a61e4c6fb816713d213b42b0809d0739007e00d897a801b007c008822f001a006c0078067000e117437d8efb0c22085c15a89f4803f0044006801b0316231a00dc22f001e019c22e86fd0ca2001c1758d45022e1bec76780bf0176030c00d801107be007c175822f120602dc0e9816502ce205c1b6401f842e10c200dc22f00220034007800705d60f7c03383ff1d9e11746a280bb0df61bf408f8eff0ca2006c10b8935038e37c405181a480230044117800f000e007c4678217118d007e117800f0022001c1758ecf0186007c10b894a803f08bc0078011000e0bac76780c312050046117800f000e004422e86fd1e06007c01f821709a627ca01fc9a91cde268a00fc22f001e019c008845d0dfa194400382d9003e094c10b847103fa27a200fc22f001e019c22e86fb1df6001c40781a080230044117800f000e0bac76780c308aa1032008c01f04ae006c168822f001e001c0dd82eb00ce3b3c22e8d45018602ec37e81170ca237c410b80a303de2ef42e480870b2a004200fc01b045e003c00382eb00ce3b3c6a280c3023e085c5b9401b845e003c003806707fe006c0f7841304e9006e117800f00ce001c1758d45023e3b3c0618aae801f006c01f800f003e231c162808311ba235403b88d30792117437e87051e061aac79085db0932158427688cd04460a344448108810700344668157056a237a00fc03f0106007c00d8991004a136c4c34083803e003c1638159007e006c4d4878d0b8e38e44d589a102f2088c146809b134a117437d86fd0d9e19447818121098a3c84152899f0ac60dd47ca803907a602e419084c8803f006c007803f001a032c0bc400f8036266c46782d1001e27cc14a845c801f003c467401b807e020c00f801b018a0a3406f810f05c20b1481a8eff02e202e471c845d0dfa3c0c47a8f210072158430b40df801a23ca062c083003e031447982e1086a137206cc94307fa25ca062c0830036007c01f8177056a0b1417083091a8a031412f88e48037007c04182e1007e043c00d890b206a38e477f890d02e20bd429680b9041e084415982a50392036447d828d0356064c61040d9807e007c041801b121638e448689031a9a40d477f8ef1021e126408f86a9120e1b74101834c80371b7c627800d056a14dc47d801b1219007e04182e1045e00fc0ad83df058e007c12e80d904460a3444482f1007e003400f8083021e08941fc857f0aee04c417d82e107be08bc6a280df0226) (ReplayFast.packedGroup 6 0x194486b8c531be2155c20280f101460e4a0b5c19b175104c61db80ef0b0e193c098414b86722ecc1818bbc81eb025400d8019004225244aa894b05de17240ad83df02ea0eec1ba86fb1a4e01e43628eff1df603042ab8c53080a03c41ad864b1cbe048a04ac01b0032233c043c14b1335006e00c80210036021c04a83c901ea116c00f8bbb1616069c5e740f5879202bc014842907ae04bc168813d01ea13b4283860502d608145dd416b877a3b7a09ec44915fd04be54881a7157503d622e86fb0dfa068c328813d0d2503161de8004805302bc177845d0df63bfc77d903b005102be5868ba7017e2ef204ac0210032006c04383a51225021e22888cf13ea26c417681f913de10a41eb89eb1bfe063c3a389e704aa02544f9401b80320084057801b007a03145628abb05de09d4214812f156e0ef46a480871bd2044c2c586f704cd03161e4800d018a001407a816b08b62eec5e7845d01de1bea0b5c08305de05ac4378bbb03f203f663880fc82d70ef40778ba50e6a176207ac3c9003e020c17780f503f210448668d45010e2edc2898b730226162c11b40f585de0b441de81f9174210a4077864f1be2059404e80f71f9d03be77f8efb06f9031605783df10722d345a182ef03f22d1c214812f167e0ef40778d49082243340438ecf1696044c28983af1662162c20b8ecc81072e9c1de8bbc800b003422f86fd0ca237c404e81d7000900f600c88e6803f0f24046842d06561144283836b0499006e01083c90032003446789c5133627ac0b589f308b617644f3873f0dba107a00cc01f003203d400d803d05c2020c0fa403d807a05dc56680bf1f262b1c32e808d079603120bbc217007b0b84101401b81ea00f400c801f004218b400d84eb0471006e006801b11ee117c861870512421aac026854681eb006400f80f502ee00340d582df042e265c4d0849d02e906ae4ca815f136d05de00f801903c103d646388d3014f23240078176807b006400f803d011a16ac05380f5058e06ec0d581f5801a08642758200837706ec16385ab035506ee0068219042e2a8207ac00d01e9029e2d5800d044a06ec0f08195093a029c0ba89a083c311ec4da41bb91a609ec4644193932a26ac1c689a0807b00642d5801f044e00f40c9849d08be05d41df825d1621064e0c2819307862c6a0c9c0bf077a38ac58f4185961e2f5c0d38bd081eb090c24a80db8432069c4954019803e0084006819302520b3c296820f01b6023421683cb01ce0064864832f0369036e1ef8129037606140f082e10a5a0bd486a80db08be0edc07a86510d4e383a0f0c2e1001a07840fa845f02ea0efc5a841f5801a1bec37e8eff0ca23bc4129827f155107865ad884101dd06160068185038a170c0ba86fd0ca23c0c12985d9135107164fb8a0b01c207820ddc129001a07fc0e281ba83a3258c71c89648393231c46988d500ee23720c2c185119506560ca8da30ca21a9c37e81a5039205d46618a128393182470741a5939205d44e541959196234c46f81d111a9064e00f81a5032607240ca41d18b6a330a0cac00d032a0b1c1708d1508ba164c6a286fb0dfa015c3288da304a607445ae81f903e9064e00f8193034906ee00688f9125224ac03b8930834b016c05d40e1877e03820c2c997139200944e9405b801a117437e87050ca21aac065805b01b103861de8a0281b3330c4d5405b8ca2368c779815904a6016c50640cb932e094c4e440bb801a0614465401f804200341e4801f08460b3c0658d1703fa023421680bb046a43241b8836906560e5403884d90ac20c142c1855b07b23d6c07b81a501b200b47798f1b047d03660dd80d9051603820ddc00d037623e20fecd1703fa072401e423381ae2c5a01ec219001a345410b803c83fb003412081c5043202fc49540cb801a00841e4801f08460b3c057823303fa032a11ac08d085a02ec20c8368819707140654233879202bc21181fd03ff232c1c388dc803f07fc119801f082608d212ec217159108d62d582038106086200fc23303fe00841018243046a086406b80931242025400f4203848608d41018914846b08d412142038432080c48c4243921a085c491424191fe085c48a4235834e08e2119c1ff1a2d089e112861b044e08cc1e089948467080c10b89b6844f26cc10b899c844b00340dd8996843f085c46441ff8792008405781fd0042064c0ff4203877a38aa0ffc0af0792074c0fed0c701eb3bcc6d180f7013a039c04280890272009c08383db01ea0aac1598c0c83a7235446f800d119602bc7158093077a23644688429025d0476060811d02d9057e1818252817702341e383690ba20f5c22b812f065a057c05d41ab85160c42097c08d078e30dc1b4832d0219031632880c4800b00147bf80e6821310b41f740bf85d6030c1de8d26812305d41be8bb280632d040ba8b428053109458340218062296c018810108ba1bf4328800d004202444a480bf00620084006810108ba1bf4328809112923c0c29a86fb1df63bfc0148129025e0bbc6238c532162021c18a811300ae162c25985c90ee21bf436486fb02b6252c1ba83bb017a145485f86c5129e0f441e78421061a3ff41c7808d0796072a010c03108ba1bf4328800d11ce320454e8df1013a00341e4817b00622a7422e86fd0ca200a40738021011a12ec1de8b428203)))) (q (q (q (ReplayFast.packedGroup 6 0x85449e40cb8dce1bea054c3bf08b21bec00e8005042a02a405d86e71c7225e205dc8cd119602de14680368153084c47940a38a1203ca04fc0a9013e245c4b2818f12bd027e05480a31226027c4aa40a381520efc05182191c56248a05ac92320762472054c91512b223442758956814723b405f88c4813f063c4a540838a16060c04180b520ad021e46580db1265018e18d841c8007174417a807b0d0e018c2f284ed0a1a05140018f0c80d310fc03440478c06011a041c1d502f5010e170804280f702c410e406d84322bba035c1cd0009019e1178066800f08bc0034069886e078a02ac05506a5016e46e88cb04262352027c06b036900c666290348057128c2c1402180f62f2200fc2df137d006e50583bb1421003e1c389cc801b39e44e9400b85c60c22002c01b0042003c006800502d603d437e803102ea0e1c5d8400580560084007801b010e007c00280b9001601340548ecf08ba0b9c37e8d5716e100ae010800f0036021c00280b91b12052a00fc01b0042003c00681168037016c010800f000a0f24015801f014600340028021001e016c015801f059e0f2405c80cd019e0434034801b009e117479486fc809f013c00680050042003c02d802b003e21ec5dd8ac301720f2416780cf019a11bc5d28ecf02da1bf41de82e70ca22dec28e816507aa0254019809f01d22f1c7b68027023a0c7404481871c9501a65a18b4b08b62cfc1de841f1a4e1bf41738f031662176c04a8168809f0014010805b0172013c0218ece809f00340028021001e016c015801f059e0f2405c80cf1b122f3c22d8083016e117c04a86fd0dae09ba00fc3c90172007c21180bb0772033c034806d015e00a476c8429009d02ee04a8d89016f020c2818b7c81372d348668b30805700140158021001e026c1c380a789962f0204dc00f0042003454e82b11695023e5e78bc3197a2d3203bc4cb1785016e010800f000a00344e2899b13d6040416683c9005627cc22d89e7077a0a7422f404b938a27b465e89f280870bbc1758b0c807b08646408b04801f008446788fd000a02e40078949007a010c4a583bb09d6349c48982e703ca24d2021c95300ee05aa01ec02112aa008446782ef001e252400280b912960eec693400f80420034002802b12a6249c0078021000a00ac46780b9007a3484489403d819a033c151810d003730dc00d4021800a0084017c0b91a29008601e8021005e0894021899f132a0b7c0c984cb0c6e268c4d4804d02f1010e01e8021005e078410b81aa805f012c02d899f134205d438286ab005e010c4cc81e5011d016e025805b0136261c01289908137079404d82dd050a164a04dc9db02be2772025c00d01963d0c0d2402b8792141c06a83988043345c1e4803d000a0034015852d0042012c4cb808f870e26a2025c3c90a5a00840ac804b011e1a9c35486511e061b747798da3190203dc04e815d0136042416e80b71422107c4ff408f879214b4010804b005e023c7d3809b88a219447818da3013a026c0cf82a9087e0e5a04dc5d913c5023e7d386511902081c50b404b858e00344e589d30746273422d89c7083e1bf43288f031b4632246794043801a03644cb402b819e033406f8043001a023c086809b00560254013808902f6012a04dc4d11c1d02560928106811f330c0c5403d807a001404780b905c205c477f86fb0d4a003404a81751c1e24aa04ac00d1c1e24a2047c03d118e234c05d80a711a6003446588d502ea072438281e50d56178201ec005007a02e417081711dfe1a940068e0f11c500f6463803d043e0f24006852d004207fa01ec8c7043e003446581d30135008628386030a9d006e046820c8033193c32880ef20210016002801b0032008401e80950252023c0b5817702622ae2047c00d00160134054817716862edc0478b7282ef117437d86fd1dfe19447c982531601051e5a084eb043104c62758a90825f2ec42758b0a8253025401e801b0032003409482cf02d604bc37e80f59e0603d454e85d9158504be018845f02ea0edc2c38bb1011a1764073873f013a05fa07ac6511e06094c5a085d91761025601e80050036006401083c908460254051c00d01462d0c1c38bba81470f7c051845b070a2c2a051c0c501ea028c57f8f930cb6176207ac431043103165dd8b0b017e2e9204ac02100360f24211803d00320034296820f046a025454e8abb15862adc051c56b08010256010801b079214b41078235084600f400c8095070e006401e83c90042006c211852d041e08d404a800d059e2d0c59f8295083d02565dd80c51749003e1308146800b0064467899b003600844f58095001e0f2421189f308b6001204ac9eb133614b4094820f13e600944f483c9046a001600283bd13cd006e00c801b012a052c007812f014603d45818ba90cca160207ac1a702be2c02051c91312920ecc4a5400f933626c44f489eb001e05d204ac0f5012a056c00d801900420f7c006814b0b920bbc09880a310022ae454e817507760dd416681f90df61bf469380790d8a3bfc32880c1017a1634629816501e20c9a098c0950032006c0a582ef00422ea42c0864f0ca207e477d86fd176e42c4032845f08520f5c0d1851305e20edc2c390d5011a039c219843881470b4417785c902b604c422f8d2700f2110c37d86fd018202f41d68eff0cf2) (ReplayFast.packedGroup 6 0x1364e3838713fd0046026800b000e004402a407f86e61a9a02ac05504320bac27182eb0b322f7202ac2cd00aa0bac19d805b870e2e9202ac23315fd00460148005009a002c00382db0c060a6c2f3845300aa016c265821900220bac5998593167d016e5ec8b1309d62f4a02ac6030536114c219813705ee142416d81ef1fb604540c8849f0735013600280070016013402a8219138e279c03c89fe80ab013400389e71366016c4ff404d800e00a40058005053626cc22989fb099600444e34007809a00a4003800b08ba1bf478186fb0d9e3bfc00281c103b200e402380b91a2a05c417380551e3e2d0c59883d501062d1c12d8b4080ab070401c80b917762dec1ea8083178e096c5d8405393e608f44f1404d8052001400381c10016076401c80b9009a27144e5841f0df61c1436786ab03be270c1ea8083139e096c4e4404d870e002c16680050052001c0ec8047038200e405c89f314220a2c20f83090df60b7436789e307aa020c50e825b0389011e16d85090c061444023401183de0042003c029001600140268055045e019c003801100fe0ff405f82eb00a501fe00580051322260c03cc2df0691004628482f70c0604dc0088081013e06c429485b080ab0134014800b00aa029403c807f04322cc45a582e509c501fe22e86fd1e0601fa052c02900aa013405289f3138a084c4f540a58016029410c89c313a60b9414484dc814b007c20f8a11099a18da02ac00500160b6c2848603053604dc2f3843308a6045404e805508ba1bf43288da308ce021e0a38b4280ab038423086fd0ca2368c25f404d80520014005804d000e07bc146845d0dfa1a344c880bf1501013601480050016013404381d500a9021e0028029009a002c22e86fd1e0601e4043821916960bac2714087801601fe78f80c480f3002c22e87050d560b1c40582e10516086427180bf16c1015602a89f3070e271202ac055077e16b44e4808714150156163815908c21bf437f87050ca23c0c36186ab1de6059c019801f04321e644e489d3001a0b7c05085c70f263a4c4e682f907160e0c19785bd139e01541e98f94803f1c1435586fd1e063c7c00f8e0e809b0b6c2848603053604dc02685111d1e10cc08a842f1fce038c739405389c62e3201ecc750c0100a6014803d03ee002c035807900a62e9c5008be701ae0962029c053219a01fa045c2d508fd01fe5c18e3916dd014e00280530dce40d203cc029000a00f40e0800b092e16fc0f5809d00f22e9c5008b8505c20fca03cc08b00fe029423b85910b0e01e2052cb6f16fe00646d1407f93ce0d544ec405393ce38e44ff403d805200f45d38a0116320fa45ef403d8052001400581d51e7200f409e818503f2019c029821907662d42029c47703f20b1c2e481590516330c446807d0532348c35280a1014a03e402b902d0cf2120201ec9e713f226cc1c689f6805300140148083000a00a4005845d0df61bf477d86510d9200f4005800508ba01fc38286ab0dfa194400e806b00a602bc05d8b4d0d622f3a05dc1f71b46077c12c809d173218645b640af94421ac44ea40538016001422e807f0df63bec77f81f7219a02bc373831505de38547fe84e30926218c5ca81b9066610a402940af88ba1bec77d86fd000a038405789f30d622712057d09d1cce38e450e858b13a61284187407f8e0a1aac37e8f030df6002c78f807f179e12dc510407f800a330c06586e713e500f628484970b7e02742338da301360194627803d219a2ecc2318bc2807b2dd42318b70805300a410c803d132602fc541403d88ba1bec77d8219031e203c0338197139500a600281d5001600a422e86fd0e0a3c0c3558f1f007a03144f94029801600a422e86fb0e0a3bec355803d017500a616683bf08be1bf43288167014a028422f87050d5600a401e80af13e900f62d58e0e80530b3422f86fd0ca2059407b87050d561bec77d8eff198600a424589eb10de190a014c9b1007a01fc01440cb9986124a05dc62f1765016e16f808680170014005805b119e252c22e86fb0dfa3bfc7818f93122607040ec8039124e03542ec849712a5021e7078f0b0bb1016e005800500b60f2c05480870382076401c80b91a2a07fa054c2db0a120bdc301829b0bc6153c2a98433093e14a4040804518ce156415685fc80b7002c002808703b2070401c80d5092e00bc02d88d0810f231404382e11d9e030c476409f85b6142430185e30aa6153c24f8484810f125410c4061877605d469386fd01721b2425880e680170014005894b12aa233c0d38913206a3bec3738060801723d4002809f0016032c04381c105c20f2c04681f901760b5c03d8ee30152036409385e501ce04d403940d992ce0d741dd85bf088e01e205dce3905c224ac49880bb0b7e0eec2b289248197237c46582e303f238e403388d911ba02d609381350bed002e14582c3048a002c46f409f800a02d404f80bb0106074205dc1c103d602a204fc3810176027c4ae40bb8702001405d80b508ba433437d86e7013e24da05ac0bb010f0b8481a80b507fe019c24a8086816b3bfc77d80b5037e129205dc01d000a234446a88df077a118471586fb1df637fc72f80bb119102a60e885bf07c9027e04f88f5077e001405488d5042a1164065893a81530efc00281c10152125c2df80a3013a116437e86c908c6)) (q (ReplayFast.packedGroup 6 0x2cb2025c00115cd011e0008bda808700045ea403f80022d4a01ec001162900de0008aca80631d34331874b0c3e030c28d819d00c60ed2017c5d30baa0112016c001003625440008b0913e200045dc8b4900ea11045e54029875a1b12011c0010b9a18da00dc00100ea006c0108023004f000403a8a88804700041458f1f0e821aac396898e80430004478401f8002193431b401b800227445b4892f05c2003400ccd2b002b0b84163872d053201fc35240138232004c76d834b1d8d004e1a78dae802300042c28c011dc9003e0008585018d003600081af14b9002e0008ba305162d4a003c00118c500160008bfa800704cc15e80b680030004008800d000a004c00780030382001c046852d079600e415d80b9009e10b42158ecf06ca0a4417383a316e90006008800f000a00340058001000e0f2c00a84b508ba1bf47818e93014e2d2a008c0190016001c0468003000a003417083170512007c009800f03b214b41e5801105762cdc215804e8033002c003808d0006001400682e1062e0a0c1c480228027004c007800b0006001400681c1000e006400d82d71dc6009c0328021179e00f45d9402185de07e472f8020804f1d1c3a68c750dba2ec40ba8bba80432dec5b88b77048e10ac0f4401b801e004c00c8005000e0f2c001800b011a075400d8b4110722cc45a18b4b169a16441dd805f0115006e00d82ef00863c7c5bd8bb11776164401f401b979e2df478f82e7008500660058003000e023417083170512295c71c8a588027003c0058003000a00340e08007011a0bc4000801300320f2c00a40198062023a00ac2f10382023404a801500b5004e00f8a4b1c722922007c005000e009c009800f000a00340e081eb0016000c003808d0796125c2df809d0036006401480b5219a0082014c15916fa2dcc5b88b750b920bbc1ba80611f2a0f840b1401985c20c5c6d1828914a2006452c401b81360b8418b8da305122cf400c8b34801f002c0018007011a132c00f80130016000c03b800d000a125c04e8bb50032119a001c983001e0014006800b058e00b40018029008e0b5c09f8001005e077c3538c750036014a017c9df13c6277429089da8053000c005800f000a003401482d70096000616b81c1051a00dc000833700a1000e005800f000a00340e081eb005e05f400181a501a6270a017c00b000a00342df84d1092e354414b402d801e00140068007001610b4009804d005e07644e989c3005a077c7c681a4805f002c002802f13a6117437e86511e0612b4779404d8016001401482d7005e012e02581df13ca38e44f1404b8d4a1a9c77d8c75015e397c4f1402f80f6025414685e500a200da007c00b045e003c017804b001e27ac005802f13e63c7c39f86dd000e10b4016817513d100be007800b0342004e002800d0382028a007c00d000a00bc009800b099608bc0e08007011a14b41e5803905760134027842d001d013e0e0804f007101361e58015001d00be009800b099608bc01780550099016e073820b035201ca02ac005001a001c04683cb03aa065400a81ca809b0b3426886371442055c4f1402f943238e450b4015819e0334046842d021a43241fc8371025a092418284aa802700140038027045e001400681c103d6125c04e819480230ff42718b3a801b00340098219000a0044003808d079602a4175800b08ba138c76786fd0172030c32880e71b4e2eea006c983005e001c008801304320054006404793a60e8c4e6400d80160b1c002845d0dfa3c0c006807913210036006800e802b002c1638005078a005403389cf034a0cbc382832513850056002821905be0f2c046800b07fe11742c986fd050619446d18ef3013a03dc61580e706c2073c00a809906ae25fa017c00700220014013c3cb0151004e00380110026002c0468005079602a400f802705d60f140178f1f00871cd439f8eff0c4205c40ee8466805f04bc5dd402780160234002801f078a2c2c58180271601007e1708046802700140088007079602a40058013078a007c4f989eb13d2009e28f8f1e803f0b7c00f8637142205d45054013801600141e28012801f003c50b4013936226dc4da801f02e900460088013004e010c002802f0432002c02684e31d9e030c5fe404d843207e471c81a700ce2d82013c0130022010c0058007000a023402381d5009a009c5868bb309d62ef2013c027034e21bc07e8bba804f208407e8b0a8027004c0088005004e00be026806703aa021a013c01304320044021802700ce07e476780c31505009e00380110026086400583cb011a009c04e802f01cd009e6d1864f0cca3bfc2dd40138016001c04680110086011c265804d002610ec5824013800a001c11781d50016114c2d78013013a02c405684670c9e194477f8efb0dfa117c01380911779009e3278efb00322edc0328161012a162c09580268027142416d83cb011a07cc0f880e7038603440099060809b010c0fc8ecf161a030c5de404785160c5a014c9d31c722752008c011005208644fa89c505da07e40334029800a00442d5802900ce07e44c940298432272c4ea81d5071a2722008c00503aa00444fa89b1036e27a2008c00b059a0a2c2d58308800f001c0028011005207040fb800b00d6076401c80470172013402a8b3f04b22d5202ac005008e0b3402d82e10d15) (ReplayFast.packedGroup 6 0x41e200cc0e5079600cc7fe85390a8a141427d801700460adc034843d0866050c00c406d9d623aac04b8eac806703940b1809b079201dc033837500ea022c2e380a307960edc06e8021026202547c980c303ce197433086510d3e187c307823b076200cc07680a100da0fac0858673019238ca02bc12f0266032a00bc01f01c6005c02b80e501ba0f2c03d816301b63ff42a2807902a2006607c8018802f015c06e807500de058c054801680f30f2c06d8543007901be1e58ffd00ae039406e8075001a1814037828f04d63d74016406f8796006202bc0e501c60f2c29c853f00de01e47fe805702a2003400c407982c6007a037d057003d003e006800e80bb042403981a701f9006675680191d5500de032803701c1008e0008023012101662b4807880af14f4072803c8047009c010806f0002008c02b80cb00b22604094831880af049c16a80570ad230bc000810105ce175c09e817103b214b417a82fb01720d44737809f0e7e0f24310864901cd015e00083ff025215a402e83790cfe1cd408c807301f603fc77f817102de015c05e848280df008c000822f01ea03a40798289002901662b480f48047000401080590046020a02cc12b016a02ec0948d2a808f38f475380d11d5101060838ec4807700241c5888c801738fc755800b1d5d00e601c8081017e392201cce5100163af2012cec91dbe002c72e401f812a019c03f81a70135006605b8e3e802f007c0864001811e02ac00080750032095c0108077002e345c01c810d004a045a01cc2170072029c31b8f930cba03ac02c81fb018d005e03a808b011e02ac03a8021002e006a01ac1350631005e1798223051a00ec01a8f750b4a005a01ac28d05e601042d281ad02e600d2020c2f30cea005c83f403b85ae010200bc1890b3e088c1798191002e1494023403585ae0a3411185d1007606cc01a813708f2070c0378105022219c2055c075011e006c0ec815d0033023c01080750156006c117808b012a0b8400180188157075404780010702008416382571a2e040c01c80a7022e18dc7c9865d0ca23c0c075860f04763a4c2ed81bd09c200cc0558567098d040e0478217013503ae16a85c702b21944781829f0c1e08ec7498e6f006603ac081856302890456335872c820f396405b8ed281bf014c2cd8100815f01d434b40a98c0a0602052c65d1dfe1a34352863880f7088c16b8c2b038201ec82b82f1033207b2043c0a5015e037c0548407010d00ee179822300750076214801c81f3049404740db89723d72005c34b001503461a3800a817f0d1400540b78682002a04bc33f0015020619e800a80db0c7c0054069a176052a031c44d00d100be16a8096802f00bc00b4055827a032a00fc01f00d9011e22684728027004c1b8800a80870c74005403f86de18cc005403d9b9e002a01bc30b0015007622882d50ca23c0c12a81670f26111409d400b817e0074083828905ba002c01b807500aa0b2424c8d2b0d4a1a9c07c8eff0ca23c0c37280430792020418c80090476183c2b084ed013a03dc1a1904d0852018c06d401d80ea015406882e1003a00f40018d2b022a020200ec169001701d402a801d001600f4068808105c218dc01f82d7016e0494132400b808e01d402a82c905be002c0908107051205aa005c2df00ea0154164800b02d71d940684121808e01d402a828d05ae088c040812106b203420b4c217006d045631b8014818f0dd40f3406388d6034202fc07502b9007e02f801f00c5016e02d81151bfe014204fc09f018d058e0e080dd01c60cc425c820a807700ec6b5415f85d23fca0aec08b01320084012807682af022c33f802080231814008404f8b92171c0274083816a020c080828701d1003e302800e829708b415f407180e20a041188eb282230b5c0c68110829304a402f82eb0195051e1468f62826f09c485641138b1e02b617186f8807301d4056400380ea022c1788283000614b400d82fb0042025411181d91112026408282ff1dfe05c40b780b9022600e483f82a505722a540a4400385e20a0c09b8223004201fc04a86ef00060bfc04c41458c2a088204fc0c5014a00940414091813e008404a80910d06023a09fc085036504f602f8f9300d50006000864c826f00040d74075800201d209ac001180104ce0008d0e82630004681412f800233c2095c001199504a600085cc824b0004336411d80022e4a08cc00110bd045e0008a96822b00044de410d80022caa084c00115f1041e0008b80820300045bc40fd80022e5a07cc00117c103d60008a1481e700045c740e980022efa070c0011645037e0008ae281b700045f140d98002286a06ac0011789034e0008c0681a300044fe40cf80022782066c00113a1032e00089f0818f00045e540c580022eba05fc001174502ee0008b64816b00045a440b180022daa057c001156102b60008ae4815300044d340a780022b6a052c0011581028e00087e4813f0004543409b800228e204cc00114550256000898e8123000452a408f80022972045c0011511021e0008908810700044a840818002256a03fc001151501e60008a8480ef000453b407380022e2a035c0011771019e0008a7e80cb000458e40638002247a030c001164d017e0008b0880b70004507405580022f92029c001179901460008a1e809f0004604404d8002))) (q (q (ReplayFast.packedGroup 5 0x6c1178027059200840b280f704760274033813105e2417403d858b02a60a94108851300221a940034011859204cc03a804f1dfe3bec3748679090e05bc2f9802f01a60f340218408801f019c3278eff1f2619643a086510d4e009c1648efb001e01341b381610b723c82007c6510d4e001e0028133004e0b2400182f8800b009c010800f0022004c2438005000e3bfc0124013801e015c01380050022001c01080250032004c6258072804b193c39a82ff04761e4c04e84ed0256415c04c4019817a0304010815b059201d40278eff1df619e40b780131896058485885190a2a0eb436284050aae03c4091864b07d60d6c20d80ff0ade19fa009c28901f9001e008815b004e003c164805700ea013c009800700e603f408e829905f202b46198021080a1a940148114800f0b2414c811f01a6001c0564013801e004402b802705920be43528eff090e02e435386511df6001400b802104760274073808d029e0f7403f4011801e033c0288301004d0016013800f000a014418080ce800b003c0138011000a013410b804b0042071c7c980a501610046007802706020172007c1010196003c06a811f00ae05bc00780d501be014c02b8c28801f0ffc013802105aa032c0ad806b00a6040403a804f0c0a397c6078747016a3c0c73c8f2101d215842b1842907ae043c82683f7018a10cc1ba80191cee1a7c018821a8017005c0098e8f005601d4016800b029a0504007814d0526094416b84650806154a005c02d00263a3c0158011004a002c125840f0071004603a828d02a20042016c013085200b40a68024805b10a41eb802b025a00b4160814107f63d92016c42900260092005c00d0015004e009842900ea008c302401380260d8c0164013825a004c0a682c08027004c0968ffd0066046c255802b0a76150427f85e90c0900ce2d3802d80ea1812015c02b00ea00b42c283070c0900b603a832f0c0900ae016814d051a3a3c03a858502be0ba421480170aa200ac27c8273007e3a2423a822b05e23ff4038402d805a01d42c28d31025a005c01984a104fa04fc7fe803980720102019c0af04da128c2a9402d805a3ff409684291eca10cc21085a107ae00cc08783f4806701d4636800d00d900b6096822904fa16842d48429005a3d9421986571d1e005c01582231faa130c27c402b98da00ac2a9402d825a09f42d482af045210a4160815501ee0fc401685cf00c61052016c56102ad00660248e5e802f0f2402f80e301ba006400b802d0a5a036a016c01707960f24071801903e203940198ffd00d200f40a88021000201dc07c802d004e0524023868d0076197402a40698796) (ReplayFast.packedGroup 3 0x144c2a784ed00120082005c0750bd6181400685eb004e00141718017001604b421584d709b210842c585a1004201142f787471e061e4c276854f0a4e007a006c5eb000a0d7c00584d9004217ac002800b085604b403a800f07ae00341fa83f9028e3f5c255400d81ee043c006807c801f17ac0138005001610ac096800f02aa03dc02c867e801f01d42f58005004e0b8c141828d0069001e04a80270042001403382c90266003c11d8165013a03dc073814d011202340428139003608bc111800701660a841568153049e07cc771856109da177439a873d04ee3bfc36583df1f2600dc026806501de424a003c0050016)) (q (ReplayFast.packedGroup 2 0x74043400380ea17ac30280170016154c27685510a26009c164800505c6008400487930412000c795805a8017002c2f58005004e0b24171800d01b2024c089909d019a0a0c001874700421a3468b400d801617ac00282e3002e00340018067034e001c6528060801b17ac01382c900ea181417180171866) (q (ReplayFast.packedGroup 1 0x121a002c027000a008c1ef80f90042025406b80148013017c005801700460004094802701f20022005c00300fd002601082c9111a002417c81db0d4e) (ReplayFast.packedGroup 0 0x8f002e000c013800900420014000805101ae001c05880b9014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29814 : (runProg 6 (evenMask 217) (s29814,get4 s29814 0) p29814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h47 h60 h64 h72 h76 h80 h84 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s29814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4325 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1158 24),(R Z5276 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2203,(R Z5845 u112 112),Z2203,Z2203⟩,⟨Z3263,Z6664,Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4549 u96 96),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1412,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1412,Z1412⟩,⟨(R u113 Z2516 113),Z6078,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,Z7390,Z3545,Z3545⟩⟩,⟨⟨Z478,(R Z5093 u78 78),Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5533 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2771 120),(R Z6268 u44 44),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5196 u20 20) u79 79) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1924,(R Z5667 u112 112),Z1924,Z1924⟩,⟨(R Z2993 u124 124),(R (R Z6542 u44 44) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4377 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1278,(R Z5312 u79 79),Z1278,Z1278⟩,⟨Z2239,Z5962,Z2239,Z2239⟩,⟨Z3337,Z6692,Z3337,Z3337⟩⟩,⟨⟨Z256,(R Z4602 u112 112),Z256,Z256⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2552 113),(R Z6130 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,(R Z7614 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R Z533 u12 12),(R Z5113 u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1782,(R Z5564 u103 103),Z1782,Z1782⟩,⟨(R Z2811 u56 56),Z6378,(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3818⟩,⟨⟨(R Z957 u20 20),(R (R Z5214 u79 79) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1978,(R Z5711 u96 96),Z1978,Z1978⟩,⟨Z3041,(R Z6576 u44 44),Z3041,Z3041⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1335,(R (R Z5342 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u109 Z2320 109),(R Z6004 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R Z6839 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z318,(R Z4708 u112 112),Z318,Z318⟩,⟨Z1500,(R (R Z5459 u96 96) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2603 113),(R Z6168 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,(R Z7742 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5133 u78 78) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1822,(R Z5599 u96 96),Z1822,Z1822⟩,⟨(R u120 Z2877 120),Z6426,(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3879⟩,⟨⟨(R u93 Z1070 93),(R Z5234 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5736 u96 96),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6606,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R (R Z4256 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4496 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,(R (R (R Z5372 u20 20) u84 84) u96 96),Z1376,Z1376⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6036,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3464,(R Z7009 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1556 29),(R Z5489 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2688 49),Z6216,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩,⟨⟨Z688,(R (R Z5160 u78 78) u112 112),Z688,Z688⟩,⟨Z1861,(R Z5630 u103 103),Z1861,Z1861⟩,⟨Z2946,(R Z6508 u44 44),Z2946,Z2946⟩,(R Z4132 u78 78)⟩,⟨⟨Z1127,(R (R Z5253 u79 79) u112 112),Z1127,Z1127⟩,⟨Z2145,(R Z5769 u112 112),Z2145,Z2145⟩,⟨Z3205,(R Z6634 u44 44),Z3205,Z3205⟩,(R (R (R Z4284 u20 20) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4334,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1193,(R (R Z5280 u79 79) u112 112),Z1193,Z1193⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5868 u112 112),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3318,(R Z6672 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z4553,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u60 Z1420 60),(R (R (R Z5410 u20 20) u84 84) u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2523 49),Z6086,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3555,Z7514,Z3555,Z3555⟩⟩,⟨⟨Z495,(R (R Z5097 u78 78) u112 112),Z495,Z495⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5537 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2775 120),Z6276,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3767⟩,⟨⟨(R Z907 u20 20),(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1940,Z5679,Z1940,Z1940⟩,⟨(R Z2998 u124 124),(R Z6550 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4392 u103 103),Z35,Z35⟩,⟨(R u93 Z1292 93),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u76 Z2272 76),Z5974,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3353,Z6704,Z3353,Z3353⟩⟩,⟨⟨(R Z268 u8 8),(R Z4628 u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2575,Z6138,Z2575,Z2575⟩,⟨Z3618,(R Z7691 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z546 76),(R Z5118 u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R u120 Z2818 120),Z6394,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3854⟩,⟨⟨Z979,(R Z5220 u79 79),Z979,Z979⟩,⟨Z1989,(R (R Z5717 u96 96) u103 103),Z1989,Z1989⟩,⟨Z3045,Z6584,Z3045,Z3045⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4464,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1353,(R (R Z5350 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R (R Z6847 u64 64) u98 98),Z3422,Z3422⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z5059 u78 78) u79 79),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1504 29),(R Z5465 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2613 113),Z6192,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3672,(R (R (R Z7753 u44 44) u64 64) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5139 u78 78) u96 96),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1830,(R (R Z5603 u96 96) u112 112),Z1830,Z1830⟩,⟨(R u120 Z2887 120),Z6434,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3883⟩,⟨⟨(R u93 Z1083 93),(R Z5238 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5742 u96 96),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6614,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R (R Z4263 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,(R (R Z5376 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u49 Z2495 49),Z6050,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R Z7100 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5078 u20 20) u78 78) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),Z5508,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2719 113),Z6224,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,Z7844,Z3716,Z3716⟩⟩,⟨⟨(R Z696 u46 46),(R (R (R Z5167 u78 78) u103 103) u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1866 u98 98),(R Z5645 u112 112),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u60 Z2958 60),Z6516,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4136 u78 78)⟩,⟨⟨Z1140,(R (R Z5259 u79 79) u96 96),Z1140,Z1140⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5794 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3209,(R Z6642 u44 44),Z3209,Z3209⟩,(R (R (R Z4296 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1198 u88 88),(R (R Z5290 u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,Z5910,Z2224,Z2224⟩,⟨Z3323,Z6680,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z195 1),Z4564,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R Z5420 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2527 49),Z6094,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3564,Z7540,Z3564,Z3564⟩⟩,⟨⟨Z505,(R Z5103 u78 78),Z505,Z505⟩,⟨Z1733,(R Z5543 u103 103),Z1733,Z1733⟩,⟨Z2785,(R Z6292 u64 64),Z2785,Z2785⟩,Z3794⟩,⟨⟨Z928,(R (R (R Z5206 u20 20) u79 79) u84 84),Z928,Z928⟩,⟨(R Z1948 u46 46),Z5691,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u60 Z3006 60),(R Z6558 u98 98),(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4413,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,(R (R Z5330 u20 20) u84 84),Z1309,Z1309⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z5988,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3372,(R Z6712 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u72 Z285 72),Z4652,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1492 93),(R Z5449 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2579 49),Z6148,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7722 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z558,(R Z5125 u78 78),Z558,Z558⟩,⟨(R Z1812 u103 103),(R Z5587 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2831,(R Z6410 u98 98),Z2831,Z2831⟩,Z3866⟩,⟨⟨(R Z984 u84 84),(R (R Z5224 u79 79) u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1999 u47 47),(R Z5723 u96 96),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z3049 u124 124),Z6592,(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4472 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1357,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2360 109),Z6020,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R Z6855 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5063 u78 78) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1508 29),(R Z5476 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2617 113),Z6200,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,Z7773,Z3684,Z3684⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R Z1839 u44 44),(R Z5609 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6442,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,(R (R Z3910 u20 20) u84 84)⟩,⟨⟨(R u24 Z1098 24),(R (R Z5242 u79 79) u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z2090 45),(R Z5753 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6620,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4267 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4524 u96 96) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1400,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1400,Z1400⟩,⟨(R u113 Z2506 113),(R Z6062 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7169 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z5083 u20 20) u78 78) u84 84) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1590 93),Z5519,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2751,Z6238,Z2751,Z2751⟩,Z3735⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5178 u78 78) u112 112),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1870 u98 98),(R Z5654 u96 96),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2965,Z6524,Z2965,Z2965⟩,(R (R Z4145 u78 78) u96 96)⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5263 u79 79) u96 96) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2181,(R Z5802 u112 112),Z2181,Z2181⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6650 u44 44) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,(R (R Z4309 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4364,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5297 u79 79),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨Z3328,Z6684,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z232 65),(R Z4590 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1473 29),Z5430,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2531 49),Z6106,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,Z7544,Z3572,Z3572⟩⟩,⟨⟨Z528,(R (R Z5107 u78 78) u103 103),Z528,Z528⟩,⟨Z1737,Z5550,Z1737,Z1737⟩,⟨Z2804,Z6368,Z2804,Z2804⟩,Z3810⟩,⟨⟨(R Z932 u84 84),(R Z5210 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1973 u98 98),Z5707,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z3015,(R (R Z6566 u64 64) u98 98),Z3015,Z3015⟩,(R Z4201 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4425 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1323,(R (R (R Z5335 u20 20) u84 84) u112 112),Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z6798,Z3382,Z3382⟩⟩,⟨⟨Z300,(R Z4676 u112 112),Z300,Z300⟩,⟨(R u93 Z1496 93),(R Z5455 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2589 49),Z6156,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R (R Z7734 u44 44) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5129 u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1817 u103 103),(R Z5593 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2869 120),Z6418,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3875⟩,⟨⟨Z1042,(R Z5228 u79 79),Z1042,Z1042⟩,⟨Z2031,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2031,Z2031⟩,⟨(R u60 Z3056 60),(R Z6599 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1363,(R (R Z5362 u20 20) u84 84),Z1363,Z1363⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R Z6027 u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3458,(R Z6862 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5067 u78 78) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1533 93),(R Z5482 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 Z2666 120),(R Z6208 u44 44),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3697,Z7789,Z3697,Z3697⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5149 u78 78) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1851,(R Z5620 u112 112),Z1851,Z1851⟩,⟨(R u113 Z2921 113),(R Z6496 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨(R u24 Z1108 24),(R Z5248 u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2115 109),(R Z5761 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6627 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R (R (R Z4272 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4533 u96 96) u112 112),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1408,(R (R Z5388 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u113 Z2512 113),Z6070,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z7285,Z3505,Z3505⟩⟩,⟨⟨Z465,(R Z5089 u78 78),Z465,Z465⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5527 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2763 120),Z6258,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1886 45),(R (R Z5658 u96 96) u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2989,(R Z6534 u98 98),Z2989,Z2989⟩,(R Z4152 u78 78)⟩,⟨⟨(R u24 Z1149 24),(R (R Z5269 u79 79) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2186 u98 98),(R Z5826 u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3258,Z6656,Z3258,Z3258⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4328 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R (R Z5277 u79 79) u103 103),Z1167,Z1167⟩,⟨Z2204,(R Z5846 u112 112),Z2204,Z2204⟩,⟨(R u120 Z3292 120),Z6666,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4550 u96 96),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1413,(R (R (R Z5396 u20 20) u84 84) u103 103),Z1413,Z1413⟩,⟨(R u113 Z2518 113),Z6080,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z7493,Z3546,Z3546⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5094 u78 78) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5534 u96 96) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2772 120),Z6270,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5197 u20 20) u79 79) u84 84) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨(R Z2994 u124 124),(R (R Z6544 u44 44) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4380 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2240,Z5964,Z2240,Z2240⟩,⟨Z3339,Z6694,Z3339,Z3339⟩⟩,⟨⟨Z264,(R Z4604 u112 112),Z264,Z264⟩,⟨(R u93 Z1485 93),(R Z5435 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2553 113),(R Z6132 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z7625,Z3613,Z3613⟩⟩,⟨⟨(R Z536 u12 12),(R Z5114 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1783,(R Z5567 u112 112),Z1783,Z1783⟩,⟨(R Z2812 u56 56),Z6382,(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3823⟩,⟨⟨(R Z959 u20 20),(R Z5215 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1983,(R (R Z5712 u96 96) u112 112),Z1983,Z1983⟩,⟨Z3042,Z6578,Z3042,Z3042⟩,(R (R Z4210 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1344,(R (R Z5343 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R Z6840 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z320,Z4732,Z320,Z320⟩,⟨(R u29 Z1501 29),(R Z5462 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3656,(R Z7745 u98 98),Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5136 u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1824,(R (R Z5600 u96 96) u103 103),Z1824,Z1824⟩,⟨(R u120 Z2878 120),Z6428,(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3880⟩,⟨⟨(R u93 Z1076 93),(R Z5235 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5737 u96 96),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6608,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,(R (R Z4258 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4505,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1380,(R (R Z5373 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u49 Z2490 49),Z6038,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z7029,Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1557 29),(R Z5494 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2694 49),Z6218,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3708,(R Z7825 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5163 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1862,(R Z5631 u103 103),Z1862,Z1862⟩,⟨(R u60 Z2947 60),Z6510,(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4133 u78 78)⟩,⟨⟨Z1128,(R Z5256 u79 79),Z1128,Z1128⟩,⟨Z2146,(R Z5774 u112 112),Z2146,Z2146⟩,⟨Z3206,(R Z6636 u44 44),Z3206,Z3206⟩,(R (R Z4288 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4336,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1195 u88 88),(R Z5283 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5875,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3319,Z6674,Z3319,Z3319⟩⟩,⟨⟨(R u72 Z180 72),Z4556,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u60 Z1426 60),(R (R (R Z5411 u20 20) u84 84) u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2524 49),Z6088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3559,(R Z7523 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u76 Z499 76),(R Z5100 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1723,(R Z5540 u96 96),Z1723,Z1723⟩,⟨(R u120 Z2776 120),Z6278,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3773⟩,⟨⟨Z908,(R (R (R Z5201 u20 20) u79 79) u84 84),Z908,Z908⟩,⟨Z1943,(R (R Z5682 u103 103) u112 112),Z1943,Z1943⟩,⟨Z2999,(R Z6552 u98 98),Z2999,Z2999⟩,(R (R (R Z4190 u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4400,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5322 u20 20) u84 84) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u76 Z2277 76),Z5978,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3355,(R Z6706 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4632 u103 103) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1489 93),Z5442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2576 49),(R Z6142 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R (R Z7696 u64 64) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5119 u78 78) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1799,(R Z5579 u112 112),Z1799,Z1799⟩,⟨(R u120 Z2820 120),(R Z6398 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3859⟩,⟨⟨Z980,(R Z5221 u79 79),Z980,Z980⟩,⟨Z1990,(R Z5718 u96 96),Z1990,Z1990⟩,⟨(R Z3046 u124 124),Z6586,(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4467,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1354,(R (R Z5351 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,Z6848,Z3424,Z3424⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z5060 u78 78) u79 79),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1505 29),(R Z5468 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2614 113),(R Z6194 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3675,(R Z7761 u98 98),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z5140 u78 78) u96 96) u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1831,(R Z5606 u96 96),Z1831,Z1831⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6436,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z3884⟩,⟨⟨Z1091,(R (R Z5239 u79 79) u103 103),Z1091,Z1091⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z5745 u96 96) u112 112),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6615,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩,(R (R Z4264 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4517 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1391,(R (R (R Z5377 u20 20) u84 84) u112 112),Z1391,Z1391⟩,⟨(R u49 Z2497 49),Z6052,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,(R Z7106 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1567 29),(R Z5510 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2731,Z6226,Z2731,Z2731⟩,⟨Z3719,Z7846,Z3719,Z3719⟩⟩,⟨⟨Z741,(R (R Z5170 u78 78) u103 103),Z741,Z741⟩,⟨(R Z1867 u98 98),(R Z5646 u112 112),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u60 Z2959 60),Z6518,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4139 u78 78)⟩,⟨⟨Z1141,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1141,Z1141⟩,⟨Z2165,(R Z5795 u103 103),Z2165,Z2165⟩,⟨Z3211,(R Z6644 u44 44),Z3211,Z3211⟩,(R (R Z4306 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4350 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1199 u88 88),(R (R Z5291 u79 79) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2225,Z5930,Z2225,Z2225⟩,⟨Z3325,Z6681,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z201 1),Z4568,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1469 29),Z5422,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),Z6096,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩,⟨⟨Z512,(R (R Z5104 u78 78) u96 96),Z512,Z512⟩,⟨Z1734,Z5544,Z1734,Z1734⟩,⟨Z2787,Z6350,Z2787,Z2787⟩,Z3795⟩,⟨⟨Z929,(R (R (R Z5207 u20 20) u79 79) u84 84),Z929,Z929⟩,⟨Z1966,(R Z5693 u112 112),Z1966,Z1966⟩,⟨(R u60 Z3009 60),(R Z6560 u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4197 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4414,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1310,(R (R Z5331 u20 20) u84 84),Z1310,Z1310⟩,⟨(R u109 Z2313 109),(R Z5990 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,Z6735,Z3373,Z3373⟩⟩,⟨⟨(R u72 Z286 72),(R Z4656 u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1493 93),Z5452,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2586 49),Z6150,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,Z7725,Z3635,Z3635⟩⟩,⟨⟨(R Z564 u79 79),(R Z5126 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1813 u103 103),Z5588,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2839 u103 103),(R Z6412 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3868⟩,⟨⟨(R Z985 u84 84),(R Z5225 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z2001 u47 47),(R Z5724 u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3050 u124 124),Z6594,(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4476,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1358,(R (R Z5357 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u109 Z2361 109),Z6022,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R Z6856 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5064 u78 78) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1509 29),Z5479,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2628,Z6202,Z2628,Z2628⟩,⟨Z3689,(R Z7775 u64 64),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5146 u78 78) u96 96),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1844 u44 44),(R Z5612 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6444,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z3918⟩,⟨⟨(R u24 Z1099 24),(R Z5245 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z2096 45),Z5754,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6622,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4268 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4527 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,(R (R Z5383 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u113 Z2507 113),(R Z6064 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7207,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1592 93),(R Z5521 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2754,Z6242,Z2754,Z2754⟩,Z3737⟩,⟨⟨(R Z750 u47 47),(R Z5181 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1871,(R (R Z5655 u96 96) u103 103),Z1871,Z1871⟩,⟨Z2978,Z6526,Z2978,Z2978⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R Z1145 u88 88),(R (R Z5266 u79 79) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2183 u98 98),Z5806,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3237 u47 47),(R (R Z6651 u44 44) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩,(R (R Z4310 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4365,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z5298 u79 79) u112 112),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨Z3331,(R Z6686 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z244,(R Z4592 u103 103),Z244,Z244⟩,⟨(R u29 Z1475 29),Z5431,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2532 49),Z6114,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,(R Z7545 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z529,(R Z5108 u78 78),Z529,Z529⟩,⟨Z1765,(R Z5551 u103 103),Z1765,Z1765⟩,⟨Z2807,Z6370,Z2807,Z2807⟩,Z3811⟩,⟨⟨(R Z933 u84 84),(R (R Z5211 u79 79) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1974,(R Z5708 u96 96),Z1974,Z1974⟩,⟨Z3018,(R (R Z6568 u64 64) u98 98),Z3018,Z3018⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4427 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,(R (R Z5338 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z5998,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,Z6809,Z3384,Z3384⟩⟩,⟨⟨Z314,Z4688,Z314,Z314⟩,⟨(R u93 Z1497 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2590 49),Z6158,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,(R Z7735 u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R Z5130 u78 78) u103 103),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u120 Z2871 120),Z6420,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3876⟩,⟨⟨(R u29 Z1044 29),(R Z5229 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2032,(R (R Z5730 u96 96) u103 103),Z2032,Z2032⟩,⟨(R u60 Z3061 60),(R Z6600 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4491,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1368,(R (R (R Z5366 u20 20) u84 84) u96 96),Z1368,Z1368⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z6028 u64 64),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3460,(R Z6863 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1535 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6210,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3699,(R Z7797 u44 44),Z3699,Z3699⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5152 u78 78) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1852,Z5623,Z1852,Z1852⟩,⟨(R u113 Z2928 113),Z6500,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R u24 Z1111 24),(R Z5249 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2116 109),(R (R Z5763 u103 103) u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6628 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R (R Z4273 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4545 u96 96),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1409,(R (R Z5389 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u113 Z2513 113),Z6072,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z7312,Z3506,Z3506⟩⟩,⟨⟨Z466,(R Z5090 u78 78),Z466,Z466⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R u120 Z2764 120),Z6260,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1894,(R Z5661 u96 96),Z1894,Z1894⟩,⟨Z2990,(R Z6536 u98 98),Z2990,Z2990⟩,(R (R Z4159 u78 78) u103 103)⟩,⟨⟨(R u24 Z1152 24),(R Z5270 u79 79),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2187 u98 98),(R (R Z5831 u103 103) u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3259,Z6658,Z3259,Z3259⟩,Z4317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1187,(R Z5278 u79 79),Z1187,Z1187⟩,⟨Z2205,Z5852,Z2205,Z2205⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z6668,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4551 u96 96),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1414,(R (R (R Z5398 u20 20) u84 84) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2521 113),Z6082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,Z7497,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z488 76),(R Z5095 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2773 120),Z6272,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3764⟩,⟨⟨Z883,(R (R (R Z5198 u20 20) u79 79) u84 84),Z883,Z883⟩,⟨Z1936,Z5671,Z1936,Z1936⟩,⟨(R Z2995 u124 124),(R Z6546 u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨Z3351,Z6696,Z3351,Z3351⟩⟩,⟨⟨Z265,Z4613,Z265,Z265⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2555 113),Z6134,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,(R Z7629 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z541 76),(R Z5115 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1787,Z5571,Z1787,Z1787⟩,⟨(R u120 Z2815 120),Z6386,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3825⟩,⟨⟨(R Z960 u20 20),(R Z5216 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1984,(R Z5715 u96 96),Z1984,Z1984⟩,⟨Z3043,Z6580,Z3043,Z3043⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1347,(R (R Z5345 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3418,(R (R Z6841 u44 44) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R (R Z5057 u20 20) u78 78) u79 79) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1502 29),(R Z5463 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3661,(R (R Z7747 u64 64) u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z5137 u78 78),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1825,(R Z5601 u96 96),Z1825,Z1825⟩,⟨(R u120 Z2880 120),Z6430,(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3881⟩,⟨⟨(R u93 Z1077 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 Z2068 120),(R (R Z5738 u96 96) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3105,Z6610,Z3105,Z3105⟩,(R (R Z4261 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4508,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1382,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1382,Z1382⟩,⟨(R u49 Z2492 49),Z6040,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3467,Z7082,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5501 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2708 113),Z6220,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,(R (R Z7831 u44 44) u64 64),Z3713,Z3713⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5164 u78 78),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1864,(R Z5633 u112 112),Z1864,Z1864⟩,⟨Z2952,Z6512,Z2952,Z2952⟩,(R Z4134 u78 78)⟩,⟨⟨Z1138,(R Z5257 u79 79),Z1138,Z1138⟩,⟨Z2156,(R Z5781 u112 112),Z2156,Z2156⟩,⟨Z3207,(R Z6638 u44 44),Z3207,Z3207⟩,(R (R (R Z4293 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4338 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1196 u88 88),(R Z5284 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5879,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3320,Z6676,Z3320,Z3320⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R Z4558 u103 103),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u76 Z1442 76),(R (R Z5417 u20 20) u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2525 49),Z6090,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3560,Z7531,Z3560,Z3560⟩⟩,⟨⟨(R u76 Z500 76),(R Z5101 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1729,(R Z5541 u96 96),Z1729,Z1729⟩,⟨Z2778,Z6280,Z2778,Z2778⟩,Z3774⟩,⟨⟨Z926,(R (R (R Z5202 u20 20) u79 79) u84 84),Z926,Z926⟩,⟨(R Z1945 u46 46),(R Z5685 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u60 Z3000 60),(R Z6554 u98 98),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R Z4193 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4401 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1304,(R (R Z5325 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u76 Z2283 76),Z5980,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3357,(R Z6708 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u72 Z276 72),(R Z4644 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1490 93),(R Z5443 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2577 49),(R Z6144 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,(R Z7704 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z548 76),(R Z5120 u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1800,(R Z5580 u112 112),Z1800,Z1800⟩,⟨(R u120 Z2822 120),(R Z6400 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3860⟩,⟨⟨Z982,(R Z5222 u79 79),Z982,Z982⟩,⟨Z1993,(R Z5719 u96 96),Z1993,Z1993⟩,⟨(R Z3047 u124 124),Z6588,(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R (R Z4224 u79 79) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z4469 u96 96),Z88,Z88⟩,⟨Z1355,(R (R Z5353 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R Z6849 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5061 u78 78) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1506 29),(R Z5473 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2615 113),(R Z6196 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3677,(R Z7769 u44 44),Z3677,Z3677⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5141 u78 78) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1834,(R Z5607 u96 96),Z1834,Z1834⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6438,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z3885⟩,⟨⟨Z1095,(R Z5240 u79 79),Z1095,Z1095⟩,⟨(R u45 Z2084 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6616,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R (R Z4265 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4520 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R (R Z5380 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u49 Z2498 49),Z6058,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3495,(R Z7154 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1568 29),Z5512,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2734,Z6228,Z2734,Z2734⟩,⟨Z3724,(R Z7848 u64 64),Z3724,Z3724⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5171 u78 78) u103 103),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1868 u98 98),Z5652,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u60 Z2962 60),Z6520,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4143 u78 78)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5261 u79 79) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2174,(R Z5797 u112 112),Z2174,Z2174⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6646 u44 44),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R (R Z4307 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4352 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,(R (R Z5293 u79 79) u112 112),Z1200,Z1200⟩,⟨Z2229,Z5939,Z2229,Z2229⟩,⟨Z3326,Z6682,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z206 1),(R Z4572 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1471 29),(R Z5423 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2529 49),(R Z6098 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3569,Z7542,Z3569,Z3569⟩⟩,⟨⟨Z524,(R Z5105 u78 78),Z524,Z524⟩,⟨Z1735,(R Z5546 u112 112),Z1735,Z1735⟩,⟨Z2801,(R Z6362 u98 98),Z2801,Z2801⟩,Z3799⟩,⟨⟨(R Z930 u84 84),(R Z5208 u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1971 u98 98),Z5696,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z3011,(R Z6562 u98 98),Z3011,Z3011⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1321,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2314 109),(R Z5992 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z6766,Z3375,Z3375⟩⟩,⟨⟨(R u72 Z289 72),Z4671,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1494 93),Z5453,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2587 49),Z6152,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,(R Z7731 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5127 u78 78) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1814 u103 103),(R Z5590 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2867 120),Z6414,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3873⟩,⟨⟨(R Z986 u84 84),(R Z5226 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z2003 u47 47),(R (R Z5725 u96 96) u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3051,Z6596,Z3051,Z3051⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4484 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1359,(R (R (R Z5358 u20 20) u84 84) u112 112),Z1359,Z1359⟩,⟨(R u109 Z2363 109),Z6024,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,Z6857,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5065 u78 78) u79 79) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1510 29),Z5480,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6204,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3690,(R Z7776 u44 44),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z5147 u78 78) u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1849,Z5615,Z1849,Z1849⟩,⟨(R u49 Z2895 49),(R Z6448 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3934⟩,⟨⟨Z1105,(R Z5246 u79 79),Z1105,Z1105⟩,⟨Z2107,(R Z5756 u112 112),Z2107,Z2107⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6624,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R (R Z4270 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4529 u96 96),Z139,Z139⟩,⟨Z1406,(R (R Z5384 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u113 Z2508 113),Z6066,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z7257,Z3501,Z3501⟩⟩,⟨⟨Z455,(R (R (R Z5087 u20 20) u78 78) u84 84),Z455,Z455⟩,⟨(R u93 Z1594 93),(R Z5524 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2757 u56 56),Z6252,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1873 45),(R Z5656 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2979,(R Z6531 u64 64),Z2979,Z2979⟩,(R (R Z4147 u78 78) u96 96)⟩,⟨⟨(R Z1147 u88 88),(R (R Z5267 u79 79) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2184 u98 98),(R Z5810 u112 112),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3242,(R (R Z6652 u44 44) u64 64),Z3242,Z3242⟩,(R (R Z4312 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4368,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5301 u79 79),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨Z3333,(R Z6688 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z247,Z4596,Z247,Z247⟩,⟨(R u29 Z1476 29),(R Z5432 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2549 113),Z6118,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨Z530,(R Z5109 u78 78),Z530,Z530⟩,⟨Z1770,(R Z5554 u112 112),Z1770,Z1770⟩,⟨(R Z2809 u56 56),Z6372,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3813⟩,⟨⟨Z934,(R Z5212 u79 79),Z934,Z934⟩,⟨(R Z1975 u98 98),(R (R Z5709 u96 96) u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3037,Z6570,Z3037,Z3037⟩,(R Z4204 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4428 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1329,(R (R Z5339 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u109 Z2318 109),Z6000,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R Z6829 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z315,Z4691,Z315,Z315⟩,⟨(R u93 Z1498 93),(R Z5457 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2591 49),Z6162,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,(R (R Z7740 u64 64) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z600 76),(R Z5131 u78 78),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1819,Z5597,Z1819,Z1819⟩,⟨(R u120 Z2872 120),(R Z6422 u44 44),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3877⟩,⟨⟨(R u29 Z1056 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2035,(R (R Z5731 u96 96) u103 103),Z2035,Z2035⟩,⟨(R u60 Z3067 60),(R Z6602 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4492,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1369,(R (R (R (R Z5368 u20 20) u84 84) u96 96) u112 112),Z1369,Z1369⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z6030,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3462,(R (R Z6868 u44 44) u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5071 u78 78) u79 79),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1554 29),(R Z5486 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2682 49),Z6212,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3703,(R Z7799 u44 44),Z3703,Z3703⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5156 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1853,Z5624,Z1853,Z1853⟩,⟨(R u113 Z2933 113),Z6502,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R (R Z4126 u20 20) u78 78) u84 84)⟩,⟨⟨Z1114,(R (R Z5250 u79 79) u103 103),Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R Z5766 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3183 u46 46),(R Z6630 u44 44),(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R (R Z4276 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4546 u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1410,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1410,Z1410⟩,⟨(R u113 Z2514 113),(R Z6074 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3521,Z7323,Z3521,Z3521⟩⟩,⟨⟨Z476,(R (R Z5091 u78 78) u96 96),Z476,Z476⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5531,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z6262,Z2768,Z2768⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1905 109),(R Z5662 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2991,(R Z6538 u98 98),Z2991,Z2991⟩,(R (R Z4160 u78 78) u103 103)⟩,⟨⟨(R u24 Z1154 24),(R (R Z5272 u79 79) u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2188 u98 98),(R Z5837 u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3260,Z6660,Z3260,Z3260⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4333,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1192,(R Z5279 u79 79),Z1192,Z1192⟩,⟨Z2209,(R Z5856 u112 112),Z2209,Z2209⟩,⟨Z3317,(R Z6670 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u72 Z174 72),(R Z4552 u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u60 Z1417 60),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2522,Z6084,Z2522,Z2522⟩,⟨Z3550,(R Z7500 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z489 76),(R Z5096 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5536 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2774 120),Z6274,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3765⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5199 u20 20) u79 79) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1937,(R Z5675 u112 112),Z1937,Z1937⟩,⟨(R Z2996 u124 124),(R Z6548 u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2270,Z5968,Z2270,Z2270⟩,⟨Z3352,(R Z6700 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z267,Z4620,Z267,Z267⟩,⟨(R u93 Z1487 93),(R Z5438 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2557 113),Z6136,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R Z7688 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5116 u78 78) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1788,(R Z5572 u112 112),Z1788,Z1788⟩,⟨(R u120 Z2817 120),Z6390,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3830⟩,⟨⟨Z962,(R (R Z5217 u79 79) u112 112),Z962,Z962⟩,⟨Z1987,(R Z5716 u96 96),Z1987,Z1987⟩,⟨Z3044,Z6582,Z3044,Z3044⟩,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4452 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1348,(R (R (R Z5347 u20 20) u84 84) u112 112),Z1348,Z1348⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3420,(R Z6842 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5058 u78 78) u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1503 29),Z5464,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2612 113),Z6184,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3671,(R (R Z7748 u44 44) u98 98),Z3671,Z3671⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5138 u78 78) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1828,(R Z5602 u96 96),Z1828,Z1828⟩,⟨(R u120 Z2883 120),Z6432,(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z3882⟩,⟨⟨(R u93 Z1082 93),(R Z5237 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u72 Z2069 72),(R Z5741 u96 96),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6612,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R (R Z4262 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4511,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1383,(R (R Z5375 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u49 Z2494 49),Z6046,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,Z7087,Z3488,Z3488⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R (R Z5077 u20 20) u78 78) u84 84) u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1565 29),(R Z5502 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2713 113),Z6222,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,Z7835,Z3715,Z3715⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5166 u78 78) u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1865 u98 98),(R Z5638 u112 112),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u60 Z2957 60),Z6514,(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R Z4135 u78 78)⟩,⟨⟨Z1139,(R (R Z5258 u79 79) u96 96),Z1139,Z1139⟩,⟨(R (R Z2157 u44 44) u46 46),Z5788,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3208,(R Z6640 u44 44),Z3208,Z3208⟩,(R (R (R Z4295 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4340 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5287 u79 79) u103 103) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2223,Z5899,Z2223,Z2223⟩,⟨Z3321,Z6678,Z3321,Z3321⟩⟩,⟨⟨Z194,(R Z4560 u103 103),Z194,Z194⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5418,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2526 49),Z6092,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,(R Z7539 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z501 76),(R Z5102 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1730,Z5542,Z1730,Z1730⟩,⟨Z2780,Z6286,Z2780,Z2780⟩,Z3793⟩,⟨⟨Z927,(R (R (R (R Z5203 u20 20) u79 79) u84 84) u112 112),Z927,Z927⟩,⟨(R Z1946 u46 46),(R Z5688 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u60 Z3005 60),(R Z6556 u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R Z5328 u20 20) u84 84),Z1307,Z1307⟩,⟨(R (R Z2289 u112 112) u124 124),Z5986,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3359,(R Z6711 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z277 72),Z4651,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1491 93),(R Z5446 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2578 49),Z6146,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7711 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z554,(R (R Z5122 u78 78) u112 112),Z554,Z554⟩,⟨Z1811,Z5586,Z1811,Z1811⟩,⟨Z2828,Z6408,Z2828,Z2828⟩,Z3861⟩,⟨⟨(R Z983 u84 84),(R Z5223 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1996,(R (R Z5720 u96 96) u112 112),Z1996,Z1996⟩,⟨(R Z3048 u124 124),Z6590,(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4471 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,(R (R Z5354 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,Z6850,Z3451,Z3451⟩⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5062 u78 78) u79 79) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2616 113),Z6198,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3680,Z7770,Z3680,Z3680⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z5142 u78 78) u96 96),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1837,Z5608,Z1837,Z1837⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6440,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z3886⟩,⟨⟨(R u24 Z1096 24),(R Z5241 u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z2089 45),(R Z5752 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6618,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z4266 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4521 u96 96) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R (R Z5381 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u49 Z2505 49),Z6060,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z7165,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1569 29),(R Z5516 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2742,(R Z6232 u64 64),Z2742,Z2742⟩,Z3733⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5173 u78 78) u112 112),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1869,(R Z5653 u96 96),Z1869,Z1869⟩,⟨Z2963,Z6522,Z2963,Z2963⟩,(R Z4144 u78 78)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5262 u79 79) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2178,Z5801,Z2178,Z2178⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6648 u44 44),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R (R Z4308 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4361,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1203 24),(R Z5296 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2232,Z5942,Z2232,Z2232⟩,⟨Z3327,Z6683,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z221 65),Z4584,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1472 29),(R Z5426 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2530 49),(R Z6100 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3570,Z7543,Z3570,Z3570⟩⟩,⟨⟨Z525,(R Z5106 u78 78),Z525,Z525⟩,⟨Z1736,Z5549,Z1736,Z1736⟩,⟨Z2803,Z6366,Z2803,Z2803⟩,Z3800⟩,⟨⟨(R Z931 u84 84),(R Z5209 u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1972 u98 98),(R Z5701 u112 112),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3012,(R Z6564 u98 98),Z3012,Z3012⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4417,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,(R (R Z5334 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,Z6770,Z3378,Z3378⟩⟩,⟨⟨(R Z298 u78 78),Z4672,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1495 93),(R Z5454 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2588 49),Z6154,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R Z7733 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u76 Z595 76),(R Z5128 u78 78),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1815,Z5592,Z1815,Z1815⟩,⟨(R u120 Z2868 120),Z6416,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3874⟩,⟨⟨Z988,(R (R Z5227 u79 79) u103 103),Z988,Z988⟩,⟨Z2030,(R (R Z5726 u96 96) u103 103),Z2030,Z2030⟩,⟨(R u60 Z3054 60),(R Z6598 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4487,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,(R (R Z5361 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u109 Z2420 109),(R Z6026 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,Z6859,Z3456,Z3456⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z5066 u78 78) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1531 93),(R Z5481 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u120 Z2660 120),(R Z6206 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3691,(R (R Z7781 u44 44) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z618,(R Z5148 u78 78),Z618,Z618⟩,⟨Z1850,Z5618,Z1850,Z1850⟩,⟨(R u49 Z2907 49),(R Z6494 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z3942 u103 103)⟩,⟨⟨(R u24 Z1107 24),(R (R Z5247 u79 79) u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2110 109),Z5760,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3158,(R Z6626 u64 64),Z3158,Z3158⟩,(R (R (R Z4271 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4531 u96 96),Z141,Z141⟩,⟨Z1407,(R (R (R Z5385 u20 20) u84 84) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2509 113),Z6068,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,(R (R Z7277 u44 44) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z459,(R Z5088 u78 78),Z459,Z459⟩,⟨(R u24 Z1611 24),Z5526,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u120 Z2762 120),(R Z6254 u98 98),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5186 u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1885 45),(R Z5657 u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2982,(R Z6532 u64 64),Z2982,Z2982⟩,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨Z1148,(R Z5268 u79 79),Z1148,Z1148⟩,⟨Z2185,(R (R Z5818 u103 103) u112 112),Z2185,Z2185⟩,⟨Z3243,Z6654,Z3243,Z3243⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4369,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨Z3335,Z6690,Z3335,Z3335⟩⟩,⟨⟨Z255,Z4600,Z255,Z255⟩,⟨(R u29 Z1483 29),Z5433,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2550 113),Z6120,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z7589 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z531,(R (R Z5110 u78 78) u112 112),Z531,Z531⟩,⟨Z1772,Z5558,Z1772,Z1772⟩,⟨(R Z2810 u56 56),(R Z6375 u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3816⟩,⟨⟨Z936,(R Z5213 u79 79),Z936,Z936⟩,⟨(R Z1976 u98 98),(R Z5710 u96 96),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3038,Z6572,Z3038,Z3038⟩,(R Z4207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1330,(R (R (R Z5341 u20 20) u84 84) u96 96),Z1330,Z1330⟩,⟨(R u109 Z2319 109),(R Z6002 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,(R Z6838 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z317,Z4692,Z317,Z317⟩,⟨(R u93 Z1499 93),(R Z5458 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2602 113),(R Z6166 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,(R (R Z7741 u44 44) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z601 76),(R Z5132 u78 78),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1821,(R Z5598 u96 96),Z1821,Z1821⟩,⟨(R u120 Z2874 120),(R Z6424 u44 44),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3878⟩,⟨⟨Z1065,(R Z5233 u79 79),Z1065,Z1065⟩,⟨Z2041,(R (R Z5733 u96 96) u112 112),Z2041,Z2041⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6604 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,(R (R Z4254 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4493 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1370,(R (R (R Z5371 u20 20) u84 84) u96 96),Z1370,Z1370⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6034,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3463,Z6876,Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5072 u78 78) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5487 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2687 49),Z6214,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3706,(R (R Z7802 u44 44) u64 64),Z3706,Z3706⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5157 u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1854,(R (R Z5627 u103 103) u112 112),Z1854,Z1854⟩,⟨Z2942,Z6504,Z2942,Z2942⟩,(R (R (R Z4128 u20 20) u78 78) u84 84)⟩,⟨⟨Z1120,(R Z5251 u79 79),Z1120,Z1120⟩,⟨Z2136,(R Z5767 u103 103),Z2136,Z2136⟩,⟨Z3195,(R Z6632 u44 44),Z3195,Z3195⟩,(R (R Z4280 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4548 u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1411,(R (R (R (R Z5392 u20 20) u84 84) u103 103) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2515 113),(R Z6076 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,Z7374,Z3528,Z3528⟩⟩,⟨⟨Z477,(R Z5092 u78 78),Z477,Z477⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5532 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2769,Z6264,Z2769,Z2769⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5664 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2992,(R Z6540 u98 98),Z2992,Z2992⟩,(R Z4167 u78 78)⟩,⟨⟨(R u24 Z1155 24),(R Z5275 u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2189,(R Z5838 u112 112),Z2189,Z2189⟩,⟨Z3261,Z6662,Z3261,Z3261⟩,Z4324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29814 ok29814)
