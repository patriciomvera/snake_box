import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s15586 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 9076689887159191650340) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 134702591025301) (lf 14832738461) (lf 94568603549726)) (node (lf 2080497675) (lf 4094009373) (lf 128108541542600) (lf 7379517371482252951582)) (node (lf 12684861589) (lf 48933166964745) (lf 140204310323415) (lf 1130531059751780372)) (node (lf 59926672416781) (lf 48934106488855) (lf 3178789) (lf 1130531063778312272))) (node (node (node (lf 11074183301) (lf 1044936279760633894) (lf 11074183301) (lf 11074183301)) (lf 105015777091751) (lf 12986944728738600517712) (lf 139649520484396)) (node (lf 5704491029) (lf 4228309023) (lf 139104127639725) (lf 117661166649416)) (node (lf 15033680028) (lf 15638143177) (lf 1024123) (lf 1130512369127571492)) (node (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 3211591) (lf 1099008061853302892))) (node (node (node (lf 13355835527) (lf 1107999869891428432) (lf 13355835527) (lf 13355835527)) (lf 105565532897460) (lf 1990891) (lf 1490998)) (node (lf 5838725143) (lf 1441187619047702576) (lf 139654017663150) (lf 1130512367248523272)) (node (lf 1368103) (lf 14027432077) (lf 17114783983) (lf 1062940781927301158)) (node (lf 8781505959783715651750) (lf 123159866671304) (lf 3228003) (lf 9002803816279254106120))) (node (node (lf 13624270987) (lf 1564827) (lf 7986864231) (lf 1736788)) (node (lf 5972877333) (lf 125358554317000) (lf 139104664461525) (lf 1130493675819008012)) (node (lf 7046750217) (lf 14430150867) (lf 3449251) (lf 138003206307928)) (node (lf 16308936883) (lf 1810525) (lf 3539325) (lf 972878684648833046)))) (node (node (node (node (lf 1138823) (lf 8781587017975575740452) (lf 1138823) (lf 1138823)) (lf 9002857885867424759956) (lf 8523620447) (lf 116558836432926)) (node (lf 783713206178758790) (lf 12953559213) (lf 15638233288) (lf 139648580960286)) (node (lf 10551960965571011592206) (lf 57729796874249) (lf 1144050111280365782) (lf 792718756635082774)) (node (lf 90673421238059478307651596) (lf 119311441748119) (lf 3359023) (lf 1130538760359821392))) (node (node (node (lf 2617319431) (lf 972878686393663536) (lf 2617319431) (lf 2617319431)) (lf 135802102669479) (lf 1585320401323098192) (lf 116559910174766)) (node (lf 117108525670547) (lf 8523341855) (lf 130307497500845) (lf 698134917183275016)) (node (lf 15033958556) (lf 128107668906121) (lf 2056435) (lf 1044925283906158628)) (node (lf 61026184060943) (lf 6510288983) (lf 3457359) (lf 6493992579054663139336))) (node (node (lf 7305658333200028598407) (lf 12886417588) (lf 15906709733) (lf 116561118134336)) (node (lf 118208171532435) (lf 1581247) (lf 16443662515) (lf 1130522262853320712)) (node (lf 127005338427527) (lf 7449747527) (lf 17114833121) (lf 138001058758704)) (node (lf 8781505959233624260750) (lf 2056413) (lf 3252619) (lf 7969885227341442498568))) (node (node (lf 9887652997285959254020) (lf 2056371) (lf 16577798375) (lf 1753174)) (node (lf 153937533648904) (lf 1630279) (lf 1135041812513980628) (lf 1062934733606715404)) (node (lf 7046832137) (lf 1089988771796639890) (lf 3383707) (lf 138004548485228)) (node (lf 1482805) (lf 6510321693) (lf 3441023) (lf 7969741127546529169444)))) (node (node (node (node (lf 1089541) (lf 9076770951952484466724) (lf 1089541) (lf 1089541)) (lf 1499191) (lf 1040479) (lf 100067101294636)) (node (lf 1543675923) (lf 12684992669) (lf 16040943819) (lf 100067235512366)) (node (lf 12819095703) (lf 15638012103) (lf 1144050110474928310) (lf 1062934734277804054)) (node (lf 97318390243469) (lf 119311441649815) (lf 3424567) (lf 1130534362850115672))) (node (node (node (lf 2617434119) (lf 8560226095687728234544) (lf 2617434119) (lf 2617434119)) (lf 135801968320663) (lf 1843409) (lf 138550143057966)) (node (lf 117110136348821) (lf 12819292335) (lf 1067481769849749676) (lf 738675560167014408)) (node (lf 55528894341157) (lf 13758980235) (lf 14020088513050138345532) (lf 792724804284579878)) (node (lf 97318524510351) (lf 729173) (lf 3318163) (lf 9002749773083725561864))) (node (node (lf 109960357789828) (lf 94905178124558540946620442) (lf 16443613413) (lf 138551351017536)) (node (lf 118209782210711) (lf 1581241) (lf 2007157) (lf 1130533257969762312)) (node (lf 126455515504774) (lf 12322920488879407054862) (lf 17047716064) (lf 1130531061630828592)) (node (lf 4362477613) (lf 2056415) (lf 3539321) (lf 936849887495585812))) (node (node (lf 112711552835723) (lf 9224227824150015983770) (lf 16040911047) (lf 139653010145376)) (node (lf 1286299) (lf 127008023044231) (lf 8523800691) (lf 936833944174329870)) (node (lf 11611234443) (lf 134704738771155) (lf 3391773) (lf 972886381565771846)) (node (lf 101716973740197) (lf 6241755165) (lf 94568469331996) (lf 7969786163542802956324)))) (node (node (node (node (lf 1122437) (lf 8560081975002093977638) (lf 1122437) (lf 1122437)) (lf 11437512784544503480342) (lf 17114587351) (lf 117659287601196)) (node (lf 7748434236364146507923) (lf 4362592303) (lf 1941613) (lf 7896107283534492270646)) (node (lf 15100797085) (lf 119310502125705) (lf 7852597337) (lf 1130500274499485732)) (node (lf 8707709976289488486564) (lf 8191327264458147414166) (lf 3440961) (lf 1130533264412213352))) (node (node (node (lf 11208302727) (lf 9076770958549554233392) (lf 11208302727) (lf 11208302727)) (lf 9076626847213796245654) (lf 1925349) (lf 1474612)) (node (lf 954862087519248516) (lf 17114325167) (lf 140203773485231) (lf 1130500272620437512)) (node (lf 125905692565637) (lf 12249052440094493458444) (lf 9335178535360133824700) (lf 891803996086911014)) (node (lf 131403384971431) (lf 119311441764553) (lf 3490145) (lf 9002758780282980319240))) (node (node (lf 9597722763) (lf 1548443) (lf 16443547813) (lf 116561923440716)) (node (lf 963870386419851410) (lf 13758963845) (lf 68727329169461) (lf 1130537656016338952)) (node (lf 2617548809) (lf 15034097868) (lf 16913268928) (lf 108864000450630)) (node (lf 12886352044) (lf 1728667) (lf 3391869) (lf 7969732112650693017622))) (node (node (lf 112711552966797) (lf 8389140541) (lf 15503777959) (lf 9371765730346996776988)) (node (lf 1286173) (lf 1646665) (lf 69826975031351) (lf 792718756500865044)) (node (lf 1053937981860438154) (lf 16443416725) (lf 3408159) (lf 1130533262130511942)) (node (lf 103916265447589) (lf 14832804045) (lf 123155772080156) (lf 972878685588357156))))) (node (node (node (node (node (lf 1106053) (lf 7969930278730879074340) (lf 1106053) (lf 1106053)) (lf 134702322458773) (lf 16980353181) (lf 95668115193886)) (node (lf 3154370575) (lf 8389107757) (lf 15638249700) (lf 7896107270340352737310)) (node (lf 14832345229) (lf 57729259986953) (lf 140204310323383) (lf 1062934734143586324)) (node (lf 59927477723173) (lf 65426915254295) (lf 3227941) (lf 1062963871671484496))) (node (node (node (lf 1220741) (lf 8560226090190170095654) (lf 1220741) (lf 1220741)) (lf 105015777091735) (lf 1585320401457348696) (lf 98967723868206)) (node (lf 5704687637) (lf 8523341879) (lf 130307900154029) (lf 139651667968076)) (node (lf 123158188507292) (lf 14564270217) (lf 1040507) (lf 936838892849070116)) (node (lf 1433647) (lf 1777753) (lf 3260743) (lf 1130537662861443182))) (node (node (node (lf 11208417415) (lf 1044953873154637912) (lf 11208417415) (lf 11208417415)) (lf 105565532897460) (lf 133056612319460) (lf 138550679928886)) (node (lf 5838921751) (lf 175926223028272) (lf 139654017630382) (lf 936833943771676680)) (node (lf 10847144912193109417990) (lf 15906611405) (lf 17114783967) (lf 1130533259983028262)) (node (lf 8781442908838841073806) (lf 778333) (lf 3309923) (lf 936849886690279432))) (node (node (lf 7453250302387237781643) (lf 2056383) (lf 7986798663) (lf 138552693194836)) (node (lf 5972877321) (lf 125358017413252) (lf 139104664461493) (lf 747682759690207244)) (node (lf 3288637449) (lf 16309199059) (lf 3482023) (lf 127555698122856)) (node (lf 12282388627) (lf 6510321749) (lf 3359103) (lf 6494001601647080685604)))) (node (node (node (node (lf 1204359) (lf 9002947946860493013028) (lf 1204359) (lf 1204359)) (lf 9002839869819446395028) (lf 6510338079) (lf 1294366)) (node (lf 86871016292486) (lf 12685058221) (lf 7449976939) (lf 7896026213243641315372)) (node (lf 10551960982613777399830) (lf 57730333745161) (lf 1144050111280365750) (lf 101165472858134)) (node (lf 97318390292645) (lf 135804653084887) (lf 3391797) (lf 1044953871208480856))) (node (node (node (lf 4764803079) (lf 1044936280431722544) (lf 4764803079) (lf 4764803079)) (lf 135802102669463) (lf 15101272273) (lf 117659421818926)) (node (lf 117110136283283) (lf 12953575607) (lf 139104127393965) (lf 698136016694919176)) (node (lf 1351717) (lf 8560262142083443769480) (lf 2056427) (lf 1062939682415673380)) (node (lf 61026049777679) (lf 5973401673) (lf 3490133) (lf 828752500516749320))) (node (node (lf 1122313) (lf 516157) (lf 16443580645) (lf 117660629778496)) (node (lf 118209782145171) (lf 106115557171377) (lf 16577880275) (lf 1044920334828765192)) (node (lf 127005875298439) (lf 5436399631) (lf 17114833089) (lf 1130512369932877872)) (node (lf 1450033) (lf 1810587) (lf 3309943) (lf 9076770936559321677832))) (node (node (lf 9887797121270128132100) (lf 1400987) (lf 15638257863) (lf 138552827412566)) (node (lf 153937533632520) (lf 12027736550504451858438) (lf 1135041812513980596) (lf 1130533258238197772)) (node (lf 1400875) (lf 64327403610133) (lf 3244301) (lf 138005085356148)) (node (lf 64324987297813) (lf 8389369941) (lf 3506559) (lf 9002758795676143108132)))) (node (node (node (node (lf 9463472261) (lf 828759099599880230) (lf 9463472261) (lf 9463472261)) (lf 65424633159703) (lf 778271) (lf 105564659515436)) (node (lf 10134659219) (lf 16980091053) (lf 16040943787) (lf 116559910174766)) (node (lf 14966579351) (lf 13490512009) (lf 7986913385) (lf 1130533258909286422)) (node (lf 130304007577765) (lf 135804250415255) (lf 3359035) (lf 1130537661385048152))) (node (node (node (lf 4764917767) (lf 8560262124484747264048) (lf 4764917767) (lf 4764917767)) (lf 7010591510958326464662) (lf 843877) (lf 139649654702126)) (node (lf 117110136283269) (lf 12819292319) (lf 1957999) (lf 747682759421771784)) (node (lf 10773348927599370608644) (lf 128656552321162) (lf 114852565098911132447113276) (lf 1130500274633703462)) (node (lf 105015240155303) (lf 794713) (lf 3375457) (lf 6494001586253917896712))) (node (node (lf 13422895238) (lf 1564861) (lf 1941733) (lf 1638472)) (node (lf 118209782145159) (lf 1581233) (lf 8389566549) (lf 1071941932593037320)) (node (lf 126456052375686) (lf 1712209) (lf 17047716032) (lf 1062946279485440048)) (node (lf 106114751783085) (lf 1826971) (lf 3187075) (lf 972878684514615316))) (node (node (lf 95118293049477) (lf 4362575925) (lf 16040911015) (lf 2064508)) (node (lf 1302683) (lf 126457260597382) (lf 8523800663) (lf 1062934733740933134)) (node (lf 15772000427) (lf 16443449557) (lf 3490077) (lf 1130522267014070342)) (node (lf 101716973740181) (lf 8389369885) (lf 95667980976156) (lf 8560081973902582349860)))) (node (node (node (node (lf 10000375941) (lf 9002803832771928522790) (lf 10000375941) (lf 10000375941)) (lf 93696104730988573316399126) (lf 14967038111) (lf 123156845821996)) (node (lf 1220629) (lf 4362592287) (lf 68726792233005) (lf 112162400469046)) (node (lf 15101075615) (lf 14564335817) (lf 206716105818200) (lf 101166076878884)) (node (lf 8707655931444491223180) (lf 9076798002144061571222) (lf 3506497) (lf 1130537662458789992))) (node (node (node (lf 13355786375) (lf 972891881070067792) (lf 13355786375) (lf 13355786375)) (lf 9076653869361651826838) (lf 1990885) (lf 138550545711156)) (node (lf 1237015) (lf 17114325151) (lf 140203773452463) (lf 101165472743432)) (node (lf 125355869642884) (lf 15906480331) (lf 2089087) (lf 1130512369261789222)) (node (lf 131403384971407) (lf 123709622509769) (lf 3514795) (lf 828759097586614280))) (node (node (lf 11476770955) (lf 2056381) (lf 1876133) (lf 123158993305676)) (node (lf 963870385950048390) (lf 15369674953) (lf 139104664576213) (lf 1107970729612066824)) (node (lf 7046750245) (lf 15034097864) (lf 3162371) (lf 138001998348358)) (node (lf 1466419) (lf 2056395) (lf 3416479) (lf 9076536757075279380502))) (node (node (lf 774704907278172292) (lf 4094074925) (lf 9076870068535266164902) (lf 9298113862040845713436)) (node (lf 10478164998020038606868) (lf 57729796874311) (lf 113039213249465437307715638) (lf 101165472841748)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3440927) (lf 1130534361642156102)) (node (lf 103916265447573) (lf 16980353237) (lf 1277980) (lf 1044936279626416164))))) (node (node (node (node (node (lf 1138821) (lf 8560226089090658467876) (lf 1138821) (lf 1138821)) (lf 6936804533563976614036) (lf 6510338135) (lf 98966650126366)) (node (lf 96217938911371) (lf 8389107741) (lf 128108541542600) (lf 112160789856286)) (node (lf 8117414155484147122316) (lf 57730333810761) (lf 140204310192311) (lf 1130533258775068692)) (node (lf 59926403915789) (lf 65426780905495) (lf 3309863) (lf 1071971070926241872))) (node (node (node (lf 1351813) (lf 8560262118987189125158) (lf 1351813) (lf 1351813)) (lf 135802505339063) (lf 1585320401457348688) (lf 100067235512366)) (node (lf 46732801187861) (lf 4228243487) (lf 139104127590605) (lf 138552693194836)) (node (lf 123158188507292) (lf 15638012041) (lf 2072827) (lf 1130517866685792292)) (node (lf 26941189316623) (lf 53332287348821) (lf 3293511) (lf 1130538762373087342))) (node (node (node (lf 13355901063) (lf 1098997068683182168) (lf 13355901063) (lf 13355901063)) (lf 12416630964) (lf 1876069) (lf 139650191573046)) (node (lf 84023517546408279781031942) (lf 175926223011888) (lf 7986913395) (lf 1130517864806744072)) (node (lf 100617059360903) (lf 15906480269) (lf 17114718431) (lf 1130534359494672422)) (node (lf 8781505959783715651726) (lf 761939) (lf 3244397) (lf 972878683709308936))) (node (node (lf 1155085) (lf 1466539) (lf 6912794663) (lf 139652204838996)) (node (lf 5972860937) (lf 125358554284164) (lf 139104664330421) (lf 1130500272888872972)) (node (lf 7046832165) (lf 14295916691) (lf 3514795) (lf 138004280049768)) (node (lf 16308953267) (lf 6510321741) (lf 3383707) (lf 828753601907441700)))) (node (node (node (node (lf 1204363) (lf 9076734923155465437220) (lf 1204363) (lf 1204363)) (lf 9002857884217955877012) (lf 8523604055) (lf 138549069316126)) (node (lf 95667109314694) (lf 12685058205) (lf 16040960235) (lf 7822239238048180518958)) (node (lf 10551960982613777399822) (lf 14027399367) (lf 1144050111280234678) (lf 891797948437413910)) (node (lf 95119232770189) (lf 122610110881943) (lf 3424565) (lf 1130531064315183192))) (node (node (node (lf 1543626759) (lf 7969885249331675054128) (lf 1543626759) (lf 1543626759)) (lf 100617327796375) (lf 15101272273) (lf 123156980039726)) (node (lf 99516339626117) (lf 12953575599) (lf 1135037413930598604) (lf 698139315229851656)) (node (lf 3557138469) (lf 630859) (lf 2072701) (lf 1130533259848810532)) (node (lf 91276186993368266130636814) (lf 729175) (lf 3359063) (lf 7674584199774221926408))) (node (node (lf 598025) (lf 499763) (lf 1908965) (lf 123158187999296)) (node (lf 100615985488007) (lf 12953526449) (lf 16577880243) (lf 1130531058946473992)) (node (lf 100067236438150) (lf 7449747471) (lf 17114603713) (lf 972874286937866288)) (node (lf 35737416622125) (lf 1827027) (lf 3424633) (lf 7674584203072756809742))) (node (node (lf 95118293049483) (lf 2056363) (lf 15638257831) (lf 1835104)) (node (lf 237595) (lf 127008023060679) (lf 1103514964915290292) (lf 738675560569667598)) (node (lf 3154485291) (lf 12544308436063486623764) (lf 3277079) (lf 936857584546742342)) (node (lf 11363716799950764785684) (lf 6241820701) (lf 3539327) (lf 828759099465662500)))) (node (node (node (node (lf 10000343173) (lf 7674638259462424887334) (lf 10000343173) (lf 10000343173)) (lf 11437512784544503578646) (lf 8523603999) (lf 109962706092076)) (node (lf 12013707411) (lf 16980091037) (lf 15772246187) (lf 9298113871936450363438)) (node (lf 8191210140077751713934) (lf 128107132035271) (lf 7986913369) (lf 747687708499165220)) (node (lf 130303739076749) (lf 135804116066455) (lf 3375425) (lf 1130538760896692312))) (node (node (node (lf 9597689991) (lf 8707836077074692112432) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925158) (lf 1594336947366314084) (lf 105565196386356)) (node (lf 954848892909928580) (lf 17114325175) (lf 8523735147) (lf 1130494775062216712)) (node (lf 99517413499013) (lf 1679437) (lf 16980549869) (lf 101166211096614)) (node (lf 97318524477583) (lf 729161) (lf 3408225) (lf 828753600028393480))) (node (node (lf 13422895236) (lf 1548467) (lf 15906676901) (lf 138551887888456)) (node (lf 819742003734659206) (lf 14295867593) (lf 8389566517) (lf 1130534357481406472)) (node (lf 1035927981531652230) (lf 6510223437) (lf 139654889996480) (lf 1130533260654116912)) (node (lf 105564995961004) (lf 1728715) (lf 3219847) (lf 7305649325995941199894))) (node (node (lf 112710479093893) (lf 4362575917) (lf 16577781959) (lf 2080894)) (node (lf 1269907) (lf 1035945575462789254) (lf 8523800631) (lf 1130534357884059662)) (node (lf 11745452171) (lf 14564368533) (lf 3522845) (lf 1130531063107223622)) (node (lf 99517816152213) (lf 15101305045) (lf 100066027552796) (lf 9002803831672416895012)))) (node (node (node (node (lf 11074117765) (lf 936849888703545382) (lf 11074117765) (lf 11074117765)) (lf 101717107957927) (lf 17114587295) (lf 1409068)) (node (lf 1946329107) (lf 8523358271) (lf 13429720636300764741676) (lf 9298113876334496874550)) (node (lf 15101075613) (lf 15638077641) (lf 206716105719896) (lf 138001058660388)) (node (lf 8707709976289488486540) (lf 9076770979996205891734) (lf 3522881) (lf 1130538761970434152))) (node (node (node (lf 10134610055) (lf 1044949475108126800) (lf 10134610055) (lf 10134610055)) (lf 9076653868811560468630) (lf 1925351) (lf 139650057355316)) (node (lf 2080563219) (lf 1581121) (lf 139654017663206) (lf 138001058430984)) (node (lf 125356406513796) (lf 13758980237) (lf 14093884496544902398014) (lf 1044926383417786406)) (node (lf 131403384938639) (lf 123159866687700) (lf 3539297) (lf 7969786148149640167432))) (node (node (lf 13624254603) (lf 1564851) (lf 1892455) (lf 1671244)) (node (lf 963870386419851398) (lf 15369674957) (lf 139104664576181) (lf 1130538755527983112)) (node (lf 3288653833) (lf 1728595) (lf 3293443) (lf 138002669437008)) (node (lf 12282405043) (lf 1663131) (lf 3441021) (lf 7969786155846221561878))) (node (node (lf 918820095354028164) (lf 4094074909) (lf 1908841) (lf 117658213859356)) (node (lf 10478164998020038606860) (lf 44535120453641) (lf 140204310421719) (lf 891797948303196180)) (node (lf 26941055082509) (lf 1761367) (lf 3473695) (lf 972891879123910736)) (node (lf 101716973625493) (lf 14832803997) (lf 138548935098396) (lf 7674737337554715590692))))) (node (node (node (node (node (lf 1204357) (lf 8707800041680603316260) (lf 1204357) (lf 1204357)) (lf 9002857885867424759972) (lf 794719) (lf 100066161770526)) (node (lf 96217938911367) (lf 12953559221) (lf 15638249672) (lf 116558836432926)) (node (lf 1302559) (lf 48933703852041) (lf 135805189939383) (lf 738675561106538518)) (node (lf 90671650296583557193433100) (lf 103367511432038939215151126) (lf 3391789) (lf 1130537660848177232))) (node (node (node (lf 1105927) (lf 936849889374634032) (lf 1105927) (lf 1105927)) (lf 101717107859607) (lf 1585320401457315920) (lf 109962840309806)) (node (lf 99516339626131) (lf 8523341871) (lf 139104127590573) (lf 139652204838996)) (node (lf 15033958558) (lf 128107668971721) (lf 2089211) (lf 972867689868099620)) (node (lf 61026184060967) (lf 6510288983) (lf 3391821) (lf 7969669054559328321544))) (node (node (node (lf 13356032135) (lf 1108004267937939544) (lf 13356032135) (lf 13356032135)) (lf 12886417590) (lf 7315693605) (lf 112163071557696)) (node (lf 100615985488019) (lf 12953575609) (lf 16577896691) (lf 972862740790706184)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 9408965512754617893054) (lf 101166882185264)) (node (lf 8781505959783715618958) (lf 1810643) (lf 3285391) (lf 1044936277747367944))) (node (node (lf 42334217805837) (lf 1466523) (lf 16040927463) (lf 123159664394326)) (node (lf 153937533648916) (lf 125358554316932) (lf 134705544077493) (lf 1044920335097200652)) (node (lf 7046733833) (lf 14430134419) (lf 3547567) (lf 129754721378412)) (node (lf 1089971177462849682) (lf 8389402717) (lf 3408255) (lf 7674593222366639472676)))) (node (node (node (node (lf 80273610948740) (lf 8560262117887677497380) (lf 80273610948740) (lf 80273610948740)) (lf 9002857885867424645268) (lf 6376054815) (lf 139648580960286)) (node (lf 783713206178758790) (lf 16980091061) (lf 15906726059) (lf 7896026214343152943150)) (node (lf 10671546511) (lf 14564270279) (lf 1112522164304265398) (lf 1044920335768289302)) (node (lf 130303739125901) (lf 135804250415303) (lf 3359031) (lf 1062968269717995608))) (node (node (node (lf 4764852231) (lf 7969930285327948841008) (lf 4764852231) (lf 4764852231)) (lf 135801968418967) (lf 1843417) (lf 1425454)) (node (lf 117108525670533) (lf 17114341567) (lf 1135037413930598572) (lf 698140414741495816)) (node (lf 29140078338053) (lf 15772262603) (lf 14020088513050675216444) (lf 1071946881670430756)) (node (lf 97318524510375) (lf 6510288981) (lf 3424599) (lf 7969732104954111623176))) (node (node (lf 9195012228) (lf 516147) (lf 15638241445) (lf 1572928)) (node (lf 118208171532423) (lf 12953526449) (lf 9224480056519836713138) (lf 1062934733338279944)) (node (lf 126456052433063) (lf 7449665551) (lf 16980385985) (lf 1044931880975925296)) (node (lf 4362477615) (lf 1827019) (lf 3449251) (lf 7674584206371291693076))) (node (node (lf 112710479093899) (lf 2056347) (lf 16577847527) (lf 138553498501216)) (node (lf 253979) (lf 118210990497927) (lf 2023543) (lf 1130512367651176462)) (node (lf 11745468587) (lf 12544308438262711230484) (lf 3424537) (lf 1130517868967493702)) (node (lf 11363716799950764670996) (lf 8389369933) (lf 86871887822876) (lf 7674638258362913259556)))) (node (node (node (node (lf 11074084997) (lf 7969786164642314584102) (lf 11074084997) (lf 11074084997)) (lf 11437512780695877238806) (lf 15101321431) (lf 112161729380396)) (node (lf 12013723795) (lf 4362592311) (lf 9224444023324234301610) (lf 9371900848231422787630)) (node (lf 12953313437) (lf 128107668906183) (lf 7986815065) (lf 792723704772952100)) (node (lf 6936768500368374268044) (lf 9076798002144061571270) (lf 3408193) (lf 1062977065811017832))) (node (node (node (lf 10134560903) (lf 9002983982254581809200) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651925142) (lf 1892581) (lf 116560312827956)) (node (lf 954862087049461892) (lf 12819226783) (lf 8523735087) (lf 792718755695558664)) (node (lf 125906229502117) (lf 59928820162573) (lf 16980484317) (lf 138001058676774)) (node (lf 131403519221927) (lf 123709622509781) (lf 3440993) (lf 7969741112153366380552))) (node (node (lf 1006739467) (lf 1548459) (lf 2007269) (lf 139651399532616)) (node (lf 963857191810515078) (lf 15369609417) (lf 7852433461) (lf 1098963530357309448)) (node (lf 3288653861) (lf 6510223433) (lf 17047486656) (lf 1130534360165761072)) (node (lf 12886352046) (lf 2056403) (lf 3375485) (lf 7674584207470803320854))) (node (node (lf 112711552835717) (lf 4362575901) (lf 16577781927) (lf 139654889193596)) (node (lf 1269899) (lf 126458200121478) (lf 7986667575) (lf 738675560972320788)) (node (lf 15772016811) (lf 134704738771093) (lf 3359007) (lf 1062958374113345606)) (node (lf 134702322573477) (lf 15101304989) (lf 105563585773596) (lf 936849888569327652)))) (node (node (node (node (lf 1155205) (lf 972878685722574886) (lf 1155205) (lf 1155205)) (lf 101717107957911) (lf 1843297) (lf 138550008840236)) (node (lf 3557007381) (lf 4228309039) (lf 139104127639757) (lf 9371900852629469298742)) (node (lf 12886196380) (lf 14027399305) (lf 206715971502168) (lf 891802896575283236)) (node (lf 8707709974640019669132) (lf 9076798002144061472918) (lf 3547567) (lf 1071986464089030764))) (node (node (node (lf 11208351879) (lf 1098992670636671056) (lf 11208351879) (lf 11208351879)) (lf 106115288719541) (lf 1990887) (lf 105565330604086)) (node (lf 3691241495) (lf 175926223028284) (lf 131407344877742) (lf 891797947497889800)) (node (lf 1026919682631049348) (lf 15906513101) (lf 14093884496544365527102) (lf 1130531060959739942)) (node (lf 7010555477762724118670) (lf 123159866687688) (lf 3195235) (lf 8560081958509419560968))) (node (node (lf 11476787339) (lf 1564843) (lf 7047274567) (lf 138552156323916)) (node (lf 1543675913) (lf 14295867525) (lf 134706483601589) (lf 738675560435449868)) (node (lf 7046832167) (lf 5839167571) (lf 3416479) (lf 118759605100632)) (node (lf 12148170899) (lf 9224371956932425629850) (lf 3506557) (lf 936849887629803542))) (node (node (lf 1171471) (lf 8389107765) (lf 7047258185) (lf 7895981169550786134046)) (node (lf 10537312397) (lf 57730333745223) (lf 140204310421687) (lf 1044920335634071572)) (node (lf 59926672416805) (lf 65426915254343) (lf 3490079) (lf 1130522267685158992)) (node (lf 134702591025317) (lf 16980353229) (lf 139648446742556) (lf 7969885242734605287460))))))
set_option maxRecDepth 524288 in
private def p15586 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8c44664807836a06dc48787cc900b203401385131016080416882488b4b089c43b45938f5a05a401345858a26203227dc47712051196246854109790f3616a83bc85ef011c17b425187f20dea122c4091131050e08380f9057a047a013c805004e037617c84868093001422240298bca164c1284027900a00a4013803b0f5a01143eb890d062e121a013c029004e20143fe87f7009200dc01c87d70fce119406e825510060e041e682ea81bb00e43f380350f9a1fbc0d28027006e1f5c232825510060e0417585a50b6216140a18213101a11a406e4049900a00a43fe8049007a1f341a7880908ce23ca024c7ad0fae1fdc06f87cf048a01243fe87e708ca009c0ae87ef059a092412381f3042213ec17585a50b6216140a181a303ad13ee3fb82cd048e09243fe87250e460e14406822503ae021c0d8811f051a09c2122c7ad00861f5c486803f0f9a010c3eb87f708da1ff401380030016037c3e78887048a202c1088229101a131427d853b06ea02dc11f8806848b1c943918245048e053c0f981fb055a09c40dc890f869e2022482c449120d23de22084be805300a43d68805064b0c9402948ef81c21f3c449c015009d172e22588fe879f0f541e783968b43004c02740dd864a037219ec01f067912760fd824888c7122c24e4445821e022a219c1b511210cf61a282e280570cf41ef4029900a00ac2228463112616843f3815d0fde1fdc3fe880d005210cc2e54893888a23fa2d0c44511f500ae40285a1089200ac231c46b090500ae2d085bf101a1ff40158463121211b43f3815d0fee1fbc2e5c911100623bc1e6c5a50b6216141e682110286068c16681d689f7118c11d83850b4a13ec2d885ca900f10bc2ab45bf889223fa2d0c5a108d616fc4018807101a120c225890e900f200c48287e702ba1fdc3f780e30fae08ac1e645d588d60c4618880dc8b7f23dc2d0c7fd0056201c3fb88930fce11940ae87ef11e6119c2348809101a122c488880311de03942d087cf0baa0b342df8249086a0804262880a92230c84243490f8a2a202a479c44d0905224e23688930fae23cc486c0e3100523ce06f87cf06ea1134479490b85a6049a484c4490905241e24684b0920b11ac3fb89038452054a480c48d097d23fe234848291fb112447dc46d090523e60bb827091ef11ac18b82f291e7008c47948f588da224a479c32105c923c61e687ee91df118c1bf82ea91af0acc46b48ed81fe000c0058375016923ae21783be910f000c0058377040202da1e6c2cd048d0e36159888687130e341c483de873f12bc22084e8873b0e741e6839e91d30d841cd48b388ae0dcc45948e7803603fc46248e5859a047a471c5190fee0804405423b88c60e1417542398472097411d48e18896121246fc0070006035246ec00301ad09561948052841f0104179420b841e09541054877808e21da46dc31d01bb113424040d981ba002c06c48d980b201ea46bc20d04852356158823291a7024c06b48d1907a20ec28c883e919f016404445118a4e14942aa450d8a1a10fc28848cd88ee055244fc2ad113d232e10a88c98bd216462e78590918f11bc2a0850a918b016403e48c386c6133a460c059011522fe0b8800e917b077413848bb8a2a210a45cc023016922de23984428c6f22dc31d84d30c6d22de26a84d70cc51a8627986a0911f002c44742fb86120bec36048b582de06fa459c32300320b92265c4430a52132c1ef48b1864212022ecc4670905157e2ec855f0b6a108a2e6c51b0ac315842e648af88ce1202456c4bf02de09c2455c16f00be0222454c0930169229e07782a1017e042a452c0ef054a020c08644db89c2136c22148a38506126c29848a18b7216ec2cd489f82de074c0e245af870e16bc2bd489d88b201560ff813c80a701540018052913712441994899884a14fc44bc5e30b6522562e7856e85c311341704893844e054a448c46d02a1223e006808a911b0794138488b83ba08d2444c83b107a145c4204887885e049a2a3c5270a8d2216012800e8b930c442e4488388b600941714881821e03540068088898f131c28745c988d60bca0d9c10f1101018e07b8062835f06cc0d782708aef17242bb457d896607122b1c5630af92206045800d01a921fe293815508e611dc2a3487d88ee054a43dc09701a921e604980d48b9317942d940a9815e02a400742f788f20bda2b5c5c90ad517162e485c490ef11e40a945ad8bca16b22d4c5710b69158e2b185a88b0f176c2c3487590aa16d22d7c5610b5d21ce144886890e303cc07b808a8bbb135413f852e8b1b16342e785dc891305bc0e04487890e10dc244486f887e110425e45df886e10e425e42c5858a177a436c065093221a2435c2a90d01219613e886490d305bc0ce48678a4a0a4c25585388987148426148658a420fcc26a852e90c7167415f48618b2e15c62ed85708b17176c2c5435f86be0e1a42fc09b09a20dea42ec1dd10b705bc145827090b303b41f980fa8b3b21542cb45698ad216b41c344c387e614ba260c4c1087a130a2b3c5670b3916262f2858890af0d841bd48558bb61762429c59510a317942bb484f8bd615fe2dd857e8bc717942f1484d80ca06722b9c28b0331159616084298bc617942ca42c58aca15ca161c2c504960b0a213c4290786109a425c2970585212624b826b07bd) (q (ReplayFast.packedGroup 6 0x10541c6412d84f604b40f748ef88aa04ea451c09b1145025626680948bd3146c2f484348afb01fc2be48eb88b211540d0480b8812202a086c3ef021923560a288d49187103446148e3853a10d242ec5e110b909fe13f84d9073d23660ee8208901b105440648c9919210d22c6c27f0b1a0e7a0a7c473029d235e2f1838c9033056440c45d18ace1742466c855073d230e27984349177065c22a813c91670a141f98499072922961b08398914713441044563807e003a1a8c56306a1226e1d38426910f0aa421a884f01dd220625b838c813f027c07d458d8b1a07b243ec8550865219e132819889a70fac269839e90bb134c0cd45e98ac217a2424c2ad0389204627c8434842b030c10a480d8546202e27a843490130ccc1ef4237817613bc11b4095812a079a0aac03f02a9201e02080c48063116c18d803089f700fc27d4805887e23da401c01d02751f9e22d87e69003113c2ec47d780421f5a264c4c903cd156e187855a8ffb116c01282e680bb017444d47f7892605e217ac391061e0bd23f7c02104061c823f3c02505c91f6e21682cd025100c600f80308fb303fc46c47d7889e1f560fe813c841f11ac10747cf889e120a0f9c32f03e51f360ee8236890b00f44604315864e121a107c315041d0c5e235831709091c9623684848e4711e40a8472188b204f234cc1dd056208da341c4370275179614588688bbb113c09d45db802e01422e9c017020d173e236844f02a6054409e823b0275171e22d813c8b87116c09d45c185f2014a29fc017009d0b1e2ac8551058e151a10ec541043905560de847302a913ee0de84fa86ff0dfc1c0853e831f063c24785a28b7700643d645b988ee05422d8c1e5044516ae0bb84428b4f0de417345a58926168e02d817887070e0c3ea459f883e049a2c9c5df0bb1163e23389088b0b112c2ec4575856a09c22b7c41f024115b605580988abb157434180bf0d31157606180c10d01156e1ba82e48a7f0e14408437f8fb20dfc3ed453d83be026229cc7fb0fca057c3f6438387020e0c4004533883a0452298c33100c514be38f872107bd0876437821c89f711cc0a842f588f20bd2267c03d110106ce01e81b2898f14ac42444c3806a013a24ec5131175043629088a281f703b407d40ef81de043224bc5210a6503f607680fc821703bc085410981de042221ac5230a7910ce29085dc873f148429743958a4214c21c6c5230a7d0e2e2cf8574868316ec2dc43198b7616aa120c5b104810bce2ed85a6859f17942c740018ba60002165c5c30869094e2e084348003156c00042418aba0002115c53508a20e7a112c0370b41088e29488c2843f104c452409981ea0262108c529099d0416078810483e714ac24b411581e604520d0c5250a71066e14284c28203010c08040b9808623d2048c03f086501261ff886680630d041714027804e1ff404880b9006200dc01787cd0092013a013c0b90062009c401831911d5009e01880270a2e14643fb880d10160e5423a822b098d041e0cd8257034100c605c80310072041c401821103e60242108c0b9020e200c01880390fae00cc3fe81f388f20c641794107817200c401c88ef0fad03ae18982f280631f5c3f380eb100603843e78031012202e400a803b009d03ae05c803101220c6402980b8818b11c41794091812202e401387f7018a200c28b880d093a08ac12087e6818b1fdc04880c50fde0b3c1248247043e088c392872308bd031601380b9018a203428984fa818b1fdc01380b9093a1692048c02701721c8c3eb80eb0f9e03843fb880301220be400c88b31016144c406842f05a20efc1c58051024e00d408a825d04a6235a048c7d701d61f3c07088030fee0b2c3f782cd048e09240ee8091018a0e3411e40c58e461c943fb82cb0fde0b34124824703ba089422f40918fae03ac3e787f701720b2c3f782cd048e0844070880301221ff40f9849d0b4620342e383850ada0314217810685971f5c07587cf01c2200c3fb80910ffa02e42c987e703e612742d1880d0b8e0e142b6842f05a2091c10880c5020f041c09340eb8b0a1fbc16580eb10050b2e01388e305961fda075c5850fde02e43fb83a30136012c16680eb0ade173c2cc85b7084e0b0c217864c8f5b00e40274585804e16142d2c15f0fcd164e0af80268b0b1fdc05c849d10090cf6229833c88bf075c42d81d885d700dc027423b856221720f9c0b9093a203401c80270ffa117c175823b06fa1f5c11381f289f722cc405449d807213ea165c2cf04910906013815f11e108c601a80508443013c002808c843b11bc46641f38172036c003804e820308c443e40b98f5a009c3fb85930fde1c8c39281610fce02e4023847902020b2c2d287d701be12743e740b9804e1eb43fe81610fce1fdc2c987ef0172089c0218807029902e63d687d7121a009c3d681610fce02e43eb89030f9e1fdc2c987ef110e202c16685850452091a0d7c477029d02e63eb87ad121a009c3d687f702c21f9c48187cf0b261fbc392872306ea0b3401180b9043a053412081f3035d087601387ad02c21f9c39187250b261fbc3fb89030f9e1ff41ba8023017204042398809043a08840a3827103f60d3c3e641fb80be0232080c15302a208740d740b983f6040405c490381be1eb2475c39111d523ce1138246919b150428448998086) (ReplayFast.packedGroup 6 0x84c367834b0eee00ec491421380ca084c17a802f008e0c4217ac21305ea06dc06a831186961dda17ac34d0f3d0b8602a813d03fa0dea16cc4710621084e3a081a902b21cac227834d0bb21e7a0f5c41501dd06a63a081610f2d069e01a8870834b0fcc14283948347214c15f40d5808e1c8a05cc0b90e6205a439e40b982ba05843a7408f882a203442788a6808b00bc00186b7008a1aac01f808f04b209ac06a808f005e01143558041007e00f422486b30d6e09ac130858f0da607040d388ff0171023e01780450d561adc04786ca81731abc35986bf07a6098413383d90db608f41d0838504261a3a047c03f02be1aca022c6b7005e023c35f80470d6601140af86ca808b1adc017808f0d7e011c022826b0d761abc00182590346112405c8197062e1f5c36380e10d59068e35b802f011e1afc023826b0006096406ac19d0173177448e408f811e1b1c07880f3024210b405c408f811e02e61a586c2811f00bc04786b300861abc1c083a307a60f6417483990d521adc135825901e602e40d181a90da603540ce86cf0302020c33f40d588e6240205cc02f011e1acc02186af07460f4c1ec82e9073202e40a280d507021aa435b826b04b203cc0ce86cf03021a2c05f867e81ab09ac03f8261038a07ac135807f04c20714246802f0292000c12c826707b2065c22a88b7027a0cfc256891308ca084205cc02f00861abc1c083a307a60f6417483990c55023e1d1807f0d6e00bc001826b04c20f2c1ec8141034a06fc48e815f0d961aec22787d7027a1ab40ff86d706f60dac314406b81e203cc168811e805f248c135826101ee03cc18a82f501721db406a8785005e0704047834f0de100be01782e1088e11b403540d5800200bc170858f088d02e605c82d9005e0cd417082f5088e00041ee826b01ea09641e983cb07b203dc4428197120a03541a481630e5d0b6605c8335005e0b8417a8447000209ac07a825901ee1afc4428197120a113205cc0f501ee02e416c88850d610b6605c82f50d7e0b64226c3490da50b6612c826b0256065c017800105c2111c22480f501ee119c482848105b2003a05cc02f05ea0f7407a83d307960f6407b80b905fa221406ac1630a5d02e6017800105c2111c22480b902ba23ec37140b98172035412c826b0256065c30b80f501ee003c12c826b0256065c16c861481ab00bc07a80f71242247406a86f7001d02e6017817d05c20bd4223815d089a1ce438f875901721f5c38680df0df91136017815d02fa03d407b83490696221438a872f124e06f43764447889a1b2a17ac2e1088e15ac36580f701ea003c01186ff01be1c3c17a84b08b03037c387456b888e11e403544478b920b8422344b181ca1e2a18ac2e1062a1b2c017844d81ea03dc4428068888f1b2c017815d0e790c5613580f701ea096418a8885032d0c5618a8000888b18bc32781cd0c390cde07880f302410c56224833f096210f446d41eb88a607aa170c02f02d20b82171c46f08c90b8601780f501ee2214113c1650d6107ae19f89068267123445b405788620482017c02f0e9e246c02b80190d6d015e0b381610e2e1d1c39880210df203cc113805681c7059c3a387d50e2d0316229831b067e0b8a04ec42f05a2048a017c02f123501ae4848000805f000422480250032008c38b86b70df205643a38731017211b438488b101c21d32000c91b0002009400c87170d6e00bc0b381590e9e1cc422683210e49015e06f8708805f006435b80230df203943a6400192360004017403390e21bca017c02500321cac0b186ce802303943c7400192360064000891b124a027401780111252008c019833507960f64170831506f5004604e89251236038c0178181002224a401186ad0266160c2b5805710e21aaa02bc05700d500be48d809d01c600bc494831d00670594365402f83020964135819d07ba0f2c017400184b209ac0ce891b013a038c0c083dd07960064000802f868e0cdc36140019236249404e801901c60604008892900460c6c35681330636031435f802f10e21aac02b8000805f03dc01780330d5611143574133888e04ac0c08133123a05940f584730d96238436b400180021ab2071c0190d51027604e892502d21b9c23386e702c61f3c36f409d9236038c0b4802500d3058c39440018b02160c000856b013a01a2071c16301c50c1e383876d060e1dc2383c2fd06021df218ac46711c1038e071804b123a200449240e3924a119c0c087cf0e3602e4383892b062a038c393492b84b209ac0ce83dd07960d1c0138337866e185a494c02500321ac2492c26b04c2249443881c4844f089c46f40d581ea03cc06f871b0e0e089c06a49259242248c4928926921b102c48646f780461bda493c6b1123a05a40a8846d0e5124964918921123a058c0b2815108da1b2a491c0191235248607a80f71109247e14d82be923b24740ab81630d65247638a815d0d61246e07a80f7001d0426060810880cf019c07e45918b22166248cc3e9013d245e06480cf001d24561ce83a106c20f02489c4dd09c6110a405c4091016225c21144ed887e10dc276480b8546202a2bbc577084d243e03a8104921b03bc481c5770845071e02e83de831309d40e681888387071c12f81c2831305b40c448f7885210d247ac3e7086523c61b3809884f700fc0a641ef8552))) (q (q (ReplayFast.packedGroup 6 0x14ac47c41b9837208d238ac0cd018e003a388c70f008606fa206c52908191c3e0e281bf08e6054a386c05f0fed01461ec8050815b100414680ac842b13dc10a457b8af62254073470b822e1562384c7071006081211bc415055221442f182368e0f081422c82088677077419d4533840e1154299444d889a09c2381c5eb0afe085a37fc5e305e91b5e20d81148b3b16740cd40a181421b5a37ec41b01a2045224bc38b092d1b8e23386e2881f218415f4219881e086237cc3ed0df11bce37987f310321efa379c6f302c2059c3f146fb87da09dc37cc0a101f500d601a8039037d07de13281f703311bde0b0882a8de71ea40ad87b28de300240a646ed82d2057441046e9850a216235dc1010731150e04e86ba8a1f1f7c3e180df0fa108ce0ee823287b300dc1ec44978bc2125a1e5c50f0a860f2a373c5d909061b8e23485468dbf22ac467819c8db713d418e431f87fa0c7a031c27107b6018a36bc28510b20e2c42e436986d20f7a369c2a71185088601a82208d9f00f445541a7826e069a35fc84f03dd0b0615c82c08d6f237c17546b3856e216a1c0c3fd07011ac620a88a68d5b000c0a646ab852e0afa0aac41d05760552354c1df01260812347c279073d1a2e2828546858312ec25c85228313062413a85870581158e15c84bb038211dc1cc41558ac605541cc467f8a6a082a315c4111101185e1a185ec846f0bd411b810a8afb07bc2be81ea8c2b14ac0b98270896301e425842c18b2e0b02014c26103b600a22e4c0f503be216a0e3c3f3050a071c07d455b810e156a056c0ad121d071e162819a8207040c03c81c68b87010c0a845bf89d208222d7c0a7015a003a2d3c29b0346085a2c1c85301dd160624681988ad70a2c13281f5032d158e44c887f007e038a0aac15510fe010c08a455b810a003a299c2070412008409d452f83be003a291c85b03c2110a258c401020901ee03d820c89031344106435f8a060d7a232c1c1086a0712226c32f066205e2223c5ab04e110d601f8152881b078413843f1887610dc28743a585160e921eec01f05cd0f6601a80e287970ee445243a5833207c60f882708733107415d8546870302c4082436b8976110a1afc4ff08850d3e0b981f28687159c15f433f852201e40ce433b856609c218fc28b016201e4082419f820e067c0b781d6835310140d44109881e042218ec415110d027e13e809e80cf0a0403342f5882a0bd212ac2a304a9047e142811e84ff0fac13f43178046156a048c45701210c5601285c286230aa442885e3082a0bd408584ef01760e6a033c3f100cd0c361f4827d0766108c2d48918815f02bc08242f5855210d2130c28507e615c442a80fb1146066a12ac40d10210916206829d09e623dc1614227880a0fa421142198b5e042a10bc40f0182042a109c40b0a46109412285b30966214444f807f01dd07f6151886a836b108c44b843483530e941af40598382071402c8562834f0a2c4338206824b09e4269411f87e603f2071c2bb0a65038619d834307bd02e610c824f042d024601185a6808b03d407b804480d711c425e4069807e230202ac4ad00ee12ba022c01d001d00be186833f11050006000805501220114034845500f600bc001809d027a07f405c804300d605a42c086fe80d7024402280b900d201ec017804301c101a6034874f02ce1c5a034c16900d10116048806b008a1adc365807b044d038604887090e9e059c38b845500f600bc00180e301be1be204ec76302d21d1a048c5bf013a01ec0358045121211b407080911212098423683d308ce151c04e844900f600bc001813d00d6011407081ff0fae0f642ee83cb06f60b442a980490ff9038639a815d0e8d01ee00e807a813b01ac47e891d0e621c5c0ac86b680ab000402a8011804a004202ac05500d61aec035805501c223f404e40e18d761cd40ac871a813b1d8c0b3871a80f711540ca813a80d701ac01b80f101e60894070802e80d701ac04e8015064a01ea070c2d3023d027604e825500d61c2c37d80e10ebd027600c806b00f71d8c035807b013a1d1c0af8734813b00e404e407b80d601ec38d815b0f5a1cd204ec5a1005d01ee00b801080ab03c407988e4806711bc25f4011832623ba000c0110e06008c000878300660c743cb831b0f1e015428c87a080ab004438180f501e20de405a401180021e0c019831f0d9e0c6c00840338066014c36740338066121c3cb40338066000c000878301e20f2c1ec80f302ce05a439587670ea6116c09e8055059a0b940fe8125085a0dea019c0f701ea003c07b80f5110a1cac24387970032059c367400180660004374826b04b201ec07880f311ca1d9a048c0f101e6027203dc19901e203dc00f807a806703d407b888500661ddc048834b0de5024600086e9003a03c407b80910ea6064403d4091806a1b3c048815d0e8100ce01d86cf01221d0400086e9006606440ae87528123000437489210072010c388803303221d4c04886cf0ece1f5c06f870281231b3c0b48796806700742e1400180ca084c379803300021d02019c1a70d9e050404882130de606a43b387d70e0600cc01e80df0e2100ce10980328123069c367872b0122059c3cb400181ee03cc01f8001036a0222048c2130de6019417a8741012200fc01742f58e56069c0ac86ce834f084c0d386f28427) (ReplayFast.packedGroup 6 0x11cc0df41b5854e0f9c0da42c7802e130a129c2d30aa508a629285270aa10396294852708ee08a428540dd80421f52018c5250a4e2102017c0dd01ca170401782f904b609a43668775062a1d7c44187e706020bf418f87610f0200c41b983750fb60822072c02f0b820be444180e504a60b1c36082ff085a1b22163c303061610b43b94253805e170407282f904b609a416386c105fe094c36442c7805e170407282f904b609a4181830b0ee6094e18a875f0fce00c418f837306ea04a4166820881cb0bec36283030edd01ae0bd8882806300c418a402f85f201ac3cf802e80d70be40358883032203940bd419188d6116c28b873f02ba1d420bdc3db079200440c8834681cb01ac23583d1079214ac1ed826f08b6132c3ce817b0f1a039428a879a81cb1fbc072417b88b60be4421847104b60f441e4852b07b609bc26587e70ebe09a418b837304120f44292817a80d70be4184830b0a560f6c13783d10792149403584b308b6210c3f384cb04a6144c1e384590f0e05ec3c9425387a20f2429583db04de116c265875f04b6149413487950f120c5c1b9820902f710ac163406b85d21c5c035852b07b609bc1e883c908b61f9c26583730f4a144c3d1402f88d61b3423f845b108611c436a83d1079214ac1ed826f09961b7422e82f9004a11ac36683350d8a00bc0bd86d10b8a122c12984c50db2227435e433585f21f9c18286c906e6144c36c417b908611c436a8883066a0c540bd802f08c61b42235c44f08d5145e29585290fbd14263f383750fc50e3e294852708ea0e3c2844031804a09b412d803088b314a429281ff08b103161688510806300c4062819c81cb0394380446b8a5614a423543c78a4a144c28b876b06e60f1a0c9c7690a5614940c9406b8a56149c03547178ee61e4423888428327064c38b47618f1a0c0c364431788b60c5a28bc5170ec1210e295852908b6110a420c4310aa1176e01c85da893719cc24d865c907f18740e8864e8583149c16041f9856207e241ec0bf0af6229a3a9c1ff0ea506460c88314816b002c05a4823817e0a843cb481987ea0edc42b4343868616f2408c41f0aad200e1d984268f0b0afc3c2859a90030fa42fd47f7857a1e2a3f9c7b70e1907ce24f81f289c3129427081a08fcb09cc15f43a7880a0e9c211462b807e224213ec2a70c5509ae13e891884b309ac000849904b20672109c2a904251ea60b28157104515b62b687a8834f112c0d347cf88121f3c21147e386e60822130c04311a5047e130811f04ca2132108c1e109be08423efc47908850f761a283dc8faf1efc41447d1851e06823e7c8d70b651f1e45082c28ecb0784111473388060682379c6f303e21d4435c81610e651bde37b87488b7300fc2dc438184ca077423241df800e077c05586be86cb0a341c0410186ca040219dc0f306751bde35e81690ec91bb637686f681fb09dc07e4099851a16bc29780988b7309ec2dc87cc8cb30f941f186588f7f1f140b488428f7b112c22782068437232410d47b78852238a3dac875073d0c6618c859a8f67098430641f7851607da3d7c28f122606820dac40903691ea63f8881702b21ef2376c6ed0f52057c3da47a98dda1f1a1b4c1df04d207841b447a1851a14bc2d782088adb15b43db81570f5d15b60b1815d0fd104060ef856c811304040e14005800a000c044467b87ce0fa41f1867a87bb114c1ee479f8076176a3cbc40b1206042a2c1c29b0b0507e61af854683e307e40f845758a4e07742ba41678f2e1e7c0ad81670f691e7e3d581610fc91e5e3fd882102b21f1a3c7c26504ae083237bc8130dee1eea3c5c41f025108ce01e803f04651c1e2978270878f10fc21b84e8824b049413c88628133041400783c7013116fe38385be8f0b0d04213456584ea09e430f44eb853a1594461445988b213aa3bec22f0ef91bf600286fc8f070014001808a8efb025c266c4cd03cd12c614884b0815f0ff41488073015d1dde021887a8ee3106c474457d856215f20f6c27303d91c0e15e8126899711d4265459185521c0c46140b98d56164405c4293852609c23b3c06106650236006800b011900ae1fc802a8c2f0a4c2558759009116360e982ad05121d9a26cc29d0c2d0fae26c83eb01461632162c2730e19029605282c504fd0a8e06182a28e1b0a7415f468b856a1a2a235c46b08851bf6001808c89f30acc37e41b984ca06e21f6c1bb0e190e2e1c583ec85470a8c27c88cb04a91db60a281be8afb21442f1823704ca15f23b3c16f072a179c2bc857c8ec7113c083438b8716178443243ed87e6027a07dc46d0869029613e83ed014a03ea1cac28507e615c442a83948afb0aa42be4395823e21b41ca475f804a171a24bc3f3050a125c08f4759833a06643a9c01d0e411d3e0b281630f8d1d3600e801b04091bfe37f85948e8f210441f851310790dae25c836a8b9b0b0c27785cd0b3102d600180b48e830a3c29981a08e7b22a435f473984120084103473581fe1c22398c4150552042a397c28f09ca0fec0d041eb855207aa395c6bf002e0812037c17500de14c2394c44f0896082a393c0cd11a912be22884ae8c2f185c1c641b98a8206e2392c14511aa00f40e147238832151a38fc28d070202c43844069838a01a40e0471b82ce1eea35fc2050e0e04ea358c6bf0d611c5e22a84ae846b)) (q (ReplayFast.packedGroup 6 0x65c09a82ad00fa179420680010b920274189848d0ab605a40be801b00ad05f614380010bca05bc0cb8455085e05f42568537020a04820bec42f015505a62188359015712c4090409d913e00fc17f4057855a05bc02080350bca0a1c0cb845511060cac023c8fb0bb20bfa00dc2ad02de00d4143819700fa179422a84a30a46052417f84670dd900060b7807d050e0ab4000856b04b209c2000c07d055a17240b7801b00b200042b981370bb20ab40b780010ae60a1c03e81f504e2011402080f301fe015c04e40418082011c0df409d82de00042b98287055a01f40fa8271008a23b401a80f7026e006c19582e5013a0c1c36186c7060a1b2a04ec2ad02de00d41e980f30dda027402186af114a1572000c07d0932000411d82ad01fe05bc05584370952239c0df800902a502ce05982fb0e361fb2059c74f0ff605a43d540ab855a01f424c800102de0a1c206801b0b9201640ca848d0a4622dc233816480fb0a1c13485250a520044103807d05d21144274828704d200441028379040d01f614382690022081404d820709a214ac13685290a4a0ab4114811d095e060427480b3015601f40be85f1038e187a0c0c269050e004422b820680fb060402c88b7037d0026004800300f9068e0d1810a867f12ac19f41f382ee07ca1c8c7c710050e3e38683110b290dd628084fd0885089e1d4822686a72284211434b853a230c2148302862705bc0df88690626065a1a4c57b02150cd62b888550dd2217c1cf432584ee103c37c431f87c6108a0c2c01f07ba0b9c22b81a081d700ec075418180361f620bfc6bd0022058c38e417d802205f438c86e5030a1d520bec01102fa0604396417d82fe05f4375418183021b8207bc2b102de077411d85c901ee09643a6800f04661db218dc2af0e45095e132825704090c5e01283150bca171a189c45502650c3e00388dc861709f4427821e861309dc355430384ee1c3217ec2ab05f90c0611f888a85ff0ab40e9848885fb08fc3e642fb85a60b4441541658a720bec0b2815710410a0614086f885d309b417442fb9026056c41542f9883e1562174c01103310b860e9808a84630fa411842cd883e1c0a163c3a901821e5a137c03104f20d0a131c3550849094e43e85b484a3028c41e4231884206d62d4826a83570a540824191850e06420c9c7f50fd605743d8419183ba08fc104417b80ce16a421340dd83a621ca062c16502ae2092017c02f1059022e15688b480d710641ef40318766108a017c839070a1f7200bc48d091e0712008c017002200c43bf88430ebe1d740ff87870a3214543c484690f01005e3af825b04d2031400b831b0a11005e062875d0023005c017808b032601ac06e846b032200443cc40dd90861de43ba801108da1d2c0ae873a80d7064c045802f00d61de400881690e9501ae06e8353035601ac0bd830f04c61ff20d5c75f0326116c28b826e83271d7c06e81ff01161b0436c846b03561b3206ec6bd0116210c06e84790eb5037606e874902ba1cda06ec02f0325022e017808b00221b443b48011005e0d4c035817b0ffa098c190879908b60374382816101be1d0c38982cd11e5022e174835310861d7c22d83c907ae022c236823106561f9c37b81ff036908c6421808b08da1bdc062c42f0189039620f85508117210c04580e50ea2119c1a4875681cb210c04580e50462119c0ae873e846305741a4874481cb1b3423382508117022c11886b8811711f4072875e805f116c045825305c2005c163802f0d810b1e35c86cd0a2e08c2017c25301160b8400b86cd0d7200bc118c15f0d6900be045801708b614ac29488b704a1005e1298017058e0be200bc017058e0bea00bc02f0ef6005c1898025069a08c200bc79f002d0b86045884308d6119c19282e085f70d2c1a486f485c31b04128c3490da9022e045804b09320d4c42182e104a6064417d832b04a10bee233846d05f60bf40ae83490e950bf61a4873a85f71d5c0ae874484a71494293825285c3022c025849906a61d7c22d85250a4e11f4128832b0a2e094c137c47d01c9094622d83db07920f5c44187e700d60d1c37b875301ba0942131c45b004a0f241eb82e0836b03741bd40e5809609b413782630dee05a4379408b885e039404583cd0ebe096c13487fd06e60dd4062820881cb10bc1df808b89320d4c4218315004a0f6c1e883c905f60d1c038807901161f9c1ba837310320bf4072846f05fd039617d831507b60f2424c8353068e01c404587e705fa096c1b9875f04d20dd4104881900f205ec1d1826d04c60c0427780e5038206d2180c02507a20bfe180891485fb210c3af82f107220404442408b862a0bec1ed83c909320d4c1a3807102f60e8c421802507a20f5c190830f07760bf417f830308ee00fc1d0891701150c0e1368263038211ec27781b58a4a149c33986750cda06d431742ff88de0e8448b848485fb0bec1dd830f06420c541ed83c909320d4c1a3807900e205ec421802507a20f5c17e82ff08de0e84180c91702410bfe1e8826308f60e4c08a812085fb210c22d852b04da14a41e8826307ae22dc23b81c50742010c44280cb02990bee44183b90ff908c626186ee8357144c28c86dd071e1b22017c03b0a7d005e00b84b3005e09b413185db04621cec37781c90356189a17cc52b04da098c29384bd0982) (ReplayFast.packedGroup 6 0x66a0c1c417060905e6272804882d709cc1c7415f849a08520a5c0b1103103ae14d81a2818b09e448f40ab8836229203dc287117901d61b683c506dd01ce23a80ea80b70314055401f8566077414680f101620d9408c8117003e016c0c1844502021854039806d001e01ec01f814b022a0f4403a407b856607742228615047a01ec2888075867601d427384df088501ee0ee807b02bd016e08c8117051a0774058836500f60acc07882350a220cec11d807509ce137c221815f00b615520afc5030aa904ae1b280b1051a1c7c0c6820480eb0774106818d0629016e1cc836b0b49007e00f81170c9d007e078828d01620d9408c81dd00f6045c0ea8075051a02c41b28119003e0b0c2cb858710aa09e40ee807b022e016c1368667048a0eb4338812b041a134427384df02be0e7c27783ef0732196c249836b00f205e2095c16b00ca04ac0c681870c3501d6078828d01620d9408c801f0586165c2c388550b360d0413c81dd00f6019408b82b307ce07141d384d111b2083409581f102d6063413681870c31007e08c828d03ba02c41b2807b0cde007c0e68065076601d431881cf05860e442ca85970b32178c2c485870ac206b40c7807f01c613e433b86d30cd506b608c866f016212c41aa865e831f073c14c861f0aca05b40c381ad0256056c10684d10a3d01d614681dd01620d9403d81cd023219bc00f810101e2063c2ad807300ea187c32f81d106aa0e420c7c2b301c613e408a86770cd60f44122823b03a2187a00fc36503fe007c38a418383ba02c4146836503fe1c5400e820d00e6044c03d811702320ff4078844503aa05ac0c781790b4a12540c184c683ff0d9414681dd016201ec08b811901e2016c0eac5750aa9073614681dd01620d9403d81170ca101ee39784e500f5060e268872f06ca01941468117023202c40ee836106e21c240ea81ff039a0ecc41a831d0fe2184c3258651030610141f387b508450c762aa83b30b9a0e620e6c62d0c9a186c3338299039a159427583ad057e19c42cb83990b0e13bc0c3815f02561202136c36500b602c41fe826d01e2106c27c836107be125418e83ed0d16155218ec4b106650c1e168800082b31f140ac87f8860b0d841db839a83430ffc0d04301801e05d445f868302a10bee0f188f085d30a5439942e5800e000c06d41e583ca09aa06fc7d301be1f120dcc2b5037106260e68188858309cc2d342a381e61aca0bfc17f0e910a4e155830084ff0ffc270425b84b60ba2134c4a3069d09761e5850a820703c40814259851a1cd20c4c2990311086e1338368841309741c041a78892069a0f8c01103e1067e14a8049095601e425887ef033d07f61a1842283ef149414941f5857209c20f2c5710b6a089a0c0c4d10301076e43a83a680fb01f412783ea838f102c45341c587ce1a3a0d5c59d057d06561d9880a8327102c1d983e70845060604d881882fb10241c64169875e0c7a0afc51b0ba20b0a0abc4030355050615f85d10a3904ce37f8302813b064c04e881b02b21f02055c7e902be203a04ec16302ae1ee203ec07d04fd022e1bf83830ffd01f62f085670fc901661a982c280af160c1614055856205bc0e280f1052209c40f181e5062601160368073001d01061ab86528037126c30e40018036096403e82ad0b9205bc14382670e9a01640008209040a161402280350a85006e03e82ad0b9205bc143885b0476076c00d80550ae607dc09b801d00b20b04020807900e20124383816f055a015c2ad81bf0086045420d86750c820a8c33440578c1617ec33a858d0ce5010603e82ad02de01542b981370036172400e8059058212cc020823b00ae022c1aa86850d461ac434d408b82de01f411d801b055a216c02a8573003a07dc020841f000202ac1ac806d0f4200d428780430366022a02bc2ad022e02aa02ac2ad050e000400d8195041614d40b7840d08a201f442d8041083e011c02a85c900b201dc256843d070101560ca820b08a214d42e4848d00aa12b42ad80790241011e0e28133037d010600d80010082011c0ca867e808f0ab41438041003601f411d885b02de15cc0fb81a1003a012420180aa808305bc02b8573026e011c02b809d0cda006c0b78573003a0ab403e823b050e04742178431015601c4383803500820caa055c8c500121c3a04ec16f00ae15cc00d807d055a007442d828703ee000444187e700f201c438380350cda10bc40c809d0caa02ac335409d80fa08ec156816f003617242b9801d00b204dc160809d0ce902ae1d587d6813b046c04e858d0c15015e00d83450002006c0ca820b08a2134424c8065055a01f411d816f0b9212b4246801700b201fc03980570236153404e84970cee190c36d860c813b17bc2ff808f0be9015e33784970bf1006e03e823b02de0ab400d870f015610d421e85e5050e065c22a809d00ae10bc09a85c90ab6000409084b1020a100c25640ab855a0a1c0b78197003604d403e823b0e1e179404e80570b92156c17f848d02f9027609a8455055a173c17f848d08ce148a02bc28702de065c00d853f00fa0ab4143816f032e04d42e4823b00361c3c2ad885b0bca11540ed80010dda050421a8877087a11dc02b81690fae0cac03f81b3073a0ed432b809d03fa104434084f50aba086a04ec6a10639015e2a5854d015612b200dc28702de)))) (q (q (ReplayFast.packedGroup 6 0x2a6400815a813b0ecc0648407084616d442a81a680e301c406e402584260092046c6330106183a01bc855006d01de31888f50c45018630288f50c19013e30786650c7a094432240259016181a00cc1950c65001e32088230c15001607f80268007014420f82d305a200140038003003216ec1dc802505aa0d62012c2d705b623ea00cc2d3083e1544168848700a60ecc05987d711060dcc0244007800a014416882d3083e001c2a8806100a608841dc8019009e0bac17781f5073a063401281cd06b201b40b2872111a1018602882d105a61bb424382d5007f107c0b94007800a014416482d105a610640038419090e1b8c16d8482806f22cc08f40078dda014c03083b90331001620f833700a20b2416980070006154429280a9006e001411082ca806f13e4378826880070a2420c814f0d16141423985c302a201dc25f82fd00060232003c1a30766014416482d105a6107c0038221013a1544054841b007e045401b82250a7e12ac0b2806d065220ea04ec00703460ecc02882c905a20b4c20c806105de00dc191841f013a04441ac409d80a20b4441d811100d9018629f85a106560592003c1a3083e0cdc02882c905a20b4c0bf86ed013a1544054803f00c201b4024800708960014241832105d9001e20f809d00a20b4c16881a30aa202a420d86ed059204540678321000d02a620f8121028a0096258807905f5001e0d1805105a60b441d98159083e02742a882c9000e00fc030806d004a02a204ec05105920b4416984190a9602720d3c639086619ca04ec6ed0dc6120c22781a7089618dc04e41a38766107c02882d105a6121c02983c10fad05ce1ac806d00c1056e320880b0ce90516305862f0cea085432e407780ee12fa07fc7a9102a056c418407782e61602038c077055a05bc144833700e204841598270808b119c1c488d0806b014420f816f05120ab4182818702421544292805503ee078c1ac81d305a20374034804501fe230411780350a1d01560e982e1028a01520c3c2d1022e13e406880df04ba05360a381a281bf074c0b7828901bd04e629b84a1101101161688139024201140a28186827313e40688107837a08e200bc1d3113e040c00b406b8a4e01aa01fc359009212ac29282c905a20b4c003810709f2034437e8221027218ac01f85b901660c0430b41398472172c37641078592001c1ac833705a20b4c0838005044209ec3768327041e172c1ce4107822e0b4416981f500e2033c1208225020e053409c86ed026a13b4241432b8dc60caa165c2d10c5616e4165432b890611243b142ed85da11a41ce42d78dda03541954111873a0b5c08842fb895601243f7810685b310643454225844a174c1754005821e0012165c2d105a61d7c0594005800a0a2426786cf007a01ec36f88cf117509a627c86ad03a1097618e85508347141c11c4199806e00ec452413d86c21df42ea839680e301dc03840cb808a03fc06582fa80e301c403c81a281bf037406f819880b7016c3f8881702b620ca046c4390279001e0068007011a07420acc159103d090e0e9816f051222ec06e4017855a05bc14480dd033a005c25641f582420b2436b41a382420b240e8400b855a0a2444f82e1001621bc2ef8235116d002e156816f0e1e227c00582ca833b067422a819682231504088415d87fe1eba088c26906e9037e00e88c480a301443c540a9822201c4007406d86aa1972031c52702de07d2030c7c3103a05744134051883e049c20f8811068601b402881ad0ab1014628084fd0a0a0a4420c80f10a4e0d841fe83df015e107c03185590486038c054806106b201441dc825d00e60ecc06f87e080a30104028850e80db204415d834301e2149c20c836107fa0f7c05782910346063c1cc800d02e201b419880d104e20d9412184c906660d141dc83cf05b20ecc422849d108d0d1620f8359008222bc3a34343883e0d0c0cf85588687008c17c4333886e10ec21c81e71159018615d8419021e01841a0818f06661a2c04a8614868312443b3433d85761064345850509f20344178c4fb035d08f60e782c2835f077411e4111835e003a064c3e707c6198a031c29101e203240678111021e245c3be88bf00da018a120c0cf021e245c0d7c8bf0a6102a602485250962100420d80f106c202bc1bb83df06620cbc48b80a909b60bc40554015802a055a05bc0b7001e01b40ab414f829e06bc18d4131812e06fa03ac3b1014601d2097c12f0262090219cc0e300de1c5218fc0a301cd0c7625384a108850b2e43781e684830904165431987ce109443a810c823f15c408f43058a522232173c02102790ace0f1855a84db019419c426187662432129c3e704a6064a10fc2fd04c20a4a10ac40906aa0cb410f8083096e0d4204bc0970429097e1d981fc849b157c219424589a621d40b442158086036a106c25f046d07fe2bc85e705ea1cc427780bb05f9076e1ba81a283ab0ad427f8546831f0e641b0841d01c6063c1cd41d18836245c08a41cd88d20716241844b08920ba20d6c18d0e5e0cf41b2407584e6135c03a82be834710641b082bb122e0e6408a8771031f0e841dc8806831b100c1b084e501620ee41bd40a786ce0324053853c830b0f9c0ed843280470a54201818502ae008c04882e708a60ba20c3c0d3047101d618c8074830321542b886e90302) (q (ReplayFast.packedGroup 6 0x7e2054c41d093e129405481f906d614d42d840b7900a0752059c4a50f5d02ae13f8525097212ec2a0836b09b60d8c11185450342099c07040a9893e12941af4015852a100c4758014808f09940f08046813f14d4299409184ca083203bc285066901b612480f7048d018605d818280b313dc06183a9080a212c0288595078a15a2019c033078a208a028c3b300b10016002865c807f0fec272874080670a8427b821880630ecc126401782ea003a002c031000a005c01f803300da002c3348051057a01b441f839080a3226c2de85670b660b3c02880b70c81014644d85bd0ace01442b38055847a18ba028c2bb052a03c4293816f04760c1416181cb0ac60c743ac82e880971c942d7403f800a0af417c4033859a0012012c28b0675005e3fb8004801300cc25f84730525001e1688000800b193c018800500ce152c1f283a9080a02cc2114005807e0094327800b000a045c1f286690752001a002c031055e0a2c293841f0ade03cc00b816f03a600042b182a303e201440cb835900da08242c7800902a6001200bc00b006215bc1f286690752101421185b7112a0b4c33486410186055420e82af01ce03a404d804b05a21bb43718016804b00fc1f2800b00aa01841488669080a0ea421185b50b6e0bcc44a863f0c6a030c18f80e70c92026c012832d0155018633485f703ca18d202ac03f00aa019c030811707520f94003406180ce0ea420281d3051200c4036854b07ca108c05485b480ab00c400580dd0a9619a41f281170752101421185b510aa01da01fc0310a4e107c02a81dd00c200fc11d82a301e2048a030c0610c9d01fe293828b067605c415a81dd01e6185409b813506be1c541cc82f101c50186033807f022e0184305407f80620154033854b00620a2c11f83e50752101421185b503ba149c030807f0676027c0c582070122081204fc23f0bf60f941d48405084616d414580370ce501fe3d985ee80c30f94010862e80ab00c41f2800b01fe027c327852700aa19a403f84050752108c2d985b510a2215408481170a96018206ec0310016037433440ff813e193c01883e5022e002c33483a9080a108c2da88550a9601de030802100ed027e01883e5001619a420283a9084616d42b880dd0bee027c31a40dd8a960f9420283a9084616d42b8863904d606142fe40b7852e057c35540ab87fa09b40824031902219d4055811700160f9433480310c1502ae03380b707ca10241d480ab084502de03383e50bf6089c2d985b50bc615c412a809f0c8218e401f86d30c5d02a62fd8231072a18ea033c00b0cd100c615482c680430a94163400b8cba01b40108031015203fc15e80dd00ce02dc081800b09f1040e13a803d052e1902005c10f052a03cc16c800b037615d412440ff815203742a5864e81bb019c018841f0e15019e001841f015204a42a5861d0766109c2da857110aa019c08685fc815301b40548031015f045c40840a980060f940548409084a02ae2da85710155027605184d7025900c6305809d083e049c205800307ca00c42da88550a9602ba04ec0ff01ba027207fc60b083e049c2d9867510a2102c45380210c820b44169857c81ef0ac445e40df91261caa04ec09d08121a2206ec40b013900fe11f80008043008432e4035896e00fa010c06d006a02dc0108672816f000c30e40b38b6a2154057c673021a1872055c5fb00ce187201ac06d006902a62ff8621076605ea01ac0350cea0ecc213862f0b66178c13e40358a9600d204ec3e504c50176168805c812b0994095407b855601ea039c22d0eed01c600186688003074c000406384ee06aa02ec2d30165014612d83a4809f0a2c07b404587ce09ba01fc3b30f9d00f61d98784806b01b4001864f088a0e42012c3550c8d00862038318803b16bc0ab40178e52120a00ac13f004200740ab401380260052005c4190d161414083400380a2000c0e98307004a107c01e855107f6149402880030016005c15681d302de0a24168833702420c1419f835900da00d429a831d028e053417f803f008900f600584190d16014420f8003004a005c1b08527024202bc0818242802f0ab40b7828901e6045c18280170aa2061c29284ab00e1005e0688505031d002e005803d004a0144001841f024202bc03c824280170144001803d083e009400b85510a4a0ab40e9816f05120cdc138800b111e079c21f886f08c9002e0e9800a802f152c20c852706c20a2419b812100c60ff400b806b111e0d04266831a807b0094028800303a605bc20f803d009e185c2a8404f855a074c0b78563009e063c06781b30e1d013e0b7854108c900f6028841b004a045c079836100060ab40e98289083e00f42a8852507f60f7c01f889f010a04e406f403f90de0d0402e8312807b0144001816f03a6158c036841f004a0ab4168803d077211940298541007e063c0678152807b0d6401e82d101e60a24031889f063606cc04a80ab00e6143a01ec2d101e60a240318359083615040c7813d11110096028800303a60c1c028800303a605bc04e861701ba107c090806d00a2000c06e809d0a96009429282ad02de0a240788055060a1e0c44780b705a200d401e814d0639009620383b303a605bc054804f067e01b432c802481bb0ecc0288003055a074c0b78289083e03cc04e854b022e02a41828617030d) (ReplayFast.packedGroup 6 0x70c0a485aa806b107c2a884e3000207a400182ad024202b409d84dd050e1c4435b86a90b5600d40a4803f00b9017e3e587a7070a1f22028c683086900fe0e181bf08ce16aa01cc163011500d600b870e804303ec2b640118e1e09940ba82590131003e01c853f0e1e224c12b400d85ee00340e1400180020012005c36b06c600fa000c00b06fa07a40018001001e107c2ac828f0aae08a40798021036201b4008402187fe0a3c15b80e302060084272872f04fe05e407380a90392091c13287408043038c081841d056e03cc22f83ff04ca078410d81c9065e12ec059836a801f107c0008557083a1564147822901e607a4001800f0022091c03681770376037425281f88023021c0428129015a067c00e852f04b1003e0f48003083e00042ab8559051e08a4005837d01e6038c008824700da031c0668175001e02b40944011883e155c071855907fe0a3c15b802109ca1cbc13f81790e8202a404b80108043107c2ab8559077a0ecc071841d051e0adc09480ad06720bac02880590fad004613281e106d60702000c02103d2000c02f800102020b7c2ad40018002152c01a400185a20ecc0f480030002045c008405f821e008201fc21d04220daa010c2d100420a1c0f48003056e107c000805f01c61544169803f0e5e09fc023405f83d2000c0008021050e03cc20f805f03ba00fc2a8857503720b4c044839880bf0b4c005837d03d2000c00082870042077c06d8043056e107c0df811304ca00fc2a8810d00b31ef4373402185a207a40018059022e038c000802080b3002c0f4800305a600041be83b3083e0ef414382b7022e01640ee80ff0e4e037c3eb405985ca1cf4028c265026100ce18a805a80330c5402e400b80ce19a400581e90006107c00c8033006a02142a8836101e60fe4035832f01c100d608b8050806700640f48003083e00d42a883f906c20adc079803300d500d6005807103d2000c15b86d7019e13e4143811705a20b4c01a40518ce6198405085fa806b1c3c132873d0e9a1ce41158093062e0812019c2df0662074200cc0f30836002c03880190a96045c010c3b30021006629280c8802319d42048801084616d42b8861d0cc20a042fd400d837e21bc2ef84710b55002e0f48003083e19a40058129056e029c056855b00de0742001c003006a002400f800507520a1c1be860b054a030410b802110a20f142d98219084e13bc01982ab03ba08fc02c82fd0526081418780430022035c00680f50e0e0064022c2d50081006611f81dd050e01142a58018808b0f8433d84b100bd00ce305802107ce0014041808d0a9600cc0bc804480670a9410b857f0bd600841f4837d00a200cc33c408d8066190a041c02107c60f9c041854b0066164434f408380661a72022c0ad01620a1c272827f0089017e08285bf0882168a02cc09b054a10140608348800719a400180350012007c02f805901c9017e20f8121035a016400cc05f07c6006202cc00b083e048419b84190a4e02342a5805907ce017e152808304c10166152840b010603bc42885b302d21a92001c0350012007c2b7805901ca000c30084190a4e0164078800b00be02361b0802b06c9017e3068283080e09143434059835a18241f183b30a96101c21185b30bc609f4344401986161a9a004c623003e00d4002856f0032180c0048633011e1a4415581dd047e08dc2d981930c61002630183b300b202c4004866900661a440c884d100be0f9c318405f8816108c16385b5049621541cf8630806703041d98032801301641d9860300120b5434880410aee071a02cc3b30c06102c02c882308461a442d98851001219a410b824b0c620914349400981e2149c00482d880b30f9c1f186948033107c0908019096201e416982fa803302b4143801909ca09fc058804585a200de09d820a8033180c205801902d218a200cc6030a9603c429285b310a2071c00c83e30d2e1a3411f809100f500662d986030766152c31982a9006e08fc00c4037921a006415581dd046e023201ac59f003f007c31740198032189200fc01f0c7100a64008034803f02bc00f854b05a20b4c01483b3022e0a1c3398071080a200421185b5006e17ea014c005083a152c08b82870576149c07980ed09de0b44400804507f202d433483b3080a0e9c2d985ad0052077403d805902120f7c1ae83870176038c37e823300be003a05ac33d0051011608b8801050e107429380f30052077419e80b700f616fc33480b5074e041c05d804481db152c08b82870a4e03cc1cc82d1001200a6400861d0c8219cc2fd83b302da0a0c14f852101da101c21185b3005216d2004c009092601ea086c6ed02ca0f6429f41078b6616b40d48660803f007c32740af820e02bc2fd410987b61132083c3e90cea00d6153803481c30b7c16e81da81931cbc1b080e080b3031c08040518c82095433e401f803e18ba022c1fb01c5007e31c8045057a032415e84450fee041c334840500a20f8c330872f003e0d9424c8065031201643084107857a11140d6810707c61982064c7f7033e0012022c0c9000619a42028299008a19ca064c0c90532101c02240c98aca0a642038005007a097c1ab80c905aa1952083c40700a1040e0db86ba8127024c45c40ff847e07743de848311f611a414940e785c61d941b540dd87fe1f440ae84e30976))) (q (q (ReplayFast.packedGroup 6 0xc0058673001a193c000811d000d00360008417001619cc001829b001e19043f2807d0b2a19841b083b7062219d4282818301760032007c003001619cc05f800d89aa0032005c0030016193c00780110cc100562a4867480230a6c03a400f8002003c33484170016193c0018361076e00440b5867480231524000400f8016193c16080038006193c00a86750013000408e85fb0a9e0022005c54f0001000e00a86750552105400080030bf609dc09980eb09de13cc05d866903060c9433040038c72005433a82bd082a0004078828d011e164432086690022134400e867309ca19841d8800f002e18740ec883f04ea002c00184d8802f18e400e86730a4a005433a808f0c8203c411d8018801f00041fb8639051a00440078201020a005433a85910cd2023c32084150176034c07580cb04ea1872007c639003a19cc00880150cea1644334808f0c820aa420a80170176003a00ec001002a19d42c88669082e0aa409280c50cc216541b083b70621003e2688001057a139433083b10bd213bc11c8699001e035431781d7073a073c00e87ba8023000431c8431085e005433a85910cd2052c33083b1057a1054008861d03b220fc13a8057105e0d3426c4011800218e40088673002a19d42c8866902960124011401d877601343294015802a1344000801d0bf60474327801f001a00862a48672801b09e406280eb001a165a00fc29b000202ec05f80c10c8219a42828549030619cc0928660803b00040a1854d0c9d005600e80150c9d007600085490ce6004614d8639000209e40a185fb0b4e0494008866880330c2c3174017802e19d439888510b2a105416181cb01d6031413a86730c3a14940278054802f00042a48673002a193c13c841301d500562a680008027046c000401182961982004c53b0ce600042a980110cc200242c8866880230a1405284d30c72175c42a85e303fe2034320400f80261eb2006c3c31199002e0ee82b1046a002c489842f106d002e158850700190006000866c80130aa420a81810bce15e417a810b09de0182002c0070c71000600086390766003c204800507d206d421140058bf600140008638800b0ecc00780170032045c3058009001e000420f800506b6010421385b310a2178c0f5873103de0bd401680bd08c213c404084b50ce618740978015004d001600582d500090026004801880170064004800f0812002c0b48660801718742da858b013a1982004c001000a0024148816f096201e40e98197033a0b9a004c00b0812004400e80088023004408b80188017002c319801d803a00a4007401d8022045c00782a70022007c25b817d0bda159c162864e8033002c408401787ce1024018400980120c342f940118c1618bc185800f8cea002e0008639001e00640088017003a09cc00580450009002e0058005033e0a5413f841d007a0e4414b8445015607cc0fc86408033007433083b30146135c2038018803b002c327401987c609cc0b481fd0b6a093c2c581ec802f107c00585588023002c2cf400f8f16002e00086390a96002c08b80070ce5002e2a5867304a6182a003c38b0bf5000e25b862e8003000420f8127001607a40038002801b051c0d7400b800a07a4001800d083e0004093833702420d941148287055a0b44169800f0aa2004404a806905ba002a008c361083200aa007c0ad0162139413f8036801b000420f890b083e000409080ad024e0a1c1688337001a07a400180110766003a008c1dd0aea1afc0ba81b90095003e007841f00020484056812705a2004426187d70bba0082008c001001a107c09382d1001e005c33480d9024202b40f480030572004400c88770f5a05243eb85dd090620a41f8803900bd0066000800d083e049c168800f050e07a400182b9038606fc2a2826500b200ca00bc41f00020484056812705a20a1c0f480030572106400b84c30fae1b8c2ee84350ad9005e00e80ad00de006400b401d80a6121c3eb401988320ae443b80350f5a00441ce87d7029215041048058802f106415c81c3037e150413286bf00b216bc3eb82ef0d6e0e72007c41f0002048409382d107820c84056800f09861bb4028805c801f003420f8001024e04841de80ad0782003c3d683210031003e20f800103d2000c20c812705a20a1c15c81bf04ca016418a8164801b000420f812705a607a4001800d083e08a419b807b02ea07741568287046a000409080ad0aa20ffc11f801d0d7e00ec00b821f043a070a006c2d305a2107c2a8801d0cd2143400080d907660ef40f48003055a0484056801700220034017803f001e05240e287be807f07a400181c30b26177c09d805a806b010c03988790d7d0076169801d006a005e0f48003083e08a407880ad0002223c00b83b3007d005e1568287047e08cc00b80f6807f02b4261803f086a10dc236813b00b900fe05684c3083e15441ff81e900060ab414382d1007e070413287410d7e080c0b3891102b100fe2c986ec8077027c35f87af029216ba01ac0010add007620f855103d2000c1568287003a0684252804705a214ca00ec41f0aa208a40f48003055a0a1c00084e309ba00d40ee823f02420cdc0378259088e0074069814c806b0b4420f855109ba138c0f48003055a000409080ad027600d4008803f118e176402e805300760c8c1ce403f9092) (ReplayFast.packedGroup 3 0x4642fd8005014219840068641001219a419e81810cea002e2cb83028013003432080010006182c003864f023217ec050866107ea001413c80f3069619d4293800909a210c4217800b0b2e003a005c3f30a5a15c442a807701fa1ba40d283d500ca026c24c83470016006a007c2c3057e20fc14c823b0c5d003600080030c16001c32781190bf602843308279052e0c242cb85990302225433483ad09ee030c0a080e902c202e2005c52700fe1e3c0124009800e193c001860b01e603e40cd800500c6178414c85670c5e0b0c11d883e800f000c009860a8007000c003866900120b043274009800200242a68674800f)) (q (ReplayFast.packedGroup 2 0x1c33081190bf61bec2b8800a800f0004001860b0236193c00380090cea0a7415f85950bc6230c334800d0c8213d420887f2800f0004001860b0236193c13b8006801b0004001860b023217ec08d864f001219d4068818309de0c0c20887b6801300040028020800f04642fd4005800e193c001860b0002) (ReplayFast.packedGroup 0 0x2001433980150002000c305811b0c9e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15586 : (runProg 6 (evenMask 217) (s15586,get4 s15586 0) p15586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h56 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u20 := (R (R (R (R (R Z4795 u8 8) u56 56) u72 72) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103) u120 120)
  have good : Claims4 f s15586 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z7537,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1349,(R u109 Z2364 109),(R (R Z4769 u8 8) u72 72)⟩,⟨(R u39 Z315 39),(R u29 Z1508 29),(R (R Z2675 u120 120) u124 124),Z5248⟩,⟨(R u80 Z709 80),Z1827,Z3042,Z6212⟩,⟨Z1111,Z2198,Z3488,Z6608⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7582 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1391,(R Z2457 u16 16),(R (R Z4812 u8 8) u72 72)⟩,⟨(R u12 Z472 12),(R u29 Z1565 29),Z2769,(R (R Z5775 u56 56) u120 120)⟩,⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R u98 Z1858 98),(R u45 (R u29 Z3115 29) 45),Z6368⟩,⟨Z1147,Z2241,Z3644,Z6678⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7710 u28 28),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1460 u76 76) u84 84),(R u113 Z2515 113),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u12 Z519 12),(R (R Z1630 u16 16) u64 64),(R (R Z2837 u103 103) u120 120),Z5996⟩,⟨Z936,(R u98 Z1963 98),(R u128 Z3242 128),Z6430⟩,⟨Z1196,(R (R Z2294 u76 76) u124 124),Z3769,Z6826⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1491 93),(R u49 Z2586 49),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u12 Z569 12),(R u98 (R Z1759 u97 97) 98),Z2989,Z6048⟩,⟨(R u20 Z999 20),(R u109 Z2110 109),Z3333,(R Z6508 u28 28)⟩,⟨(R u93 Z1287 93),Z2329,Z3879,(R Z7346 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7542,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1356,(R u45 Z2385 45),(R (R Z4777 u8 8) u72 72)⟩,⟨(R Z347 u72 72),(R u93 Z1528 93),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5309 u56 56) u120 120)⟩,⟨(R Z746 u16 16),Z1837,(R Z3046 u124 124),Z6246⟩,⟨Z1119,Z2219,Z3536,Z6624⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7636 u28 28),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1395,(R (R Z2461 u16 16) u64 64),(R (R Z4819 u8 8) u72 72)⟩,⟨Z492,(R u29 Z1569 29),Z2779,Z5954⟩,⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z1864,(R u109 (R u93 Z3150 93) 109),Z6378⟩,⟨Z1158,(R u12 Z2249 12),Z3684,Z6794⟩⟩,⟨⟨Z139,(R (R (R Z1465 u76 76) u84 84) u124 124),(R u113 Z2549 113),(R (R Z4852 u8 8) u72 72)⟩,⟨Z551,(R u128 (R u80 Z1642 80) 128),(R u113 Z2928 113),Z6004⟩,⟨Z981,(R u39 Z1983 39),(R u128 Z3293 128),(R Z6452 u28 28)⟩,⟨Z1200,(R u109 Z2316 109),Z3854,Z6849⟩⟩,⟨⟨(R Z268 u8 8),(R u93 Z1495 93),(R u113 Z2603 113),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z1765,(R Z2993 u124 124),Z6082⟩,⟨(R u20 Z1008 20),(R Z2133 u97 97),Z3341,(R Z6516 u28 28)⟩,⟨Z1307,(R u45 Z2333 45),Z3883,Z7494⟩⟩⟩,⟨⟨⟨⟨Z35,Z7550,Z35,Z35⟩,Z1360,(R u45 (R u39 Z2396 39) 45),(R (R Z4801 u8 8) u72 72)⟩,⟨(R u1 Z408 1),(R u93 Z1534 93),(R u113 Z2719 113),(R (R Z5528 u56 56) u120 120)⟩,⟨(R u80 Z756 80),(R u98 Z1847 98),(R Z3050 u124 124),Z6274⟩,⟨Z1133,Z2224,Z3575,Z6640⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7661,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1406,(R u128 (R u80 Z2481 80) 128),(R (R Z4824 u8 8) u72 72)⟩,⟨Z504,(R u93 Z1590 93),(R Z2783 u120 120),Z5974⟩,⟨Z901,(R u109 Z1906 109),(R Z3182 u64 64),Z6402⟩,⟨Z1177,(R u60 (R u12 Z2258 12) 60),Z3756,Z6803⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u29 Z1483 29),(R u113 Z2553 113),(R (R Z4857 u8 8) u72 72)⟩,⟨Z557,(R u128 (R u80 Z1651 80) 128),Z2946,Z6012⟩,⟨(R (R Z985 u81 81) u84 84),(R u39 Z2001 39),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6472⟩,⟨(R u20 Z1212 20),(R u109 Z2320 109),Z3864,(R Z7240 u28 28)⟩⟩,⟨⟨Z283,(R u93 Z1499 93),(R u113 Z2613 113),(R (R Z4897 u8 8) u72 72)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1811,(R u60 Z3000 60),Z6138⟩,⟨(R u93 Z1076 93),Z2165,Z3452,Z6574⟩,⟨Z1335,(R u45 Z2338 45),(R (R Z4753 u8 8) u72 72),Z7505⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z7572,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R Z1385 u28 28),(R u109 Z2420 109),(R (R Z4807 u8 8) u72 72)⟩,⟨Z455,(R u29 Z1555 29),Z2734,Z5666⟩,⟨(R u80 Z807 80),Z1853,(R u60 Z3066 60),Z6356⟩,⟨Z1143,Z2237,Z3616,Z6656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7671,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1410,(R u113 Z2507 113),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R Z511 u76 76),(R u93 Z1594 93),Z2828,Z5984⟩,⟨Z928,(R Z1946 u34 34),Z3209,Z6414⟩,⟨Z1187,Z2270,Z3762,Z6815⟩⟩,⟨⟨(R u65 Z221 65),(R u93 Z1487 93),(R u113 Z2557 113),(R (R Z4869 u8 8) u72 72)⟩,⟨(R Z561 u76 76),(R u98 Z1751 98),Z2965,Z6020⟩,⟨(R u20 Z992 20),(R (R (R Z2080 u72 72) u103 103) u120 120),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z6498 u28 28)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R u109 Z2324 109),Z3874,Z7313⟩⟩,⟨⟨Z293,(R u29 Z1504 29),(R u113 Z2617 113),Z5137⟩,⟨Z671,Z1818,Z3018,Z6186⟩,⟨(R Z1091 u81 81),(R u98 Z2182 98),Z3462,Z6584⟩,⟨Z1344,(R u109 Z2360 109),(R (R Z4763 u8 8) u72 72),(R Z7515 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7539,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1353,(R u109 Z2365 109),(R (R Z4770 u8 8) u72 72)⟩,⟨(R u39 Z320 39),(R u29 Z1509 29),(R (R (R Z2676 u84 84) u120 120) u124 124),Z5271⟩,⟨(R u80 Z712 80),Z1828,Z3043,Z6214⟩,⟨Z1113,Z2199,Z3491,Z6610⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z7606,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1392,(R (R Z2458 u16 16) u64 64),(R (R Z4813 u8 8) u72 72)⟩,⟨(R u12 Z475 12),(R u29 Z1566 29),Z2770,(R (R Z5813 u56 56) u120 120)⟩,⟨(R u80 (R Z826 u76 76) 80),(R u98 Z1859 98),(R u45 (R u29 Z3121 29) 45),Z6370⟩,⟨Z1148,Z2242,Z3647,Z6692⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7712 u28 28),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1462 u76 76) u124 124),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4847 u8 8) u72 72)⟩,⟨(R u12 Z522 12),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2838 u103 103) u120 120),Z5998⟩,⟨(R Z962 u17 17),(R u98 Z1967 98),(R u128 Z3243 128),Z6432⟩,⟨Z1197,(R u45 Z2297 45),Z3773,(R Z6831 u28 28)⟩⟩,⟨⟨Z244,(R u93 Z1492 93),(R u49 Z2589 49),(R (R Z4887 u8 8) u72 72)⟩,⟨(R u12 Z574 12),(R u98 (R Z1761 u97 97) 98),Z2990,Z6050⟩,⟨(R u20 Z1001 20),(R u109 Z2115 109),Z3335,(R Z6510 u28 28)⟩,⟨(R u93 Z1292 93),(R u45 Z2330 45),Z3880,Z7489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7543,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1357,(R u45 Z2386 45),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R (R Z348 u72 72) u103 103),(R u93 Z1531 93),(R u49 Z2682 49),Z5448⟩,⟨(R Z747 u16 16),Z1838,(R Z3047 u124 124),(R Z6250 u28 28)⟩,⟨Z1122,Z2221,Z3564,Z6630⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7637 u28 28),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1396,(R u128 Z2478 128),(R (R Z4820 u8 8) u72 72)⟩,⟨Z495,(R u93 Z1580 93),Z2780,Z5958⟩,⟨Z883,Z1869,(R u109 (R u93 Z3151 93) 109),Z6382⟩,⟨Z1167,(R u60 Z2250 60),Z3713,(R Z6795 u28 28)⟩⟩,⟨⟨Z141,(R u29 Z1468 29),(R u113 Z2550 113),(R (R Z4853 u8 8) u72 72)⟩,⟨Z554,Z1643,(R u113 Z2933 113),Z6006⟩,⟨Z982,(R u39 Z1984 39),(R u128 Z3294 128),Z6460⟩,⟨Z1201,(R u109 Z2317 109),Z3856,Z6867⟩⟩,⟨⟨(R Z270 u8 8),(R u93 Z1496 93),(R u113 Z2604 113),(R (R Z4892 u8 8) u72 72)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z1789 u33 33),(R Z2994 u124 124),Z6084⟩,⟨Z1042,Z2152,Z3375,(R Z6524 u28 28)⟩,⟨Z1327,(R u45 Z2335 45),Z3885,Z7498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7567 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1380,(R u45 (R u39 Z2397 39) 45),(R (R Z4802 u8 8) u72 72)⟩,⟨(R u65 Z434 65),(R u93 Z1535 93),(R u113 Z2720 113),(R (R Z5568 u56 56) u120 120)⟩,⟨(R u80 Z757 80),(R u98 Z1848 98),(R u60 Z3054 60),Z6276⟩,⟨Z1134,Z2225,Z3589,Z6644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7667,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1407,(R u49 Z2490 49),(R (R Z4825 u8 8) u72 72)⟩,⟨Z505,(R u93 Z1591 93),Z2787,Z5978⟩,⟨(R Z908 u17 17),(R (R Z1920 u97 97) u103 103),Z3183,Z6404⟩,⟨Z1179,(R u60 (R u12 Z2261 12) 60),Z3758,Z6806⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u93 Z1484 93),(R u113 (R u98 Z2554 98) 113),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩,⟨Z558,(R u128 (R u80 Z1652 80) 128),(R u60 Z2958 60),Z6014⟩,⟨(R (R Z986 u81 81) u84 84),Z2030,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z6474⟩,⟨Z1229,(R u109 Z2321 109),Z3866,(R Z7241 u28 28)⟩⟩,⟨⟨Z290,(R u29 Z1501 29),(R u113 Z2614 113),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1814 u97 97) u103 103),(R u60 Z3005 60),Z6150⟩,⟨(R u93 Z1077 93),(R u98 Z2176 98),Z3456,Z6576⟩,⟨Z1336,(R u45 Z2339 45),(R (R Z4754 u8 8) u72 72),Z7506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7575,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1386,(R u109 Z2421 109),(R (R Z4808 u8 8) u72 72)⟩,⟨Z459,(R u29 Z1556 29),Z2754,(R (R Z5676 u56 56) u120 120)⟩,⟨(R u80 Z813 80),(R u98 Z1855 98),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z6358 u28 28)⟩,⟨Z1144,Z2238,Z3618,Z6664⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7705 u28 28),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1411,(R u113 Z2508 113),(R (R Z4836 u8 8) u72 72)⟩,⟨Z512,(R u93 Z1595 93),Z2831,(R Z5986 u28 28)⟩,⟨(R (R Z932 u81 81) u84 84),(R u98 Z1956 98),Z3211,Z6416⟩,⟨Z1190,Z2273,Z3763,(R Z6818 u28 28)⟩⟩,⟨⟨(R u65 Z226 65),(R u93 Z1488 93),(R u113 (R u98 Z2558 98) 113),(R (R Z4871 u8 8) u72 72)⟩,⟨(R Z562 u76 76),(R u98 Z1752 98),Z2978,Z6022⟩,⟨(R u20 Z993 20),(R (R (R Z2081 u72 72) u103 103) u120 120),Z3317,(R Z6500 u28 28)⟩,⟨Z1254,(R u109 Z2325 109),Z3875,Z7318⟩⟩,⟨⟨(R Z294 u72 72),(R u29 Z1505 29),Z2626,Z5176⟩,⟨(R Z694 u16 16),Z1824,Z3025,(R Z6190 u28 28)⟩,⟨Z1095,Z2185,Z3463,Z6588⟩,⟨Z1345,(R u109 Z2361 109),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R Z7516 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7540,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1354,(R u45 Z2383 45),(R (R Z4771 u8 8) u72 72)⟩,⟨Z340,(R u29 Z1510 29),(R (R Z2678 u84 84) u124 124),(R (R Z5281 u56 56) u120 120)⟩,⟨Z722,Z1835,Z3044,Z6216⟩,⟨Z1114,Z2209,Z3505,Z6614⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7612,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1393,(R (R Z2459 u16 16) u64 64),(R (R Z4814 u8 8) u72 72)⟩,⟨Z478,(R u29 Z1567 29),Z2777,(R (R Z5848 u56 56) u120 120)⟩,⟨(R u80 (R Z827 u72 72) 80),(R u98 Z1860 98),(R u109 (R u93 Z3141 93) 109),Z6372⟩,⟨Z1154,Z2243,Z3649,Z6696⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7715 u28 28),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),Z2522,(R (R Z4848 u8 8) u72 72)⟩,⟨Z538,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u49 Z2895 49),Z6000⟩,⟨Z979,(R u98 Z1969 98),(R u128 Z3245 128),Z6436⟩,⟨Z1198,(R u45 Z2298 45),Z3813,(R Z6832 u28 28)⟩⟩,⟨⟨Z247,(R u93 Z1493 93),(R u49 Z2591 49),(R (R Z4888 u8 8) u72 72)⟩,⟨(R u12 Z580 12),(R u98 (R Z1762 u97 97) 98),Z2991,Z6056⟩,⟨(R u20 Z1002 20),(R u109 Z2116 109),Z3337,(R Z6512 u28 28)⟩,⟨(R u93 Z1293 93),(R u45 Z2331 45),Z3881,(R Z7490 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7544,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1358,(R u45 Z2394 45),(R (R Z4782 u8 8) u72 72)⟩,⟨(R (R Z349 u72 72) u103 103),(R u93 Z1532 93),(R u113 Z2708 113),Z5525⟩,⟨(R Z748 u16 16),(R u98 Z1845 98),(R Z3048 u124 124),Z6258⟩,⟨Z1127,Z2222,Z3566,Z6632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7653,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1400,(R u80 Z2479 80),(R (R Z4821 u8 8) u72 72)⟩,⟨Z502,(R u93 Z1581 93),(R Z2781 u120 120),Z5962⟩,⟨(R u20 Z894 20),(R u45 (R u39 Z1873 39) 45),Z3158,Z6384⟩,⟨Z1169,(R u60 (R u12 Z2252 12) 60),Z3716,Z6798⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R u29 Z1469 29),(R u113 (R u98 Z2551 98) 113),(R (R Z4854 u8 8) u72 72)⟩,⟨Z555,(R u80 Z1649 80),(R u113 Z2934 113),Z6008⟩,⟨(R (R Z983 u81 81) u84 84),(R u39 Z1987 39),(R u128 Z3300 128),Z6466⟩,⟨Z1203,(R u109 Z2318 109),Z3860,Z7087⟩⟩,⟨⟨Z281,(R u93 Z1497 93),(R u113 Z2605 113),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1799,(R Z2996 u124 124),Z6114⟩,⟨(R u29 Z1044 29),(R Z2160 u34 34),Z3427,Z6570⟩,⟨(R Z1330 u28 28),(R u45 Z2336 45),Z3886,(R Z7501 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7570,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1383 u28 28),(R u45 Z2398 45),(R (R Z4803 u8 8) u72 72)⟩,⟨(R u65 Z440 65),(R u93 Z1536 93),(R u113 Z2726 113),Z5570⟩,⟨Z776,Z1850,(R u60 Z3055 60),Z6350⟩,⟨Z1140,Z2235,Z3614,Z6648⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7668,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1408,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4827 u8 8) u72 72)⟩,⟨(R Z507 u76 76),(R u93 Z1592 93),(R u39 Z2801 39),Z5980⟩,⟨Z926,Z1924,(R u128 Z3195 128),(R Z6406 u28 28)⟩,⟨Z1180,(R u60 (R u12 Z2262 12) 60),Z3759,(R Z6807 u28 28)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u93 Z1485 93),(R u113 Z2555 113),(R (R Z4866 u8 8) u72 72)⟩,⟨(R Z559 u76 76),(R u98 Z1749 98),(R u60 Z2959 60),Z6016⟩,⟨(R Z988 u81 81),(R u39 Z2032 39),(R u128 (R Z3313 u124 124) 128),Z6476⟩,⟨(R (R Z1248 u72 72) u84 84),(R u109 Z2322 109),Z3868,Z7311⟩⟩,⟨⟨Z291,(R u29 Z1502 29),(R u113 Z2615 113),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z1815 u97 97),(R u60 Z3006 60),Z6156⟩,⟨(R u93 Z1082 93),(R u98 Z2177 98),Z3458,Z6580⟩,⟨Z1341,(R u109 Z2356 109),(R (R Z4756 u8 8) u72 72),Z7509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7580 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1388,(R u109 Z2424 109),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u12 Z460 12),(R u29 Z1557 29),(R Z2757 u56 56),Z5691⟩,⟨(R u80 Z819 80),(R u98 Z1856 98),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z6360 u28 28)⟩,⟨Z1145,Z2239,Z3619,Z6668⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7706 u28 28),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1412,(R u113 Z2511 113),(R (R Z4837 u8 8) u72 72)⟩,⟨(R u12 Z513 12),Z1606,(R (R Z2834 u103 103) u120 120),(R Z5988 u28 28)⟩,⟨(R (R Z933 u81 81) u84 84),(R u98 Z1957 98),(R Z3234 u64 64),Z6426⟩,⟨Z1193,(R (R Z2291 u76 76) u124 124),Z3764,Z6822⟩⟩,⟨⟨(R u65 Z227 65),(R u93 Z1489 93),Z2575,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R Z563 u76 76),(R u98 Z1755 98),Z2979,Z6024⟩,⟨(R u20 Z995 20),Z2083,Z3325,(R Z6504 u28 28)⟩,⟨(R u93 Z1281 93),(R u109 Z2326 109),Z3876,Z7336⟩⟩,⟨⟨(R Z295 u72 72),(R u29 Z1506 29),Z2628,(R (R Z5179 u56 56) u120 120)⟩,⟨(R Z695 u16 16),Z1825,Z3037,Z6198⟩,⟨Z1107,Z2189,Z3464,Z6602⟩,⟨Z1347,(R u109 Z2362 109),(R (R Z4766 u8 8) u72 72),Z7531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7541,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1355,(R u45 (R u39 Z2384 39) 45),(R (R Z4772 u8 8) u72 72)⟩,⟨Z343,(R u93 Z1527 93),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5294 u56 56) u120 120)⟩,⟨Z724,Z1836,Z3045,Z6238⟩,⟨Z1116,Z2212,Z3528,Z6620⟩⟩,⟨⟨⟨Z88,(R Z7635 u28 28),Z88,Z88⟩,Z1394,(R (R Z2460 u16 16) u64 64),(R (R Z4816 u8 8) u72 72)⟩,⟨Z491,(R u29 Z1568 29),Z2778,(R (R Z5849 u56 56) u120 120)⟩,⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z1861,(R u109 (R u93 Z3147 93) 109),Z6374⟩,⟨Z1155,(R u60 Z2248 60),Z3672,Z6772⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7716 u28 28),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u49 Z2529 49),(R (R Z4850 u8 8) u72 72)⟩,⟨Z550,(R u128 Z1639 128),(R u113 Z2921 113),Z6002⟩,⟨Z980,Z1974,Z3263,(R Z6450 u28 28)⟩,⟨Z1199,(R u109 Z2314 109),Z3823,(R Z6833 u28 28)⟩⟩,⟨⟨Z267,(R u93 Z1494 93),(R u113 Z2602 113),(R (R Z4889 u8 8) u72 72)⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R u98 (R Z1763 u97 97) 98),Z2992,Z6078⟩,⟨(R u20 Z1005 20),(R u109 Z2122 109),Z3339,(R Z6514 u28 28)⟩,⟨(R Z1304 u81 81),(R u45 Z2332 45),Z3882,Z7493⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7546,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1359,(R u45 Z2395 45),(R (R Z4783 u8 8) u72 72)⟩,⟨(R Z352 u103 103),(R u93 Z1533 93),(R u113 Z2714 113),Z5526⟩,⟨(R u80 Z755 80),(R u98 Z1846 98),(R Z3049 u124 124),Z6270⟩,⟨Z1131,Z2223,Z3572,Z6634⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7660,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1402,(R u128 (R u80 Z2480 80) 128),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨Z503,(R u93 Z1583 93),(R Z2782 u120 120),Z5966⟩,⟨Z900,(R u109 Z1905 109),(R Z3181 u64 64),Z6386⟩,⟨Z1175,(R u12 Z2255 12),Z3719,Z6799⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u29 Z1473 29),(R u113 Z2552 113),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨Z556,(R u128 Z1650 128),Z2942,Z6010⟩,⟨(R (R Z984 u81 81) u84 84),(R u39 Z1996 39),(R u128 Z3306 128),Z6470⟩,⟨(R u20 Z1206 20),(R u109 Z2319 109),Z3861,Z7207⟩⟩,⟨⟨Z282,(R u93 Z1498 93),(R u113 Z2612 113),(R (R Z4896 u8 8) u72 72)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1800,Z2999,Z6136⟩,⟨(R u93 Z1070 93),(R Z2162 u34 34),Z3434,Z6572⟩,⟨(R Z1333 u28 28),(R u45 Z2337 45),(R (R Z4751 u8 8) u72 72),Z7504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7571,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1384 u28 28),(R u109 Z2409 109),(R (R Z4804 u8 8) u72 72)⟩,⟨(R u65 Z446 65),(R u29 Z1554 29),Z2731,Z5571⟩,⟨(R u80 Z806 80),Z1852,(R u60 Z3060 60),Z6354⟩,⟨Z1142,Z2236,Z3615,Z6654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7670,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1409,(R u113 Z2506 113),(R (R Z4831 u8 8) u72 72)⟩,⟨(R Z509 u76 76),(R u93 Z1593 93),(R u39 Z2807 39),Z5982⟩,⟨Z927,Z1940,(R u128 Z3198 128),(R Z6408 u28 28)⟩,⟨Z1181,Z2269,Z3760,Z6811⟩⟩,⟨⟨(R u1 Z195 1),(R u93 Z1486 93),(R u113 (R u98 Z2556 98) 113),(R (R Z4867 u8 8) u72 72)⟩,⟨(R Z560 u76 76),(R u98 Z1750 98),(R u60 Z2962 60),Z6018⟩,⟨(R u20 Z990 20),(R u39 Z2035 39),(R u128 (R (R Z3315 u120 120) u124 124) 128),Z6480⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R u109 Z2323 109),Z3873,Z7312⟩⟩,⟨⟨Z292,(R u29 Z1503 29),(R u113 Z2616 113),(R (R Z4903 u8 8) u72 72)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z1817 u97 97) u103 103),(R u60 Z3009 60),Z6178⟩,⟨(R u93 Z1083 93),Z2178,Z3460,Z6582⟩,⟨Z1342,(R u109 Z2359 109),(R (R Z4757 u8 8) u72 72),(R Z7514 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z7581 u28 28),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1389,Z2435,(R (R Z4811 u8 8) u72 72)⟩,⟨(R u12 Z471 12),(R u29 Z1564 29),Z2768,Z5692⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R u98 Z1857 98),(R (R u60 (R Z3078 u28 28) 60) u64 64),Z6366⟩,⟨Z1146,Z2240,Z3620,Z6674⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7709 u28 28),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1440,(R u113 Z2512 113),(R (R Z4838 u8 8) u72 72)⟩,⟨(R u12 Z518 12),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2836 u103 103) u120 120),Z5994⟩,⟨(R Z934 u81 81),(R u98 Z1962 98),(R Z3235 u64 64),Z6428⟩,⟨Z1195,(R (R Z2293 u76 76) u124 124),Z3767,Z6823⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1490 93),(R u49 Z2578 49),(R (R Z4874 u8 8) u72 72)⟩,⟨(R u12 Z567 12),(R u98 Z1756 98),Z2982,Z6046⟩,⟨(R u20 Z996 20),(R u45 Z2084 45),Z3331,(R Z6506 u28 28)⟩,⟨(R u93 Z1286 93),(R u109 Z2328 109),Z3878,(R Z7345 u28 28)⟩⟩,⟨⟨Z300,(R u29 Z1507 29),(R u60 Z2642 60),Z5216⟩,⟨(R u80 Z708 80),Z1826,Z3038,Z6210⟩,⟨Z1108,Z2197,Z3465,Z6604⟩,⟨Z1348,(R u109 Z2363 109),(R (R Z4767 u8 8) u72 72),Z7532⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15586 ok15586)
