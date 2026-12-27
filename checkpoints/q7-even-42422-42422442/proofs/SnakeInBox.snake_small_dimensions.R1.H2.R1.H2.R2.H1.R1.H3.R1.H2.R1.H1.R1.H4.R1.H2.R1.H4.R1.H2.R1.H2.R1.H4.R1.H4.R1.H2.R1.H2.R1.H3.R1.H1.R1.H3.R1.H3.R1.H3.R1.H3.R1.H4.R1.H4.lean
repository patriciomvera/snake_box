import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s33045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1135030259721961539) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 1135017065582280776) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 7969732108252646506510) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004101) (lf 3424633) (lf 13490004101) (lf 13490004101)) (node (lf 16174686383) (lf 963857187447881758) (lf 16174686383) (lf 16174686383)) (node (lf 1062962225558880396) (lf 1130493675953225742) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 9076861016248450646038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691175955) (lf 1008913530458210348) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669463) (lf 810743595673223214) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 972885277557686299) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 8560262124484747264048) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 963875879145463872) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 8855446060660679245876) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 8781623031379431981064) (lf 1810525) (lf 1810525)) (lf 210014640652382))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 7379481342685233922078) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899512329) (lf 9298122895628379537484) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 1044936278150021134) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 783720898397323308) (lf 16308920467) (lf 16308920467)) (node (lf 925775) (lf 1130500273559961622) (lf 925775) (lf 925775)) (node (lf 139104127590573) (lf 882806693040783396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851410) (lf 1008901984982138926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526455) (lf 7896071250339426730030) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 1130537661385048152) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 972886383511928902) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282290311) (lf 963880282359513160) (lf 12282290311) (lf 12282290311)) (node (lf 175926223011888) (lf 8265060179407863906358) (lf 175926223011888) (lf 175926223011888)) (node (lf 2072797) (lf 7305649320498383061004) (lf 2072797) (lf 2072797)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 9297969747952281223198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 9298167937122211463254) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 6493929535256949604372) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988618) (lf 918821190502998046) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322573461) (lf 7896026213243641315372) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 138001058676774) (lf 16309182611) (lf 16309182611)) (node (lf 110620845065368920025317422) (lf 8781541981979301953572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1548429) (lf 1008905279020490804) (lf 1548429) (lf 1548429)) (node (lf 1564851) (lf 1135002771931119662) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 7969624018563054534664) (lf 6510288981) (lf 6510288981)) (node (lf 7986667575) (lf 8707755023276515573828) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416589989) (lf 963882481382768716) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 900825483825446976) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 1062950676525318156) (lf 15101321433) (lf 15101321433)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 8855301933377975222302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9076861015148939018260) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 810742495423397932) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 7822338316140471222316) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 1130533260654116912) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695729) (lf 9076861025044543668262) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1843393) (lf 1008913531129298998) (lf 1843393) (lf 1843393)) (node (lf 1581245) (lf 8855301945472603127860) (lf 1581245) (lf 1581245)) (node (lf 761883) (lf 7231916385199915925512) (lf 761883) (lf 761883)) (lf 206716105818200)) (node (node (lf 1400875) (lf 131948912164931) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 1135012667535769664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 828743704826249230) (lf 1990891) (lf 1990891)) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 6641602572536254922782) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899528773) (lf 9298167929425630068808) (lf 4899528773) (lf 4899528773)) (node (lf 15638241445) (lf 9002749776382260445198) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 7896161313535881281566) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731143) (lf 1130511268139532302) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873101) (lf 7969741127546529169444) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838921751) (lf 1135001672419401772) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 7084369475098456277038) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 1130534361507938372) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 9076770958549554233392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15369281669) (lf 1008913531800387648) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 864791189248278582) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 6493893502061884063756) (lf 6241820749) (lf 6241820749)) (lf 1720439936224313406))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 7895990176750040891422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 1080980466318344270) (lf 7047159881) (lf 7047159881)) (node (lf 7986798663) (lf 7969876223440722624526) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 9297942734051098345516) (lf 64324987412517) (lf 64324987412517)) (node (lf 925773) (lf 1130494776941264932) (lf 925773) (lf 925773)) (node (lf 9298240007368016167084) (lf 1062950678135930916) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972877333) (lf 1080959575597277230) (lf 5972877333) (lf 5972877333)) (node (lf 499763) (lf 7527172397661583638574) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 1130537662458789992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 1062968271664152664) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875364007) (lf 1008916274136809539) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 963870381587415094) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 828753600296828940) (lf 6510338079) (lf 6510338079)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 819741998834958366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 1130481580922486792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 7305649324896429572116) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 122893) (lf 954849988058832926) (lf 122893) (lf 122893)) (node (lf 134702591025317) (lf 7527136367765052981292) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1130531060959739942) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 8707836070477622345764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960965571011592206) (lf 1135006070465912884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 8855401021365870575662) (lf 2056371) (lf 2056371)) (node (lf 794713) (lf 6493893499862860808200) (lf 794713) (lf 794713)) (node (lf 135805189939383) (lf 8560262136579375169606) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637880997) (lf 1008918479804039244) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943860034904130) (lf 8855337980866691924032) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 7969876222341210996748) (lf 843877) (lf 843877)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 7822320294045380313118) (lf 4362477615) (lf 4362477615)) (node (lf 5167947789) (lf 1130494775330652172) (lf 5167947789) (lf 5167947789)) (node (lf 15772246187) (lf 7231862349700968775702) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 954857684640317484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704738771141) (lf 1130538758212337712) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 1044936280431722544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352291) (lf 1135007169977540662) (lf 352291) (lf 352291)) (node (lf 16980091061) (lf 8265042163909842763828) (lf 16980091061) (lf 16980091061)) (node (lf 12765570287955020955674) (lf 891813890416492552) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 2056435)) (node (node (lf 11611234443) (lf 138551552344142) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 6124994650483552600078) (lf 1990819) (lf 1990819)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 774706002561171486) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286983) (lf 1008918473160114252) (lf 5973286983) (lf 5973286983)) (node (lf 16443547845) (lf 7305703364793423233038) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 8265105202209998159902) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 1130534357884059662) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 7231916400593078714404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532435) (lf 900815593925050414) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 1130531063107223622) (lf 119311441748167) (lf 119311441748167)) (node (lf 64329148440629) (lf 9076861030542101807152) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8412526040113556504708) (lf 1135012667535679552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9298023804341949300790) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 9002650696090946486284) (lf 15101305037) (lf 15101305037)) (lf 16175079617))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 7084360459103108497438) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502125765) (lf 1135024762163740750) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 9076689875064563744782) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301854223) (lf 819744752982736926) (lf 5301854223) (lf 5301854223)) (node (lf 11363716799950764785684) (lf 810742496161595436) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12396716473472877428808) (lf 1130512369127571492) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 1957999) (lf 7969876235535350530084) (lf 1957999) (lf 1957999))) (node (node (lf 153937533648916) (lf 864790095440904244) (lf 153937533648916) (lf 153937533648916)) (node (lf 516139) (lf 9298059828740921819182) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 1130537662861443182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 1071984267011932264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416508069) (lf 1135017068199903304) (lf 12416508069) (lf 12416508069)) (node (lf 1581233) (lf 8265096208204882935862) (lf 1581233) (lf 1581233)) (node (lf 778319) (lf 8560081960708442816524) (lf 778319) (lf 778319)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 131404458746023) (lf 8855256897381701435422) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 9002803822876323872788) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288440841) (lf 1008893184392585246) (lf 3288440841) (lf 3288440841)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130538757541249062) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 9076861023945032040484) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12819095703) (lf 918834390481076278) (lf 12819095703) (lf 12819095703)) (node (lf 4362575925) (lf 9298239972726016966702) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 828743704423596040) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 9076861052532334362712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15637815433) (lf 1135019264605519939) (lf 15637815433) (lf 15637815433)) (node (lf 117111747322053) (lf 7896125303430559924288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 9002983962463372509196) (lf 1925349) (lf 1925349)) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446957) (lf 9298059819944828796958) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871749) (lf 1130511268005314572) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 7969786155846221561878) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136283283) (lf 900827139401121836) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 1135001672419491884) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 138004280049768) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 1107986675215024176) (lf 16175177961) (lf 16175177961))) (node (node (lf 1400995) (lf 918839882200670272) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1107986672530669576) (lf 2056413) (lf 2056413)) (lf 1711436585663037500)) (node (node (lf 8633859947400709554314) (lf 1135023662652096579) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 918844280381472840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 7969669057857863204878) (lf 7852597349) (lf 7852597349)) (lf 3391797)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 8855211861385427648542) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 8855392030659290234956) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 9002803819577788989454) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 3539325) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 9298167906335885885470) (lf 12148170899) (lf 12148170899)) (node (lf 6510207049) (lf 1130500273425743892) (lf 6510207049) (lf 6510207049)) (node (lf 139104396091597) (lf 8707655926492527198244) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 95662746656814) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1130538759688732742) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 891820490707484740) (lf 7852433461) (lf 7852433461))) (node (node (lf 10847144912192639614982) (lf 109962102161480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 8855337975369133785142) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353237) (lf 7969669056758351577100) (lf 16980353237) (lf 16980353237)) (lf 16107962560))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 7822230222052832739358) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125705) (lf 8265105231896812109908) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 8781695092272004923406) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 900809546275553310) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 8855247897879028072492) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1130534359360454692) (lf 16309199059) (lf 16309199059)) (node (lf 7449960495) (lf 9076680879959936892964) (lf 7449960495) (lf 7449960495))) (node (node (lf 221195) (lf 98966985883700) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 954858784151945262) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 5460866824533992112136) (lf 5973401685) (lf 5973401685)) (node (lf 974963) (lf 1108016362565845102) (lf 974963) (lf 974963))) (node (node (lf 11879637129) (lf 112161125417036) (lf 11879637129) (lf 11879637129)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 882806691430170636) (lf 14967038111) (lf 14967038111)) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 864777995108745246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1130522262853320712) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 9002893894868871446548) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225005487863463944) (lf 1134996726899245086) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9002839869819446395028) (lf 7896107278036934131756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 1130512369932877872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 9002803832771928522790) (lf 7584211049) (lf 7584211049))) (node (node (lf 999903581552427150) (lf 963870381587218467) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107765) (lf 7527136372163099492404) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687688) (lf 6493992579054663139336) (lf 123159866687688) (lf 123159866687688)) (lf 7986913369)) (node (node (lf 1044931881714614408) (lf 117653516173379) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 954868679756595264) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 9076861010750892507148) (lf 1925351) (lf 1925351)) (lf 3326247))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 11879702701) (lf 8265060166213724373022) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 1130537656284774412) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 1044936278686892054) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 9298122878036193493036) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 135252279214107) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 9002893910262034235440) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348927599370608674) (lf 105558351306816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 532543) (lf 1080962874132250676) (lf 532543) (lf 532543)) (node (lf 1728715) (lf 7969885227341442498568) (lf 1728715) (lf 1728715)) (lf 16980549869)) (node (node (lf 24741897609229) (lf 1080987066810892384) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 954873077803106376) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 6493992582353198022670) (lf 7315693637) (lf 7315693637)) (lf 3424567))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 8265096218100487585864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 8560027918612425900046) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3449251) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607919) (lf 1008893184392675358) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062970472097464460) (lf 1130494775464869902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623630630988) (lf 6494001601647080685604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3691241495) (lf 1080958479508570156) (lf 3691241495) (lf 3691241495)) (node (lf 100617327796375) (lf 7896017207143898185774) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1130522266879852612) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 8707836077074692112432) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369347237) (lf 963877535526600768) (lf 15369347237) (lf 15369347237)) (node (lf 516143) (lf 9298167918430513791028) (lf 516143) (lf 516143)) (node (lf 6510321749) (lf 9076770936559321677832) (lf 6510321749) (lf 6510321749)) (lf 210014640652350))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 7527055295275178770462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 8855446073854818779212) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1071957875914293262) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472325) (lf 3473791) (lf 13758472325) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 7895990184446622285868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 630857) (lf 138001058545686) (lf 630857) (lf 630857)) (node (lf 130307497500845) (lf 891813892295540772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870385950048390) (lf 1008901980485607470) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 8265006131814288850990) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 1130538760896692312) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 1044943977549987910) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15503646887) (lf 963880277192015939) (lf 15503646887) (lf 15503646887)) (node (lf 12953575601) (lf 8855355989767643299894) (lf 12953575601) (lf 12953575601)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510351) (lf 7084369466302363254814) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 137997836312584) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 828744804740546580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988614) (lf 89620801503262) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447589) (lf 8264961094718503436332) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 1130511269750145062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 9002902910864219226148) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1810573) (lf 1008913530995081268) (lf 1810573) (lf 1810573)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 5460875831733246869512) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 8560262135479863541828) (lf 7986896951) (lf 7986896951))) (node (node (lf 11879620745) (lf 963882476215304259) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1071957875780075532) (lf 1843423) (lf 1843423)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 9298023791147809767454) (lf 1450033) (lf 1450033)) (node (lf 5167996997) (lf 1130538755527983112) (lf 5167996997) (lf 5167996997)) (node (lf 15906726059) (lf 6125057705276382412822) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 878300894926897196) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 8265060173910305767468) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194609) (lf 882806693846089776) (lf 7584194609) (lf 7584194609))) (node (node (lf 15033958558) (lf 1080963977066709046) (lf 15033958558) (lf 15033958558)) (node (lf 16980123837) (lf 9298023803242437673012) (lf 16980123837) (lf 16980123837)) (node (lf 778323) (lf 7305703361494888349704) (lf 778323) (lf 778323)) (lf 206716105719896)) (node (node (lf 3154485291) (lf 131954482479182) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7896161332227578953792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 8781316789903305113614) (lf 1925315) (lf 1925315)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 7084324430306089467934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 9298239987019668127816) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 9076536752677232869390) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 8265096195010743402526) (lf 16174817457) (lf 16174817457)) (node (lf 5302181903) (lf 1130512367651176462) (lf 5302181903) (lf 5302181903)) (node (lf 132507057873069) (lf 9002758795676143108132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 1135014320024813612) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 7527091332868290822190) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 1130537660042870852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 9003056039848619868208) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 1080969474624847936) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7896071254737473241142) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 828740406157099020) (lf 8389369941) (lf 8389369941)) (lf 16980517089))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 8264925058224903012382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973286921) (lf 1135023662652096590) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 9002893891570336563214) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 783715955963707422) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 6715425585324827770924) (lf 64324987297813) (lf 64324987297813)) (node (lf 794697) (lf 1130500274499485732) (lf 794697) (lf 794697)) (node (lf 9298240007368015970476) (lf 1098979475154960420) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5972877321) (lf 1080971124630487086) (lf 5972877321) (lf 5972877321)) (node (lf 499755) (lf 900815588220796974) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 1130534364192292972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980628) (lf 1071975470918910040) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005338427527) (lf 1008916280780783688) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953526449) (lf 1008906378532208694) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 828759097855049740) (lf 6376054863) (lf 6376054863)) (lf 3482023))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 7822239229252087496734) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 1130485978969063432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 828759098391920660) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288457225) (lf 963859941058854942) (lf 3288457225) (lf 3288457225)) (node (lf 134702591025301) (lf 864785691690139692) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1130533259983028262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 9076770951952484466724) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 864791194952532022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056363) (lf 9298122879135705120814) (lf 2056363) (lf 2056363)) (node (lf 729161) (lf 828740405888663560) (lf 729161) (lf 729161)) (node (lf 135805928259798) (lf 8707836089169320017990) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 15637717129) (lf 1080976071694614604) (lf 15637717129) (lf 15637717129)) (node (lf 97926090784102505085681668) (lf 9298059838636526469184) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 8781541968785162420236) (lf 876647) (lf 876647)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 7896107270340352737310) (lf 62126769446959) (lf 62126769446959)) (node (lf 7315496973) (lf 1130500272888872972) (lf 7315496973) (lf 7315496973)) (node (lf 9224444023324234301610) (lf 7305649325995941199894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704687637) (lf 864785690951942188) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503578646) (lf 963864884029276204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 138001864130628) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194349) (lf 1062950678941237296) (lf 16175194349) (lf 16175194349))) (node (node (lf 417827) (lf 900825483422752832) (lf 417827) (lf 417827)) (node (lf 1548461) (lf 8855337974269622157364) (lf 1548461) (lf 1548461)) (node (lf 1827037) (lf 972878683709308936) (lf 1827037) (lf 1827037)) (lf 2056427)) (node (node (lf 15772000427) (lf 1008922871206674499) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 6493929531958414721038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 7822194193255813709854) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028807) (lf 1080976068271784012) (lf 7047028807) (lf 7047028807)) (node (lf 16443547813) (lf 7969786151448175050766) (lf 16443547813) (lf 16443547813))) (node (node (lf 909820592747806859) (lf 3441021) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3557187603) (lf 8855401012569777553438) (lf 3557187603) (lf 3557187603)) (node (lf 100949364644899552838074382) (lf 1130537656418992142) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 7305703376888051138596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145171) (lf 900827139535339566) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 1130533262130511942) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 9003083061446384140336) (lf 8389566565) (lf 8389566565))) (node (node (lf 1368103) (lf 918844286085726280) (lf 1368103) (lf 1368103)) (node (lf 864796144030826654) (lf 7527172402059630149686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980386013) (lf 5534689831825006821388) (lf 16980386013) (lf 16980386013)) (lf 16913400032))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 7379508364282998194206) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 1080987063388209230) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8781623034677966864398) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 864780749256523806) (lf 5301985295) (lf 5301985295)) (node (lf 11363716796102272647188) (lf 7822230229749414133804) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 1130522264732368932) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 8560172045895129923620) (lf 7584211023) (lf 7584211023))) (node (node (lf 153937533648904) (lf 864790088998453300) (lf 153937533648904) (lf 153937533648904)) (node (lf 516123) (lf 918829986730311726) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 1130538762373087342) (lf 1777753) (lf 1777753)) (node (lf 9298262528114529304756) (lf 1099005864776204392) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11208532105) (lf 1135017065582231619) (lf 11208532105) (lf 11208532105)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 8781442889593360089100) (lf 6375989279) (lf 6375989279)) (lf 3211543))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 9297978755151535980574) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 138001058430984) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 972878684514615316) (lf 15638241481) (lf 15638241481))) (node (node (lf 106505) (lf 1008913529518686238) (lf 106505) (lf 106505)) (node (lf 6936804533563976614036) (lf 9298023798844391161900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 101166881308699) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 918834384642531382) (lf 14966579351) (lf 14966579351)) (node (lf 4362575917) (lf 7527091336166825705524) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 6493929528659879837704) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805122822326) (lf 9076861061328427384936) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 15637880969) (lf 116559171977294) (lf 15637880969) (lf 15637880969)) (node (lf 125907840344261) (lf 8265060184905422045248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 9076770938758344933388) (lf 1990885) (lf 1990885)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 918821190637289502) (lf 7583703085) (lf 7583703085)) (node (lf 112713566560397) (lf 1130531059214909452) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 9002803823975835500566) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147925125) (lf 918828892922937388) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957911) (lf 8265096202707324796972) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 138004548485228) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 7305793455477668479024) (lf 16175177905) (lf 16175177905))) (node (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9298077846437966217268) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 7305793433487435923464) (lf 1827027) (lf 1827027)) (lf 1711436585662906428)) (node (node (lf 1417261) (lf 1008923970718318659) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 7822338331533634011208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 8781325797102559870990) (lf 7047258181) (lf 7047258181)) (lf 3424565)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 9297933719155262193694) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 9298113888429124780108) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 9076590795872761413646) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 647241) (lf 138001058529300) (lf 647241) (lf 647241)) (node (lf 139104396091565) (lf 8781442902787499622436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145159) (lf 963865983540641827) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1130531064315183192) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 972885284000301124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282355879) (lf 109956397858883) (lf 12282355879) (lf 12282355879)) (node (lf 175926223028284) (lf 9298059833138968330294) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810645) (lf 6125057699778824273932) (lf 1810645) (lf 1810645)) (lf 138554573062336))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585063) (lf 7896017198347805163550) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 8855446078252865290324) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 9003056021156922195982) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 900806791725080606) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 9297969755648862617644) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 1130537657895387172) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 7969885242734605287460) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220749) (lf 954862087988478004) (lf 1220749) (lf 1220749)) (node (lf 1548467) (lf 963865983540903982) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 5534653800828964536328) (lf 6510288983) (lf 6510288983)) (node (lf 974951) (lf 1108019661100728436) (lf 974951) (lf 974951))) (node (node (lf 12416508041) (lf 112155421147203) (lf 12416508041) (lf 12416508041)) (node (lf 1614019) (lf 9298167919530025418806) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 891813890684928012) (lf 123160269340830) (lf 123160269340830)) (lf 3490073))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 7822284265248361283614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1130531058946473992) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 9002902902068126203924) (lf 7449960523) (lf 7449960523))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8855337969871575646252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 972874282441244699) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913457) (lf 9076590809066900946982) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1581215) (lf 963877534855512118) (lf 1581215) (lf 1581215)) (node (lf 8389107757) (lf 864790089736650804) (lf 8389107757) (lf 8389107757)) (node (lf 123159866671304) (lf 7231862342004387381256) (lf 123159866671304) (lf 123159866671304)) (lf 7986815065)) (node (node (lf 1044936279761125512) (lf 123156241842254) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125907571875973) (lf 963875879145553984) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 9076897039547911536652) (lf 1990887) (lf 1990887)) (lf 3375405))) (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (node (lf 106114751783085) (lf 8855355976573503766558) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 1130538755796418572) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1062950677196406806) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087049461892) (lf 954870334929666092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505339063) (lf 8855446056262632734764) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 138005219573878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896947) (lf 7969885249331675054128) (lf 7986896947) (lf 7986896947))) (node (node (lf 10773348923200854310916) (lf 107215269249088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 1135006070466002996) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 8560181037701221892104) (lf 2056403) (lf 2056403)) (lf 16980484317)) (node (node (lf 59926403964965) (lf 1080987063388209219) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023044231) (lf 963880277192065096) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 828752500919402510) (lf 7315693605) (lf 7315693605)) (lf 3359035))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 1135039055815114819) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035945575395639430) (lf 9298113886230101524552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 8707601871202370748430) (lf 16443580645) (lf 16443580645))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953460909) (lf 1080950779504345118) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 1130500273023090702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 828753601907441700) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838725143) (lf 1080971124496269356) (lf 5838725143) (lf 5838725143)) (node (lf 135801968418983) (lf 8264952088618760306734) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1130531062973005892) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 8781623053369664536624) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148056197) (lf 1008911880586788928) (lf 12148056197) (lf 12148056197)) (node (lf 516127) (lf 7379562420672666271798) (lf 516127) (lf 516127)) (node (lf 6510321741) (lf 9076861008551869251592) (lf 6510321741) (lf 6510321741)) (lf 210014640521278))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 783713201815928862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 963886874261880910) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1098979473678565390) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 7584096333) (lf 1130531059885998102) (lf 7584096333) (lf 7584096333)) (node (lf 139104127393965) (lf 972878685588357156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851398) (lf 1008913530592428078) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 8855301942174068244526) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 1107994372333289542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15503515783) (lf 963880284506996808) (lf 15503515783) (lf 15503515783)) (node (lf 1581247) (lf 9298077847537477845046) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 9002749775282748817420) (lf 6510338135) (lf 6510338135)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 7379517371482252951582) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044953874296258756) (lf 16845832219) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 6493992585651732906004) (lf 1908841) (lf 1908841))) (node (node (lf 1006739465) (lf 86866653634590) (lf 1006739465) (lf 1006739465)) (node (lf 103916265447573) (lf 8855256905078282829868) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 9076689887159191650340) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120958896734348) (lf 1080962874132160564) (lf 120958896734348) (lf 120958896734348)) (node (lf 2056383) (lf 8855392014166615818286) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 5534662808028219293704) (lf 5973385289) (lf 5973385289)) (node (lf 7986667575) (lf 8707836088069808390212) (lf 7986667575) (lf 7986667575))) (node (node (lf 15637815461) (lf 1008918477656555596) (lf 15637815461) (lf 15637815461)) (node (lf 46734412161093) (lf 7896107289032050409536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 1098979473544347660) (lf 1843421) (lf 1843421)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 7527172388865490616350) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315497035) (lf 1130481581190922252) (lf 7315497035) (lf 7315497035)) (node (lf 16040943819) (lf 6493992586751244533782) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 819749701120606252) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 8855355984270085161004) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 1098975073886666779) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584161841) (lf 891813893100847152) (lf 7584161841) (lf 7584161841))) (node (node (lf 303139) (lf 1080963973643788342) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 7527172400960118521908) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 7969786148149640167432) (lf 778315) (lf 778315)) (lf 206715971502168)) (node (node (lf 3020251147) (lf 138549404860494) (lf 3020251147) (lf 3020251147)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 9002677718788222386190) (lf 1925283) (lf 1925283)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 7379472335485979164702) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 954875276826361932) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8781397854696597929998) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564880044) (lf 8855392005370522796062) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449731087) (lf 1130522263255973902) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639757) (lf 9076545771971115532324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546408279781031942) (lf 810743601377476654) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 819750794927980590) (lf 135802505322647) (lf 135802505322647)) (node (lf 103366625961301253300994070) (lf 1130538759554515012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679253) (lf 9076843016143592292400) (lf 7852679253) (lf 7852679253))) (node (node (lf 125906229502117) (lf 1080969471201927232) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 7969633027961332547596) (lf 8389369933) (lf 8389369933)) (lf 16980517057))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 8855220868584682405918) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 1008923970718318670) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 7969885230639977381902) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080497675) (lf 810737553727979550) (lf 2080497675) (lf 2080497675)) (node (lf 11363464594523139899412) (lf 7379508371979579588652) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 925769) (lf 138001058660388) (lf 925769) (lf 925769)) (node (lf 9298226494919463764140) (lf 1107986674409717796) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972860937) (lf 1135002774548742190) (lf 5972860937) (lf 5972860937)) (node (lf 499739) (lf 8265042160611307880494) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 1130537662727225452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 1098997068683182168) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8486322024707295297670) (lf 1080973869248479299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953526449) (lf 1080963973643878454) (lf 12953526449) (lf 12953526449)) (node (lf 778327) (lf 7305703363693911605260) (lf 778327) (lf 778327)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 7896026205547059920926) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044953874296258696) (lf 1130493675550572552) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145191) (lf 7969786154746709934100) (lf 16175145191) (lf 16175145191))) (node (node (lf 122889) (lf 963857187447791646) (lf 122889) (lf 122889)) (node (lf 103915996881045) (lf 7822284272944942678060) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268718) (lf 8707908128071660404772) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10551960982613777399822) (lf 900819985864613942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065187498) (lf 8855446057362144362542) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709622509781) (lf 7969633025762309292040) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928259766) (lf 9076861042636729712710) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12416589961) (lf 1080976068271767619) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 918839882334961728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 8560262104693537964044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 8265042151815214858270) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 101164465217548) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002749780780306956310) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 900814494413422636) (lf 12147925139) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 1008900880974069804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704738771093) (lf 138001998348358) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 1071957878195994672) (lf 16175194345) (lf 16175194345))) (node (node (lf 1351843) (lf 918839882200645667) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 9298059832039456702516) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 1044936277747367944) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 11745452171) (lf 1008922877850550356) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 9298122889031309770816) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 828744804337893390) (lf 1876069) (lf 1876069)) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 7895981169550786134046) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 1135019264605536332) (lf 4899528713) (lf 4899528713)) (node (lf 15369543845) (lf 8560081961807954444302) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 9298122870339612098590) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510207053) (lf 1130493676355878932) (lf 6510207053) (lf 6510207053)) (node (lf 132507057823949) (lf 7969786163542802956324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488007) (lf 918829992434565166) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 8855256906177794457646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1130534361642156102) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 9076870037741356564528) (lf 8389566549) (lf 8389566549))) (node (node (lf 10847144912193109418018) (lf 918844280247222339) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 900819986267308086) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 7969660049559096819724) (lf 1843421) (lf 1843421)) (lf 16913400000))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 7527082316872943042590) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 1135030259721961550) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 9002983963562884136974) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 864777994370547742) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950764670996) (lf 7896017206044386557996) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5839167571) (lf 1130531060825522212) (lf 5839167571) (lf 5839167571)) (node (lf 7584210991) (lf 8707745998485074772004) (lf 7584210991) (lf 7584210991))) (node (node (lf 153937533632520) (lf 918833290969448500) (lf 153937533632520) (lf 153937533632520)) (node (lf 417835) (lf 8265060175009817395246) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1130538762775740532) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041811574325428) (lf 1108013064030961768) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15637733541) (lf 1135017070347386952) (lf 15637733541) (lf 15637733541)) (node (lf 581699) (lf 8855401025763917086774) (lf 581699) (lf 581699)) (node (lf 778271) (lf 9002803818478277361676) (lf 778271) (lf 778271)) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 7379562407478526738462) (lf 131404458745999) (lf 131404458745999)) (node (lf 7181279307) (lf 1130511267736879112) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 1062950677062189076) (lf 16175145161) (lf 16175145161))) (node (node (lf 401421) (lf 1080953531370700830) (lf 401421) (lf 401421)) (node (lf 9002857885867424759972) (lf 7527172396562072010796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 138001058758704) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 7969786164642314584102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095695) (lf 100066497511478) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 8264961099116549947444) (lf 8389140541) (lf 8389140541)) (node (lf 123159866687700) (lf 828744803935240200) (lf 123159866687700) (lf 123159866687700)) (node (lf 1112522164304265398) (lf 9076870070726705397868) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828759099600830600) (lf 116553870327875) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713432342661) (lf 8855355995265201438784) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 9003056020057410568204) (lf 1876163) (lf 1876163)) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 7822338308443889827870) (lf 7583834161) (lf 7583834161)) (node (lf 130305886871693) (lf 1130533258238197772) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662957) (lf 891813891356016662) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14295408773) (lf 94568939372588) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 8265105209906579554348) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 138004682702958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175145137) (lf 7969876242132420296752) (lf 16175145137) (lf 16175145137))) (node (node (lf 1351717) (lf 105558351282211) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 954862082686828596) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 7969876220142187741192) (lf 1827019) (lf 1827019)) (lf 1711436585126035516)) (node (node (lf 26941055131685) (lf 1008923977362178134) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 8265060189303468556360) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 9076473702282449567758) (lf 7047258149) (lf 7047258149)) (lf 3506485)))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 6715398556030482104350) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286981) (lf 8265105227498765598796) (lf 5973286981) (lf 5973286981)) (node (lf 7986815079) (lf 882806691564388366) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 12282388627) (lf 7379481350381815316524) (lf 12282388627) (lf 12282388627)) (node (lf 7584096335) (lf 1130512368053829652) (lf 7584096335) (lf 7584096335)) (node (lf 132507057627309) (lf 9002803831672416895012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003734659206) (lf 963865988708352046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 864786791201767470) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1130533263338471512) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 1044942878038360132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745419399) (lf 109964249645128) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047702576) (lf 918834384776822838) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353229) (lf 6493992581253686394892) (lf 16980353229) (lf 16980353229)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 8264952079822667284510) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 9298167936022699835476) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959))) (node (node (lf 86871016292486) (lf 900827138461597726) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 7527091331768779194412) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130538757407031332) (lf 16309215443) (lf 16309215443)) (node (lf 7449927727) (lf 8560181053094384680996) (lf 7449927727) (lf 7449927727))) (node (node (lf 1548437) (lf 963869287243235380) (lf 1548437) (lf 1548437)) (node (lf 1548459) (lf 1008901980485697582) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 6493884492663606050824) (lf 6510288983) (lf 6510288983)) (node (lf 974935) (lf 7969885260326791331908) (lf 974935) (lf 974935))) (node (node (lf 15637880999) (lf 112163272900684) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 9298239977124063477814) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 972878683977744396) (lf 1843297) (lf 1843297)) (lf 3522841))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 7896071241543333707806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 1130533257969762312) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 9002983966861419020308) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 9298059827641410191404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 1130522265537675312) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 972878685722574886) (lf 7584210993) (lf 7584210993))) (node (node (lf 1843359) (lf 1008906383028650038) (lf 1843359) (lf 1843359)) (node (lf 12953559221) (lf 7822284277342989189172) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 7969741112153366380552) (lf 778333) (lf 778333)) (lf 7852597337)) (node (node (lf 1044936280432230536) (lf 123151745400899) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 1008911876090347584) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 6051198666989325418510) (lf 1892547) (lf 1892547)) (lf 3391789))) (node (node (node (lf 598025) (lf 3375481) (lf 598025) (lf 598025)) (node (lf 132503030849709) (lf 9298077834343338311710) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097464516) (lf 1130485979371716622) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429645) (lf 1107986673470193686) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 891820483057057819) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 8707755012281399296048) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927598900822020) (lf 954868685058244672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 8265096207105371308084) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 8560262102494514708488) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700)) (node (node (lf 26941055082509) (lf 1080987068958376032) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1008916274136858696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 7231862345302922264590) (lf 7852564549) (lf 7852564549)) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 6420241643651337650206) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8781388847497343172622) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 1134993975838097438) (lf 16174686381) (lf 16174686381)) (node (lf 1062970472097415308) (lf 138001058480142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 7305658340891777351716) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691175943) (lf 1135001675037114412) (lf 3691175943) (lf 3691175943)) (node (lf 135801968418967) (lf 8855247898978539700270) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 1130533261996294212) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 9002983982254581809200) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369412773) (lf 1008911876090257472) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 7527136373262611120182) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 6051171644292049518604) (lf 8389402717) (lf 8389402717)) (lf 210014103650366))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 7822203200455068467230) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 1008922871206674510) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1107986672933322766) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758734477) (lf 3539327) (lf 13758734477) (lf 13758734477)) (node (lf 29140480991253) (lf 8855220876281263800364) (lf 29140480991253) (lf 29140480991253)) (node (lf 794701) (lf 1130537656955863062) (lf 794701) (lf 794701)) (node (lf 9298240007368016167116) (lf 1044936279626416164) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675913) (lf 1080959579020197934) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 9298023799943902789678) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 1130534363923857512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 1044953873154637912) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059360903) (lf 1008916278633300040) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559225) (lf 954863182198456374) (lf 12953559225) (lf 12953559225)) (node (lf 794719) (lf 6494001588452941152268) (lf 794719) (lf 794719)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 7527091324072197799966) (lf 131403519221903) (lf 131403519221903)) (node (lf 972888033719779464) (lf 1130480481410842632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161865) (lf 828752501322055700) (lf 7584161865) (lf 7584161865))) (node (node (lf 3288457229) (lf 954852741804097566) (lf 3288457229) (lf 3288457229)) (node (lf 101716973625493) (lf 7379562415175108132908) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 1130522264866586662) (lf 64327135158341) (lf 64327135158341)) (node (lf 131957436268774) (lf 8560262117887677497380) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 729173) (lf 6051171642093026263048) (lf 729173) (lf 729173)) (node (lf 135805995245751) (lf 9076861041537218084932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416491657) (lf 1008918473160097859) (lf 12416491657) (lf 12416491657)) (node (lf 55531042086981) (lf 8265042170506912530496) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843417) (lf 1107986672799105036) (lf 1843417) (lf 1843417)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 900806792127774750) (lf 3288719405) (lf 3288719405)) (node (lf 7315497029) (lf 1130493675819008012) (lf 7315497029) (lf 7315497029)) (node (lf 16040943787) (lf 828752501456273430) (lf 16040943787) (lf 16040943787))) (node (node (lf 945853788350218387) (lf 878301994438541356) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437260579116744491030) (lf 9298077842039919706156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134705007239381) (lf 1130537658700693552) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488510992432) (lf 972878686393663536) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 319523) (lf 1135007172595253302) (lf 319523) (lf 319523)) (node (lf 1548469) (lf 900818886755680308) (lf 1548469) (lf 1548469)) (node (lf 778267) (lf 882806691161735176) (lf 778267) (lf 778267)) (lf 2072827)) (node (node (lf 11745468587) (lf 138546787237955) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 9298113881832055013440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 6051207674188580175886) (lf 1990851) (lf 1990851)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 7527046288075924013086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 963882476215320652) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 828759097989267470) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9298113863140357341214) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 1130531059349127182) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 828759099465662500) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488019) (lf 864786796906020910) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 7822239238048180518958) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130522267014070342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 9003074054247129382960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229436549) (lf 1135012670153392192) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 8855301946572114755638) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 8781289767206029213708) (lf 15101305045) (lf 15101305045)) (lf 16980385985))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9297942726354516951070) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 1080981565829988430) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 8781541969884674048014) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154370575) (lf 810734798842003486) (lf 3154370575) (lf 3154370575)) (node (lf 11363716799950764785700) (lf 7527082324569524437036) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 925793) (lf 1130511269615927332) (lf 925793) (lf 925793)) (node (lf 9298240007367613317292) (lf 7305793448880598712356) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153933104447496) (lf 1135002771931029550) (lf 153933104447496) (lf 153933104447496)) (node (lf 516147) (lf 8855337970971087274030) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 1108015258624950299) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513849524) (lf 1108004267937939544) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11879637157) (lf 1080973874818842696) (lf 11879637157) (lf 11879637157)) (node (lf 1581241) (lf 1135007169977630774) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 7969786150348663422988) (lf 6376054815) (lf 6376054815)) (lf 3490059))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 105015105872015) (lf 8264961087021922041886) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296242312) (lf 1130494775062216712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257865) (lf 8560081965106489327636) (lf 15638257865) (lf 15638257865))) (node (node (lf 401423) (lf 1008895937332641822) (lf 401423) (lf 401423)) (node (lf 134702859460773) (lf 7896071249239915102252) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 1130537658029604902) (lf 51132995510293) (lf 51132995510293)) (node (lf 131957436235950) (lf 8781695104366632828964) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10671546511) (lf 900827140072210486) (lf 10671546511) (lf 10671546511)) (node (lf 1548349) (lf 9298167915131978907694) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 6493920521460625080328) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805928128694) (lf 9076843038133824847960) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 15637881009) (lf 1080976073842098252) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 7822338327135587500096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8707836057283482812428) (lf 1892581) (lf 1892581)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 8855337962174994251806) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 138001058463756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722712109) (lf 828759098526138390) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14295408787) (lf 900814488306475052) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 1080958476085739564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134705007206597) (lf 138003206307928) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194289) (lf 1098979475960266800) (lf 16175194289) (lf 16175194289))) (node (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 2072765) (lf 7822338320538517733428) (lf 2072765) (lf 2072765)) (node (lf 1810635) (lf 1098979473275912200) (lf 1810635) (lf 1810635)) (lf 1711436585663037532)) (node (node (lf 15772016811) (lf 1135023665269669972) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768226848834) (lf 9298167925027583557696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 7305586271203111387150) (lf 7315726437) (lf 7315726437)) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 8264916051025648255006) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 8265096220299510841420) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 8781442890692871716878) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3020005381) (lf 3506557) (lf 3020005381) (lf 3020005381)) (node (lf 12282405043) (lf 8855446048566051340318) (lf 12282405043) (lf 12282405043)) (node (lf 647245) (lf 1130494775867523092) (lf 647245) (lf 647245)) (node (lf 132507057823917) (lf 8560081973902582349860) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532423) (lf 95668451000366) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 9297978763947629002798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1130537660177088582) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 9076897059339120836656) (lf 8389566517) (lf 8389566517))) (node (node (lf 10847144907794593103878) (lf 918844288233209928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702576) (lf 8265042165009354391606) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 6493929530858903093260) (lf 14832804045) (lf 14832804045)) (lf 16913268928))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 810734799580200990) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906183) (lf 1135039055815114830) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 9076770939857856561166) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 878307491057238046) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130533259848810532) (lf 14430150867) (lf 14430150867)) (node (lf 7449960527) (lf 9002893903664964468772) (lf 7449960527) (lf 7449960527))) (node (node (lf 253979) (lf 918833285130903604) (lf 253979) (lf 253979)) (node (lf 11584834534455200006170) (lf 8855355985369596788782) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973401685) (lf 5239505895649074839560) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 1108015263054217324) (lf 2023543) (lf 2023543))) (node (node (lf 12416589991) (lf 112155421147171) (lf 12416589991) (lf 12416589991)) (node (lf 614467) (lf 9298122883533751631926) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 9076590794773249785868) (lf 15101321431) (lf 15101321431)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 7527136360068471586846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 99740291179273090748661770) (lf 1130512367248523272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 1107986673335975956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 401417) (lf 1080950779504255006) (lf 401417) (lf 401417)) (node (lf 9002857885867424759956) (lf 900814488709169196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 1130511270421233712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 8707655927592038826022) (lf 7584211053) (lf 7584211053))) (node (node (lf 14966579343) (lf 954863187500105782) (lf 14966579343) (lf 14966579343)) (node (lf 4094074925) (lf 8855256909476329340980) (lf 4094074925) (lf 4094074925)) (node (lf 119311374647496) (lf 7969669054559328321544) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986913385) (lf 9076897092324469669996) (lf 7986913385) (lf 7986913385))) (node (node (lf 1044936280432230564) (lf 117658683621454) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 9298077853035035983936) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 9076842996352382992396) (lf 1876131) (lf 1876131)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678124) (lf 7896125284738862252062) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629957) (lf 1130534357749841932) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 972878684648833046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670933) (lf 107213927071788) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 8855401020266358947884) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 138005085356148) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587504) (lf 8560172052492199690288) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 55528894341157) (lf 105564055650368) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 1008905279020580916) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 8560172030501967134728) (lf 2056415) (lf 2056415)) (lf 14020088509751603462204)) (node (node (lf 59926672416811) (lf 1080981569252753494) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 8855355999663247949896) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 6125057700878335901710) (lf 7852630117) (lf 7852630117)) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 7084333437505344225310) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 8855401037858544992332) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 972878684111962126) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 7527055302971760164908) (lf 16308953267) (lf 16308953267)) (node (lf 794703) (lf 1130531059751780372) (lf 794703) (lf 794703)) (node (lf 139104127590605) (lf 9076590807967389319204) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963857191810515078) (lf 1008901980485435427) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416639157) (lf 7822284274044454305838) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 1130534362850115672) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 1107993272821661764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15503581351) (lf 954873077803057219) (lf 15503581351) (lf 15503581351)) (node (lf 175926223028272) (lf 7896125297933001785398) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810637) (lf 828752500785184780) (lf 1810637) (lf 1810637)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 8855247890182446678046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 8855446079352376918102) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 9076870019049658892302) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667109314694) (lf 918823944785068062) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 819749695416352812) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1130500274633703462) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 8707755005684329529380) (lf 7449731119) (lf 7449731119))) (node (node (lf 1810581) (lf 1008905283517022260) (lf 1810581) (lf 1810581)) (node (lf 2056381) (lf 1080959575597367342) (lf 2056381) (lf 2056381)) (node (lf 729175) (lf 828739306377019400) (lf 729175) (lf 729175)) (node (lf 974903) (lf 8560181070686570725444) (lf 974903) (lf 974903))) (node (node (lf 15637733513) (lf 954875276826345539) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1044936278015803404) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3260771) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 8265006123018195828766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 1130534357481406472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 9003056024455457079316) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 918828887218683948) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1130531061630828592) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 1107986674543935526) (lf 7584194665) (lf 7584194665))) (node (node (lf 15101075615) (lf 1008906378532118582) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 8265006135112823734324) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 828759097586614280) (lf 761939) (lf 761939)) (lf 206716105818216)) (node (node (lf 1044936280432214152) (lf 123158389325902) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 1080969471202017344) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 6493920524759159963662) (lf 1892515) (lf 1892515)) (lf 3457325))) (node (node (node (lf 13490004103) (lf 3408249) (lf 13490004103) (lf 13490004103)) (node (lf 12953460911) (lf 954849988058923038) (lf 12953460911) (lf 12953460911)) (node (lf 990904631520952460) (lf 738668406630473742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429613) (lf 9076770944255903072278) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080563219) (lf 1008900885470511148) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 7379508373079091216430) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 1130512371275055172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 8781541988576371720240) (lf 16443662547) (lf 16443662547))) (node (node (lf 12148121765) (lf 954868679756505152) (lf 12148121765) (lf 12148121765)) (node (lf 516151) (lf 8265105214304626065460) (lf 516151) (lf 516151)) (node (lf 1126021967398977738) (lf 8707836055084459556872) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 7986864191)) (node (node (lf 59926672416805) (lf 1135030262339436640) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 1080973869248528456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 7305649321597894688782) (lf 7852564517) (lf 7852564517)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p33045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2e182830b069943e6445885b0b9943de27982cb0e6143d604380bea1e70ec40b150f18ef21aba877c4330cad43b61d9802b079d1b2e31786caa1d70b7c09150df8776437a874d0c30d4d439e37e87790e5543960f7834ca1c700ac29750df808e437a870c1670c5a066286fc43d07cd437641190cf032d436e1da86290a060fca86cc2870f35435e2e38554a1ab171c2ac50d39f9e2082868c007002613b416580faa19f212c3eb50cd8c6e3ebc2f086c8a197087423d80a8a193178436850c7a0b2218a862c235032d430e2f0872a8a5f0ecc2fe84cb079d14b629685730a5d3fb60398feca18312dc29550bf8dfa18442f550bd899a0f3a830c61109d241827c0c3bb1f0142ee172872ea17318a428483f2863318f40338402862f0c5c1a08318a16f00dc84750b58e560a6c357472f82ce1cba55dc51708051cd6005800702391cbe310805b03310ff61de83fc85bb01b420042d985ba0cec16c412586aa0d441a98aba8243049400981208d5f1cd42e9872e8d571abc2e886aaa167164424350b18b1a02648218681041e42be44a87df90f21f7a856c7170e322f9a855c615032142a6187830103ad429e271857ea14b1bf439650a38dfa184439650a185f60bd41a641ad871e0e440d6509f871a0c4284ec0db023d426e6de8dbf0eba3712710ce1f1c421d747125099894212bc2548c109ef33de4120417b82ca00b4103817aa12f1bf47d7509581b603ea849c0f705ad424604380baa11f021c05447538ece1e5a3a7c74f0bb61d4a846c16f211718fc0d6503d871240f2844c2eb11421fe644187f8a10f0eec2e984c107d2166c07784f8a10b1d343a5830f0a51420e25c8708a103021c05e502fa05e3ba283fc17103d2008a83ec0150bd541ee3169079876a0fc279dcf3b0eba3cba83bc3b500be0fca83ac297069941ce3ac8f26a0e305bc31d85ea8fd321ec3f4506f8c92065c836cf7f10c5409e0099026a0d710b42098c56a0d3079c12b5067893e2ffa832c4d320c7224c41ac883106941861dd843f007a0f9a3cec5eb0ed21c0c2bf4005800a1f2c444879c911f0cdc403889d0ff522061ba83988f4f223c3d3884f0b7d1ea63d48880a0bf0d543b8505d8b0e1dba82dc3b307990fbe1da83eea0b3222440f505782ca05ea82ac0630105414e0eb81df033a020a828c3590ee141363b4904ca09f0ecc2f9841f0799413637f857ea08341042df504b8b2e0f4423f5049826e0df4081814a816b04dc1c080b5029940761ba901ca08f1c8c38e85eaa08b1cf43c0504386b61a043ba5041873a40fe4298855101d40f60f3827b04b940ee2d78137020a052481cc50f206f3f1c3e147a38032004c2dc80bc8f4300143d187a0a06b199422f50338f0e40c644d884c8f73220c3dc502f9dce1d6c7784e3f8c36187471f502d8bea05ea277c4e109de15fa815c08d049202ea814c14f023e409e00c80bca04b16540b15023853e0d32810c2970625406e0a7901b0175407e02380faa03b0d541ce501b8032047a80cc0db0245389e7138e1f0eb6388280bc3bb02da01240115015896e15fa809cc910afd40463e68864a01f185402483e49037212c40d500d829e047400c80ba8f9b222c3e6500b829e0302804c6fd0ea1401e1528324a00b18cc7fe500381ba0d32800c0db1fe7011416880fa8fa3053c7f947a58f4a1f427ffc08f01793f2e2bf833f02891efe7e587be87ff0ef41ff4ffd877a10027fdc7790f353fe631c864104b13fb61de8fec9fef06040114fe39fc61efa7fac6b104b91eae3d587c49fe702f4451c019023920b6451882c9fe3197c3634fef875e39ba7f6c64108013fae0b781ac9fd31c5c3968eee9fcf038408e4fe581b604727f1c89d10993f8607a80ef00453f7e0f3825c9fbb165c27b4fdb8c7a10161de84049fb30ef432084049faf05bc32081ac9fab057453d4fd382ba29da436c87b10d93f462c8847e9f9f222c40b4839913a20e23d5c7ab10591f7644887dc9f9b3dbc4274fcb913a22327e4c655089d20fe42a883e9f8f1ea441e4fc59036212c3e74fc38b3a12127e0c35f1f4d3efe40b888b10c93ef638b83590ee53eee3f9888311253ee60f382589f6f18c432b4fb58b9e1d327d9c5db0bc21b1a7d8c5cf0ba21b1a7d7c6370e993eb618d834704c13eae0b8817306993ea62d883790d663e967d2839a9f4f079c1144fa587421e1a7afc6b31ebd3e8e22d857e9f431d9c1b686a50ef93e7e03480bc9f070dcc7c14f9d9f0e0e6a7cdcf8707313e660bf836504453e5e1aa835315b93e561588f9390121fc644887f09f230efc1e0857e9f1f14dc25a84d69f1b0a5c7c5c1e706ca0d327c4c71707321dc47c3cf6f10113e16259857e9f070a441754f818c220f9a7bfc8890fa51b3e1d0839e8d9b1b342ec86ce9efb2954061c0b11ec903060608011018520461cc87ad8f5a204242cc5b10f0d1e7e3cf88590b993de67bc8786914721e44514f7b84823de645187e390f21f8a7bbc3890f291f8644e87e09eeb036c0114f73813a028c0114f71896e13e27b7c891111d3db603080bc9ed704dc13a8377073a05347b4c8071ecf22743df4f658b6604dc35983850f0e05347b1c8a50f8f21543e3489b913a226a7b0c36504493d7e1bc85b10f0e3d761ce83a191362274403439f87420c9c1cf4f5b88b211f27acc373073d) (ReplayFast.packedGroup 6 0x41ec06a90591b0e218c89f86491bfa17bc1628e04a29f04241f950b19d0e07346fd4e87a2ae222c6cd914f2162122c743914ca16339ac02a80cf1d2e3a4c74184912206215474d82df1d3e18dc8048e9d0eba43548584e6b9cd6122c8b0514fa2ae366c0e6914f22ce122c7515167839a222c5fd81091d46440c742514f839a399a75ec03d0c0e0f92445d0d511152246310862d1d79222e445915703a62242445d14f1116459601e916380ce020a8b0ce6300ae39ac8538e64a2bf4554752515d8532039a8adc4cd1d7d4036318910a9ebf0a740734ec7a1a60fca759c82f1031222e806806711163acc758841f1d8d09c61388f5ea2b313cc7c0515780ce0ffa8aacead0eb63a9a8a9c53b1d954546033888aa29f3a8c2088ea4a173116c0494fad871a3eb26d0c3470635366e03190b9111607440e98d9b1b42122c6fd4da19bfe033c7494d9ba17206fc82a80630016048c16f914f111600dc6d091031b3637da6d0cda11bfd453e03190b91116415401e90d52019453606780c91b3942e682a8037007a0094005806302460b7c85c914d229e380c6ff8d871bfa187c85e88151f9e3dfc43290e1227e37dc37281b91bf1453e8a6806320aa00f401b800b02460b7c85c8da10916440c6cdc0cf019236740dc8d9a9b4303246d0514d80c60ffa8a5cfbf227d41b6836913ea1730ffc85c8ebd083e3aba759c429083a3aca26ec5570b1e320426e91490b8317042bf5149811611cc81a4ebfa27e17cc01988651f9e4482743cebd1bfe3a1c749889d0c42450c7bf88630c9244fc2f78eaf058a3afa8a3c2df2031451630f9078a287015c11991418c42065a89fc5f30c913b3e37286dd1d9d440e83d90cfa19e438285fc6fd099142f6234904ea173104c2048eb2a16344ec7008e951d12429e31682332037406c83d50878c1a0f92766c6e50dc63b32760d02d1bfe12347605085a27a18b4839c233203541167d984c8a05b122c2448e069123224475d84131d8d406e41287d9032d40368068ebb08123ac2806c41d08223aba44ece930dca3af2448c42908223af2445c6330805205e02f881691073e44853487b8c7e42121f8c62107e11246312849090f30d6c85848738016421a430c0692019217e034901a8fa301a43e8485d877642fa42ac05f2205214e1da90b890971d5c839484982ca40b2422c5ad2089053609b814c82f305940bc417d82ca05f21e4c3b307910f2e1d983ca829704dc0a54149826e05221f9c3b507e5065e0b38196832b059c0ca4813884642f23e4c8130f911ef640987bc810b2154042484390aa214a41bc855106d1eee42a87ba88af212c22b48239096208a3d8c8790f611fce44187f28fff22443ff47eb91221faa414c8911051200644e88008fef22743fb47af90e61eba417c87b105d0a5644582948b9b21842e6482790be1732401c85d0b9915a642485689003210c2b447ff908a15a222bc82708ad0cde40183368ffb1ffc19b47ed90020cda3f5c7fd066d0a563f582948f5f1fb414a40858f5e021289ec62d00be122c83c51178c720ff2870c05f21c1436e20c90da85bb0ef416e41ad82de06b2855c16d2155420e3b4908282f717ec0bd507b80be41ea81ac3bf206902d62d980b4a05701ac81547098ed21c220f8c17103e1117e1df845e832305b40c843e387760f8a1f4c3bb07d119ae3b5866a88070ef420142a382e60a8a261c3c109851df63b3877c87cb0eec1f243e187760f827ebc63d222d01ce0398fd6a01f0eec8074fa18b3a3e8289dc05900be37da89cc34706860c4a89bc19b018144d625b8526a2671494116c63d06024022113c227067a08b2898c4351ff944be0338ffca17b00cc85e512d8c723ff218cc439077a145418c512b8cbe1a9a7c6c30d02a20472162c60d058920161c68f8c8fb320143ec506f8722058a444c03920a920f622d8482903f0bc41a6481782ce187c1da8235032e1f64402882507e614043a746db875e058a267c0610105132631b874a87e3059c11a86db20dd0f3e8368648879b00cc1da886510c6222c4448817103e0f341e783f307e2133c26485ab08a615a441e850ea053018c8145129a18e1922893c84f1067224441951258ef21cb285ec3b30be642f2853d04d0afe038c26144f189e2429a891c167047a065a890c3b3079d4376397908b85be1d3a0ccc167033112460b38491047a4372187c06f02de0c3c84550e78c16439a862c6fd0e99211e0b390c4907b20f44418846a23f022c2bf511d80da101288dc5f30c361b6c32447d391121f4c39750f78dfa184487b4ffb8cc215fa7ecc3af1ff514860398fd88a37148428d51198fb217344028860957701c455d5117877a01c4292840290b71b042e6886f1116216a88ac59709f1444e376865690e321ec4385111880e020a86fc60721bd443e0a7811ea21b00f404150df89d6437a3fdc89d0ff60cda877c63321dd442e37e874a892318942489078a21300e40414401877a18cc21d840089ff13b42ad44fb89f615b427f43e787760f9a883c5790aea149a882c33d04ad43fe01b8082858b0eec02190fe85730b1415c834c8d0b19643424abb8c660ef421b8abaa2070ed417290b921c2433e8678822a203053c84050ff88f60f9223cc47908e615fa877c60721dd146e28d857ea1fb08bc05f50fb83361d3a86dc05321b5)) (q (ReplayFast.packedGroup 6 0x3ae44318ee11efe017c1e681971c7a08bc87a50098dca104c3244fdb9bb2399c06a8f109eeb44a483c4ec3a0b63efc3244e8980c2021c7444eb9883e399c78886e51116376489f886320b23b0c75c90789eaf00b40fe90569d8b00942f985f11e8e41847ab4eb980b23ae2761ce671e221b9430f848b1d7338f475781b31da13a862b5852a9d0f1f344328648804b3d4474380251e9a40247508ec31ea53aae02f862d108d3a867688f370bea105c30f80631cce3c440dd8ee100be1b941e686491c7a218c82c8e8d0a020fca012ce8700c63d447338f111d42009401e803b007200dc7a38ed11cc2376426681fd1d5607f475c90051ea53ae6211906c9d57101c8364ea19d0e3d447508e3d077a018c7338f111d8a3b8482a8407086a10ec7a38f530be618843728649111621946ec8fcf010e3abc4098ed11cc205b47ba4ea19d0e02ac82a843b1ea63a847ed4e879d72376401b8eab1e9a019c7438f530876020a743ceab1e9a019c7438eb91bb200dc7628ee101063a862038ea09d573a047438e3d1ea23f6c02a8e671e2218b483990849d0f3ae46ec8e811ea2429c7ed840720123b447438f4d086a10ec7a38f531d5618847574e8780b6021c03085050c5a0fcc41287d91d0d429e75c8dd92117018487f50858a0a10441f950258c5e444a804c1c71e6d3ae67408f51201238f48128eb8a10700ec0414eb980c23ae2836c60120ae3f14890502da18e0fca812c4071cce3c447628ee11e6e071c0e98ed11ea600b40fe85f50c4221243e688650dca1922804ce67018e3c427edcee11d8b06ec79b4ec383a63cda75cc083007204a47304eb7868608a2200c06708013a8621a8ea09d6b019c8024eb1803203ea757c0350bea19244328fcf0f9a416c82b846103e642da755c0610db21b947aa8ea79e223a8e12390f49d433d1c71e84871e22399e0e68f36890f18847334481890215bc2434e8d9efe3a24870801921d53a2e316805f046a122480d4e898c5a017c7bf8e87a1fa065a742c69d0ded3926129863b1fd53816011810f0175222e8a5802e845b222c702822c911708b40dd8e49111539ae10b86631bed39a62df87ff109d398e37286d91d3539260dc822c9c8f0a5c1694e0b82760b62704c29f2105381e0f785ea9c0708dc3604e0189e60fa26ffc6671bef02240f84de78b7a058a6eec4f501f5361e812814498ff0e3c0b1489d88ce413a448c0632139205e31c840489bb0bcc091422d89ba101c116843b03a2074c7428dfb1d1e0f34751422d912208b470180cf1d2d1f4e2c784f6879b015c842422d9122075c26e8407045a0f346fb8df900b6188437287d31bfe215470588171c0210fc6fe913f10c63dfc86e48178a661d742228e0921ee04a46ee47d3880e10e421a8e011bfa1d6c3ae85f31c1638241f890bf1c0d0f3626e889103ae08b43e98e8709ba101c3108817079a450c37287d71efe208c431913d227e3aec21f8eae879b101c1e64817880e14cc3ad875d088a361c73191430fae208c89e8ec321ee04a472447d3880e10e421a87d31d121d6c3ae8e8d1d1618f488547d38c4239a4310875b0eba391c3e991431efe218c89f86491d723adc2f685ef0c7a402437e8eb5063e44923e9c6211d223a7c74e913f0c7a402443182df0fa50f36749848b10aa440c8458d86845b22440eb84dd00fe101c116889d18fe379c6fb8df91bfe1884372913b102e380421f8dfd0be644fc4318f7f20b243841f982df0e8240641e68ddc902f1d6c3ae8e0b1c120c0485f88171c0d227626e889103ae08b42038e6b113a3a1e0678e82913b101c3108e871d42122c44e8e931d76450c21f8f7f1d5e218c89f4ea1880e3a1c02b807f1d420b7c80c80cf1d263a54722913d087e20847488fcf0be600cc89084c521ad3a8631084070332440c7bf889d1d76218c21f913f1d5d3a1e3ad875d1b0e033c731c0571d263a7424890bf1d35361e02b8ec5210a3a7a116c07f080e10e421a8e631b0e379c700875b0eba382c1168e089cc7398c744875b0eba3a341168e8a9b0f18846c38e699d2a3ac4733d1430dca41b26c3c62100ae1d6c3ae8d870be6391c324886510c63f3c7bf88132286066472291471cc9391e36c86e51d363a7c85f8e9c9b0f39a475c822d1d6d22460e68dfb112213746c381cd1d09361e0e684071b0e3a8c24588552206422c7564d8780fe10e47528fdb22a922460e68dfb039a399c0e684dd00fe02042038d871d0e3aac7538e8511223a8c750848b227a17cc881882120b20b7c7e78863024644fc00c80db0dbe391c7548033043a416c23080a89d573a1c6c381cd09ba3a9c0e6807f0102101c7518e850916187c89e910320b20b7c43181230032432c75485ef0dbe1922743cd87039a137421c84351d0a015c09d8ea70c423a947508e4722be204c31e88150eba3dfc75581990dfa0b7c3a84d87839a03246cf44dd89ba361c702c1bb1bf5361e26e81bb0372222e0678e8e8aaf03c4073402f805e42f226ec4dd0aae074c6fd455789ba222c2ab8d869b3717f48904d8783a6361c2458e8500b2429c7474d8783a64544751455783a213767438d9b1bce37dc4458e03216237e437291571bfe1884702902d01aa125c6c385571c0213742ac4557825204ec6ee44dd89ba155c6fe84c50be644fc7df83c89c0b1b948ab8dff0c42) (ReplayFast.packedGroup 6 0xbbc19782ec81bb0374863514180a24502700c0471c0140660319018a437152c2a4853f180d486628a874ea42f197c90ac6390d8d43a630590e8a427017c7ba43cf879e065a8adc42322b5481e3009206a037017c80d449180be1242908c0350c02415a907c06b210141f600b907ca03718b480d514f9efe41648a790e0a41b17cc82d520b8ef248261d687948f4304043d05207806a3f6c40e87a520ad222e31386d9083e222a902c5b50299480e2f78648a4033da41cd51ff8b6a45447b19048a3fb0b945884fc5945202cc5404d2f806a18046978fc520b547ee21a90caa3f3088c35551c7808a471a8fbc62f0d8d47d62f086aca3e71bac31b8ff0a3e3014c1f951ef8cbe41c22e6c7a50b9947b630f8648a3d711b4213905aa3d3161c195c5a90655479e11a9012a3cb0ddc1cd51e3886a10cc0ec4e879d0e21228f0c1050291477e34486950bd54776306860b09e9476e7ce877485cf0dcc173839b23b31fe440551d78ed619942bf51d582e205bc12b51d387aa113a8e8c111022e008a8e7c6990b3a12dc2a783d1236e13d47ad9046a39b14b429884b70ab5472e25b854f09ed47260d181d8a38f0b4412f51c583da09728e1c3bb077e11f28e0c6930d0e17aa8dfc71f0e4a17aa8dec5a71d1a40c42df4f7983c602cc7bc51bb8bb6173c3984f7984ce0e0c35f8f789d1b0dfc74651b9828a41cc24051b78c960fd422251b58c2241cc1f391b3814605127f1c5790aea14aa195c14d04273f8c2df420d84260cac10651af850246ba8d8c409084235a28d7c19b04b546b6330845ea3573d542bf51a786a609948d351a980da14c212fc6130321096e12f834304b5469e0f1820ea34b1a6423e51a3a33a07528d0c19b062d467e89c8258a33b18240c850dd8f0a3b8486e519b87421e128ccc7170e3230127bdc6bf1ef61e228cbc6b103260e2412c51958b0e3ef28c9c1e304ce21e28bdc4bf01cd224e8bd8892a3231ad48c7c3850b6a1e1a8c6ceeb0ef23bba8c5c58d0ee9012e382804aa3131d8477087849feb02ac7fa47e58f8e1f928c3c335055d461635a8782a307066c12c518185220aba8bfc6130c1e1df2746c5a71d19410e2c69042a2fb0cbc158517b906a135a8bcc1a7213d45de34b868b0bd545d61bc910f8b5a443a8b9c3790f0944962d89124a2e30d6438d87728a1f20fc287516f82fe0a64169516d8b660e14892516b82fe0b4a8b4c6b50f0d459e14b82d6a2c315d4241446388c6134a8afc60d07cd3e6e7cd8772a2b31cdc07e8316a2ab068418851518b6a3a8a740c58b0ec23a043b9514b87323e1c3ba51478af2120a7ddc3591f761dca89dc7f90f8544b614e84bb01cd44a63d68886a24b1acc3c351139ede1dca887c73d0f09440e0bf91010ef20892880c17f05a943f625b8528a1bb1c643b050d780d6008a869c2cb0d5d43461c28785217b3d8c0a650b18d7e1e1a7ddcfbb05613d5e7b78fbc9ea70d1c1124f518b161c543b94f4d8b623a8a788c7611dc31ea44504ed18712097226fc4df0afd3ae63a287849d4f04241754ea386fe3a3639f87849d031ea4449483f907e2292733c63d225d398622f857e9c9313b43574e3d81fa376639b83149b0b066c12b4d2f8c023d5a3f6c43b22a10eae3168196804b3ae4012404b81ba0a8a012c04b004a3b42123c06b1c910906034910e804b38f40128d85217a3c440688dd9048201a487e8e80848338f404380bd1cce42c2025ce3d004a05d4120806b03b607640258e3d048e01a474080251b0a049c0958e611ea20eac86886ef0b8e0a343cd836b027e1df2120c0251b0a3d4c7538f4d0836187c0298e3d0fda37640688d2f1dc209043e58f7f20b243841f9850102123a347404d2f804a361406890d68fdb00940ba8e3d0096021c75181d904a602fa120cf53004a3614014884903f2080c0f985f502fa012c71e8f11048e05d405586b11a5e064c31081db04823dfc43186490da60eac14642418c4201448a0819905220dec12087e30fd93a9e71e806d009600946c280d301ae3a9c6ec507b894212a483d50cb80da44b26cdc4d11b351f6e3fd87db041d401e803817c9c7b00946c280cd1c7941ee82d90d320f5013e30a804ea18f1c0415143e380860f8a853c5f51ead40d630a804907d13d5604590349e6f199c0f845138bc21744398404f80920f9a025c0251b0a012c0698dd8809b144c288857e80973ae47a980251b0a10b479b80251b0a012c027804d1d02440471e4f37804a36148538eb91ea6431c76885f521963d347aa861b004a361436c80cd0c9238f4431806d1efe04ec7308e671e6e437484850fd824e42c2863c0251b0a43f471e80cb218d43f609d8e6121963d3403690811ccf00946c281271ccd43ae11e9140a1bb06dc11791411dc1435e78881b71e6d432e0128d8500a63d5475c8f531eea17d406b8ed1218f3c4485ec1c11e6d3dd630d86d909123dd2858c13b1cc13ae60128d851d72429e06b8f10a0e7011c8ac48478c4e211a836c07120093f6e300905a9e8f11643354ec5852e0c5275cc1cf1e6d399e0a78e80879b053c0349080804b00947ed83cd1e9a019c21c90fe879b3cdc1e6861f1ccd0f3679b83cd1ccf074c7a943cd9cce3c4476283cd00ca01847708e3d22863dfc4319008879b3f6c01b80831d8a3f6c0128e671e22101c21f8f472012))) (q (q (ReplayFast.packedGroup 6 0x16bc1c28eb902164b8a996cbb9149e4cae1c0931ca6530e0c8875327857a0d32992c365031603cc169532381424c8a86cc28521b14c663fc82ec87174c645f783af07154c86707902b06994c1e0f382571f7202ac358931b24094c0e0d4825887171e4c0bf8365264a0a5c169931917de0e1c142838b1532280c4ff9307169e02bc8688737062a0c4c981806f034603cc83f9320a64b0e2c54c8f5317754c8e1b2813b01364a7c1694f538e7e43440588c34981304ec7cc48879b5e35940628e1287171e4c98c8bef07163d4c0bf8365052e0b4c8758285110e077c32a8c0909fe01f42a58d6a910f27fc501829722aa05fc1b282d301d243ac38580770072020c32a81d703464c8483f810f01e20c5461e87370a8e1d844438134a64308941a6876922ed3d4e5f7828507160d940bf8a0313fe3d4c0f382250f2648dc345922e9ea72eec142817f03e60a945a787930e7e3d4c99081df1ae2195403e8c08a6433bc499086ed037e3ce411a8edea6433ab477881d71e6a01cc2fa8f2502f21f3443290089ea705fc7a9931f83be4c7c0eb4f5382fe1934378874d0dfa3d4a98fc06521194c7635a927d26373d8c8c75155822a455283dc03520f54c661ca8796a46f1a5c91b53178142088a98ac10305d54c4e7cc834705a54c4603e854b02694c3e05392f4a4cf166c933530d886a14a2985c73701fa0c6a984c5b520914c1e1c681e706ca05fc18f819b044a3ee437481d6a60b0dcc1cd53038532036c169530186aa1dca97fc5670f094bf650b927d15494bee0c98316a5ab1a6c96a52d3a5a61e0a97cc7850b622cf297bc5b10f094b2696482088f131cdc3588788a5eb05fc1438226a5b31a7411351a7a34e0d4c3ee92d8a4df4264937849718651d7e385875ea5e7061416952f182ea0b52977c77904554bb63bc82d8a5d73d9c93450b18b6242c2974c37724d145468a88ac2a5cf0fdc296522d86820d1c91652e5a1c64b8e7b1814a9c7b438c71e814aa5c315b42bc8484a5bf05cc94f4ff5a31e3fd490251618ad6458296ec76b03d60d3296dceb9152145468a88a16a4fb16d493e52afa55e2d3294cc0a725314b66404839ca5af01840ea52d5850e4892969c33504720ba2968c38102994b3e7b78774a59b0a647c552a781724a9a740c7150a8e3a02965c0f323654b260ba82d2a58f01ac05f52c58ade0512961c3d12395490e1b2821524854b0611586f304454afe5d58497174146ae0a180a723554af639582d6a57703b40798022a4db165c93652b986ee480491452b787a21202849c36721254ad67b4814ca56719b43b852b186ca0d1c15e8222a55f02bc54b52ad9efe0652955c347067a381a954c347067a0b52953c0b700454a965d98105149d4a8e14d8708a54323fc48085ea93f327e44fe85eaa53f0a64011529d86ca3e2c7d5829b0bd54a6e2cb83d1249e13d294cc59f02894a5e38582daa52b1ee40995293833a02e412d529188b2116c0f8528f83da0982946c043089d381e7d58e0706994a2e5d580b1149d4a26134826f15494a061ba9280866309bc19848878f7a221a89dd13b05d94a1e3ad8e1aa50b05fc0ec528380d60762940c373162549fe14d834ca4fb02bc0a6527b87ae1ca430b52798b36051293bc34d1f5607ac2f55275a4ea2cf40588a2aa4eb02bc0598a82a4e73da41cb527180860fa2381c7030bd51016227844500ce1012937c0a7184549b61e8847ca4d702340f85269816216cc0a6524d8b2e493215bc2b70699499e07b8144a4cb09a480e44b9897213d2931c1eb1e8d49863d6839aa4bf195492ec2810ded496e7b3925986ee053243cc36b014e08a2408c36b014e3e9a198c355208621e444c83311021495e1c7834ca4ab03f4099525386ca05fc143922505b5494644c87ad073d493e2bc847ca49b0d9407b80a70289462e33b918aa497061c0ef524987a6185a923c1870bd549160ba820ca48704ec169524182fe077a91bc36504fa0634915c1e70449484e36186c50bd546e62cf91b8a0f712b483d42ef881a0bba905c4132425480e379920aa3c318849014f7588263dd2804c61f2011121e20f8486a36b18448da5169870645a28b8c27d24553de62d88f78a20316bc8f050d18b6a4342875c3652201421602e908489bb0144875413981c21372042c13901091ebe0b587ae852b05ac14a4457876e115a871c5b5246d3ae61bf8eb89fb700d47ed43ab80be0eaa855c58b22e13e2621290e29b3700cc6cd485380ba214a79dc3551f113cb679d87570eb63cb223bc60f08ed037616080dc9c0318447004ebd88823af2024c049215548fe3b3836f0efa1a7c346857f097a17aa91ec3851ece226c2da923702961cdc07e852aa30f461c104523b834201840ec523981ea051291bc3850f09427e0cd909e9d7316b475c52358b5a0de439e919b073d48ce1a9826f072d46d61f0859f236948c62d385bea45f48ac2f5876905363e2a916c29921ad48ae0cf86c51f7140e681c814aa45316bc082814aa06316fc81887849b0b0e346c2456988a616242b452278abe15741bc873d0a1e1e12912c347067605fc11250d784b2097404390d69ea70d947a982d4a4470d547a84df18a0637c2910c06b2119487e16980ed20fd48761b9839688ef010410f8190865f11c423b857e85df187c01585f30a8e14fc763912085db) (ReplayFast.packedGroup 6 0x63494492ae800b082418f818d154a4b2c591835325120de41cb880b0f52202441487dd100e1fdc44d8923123e1b6c2d08369054a2c4c39f92430f0a1df42b2855d0f3219b434c8b350132083c106846f066a079401a860105d605f4083810100094b2e1d78208a593167c1b392ca8db7454436d8208a19b151c9a34ea78dfa3ed43954dd98e823a9a57ec4b709fa13e42a782c48fcb4d645d5420986ce2bf43b387e504120e3c7d58297069a37642d090cd031a4a2497c81e326fe0dd41a98afb10121f74964814501e603b48aa838f1ef2277c91a8023185a02349b6532d907e142a97ec4bf0afd4bce1b380f325e508266ec836715fa1684866818d25124be40f1879907064bf41a98afb1012202c3dc932d0efa082437986f1012a3bbc774814501a61d749a3c0e902694cb60c690cd2512376497c8f79175643340c68afd2512376497c838325fa2bec393870b10161ea4403889b26b14bf69bf92f9831a4abe9c58ad09c171c2c39387610a8e2bca6ecc7e5219a1e640c6928915fa2a94591837915f648d4404880b168e1f743d48e0b0e161c9c5a1935d0a8e0a5c1c781191bb21d82705c5a106ce1df49be866d0de62cd404c8dab1c160832921c70b0e4e4d5a866c15b0fcb1f940b14afb86a60e723f2d2fd031a2bf43c68afb07064be41d883a50fca490c99686b521991f9697e818d15fa1e3457d81e307064be454b92af0fca434439f932ca5fb2bf4515878d26f22d32971c727212549d63e187b9026127264e289c9004514e62d687451d7214e425a81090a1d2bf657e915182b61e5a57ec16315fa4542921c1e31ef21f945415151a4ea03041d88e0e8fcb02bc3f24e3d8b6a0e1471e4f738e7e3a045454afd831a4e448a88afd1ee6099c1c18aed25fa3d8c8584f73a4ea0a5c1b3818d124224945528a2b24864d1c1ad8385240a43440d087c10e6e1cf47b78315168e3d440898b431ee6499a57ecafd04ce2d3a71ecf67113638f28a8d2e304ce0e0c8a8539186e20e1c8a8826725c54e3e169861305ad4e3624b84a317f94e2e1bc8aed073e0e8485852f18e6e190a441c153110531b61c7831284131f741b392f1041231b4705c1751c154b261b3809502764b229bfcf7917b945561c79154a4af0a5c92b52f18fba4bc43f55289a5124dfc591524781ee424c16c829b248d0cde3e383369ef716c47bd538986b63d429c3c7b9025d4e160eb81df00ca3faa9c1d29106994e065d091ff14f14df62ce937ca6ff09a41338ad0a6fb1a643be537b94564de60618b3ca6ef22943e39228a6eb0de41ce52d386f6226c3fb92d30ff54bc614792f104114dce2dc8158a6e3119c7ed536f8b2e11f29b6c5b9023205629b5c63d0e994da631f874ca697064c11f4afb942e4cac57d52f984da099c57d47e5a68249f40c987e4a2a34bf47b19150a4872cf424b8b34a0c749ac1a647e58fca08fa0c6c18d06ca1684831877d0d36490a831c17f031a0d94831877926cd418e0c6934b20c61a9405392d5a5ea1e6261dc54718754a062b1883309ad418e8319243a6961e62831c18d0e4e1c2c8319243063e4a0496a839f100e202c44d87a926ba4d6495f52d5a50209a49ae8b1310fa1cfc44d92f8a0c70634393870b26962f9459185470706490c18f8b8d0e7e1d8443e889b20c5490e0bf818d0d360d94143822525ea4b5492150398b5e40e29b3c1e704f208929b2c62f03ad4d8e34d8798a6c31b34321535f8a8e1ee409a535da6ae2c4a9adc5b913e94d6639f90b10ec2151c61353579686151c9a7535580c2019412b5353868e0afc1125351818a357a9a7c73f0ec14d3609d8226a6970634142832302fe4d2c3bc92a918120b629a5c365050a0c8c0bf9225044a490c113418b86ca062c98b53498bba178c3634f65a1a21cfc7b250cd8e7e3bc48668eeca68f4d0451553458c761b229a1ced3047a3bb29a0c5b5070a0a5c189925325cb1cdc07e92e4a67b162c3b753378d62463a94ad2950f854c8e39e90d0831b06343cb52e3962647fc515418d874a06343cb526f870a16d4971918e831b0ebc937816f031a09ec0f3815b02fe066c7cc819d26464cce4b091ff11a54c8639e8bb29ecb293c5dc8bab25163d92983c385260d49be0c6827b1f720c8c0bf81d70dda1e4a929c2970621487e1d78796a1b301f42a58132a0c742c45ee418d831a1e5a1c5c13b24a506361d7879721b20e2c1b2933d02fe056c0c68297034243ac169870b264a04ec07b813f01da3e64113834b20fe19b4873892511a63e444f68315015e168c2c580fd02921efc3b7418d82fe05bc1b2906303be18d47f5801700d601bc90f82d3031a4b7409d85eb044e1da4378927524de2c4c99b8a2aa4df4c841368bb9266e2a5a90fc17f20c6077c1a392251f321bc4053926ea0c705fc0b7836500ca4ccc7f585dd26463e641a3921e9b13418c3b74d499a92034c6c4418d86ca063269ecd49019234f299fc72b05a94cf686c817f03aa075c999817f06ca4cfc87582d30c0a04ec07b80ed1f32089c395817103d21bc42ed85e726794cfe9998173068e0a649128f990c061bc4053809b0d4e178c2ec933d804601fc32b533b80c6047299cc64d0bd54cde0818deca66b1cfc868533382fe4c4e1b28039006e4c4a0c6c18d0c0a0b52998c34d0afa024a997c6310e994cb69968b128217)) (q (ReplayFast.packedGroup 6 0x3ccc7d5813b05ae46fc10286370026420412d4205852e008c8df86370db5080e9a088d283f30b5c02282d4812f00141c4813f06d21d9c7d58fdd031a0a941d885a102b60cd4102877d0cda19bc1478347053608340a29267057a0eac1398cd3231a36ac9bc8e8f0132025c20385ff040607e40be83370f9e1a7c346881b20b63b8c1dd85eb219a067c9b2420d8cde0a6414d8347027e0da42d082050efa19b40c6815b066a0ec400283890ece3eac7ee8095027611bc16c81750cea09cc8c6820d0fba21dc85786b11f5e4d64373467593fa414c35890d68cdf04fc1b48205031a056c19a83b1000a0e243b38fab1fba4b8c1a682d725e607b409d80ed075609cc9bc8dab0cde19d261dd1f703b919d605e80231c1e234c05889de8cdf01fc0698d5e87573d9454b4205831a04fc0ad83350b420ec4002838906d21d9c7d58fdd0e161c9c3bc83ab051e0d1c14c82c1057e051461d82731dd6334c9bc8e8f0cf608140fd8337013a4b2485793490046067403f81d4875704fc3bc87250e3e1c9c385818d02b60cd42d083b1000a0e241b487671fba08bc799834d187609cc77593570cea19bc09d82d326f24dfc12590970d8e18e47698ef10c323b940b383b507564e063ea873921f14dfe77686d51dd206d4327825b20fa42029bcc55b25f23b9a61dcbb9152e30ec39f93090ec21ea43e1535d82ae3e4495353598eae3bc219bca7917420df419b9308a6af05148e38210a68f004400380a89ecb30cc0588f64a66716d41c2814aa6630da439385990ef948161c292049fbb1e3409f43df87be03e47ee531b880e3f6a97cc54b0a8e300a96dc39b1ed24c2296bc5dd0c6e4a3c011413f827e1e5a965c48d01b14a2e1fa844ca4ff07b404e90b8827f0ec409f8796a4870dcc7ac873f233716c48cd522d86f216c41cd83a11d4504fe1d7813ea41f096412d81ed1ed947560848103152145e635880ab04b53d4e2a784b71d670f447ee482980464a9c0f6933085c30b845ee418f831e0b62170c49717a504fe09f8796835742d407980ed254e471412d81ab004504fe09f8eb30f260d9c14b82d502da0b5c002838902b60b8441486ed0336427c0c3831303ba484c3a3889090530a5c36d88289d671e4c0028367071204fc7a98eb3052e3ccc0ad86ed05c245e4909907102da075a8bcc0050c2642f60cd81d69d670a5c37e8eb30ac93d4e7a98792a16b05c40b782589ea7001409f82970db60e240ad8829833646bc12c81ed01791b6e0d3917900d2096a170c82911a504fe09f8bbb02b63d4c54c413f827e1e4a108ceeb1d1e081c6d5413f800a0e240ad818d066a4ccc09f821105c24e0496490b502e60a6c36d50b582b60d9c0028389031a0cd410882e127024b242cf86ed0dd64ccc84982d705aa03b409d816d030e120c24086db07ce116c2b28023049601fc0ee421182b64ccc0c68335000a0e241088173068e0a6c12e825900d6067c8408fff05c24e042cf91df09050b861ad9043092e22345d582e1150508460ad8367266600141c490931e660b5c16a80f301da04ec0b68187219a07b4011819d04b601840ee86f10caa0f9c240938d270104fe0ad83672666063419a835b000a0e2409f86b10d8a1b0c85a821124ce1ca4390921320fa42048ea50b5949e4a2c7b9d18f070a16d485e4211a3fe3dca09fc15b06ce063419a8005071204fc1a382c1248608448579267216a182c6e050af84ba483c12c4211868e097412c806b053205cc999866d0d024e042cf92c91e8e48b493f413f82b60d9c999818d066a00141c48f3325e6084407b80ed027e04ec8e390af25964b5c2f485d70e554b5e1b38f33004607b41a690cd0c16338463a81fd196d4b2e999866d0d024e0493f801b255f02f48ea527f804607b422d90cd2203184424250af833a4b5c12d421186ce056c0c6833524860b4c0ba816d271e00141c48f330e160d6c866910103c21dc48578210a487025404c81450b3e4e02880c00507120d9c799938f05a605b486681ed0e1606340ad833506b619b434093810b3e051492185eb0e42440444687730b162ec48ff8a8aa2031bf488080bd04b649260da86f6a203226c0ce825b01561f44030806d03ba19542ad852d22024b6c52751019ece0b848808bb2a48719340cf825b03ba43960309080a19b0d9c2b28259033e17aa829cbb9152e4c6c98450158c1e1aa279bc19f04b53cce3b590e49d67092c1894d49870a463c7b192689a7b12dc2a7859707a213d2170c89b266e0df409b8f671136481417080ab0ff6078412e4c39a6d2096a48fc115021e008a414c19b26811f967968f3285c30dfc2da90e305c2052a36dc6ed0dd6484c0c3924920a515963b4927e866b285c57680b1066911be01f804105b10cd699a8ac28413165c80a408d811a3cda0f2ceb309610016104831f0009041e69e80cd1a9104062a38c38800b041c002810125960e0c36d85a1031a4a241b4937f03ca1df433680d3234d0796080800507061b6c965937f0e161c9c919880b0f52201c44d8f790fc9041e080800507064b2c36d85a1031a4a241b4879926fe48cc40587b9020e1df49be866d234e025404c9267028a433460b4107820200141c182090db64b2c0c6928926fe48cc40587a9101a1ec440385a106d20b2c0a2809501b202cc393870b11361f92080d2cb000a) (q (ReplayFast.packedGroup 6 0xda43be544b8b4e45caa24c019001602a2a1fc16d287d511e2d0877ca88b40d4224544380e60772933c36724cd155e25d8556a8831a6c998543ba8763d0c2078f48a87f05c4112543d881a35e2a1dc41b084e3cf2a1cc5850b062f3a9bac35526e950de89f8fbf24192a7e1348a9ea86b19347f550c38c16430c35654338c0a182416a54318b0646f2a17c35506a6286aa16c3a122e550ae1bc8f9aa8533f343b94837906e203aa13c387071201caa12cd3f01aa357a9a9c36526a5508e1b491bf0ef940c62d39030a843167423e51f58ba647d2a0fc36725be0b5c16a816d257550762cf847ca8371e5c3a985a10afd50660b6816f03b5503e0b6940ea82f0f9400685eaa82b09bc13488dc8aaf0a642ab54138bae179435642138b52084c0a444e78e520b5226fc4e709bd504630686f6a4ef0d9493b540f82de0752938c60d24e150361a0833905b54ad62d4821302950b0e1bb92b4856f0b0c15b540b829e039aa04c5f324154ffe308872a940f281c9ff540780d201ac929540586a60d54483540384ce2c82a00c367253f3eac94f834ca7ff282c1338a1ea7fb176c2e7872aa67f05b40b9933ea50701849414f9b86aa3e6a99fc5e90bae4cfa7ced22306aa3e72503c26f04d2281a9fdcdaf040e3a529fcc38106554fde2c385850b06306a9face1f019635aa95ec2d70dfa4e3c95e53f39ce235940938e4ca7e315243b153ef9dce357c0968e4a9b7b169428540c59c3e35ac0628dbc95372a6c1ad8b26a7db0de47ae910ea7cb4f940ac53eb8ff20ba29f4c4b724794f0614893c0a54b068c0ee51d5a3aa4a9298ac37d26293dae1aa8f6aa74b184c3964b7d96fa4e945c14b7d8e2e2df29efd3ad27be17aa9f3c60f03214f96183834ca62f060498b53dd8b3613da183c30727b91f3e1b987cea7c7002400380bca7c3006400980ba8e073e44381857ea7bf41f400e80baa7bb038438282a29dc33b843b1529986d64a6291cc59b06d6028491c53db80de3f9a93ec38324f94f662dc90c090530e344144b7d8e2a2df29ebcf6724514f561a882b0a7a70e540b153d1808a088a9e7c35106a62ada88cc16722320652969c89b25fe4b4a9e6c3550ee94c8644d93210ace3a8a9e5c4bd0afd1e7631e879ca793368412c53c78e6e1d829e2c03b20a93e3e0758f8ea6b3173c9ac53c3a6121cfc98ac7c30ff24c529e0c1e306ae1faa9dfc58d1f794ef634e8878a62b0a4498a477786b21dda9ddc5db21914dde1c29377221d3ac60048eb0a5cb02840a242a9871a066c1c285b5213e4b94189420b8fba1fac154820aa55f006c00a92aea7731ac49cc53b786da0d329dac183044d4ece3088730a763060c0eb53398ca24ce29d7c2230cbe183c35353ad8036005405d53ab811e117a9d4c019002602fa9d3c5970afe11cc27e53a58e3230f29d1c64500ee07629d0c7010e594e7e38384bf05454b6e1c292daa73b0a7c189539b84f2066c1c69306a73309e40cd838d1f713e961bc8fa4a72f130438442e785220b9a9cac32503ad4e4e3b482a106994e462ef85e50d8d4e2e0c081d88dcf3d9c44d86e69f771c6c2c580eb1f754dfe2d685b118594de61a891f6a6db0a1c3cc532185224c8215dc29105751c3e38790f8a6bb05b40b781d6a6b31744368535783d61b429a8c181014a089a9a0c6b31679334e0848cd2a6431cfc969487790ee201a8fbc37907354766403889b221d467e7b3889b240a463c055919e9fbb3d9c7ee4e0783ae381c0ee519f8d6209828c6c61300820642866c6330bd5206e385881aa11301040ea5053871e4db23fec6fd23761d323f9c7f30ff93fd60cd8fac9fbb201c9194f65871a066c13f83211eca1f1c45290e3231e1cdc358919e9ecb0c8413f83850b6a48140a580ab01fa3d366c28347213d382e1b99232811b093404641f583ea1fea703c03b04bd334e1bf874521123ae243bcf67240920a67b3889b1c7a0d1c373481b82ea0aba1eec3dd0c2d1f3e7c191d9072d19d625b86748dcf0e147fa46758e6e14aa175c291113e22843f887f90f520ac417581290ec119be2e7872c866b22347de42bd8e6e45ca15dc3971f260aba0c6c6050e5904fe1e083bb09e9025e39f9320800b04fc1b48767000a025c2d0816307223eac0c68297063e455484f834d25e6054c08781ed1f22008a102c379224906ae6d593511c1d06360c680970f31063609f83690ece001404b816307223eac2d0818d050206ac9be877d0d261a1c3759293057a0aec0a280f301da20a44c4890104de081215dc13b05750af61c8834705320974866800f26b90aee1a682db03da061405441ab812e04fc002828106d21d9c0b183911f5616840c6870b0e4e1c7c39282bd066a081490982bb028a0b040d58e06857704fc1b48767000a025c0b183911f561c9438f92130ef21c9c140818d0cde46fc9558e071e8e097415d82bf216e4de432a81de8cdf0a04237c64d0ded0cd61378ac315da1cfc19a85b110fa226c8b943ab8cbe0cde31d86c6866b2b0c39f8e0a857b2f945ee8b8d0a8e3d34106c73f1e2108164ef89892486258204bc3af012d080e840806d00c2112204bc005071204fc1b487671f563f7404b8297069a07b42d0815b04fe427c0cd92f30626080c102814501da008c36d811b20890816002819b04060a5c18992f3027e0da43b3834d03da) (ReplayFast.packedGroup 6 0xd2c1a2816d038a182466a84dd0c9a193c317825919ea08d480d892b8d662cba26eccd519821dac1a58769068a17ac26e825919ea08d480d89130d66195449544dd8dda4d2210cc76b0ed205b41de821919e2182486642199982009c0e18c53043633ec3158349068a0c4c1de8645084e077410c863919ea137489f87558da61b544098cf289bb0144172c8631efe065c26e822f193908663b5876902da17ac0c3821884371da4292863d0e95009e0e18769068a0d2418882e5038a314c6608cf1194618840138cfb0436253c6759001229e33b431e812b0eaa145467750018ed244fc36988131f5e4004679514f8c4201448a78862929f524431b8cf50aee05b41dd85710ed615f430a879d19da070c62981c519e21da43b3921519ee253c0bf93a4a42b17c4905494f80920cfc3b38349238e04ac67784e92579086e213841b19d633b431e9490804f070c6298ca305ca071467880270eae33dc8e38127193508663b487670eae4e9467b402785ca07146788cc1194642ec3ea8fcf0386314c143821b043233cc637802719d6253c8f5c407085e013c67784e9290d253e2f78cc1194642ec7bf88630e6e18846678649129e400636a8cf4804f009c2f791ea92b713a439548138ed61d9c409494f8ed64852409c21b20290b961a483450622070c2bb857b03ba11b4409862f0c6614c467d834b068a09641a4831119aa33046518ced19ea0b942849000902705b41a483450622070c0ee860908da1dac3b494910bd607744a785770af60ef42988349068a0c449978813291e256c6318d19081e34324adc95b05ca328aa47cc4f198a103c661532f8caa420a4adc73d12b5420e3b385c70f25333e6608ca319da215467d494f98a6328c0958cee902715dc2bd83bd0a620d241a28311129e26943a28cfa88db1da499741c38366071c0e1840708da204c6678e6721055226214841f1a05420e8418349068a0c442bb857b278b14a43a750838632104c6765019998233d4a5088469bbb13b43954ccf88da070c20381c7199e377480c8ced081a33aa80cc03b067e0d2430a804f07ca418427582d7253206426eecddd2916343a800c23516213a2e209841f19fd377620b8cee999f070c0338407210532363b5949c9027070c20393c48387070c236c1cb038e33c20e1d4951efe071c0e1876b19aa11b464686211946016c85d8197108e33d467d822f292511b60d981c3038e335474588651f9e11b430c86211026523a236c1c3038e525466a8f7f08da32348a18197033208bc16f81c7193b21846434c8d8366071c660481386920d140d981c710260c4c1de803b0ed61da42b8857b02da52442f58cc30c26061c6678d9b192e406406d85171bb9204e1de876b0afa15dc2b8816d0c7a0c643ce9491198e183c3098cc319965224667446d8366070c0e3949519aa3a2c4328fcf1efe1dac2be87690aee15c40b68001293e11b41de863d063214943ce94910eaa184c16f8813198e330c2978cce9027450c0ca822f10be3234644852f192511b6a4f80010366070c0e3949519aa3a2c4328fcf1efe1dac236805f2946204c64e82352926345264ec19505be2182409c34b0ed20d141178259032a18dc16f94910eaa33fc28c85f32242343c26288130a5e32748008d1688db06cc0e3949f0002070c66a8e8b10ca3f3c1a58345294a096431b94911986483431b94911986331402c8c8300c61dac3b4816d029e420405e86c718d20074909846d0c1e332aa52ccc500b2402c64154a3a286017c64554a199da017c660549fa93e0d241a281b3038e0c4c3e8549f8366070c0e3949519aa3dfc6609143190d527631c86d0a9371d6c6775495838e070ca4a8cd4a9331b6467154978db2336431c8ce2a92b218c0e381b303963a2c67854938c6e1b42a48c76b0ed205b41dd86150bd552262fb84cb08ce0f22745c76b0afa15dc2b8816d1d160ef4a4886150f3a5222a48c76b198233ac310911b227e33d43699214a91b34ac88d8d069d173a2ca468ced19d617cc804548f8c3e1884662548d8ed61da40b683bb0c2a17ac31b9489a912522e3ad8cfaa91333bc67d9061290f1d5c67b4e8b99da33d47458cc0a03708d480d54858be617c468541e5a6e2119c0f2548380be0f3aa40c05704660f3a6d1c1ff1b4551fe317863b03b10f3e31083cea8df0de42c3946e8a8315042c19230a8fb040c93a9048a0ef18b483b547b8af215bc27a54798b6e43f2a3bc4ab094e2fdaa3ac10306fa4ad2a39c59502893dc62c7854d1ee13fee3b58ffaa8e30a44669487790ee0e7aa37c355246249869308856a85b50b48fb4f478d1a3d1aa36c69f0e461df2a35c385221d51a61a8839aa8cf169429d85be912742ac38d8892a8cb0e0c818538d894e4e32177c05305dd4dfe2d3937ea1630e0c858539785424e5a91fc5a1247d435e85a90d6a30f0d5c8c3510386ca440a702c0691c0943761bc90dca8c70d9c95d92df05b5518617c8fe296130dfc58450338b4e40cc2df545f9aea107c6be545d86b61dca967c355259d516e30883e8a7f302bc9fc545986ee48a2a2bc06f21394b4605792d0a8ab033c0834d3781ae035469b544f8c8217aa443c887289e35340688d8ca4e311ec9385453819e035c6a654519ace10346b44f239e3a103c791543da87635d4a1e8d7ca89f031c0658d40a89b))))) (q (q (q (ReplayFast.packedGroup 6 0x21462c47558ed60d2c1a286c70d9a18ec12b47438c761b422f6c4691379172e02c848b228916ae44e8fbf0b5517261d887948b57187c36f913e8ad3140c66844dd8ed218fc17f874c898f1d0c87c42458ed609149a244778eb2339a22ac6bf0d6a2ffa0e0c415082231620c2c185083a1024687418599fe10446814027804e06142038fed0ad106160c28027036205b40e0861308ed070622a8027036206bc0da816d0382131c2b48641038652442f685ab0dbe19244328fcf09ba33aa2d5c0d719bd15a60c28027036233b226ec02b1139131e01381b1098e183c67944c7830a009c0d8816d08ef33b40e1c76b0ed20ef4a2741c188aa061401381b1035e06d40e1876b0ed205b430c9491038211dc6888d25077a183c2f54477804e06d40d781b1030a115430c9491038605b40e084770ed61da430d8cf30c1e17ac1de84491a2a1bac4d74477830a009c0d7876b0afa15dc2b8816d08ee1b9430e8cd919d233841de860f0f3911de0c28027035e06d43b48cdf1a22349436e83bd0c1e47bc69341c183821b8c36f8cde838315f42b8866d08fa18643b5876919d6119c0e0924b0bd60ef42248996838315f42b8866d08fa17242e5802b08ce416c40c886d0d0633dc38a87170ae215ec5b78b650e7613d42a781c119f5115601381b10386314a0c2c0270362070c0c28c52881b18ec3b5848b0da2094c6244185804e06d40c281b119e10bbe3729498830b009c0c294910c7e06c426e8cfa830b106c01381b1035e0bbc66a8ceb19ee17cc206818502fe402401588651f9e483423080d1019631bc8478c86881b1da43b393a485df009c0d88ceb004e06c4206841b00560bbc386920d1b36131c22a88630836187c029905920f247c42d585010382311467d856910a61ef409841c18ed2070222ac61f227e1b4c409440d8836187c3b4881520b247c43ab850119f6070631f874a810b1da422a4027810a009c0e08cbf0386035c62742318ed24daa042c23110c63dfc0e1802703820214628894f219a31843ab875d18c6316420682df06021cbc625440d8ed248647d78c571d56317a118c1c3004e07040428c51129e18843b5857d0aee15c40b6823118aa0eec30a86e5219a31842f887570c92318c3ce906a87e310a462c42318386009c0e0808518a2253c310823118c21d7462c87690eae318c1f8840d18ae115631e85150e950fc63b48767227e446c3698c5f0f2a0c847d74231a19a009a042c027219a253c0428f7f10c608c420d80270382326422a8c9f01a218843b58767290a192436983f10eae31e43d08d2c87e3253c0428f7f10c608c420d86210c921b4c02880270382326422a83f1193e1f5c068882320ee14043aa87d50e9e18dc18f948d08ee31da3eac76b0ece009463d87a1843e40523aac76b0d8e1d546994455883601448668ce70eae406c3aa8ce8846302147bf88630faa3f3c4a78621004e07043b4876704621e8480094910c2a0eec3b5857d0aee15c40b684550be2345c690879d0eb634d23d0d0cd0f42335c66e8f8919cd1e86a4286210f4200ac2139121227e446c64f85470da6347c68792171a391e86685875d1a051c362f9842721d908c60428f7f10c6253c310802703824334118949108aa17bc2f88ce71a2e34b40688431058a31e222ac42d0c921b94a4b4231804e43340428f7f10c61f547e7894f0382521421686210c9208c43728cd684631884324802b09524832042c94f085a009c3b487672002014401381c1129e32648678847228618840cc82df228208bc87a80851a62324c6468d1710c2453c6534085804e07044a78c99219e014487a80d110ca3f3c4319485228208c442391430c42066416f837b02ce1d5c3ae90db076600ac90690ed1b361c343cf8455010a22943c140858f7602143d08130a1eb5214310864904da450286dc7691a1a3ebc68450cf8c4201440cc82df0ed2433467387570eba33a466e874d2432406c66c50cd8ed21d9c8004c99929e009c0e0876b0afa1da42bb85710ece05b41dd861501ae32643ce8ce90eae40046734c99a922014466c901b1932339a80dc5f10eae33a431b8f7519c5326630a87690ece0b2439984f309d232640968cdca03301b405f500185924e9264fc6e123c1253e01381c90386316c0e08cdf129e032c647494f804e07240e18c5b0382337c4a780d1079a31ca4a7c0270392070c62d81c119be253c0688c72929f009c0e481c318b6253c6524c9d875e1d4a64bc6391a21253e093813b193d1d563b4874b0e9a140416f840e8a33409c120440fa19e41da172c5190e95086e3b58769077a433210cc3bd0f390716663812d192d009e01381c3068a0d246298cc1043233aca4881c519da086c3198639062633ec0ee8cf119ea1d54a48863919ea18cc678861900a20b9420744dd8ece1d5ca4d8cf709d24ff2207d4910c6633c48f5840e838b086467594910386314c1f584dd19e2071432686310c5e335467d90190fae208c86d8813a10633ba26ec21919d6524430c81c318a6330402880270c8a106c0ee894f081e218c7bf9059032e44f41178c8700d243d40698c6e881f478467986f31025086666081c3043233b426e81dd19e217cc0e18c53081e18b40158051129e192443288631f9e416490684972289253e36988130dbe33ca26ec1c318a60864676840f1982) (ReplayFast.packedGroup 6 0xefe2c3945c87770ec41d781de802f02bc8f4400f8b8a00840078017095e241200bc017001e17542e28021077e0eec3c6890b0b0e169ca0e866d193214cc2df91bd109e239c7b78fbd20ba238c3858715052e0c7484988fa801f17542f186811932171401080170f1a0efc1dd941d0cda003c1e285a30a66127c2f689e88d0317144f180208bc71b4c2e287bf004117562ea85c5095600822eac5c518f60082252c321052e424a00bc5c507820082007c5c50042178c2ea8767001e005c35684a50a923472252c5c500421a0400bc9250b8a0084252800f194e0d142b883bb077e11f464c8767133a26d42c3866d11e20d6c3ba888d113642c448982830696005c12e44a58ae21d9c2f185d50d52470c252401d804e077a00bc017003a250a007c017003a003c4a1892510261e82007c7670ae20eec1df800f08fa19b429985c5004227a447b85a70bdb161c1ad83bd8f4e1dd2007c925077a1d9c2e280210bc6175400783bb003a1ab405486811a2634ac6838c75091217b2340c767093e27a44de868111ed12962f187670baa1ab42b884a4917b0d2c45e49c9882610b46b947a1924a0ef43d08d14924b24944d5c0210b8b171c2e24925924a0f024c4c0fb028925866ee82d29287056c05e4925a6920efc1dd86eb283924060ff920691a717cc01a8ec2917b009c11247f584f633b23f9c35520811fa67b491e4894b0efc1dd847d09491efe25789e28f7716f49e94777895e51da2f3c53d020a4ad22eec9cf06aa498220dcf57109d0f1e32a8082878b167c7c843c1894e3232158c6f30ef900860108e7f12862624010878d20290a2e2ce8d3283eb04d43dc880b0735053620d8f231ad904fe1df83bb0d3a22f2010c79713121754007815b1286234c152813f120206441458021029a0a2c1528a030baa179c7f4414d9202099c4fe402191a604dc5018359054a17742ea8021002e179c190872d12c2047438b829106fa040c1588e731cda07d43f7413f878226241448a0312860d64152815b11a60e542ee85d50bce0f142cd814d004e3e442d183c702761cb438b813f056a14cc3fa947d0f76258409a83211dde03446e243c78b36262415289de878b07cc15288d314061b4c2ee85d5077a008400b800f0bce0eec00e89ed0e6603ec38d92991ca2396c72c89c9078a0f1c4d586551cbe187c32488670fd209dc11780af017637921e0c1f312860a9450189890da617742ea83bd0042005c00785e7077600740ba814d13da1ccc07d871b2532396c72c89c90c0248441e287cd1356219432a91ed1cbd05364c48943054a056c46983bb0782166c0a6813b0fe505364c4828906c2008400b800f003a088c113834b03ce19b434e8f91124a27242d18381015e163438b814d0f7e1dda4efc3bb07821fce3f984fc9313277c4fc898893fb47fc4928f6512c1277e4fe89df0186056c46949f9872a1e623f9c5d50bce1e3439642ad8fe60ab24fac69b245517762ee859b1f7d191e7c391e48bbb03a42ea85e707760f044a1800501d627b427e85dd13121cb473f816320364d6a2eec0e907820eec4a180eb13da13f400285d50bce1cb4074815b11a60eec4a180eb13da27d42f185dd0baa179c3c689f90c8e26ac8e5900093eb03a40108017001e3f04041894301d627b478c84430a9e27d480d898902b60ebc469811f020a39e2834d1290ec93f060748fc11e323efa7e0cfc100fa250c4d580eb13da153c4fa901b1312056c9bb88d2a0373bf44a14fc1877e0f044a180eb1f8227b462d8d6d0b3615fc1d790159312058c2dc89f51dfb0de477e4fc181d217742ea85e707760f0415280eb13da166c27e872d1cfe3f040ad88d30f1a195c2a79001a6ee27d27e0c1630b72156432a87989f7f27b407589429e330eec1e093dc884f0dbc0a242d786ba0b5a20dd4510836109c78c4f898e2a3e6a77ec3511df747648fb4eab8b3213da73fc7670b423e4216bc297063a0b5a738c3552609383614b831d070e0c426d6c49f13d1366e1c190329a6b0de481849e3893e278a45ec59f014e12122e2c8bd19321712699c3bf07764692698c53f1cfd34be1a992b89a4f09bc1bc91a68b8b26943b385c49a4712242458e0c9a4309ec7e049a582c21e5245ecca7133a0ef41e0815d117a02c48688737134a16dc29349a58e7a269240fc81f1df5345e2db85289a1f3bf474982071b5933b61c49068994f329c6764d0383fa373a217c15b0239109689384d4882f50ec20c842f084a3cfa205c40b082e35da676cced1a05342e2118d7a9a070ef41dd8d031aea10246bc4d03877a0eec20a84211e7933b621583bd077633b2679c2df0e9933b620e84111ae533ae14b836522d5329e2038ca699a309d41cf4ca7802e003c0414c9f82d205ac3f54c9d8162481264cc3bd077619542224c8d893e26f24a1c005128517162e185c51f21273e2a485be894b273c4de84a513c5273e24a849d139d31ee24f899c98e700dc946481f9e12142473842f785ee207a637c65f0cc6097262cc5f50c91314e3058779214931162348d2e96df17d48044b65806a44824d7c63d10b9265ea4d948b1a45253e68a8d330a06347a44eccd919d2140c66e485381a631ca40cc5c7193920562de87929027122c2448c908b931d9c2e447d78ece1e4a3eac54928dd1e862468c8a8f3b31843ab875d18c6)) (q (ReplayFast.packedGroup 6 0x11f6013852e88ab009c23e82c508aa14be62680d318cd11560fe845488fb035c23e44cb8ed6121e31d82530da111f60138c4d03fe317223bc1c104c6009c7f681d88437009c23b821b196d11de0ff81fd18e9115606b8c46866f009c1a5833f04460b1445e427f83820cdc682827f08aa11ae06b8c5a88ab0d2c131833f004e088c0f98cb50c0200d40dd8cc920ae1f2c22a89131a21115682c8409227a3a24647427f83820cdc682862b03820cdc6828027196a180401a827f0ed61da42b887670af6206468d84550d5a11847ed881d0f4a05f4152872d1a5213d426582a50ed21d9c3998c050e2e34a222ac1c11a36009c65a8601006a15c43b3857b0c164774694852f103a1e948cc817c866f09fc1318027069615f419f85710ece115419b846b0dd611dc23f91f888ef43fc030875488d7107c23b846b006e06ec0418ccd00c2121c648447788ee186c20f86e5004e11f465d88190eba32ca23ec0270ed21d9c305872b0e5a13141658ebf192911de30d841f0be61b943b58767188a234c62c846110ca218c3e6921103e61ab430584771d5e11f40678c9288fb00d43e6817d1f9e2d940b283b30ece1c6c3888c010d6e1e7a23bc5f3006a1f340be8fcf16ca1c6463c446b804e32e46228c76866f070413f8455083e1b943b5846b01ae11dc62f86eb066d11de0138c4d006a17cc3b587670c36446c469886508c23f3c3e68b65242205f40f986ad0c161c64630446b84c6009c0ec44558dca009c657846b03fa31c423b84551986009c65785f5006e11f4a4084cf191111f601b91631d1511de06b81bb18a911ae22a834b04c60cfc013846b044632bc2fa86e5006e11dc68481bb1986482c8b18cfe88ef1bac36681bb1986009c65785f504c60d2c1a2822f04ae432c67f8e8b290511ae372846b18aa15a4131834b068a2b6c37581bb1a12330c12c8235153911ae0138caf085a00a456d88490dd61f3468488650c36316213fc2630382009c1a5857d067e15c43b3822508fa09fc6578d051a0e1b940b285fb03fe1b2c56e8ad511de19c42358c7108ee076462a84dd00523434424861d0e72173223bc1bb08ed1b2e68285699032522223bd0b719865204644427f8ae215f423e81c1004e09fc2b486170d96003c47986e104c6009c3b5876908ce107c5fb847713261bdc65d85eb0c6e1d5c65e48f3801e009c1a58263067e08943b58769196a07fc23386e315aa2b9447984090dee325c2f546cb801e15c42be847d004e0d2c131833f044a1dac3b486190bd61b2c65a81ff08ce23ca365c41f08ce264a2b4c1c104fe15c42be847d004e0d2c131833f044a1b2c2b4861d0c42107c2338ad503fe32f426e8ca88d97009c1a58263067e08940e08cb503fe119c56a862b883a206468d4569883e1b842fc847708ce009c3b386491d8621940198fcf192a0f2416584c50d5d11de37085f9006a07fc743427f804e1d9c65b8d250dca00d4300841f04fe11dc89f88651f9e1f345b2817d098a0a9435744778c3a188401284dd199509fe0078d25004e1dac3b486171a5a09fc30c86210bd605bc665427f804e32dc3008035227e21947e787cd16ca1c640be41c1837a070210dc20118cd07063b5834b068a1d9c0e0821b0c66432c37686c90f2a09fc12b421b9032009c1a5833f068a1d9c0e981cf12e6096411284770ad2317c68f8d2b0d9610ac37188ed04362b6a2b4c0270dba035c6278c4d18ba08d40ff8aa711ba086a23bc1cf03a6009c66e8cbf1956338c6288ce10c4e014421586590bf615a47eb8ce908ee1cfc0b38199129a4e0223bc1cf0ed21d9c18f818d08ed15a666e812b1941086e328821a88ab035c62a41c190321d9c0e086ed12c107064a1862b03a6073c3b38577069625cc495834504b215ec29381c10f2a11544238321064615a2495c02706960cfc112857b0aee149c6718c5f1a3e253c365841915b1211e42386bf0d662d22423cb3b0d6a30ba2b4c89d07da211c11a8569198d211e58694711601115622a892b16550706007857b0aee149c3b587690c9a19440e085eb1342266448886bf129d1b2e0138cb903fe34aa315c943198a3464315802719621dac3b381d3039e315c66c802900a225cc68985fb03fe415c3e58f7f032e211c1178d150dda1b2a4b9c6f112c30ebc3ca49438aee15ec23689250602206429449258ed218c43a5471b806a3f3c3e68b650e3605f2489c06721fd0b963b4834506920c4c188863105c9242e0138769067e1d9c1a4860512c20632482c4b70a9a13d247dc14509ee13e4021861108e60f9247bd2651ed249f2478c00f045208940438ff68d571aac306847e91cf49c49d9877c91c7003c30791ee916f2f4c5b88efd18391efe37e939c8b8b171423584671b9117166e784691e8902d68588f6301690a5614a87fa892b1cf486e428b8e7a45ca007c9ab0a92003c14583c18b7a1e5a145c00f07821efc2d384950b7e16141458972892b003c1e08e7f06de1efc42688511ece1ea42e289830e7a1d844bd870b26fa12544b947f38b7a1e621e0d46f1b5a1efc14583c08b8b003c2dc88b7193a25ea010c3790b4e161c3f9400f8b8a008400787be8f431524a3245e3870e178a340c31d204117b61c4827b1f7104fe70d8edb047a3c52007c5c50042003c09f83c08bc70c7476245d5870a48a21e2c0f70e59) (q (ReplayFast.packedGroup 6 0x1914001802703b615f42bb85710af60654030910921163f2a0cac003005206640ca81c10dde1bcc3698cc1004e070c65c8cb7190217bc12241c3990e17d41228cf48383522401e9055068a0d240e041958006009c0ca8028833300a400185c90331070618889970aee15ec11893c48333009c0cac64503ad05963b485710ece15ec39686af0c2213da016c6af214613da014c029005a1bd42e4402d805200b40b24185801e503c99c41658ece000c0b2865102f71e540b0879282cb003c013876b0ed2503c2f5863503a902160138cad19ee0aac64d40518c06014201ac027043632ac635820719c100b601481bf0ece05ec01686ed134900b601a8003010a05941a483450626249408981191fae018c1a5833f004e00b4111876b0afa15c43b38259201606542eb805109063af40c288b9122202d44cc4195801e0d2c2be80930aee15c42bd802300723f2a0bdc00f006a000c042816506920d141898fd70c621cdc016876b069615f43b485710ece1e4c37686f104b2120c75e818502f619442f5417b8ece269c4d889110b0e1e820b2c0630aee15ec236906d0a4e048c0058082810b018c016857d0ae21d9c2bd85c72106242c3cb855b0de2120c75e84fd037e036c172842e806b000c2bb8345069215ec01a90d5037e0c442368eb50a6100d60018577068a0d242bd803508da24941888fed0a5100d60df857b0aee14ac3f68003006a0184041803d030a333a01ac5770af614ac001803480a31bc4354402d8aee0d141a4857b006e06fc041806700c60184188802d0a5211b401ac34506920c44651834b068a095c67d8c8719de33546608507046647f2016c57721aa171c23691cc805333c4001c02704fe059400185f50bde0fc46559203196d000e001827f006a0704206808502ca00b40ca82df004e01440bd886510c61f3482c83af033200a465e4199804e08c43a7850120ee32c4014c029200d05ee31087670c921b4c3ca83ad2931059e447839880a31cfc016c00302ca02140e0827f006a10340138767005a338c65c8ccd075a188402881991efe1e5443186d318b100b60018165010a09fc01387670c36059c0288199005a3dfc6558863075a1b648f087950de632da0b3c1650c36000c042803504fe009c3b5857d0ae21d9c6548cbf00521b6462c88650f9a21240f9816718d205ec1778cca82cf00d40b38002832b034c6348167903204ec0e2402d8c3606647bf88630db23162001c00f0386059404281c104fe00d4206802718a2313c62f8c4d18860eb40b386210db217d462c920b10ca218c62b8fcf0f9a3dfc1228c4900da00b404a8087066e000c000805b02fa2124625835703e63f5c63182e3032a08e41e7822f21220a3408c86f3080631742ef93711c0a010c62a43cf970a1dfc35c839921f2201c37d87fa85c70d5c001816705c60a44263865d0cb21f6a19bc027189a188462c88650f9a00b403688631efe17d41e78199045e0b7c118909118c642ec0a78c4a805b009c626876b0afa15c43b38c47005a05ec4248c5d03e60bbe37986ab0d51070e0b28085038209fc01a840d038607340138cbf1956338c64282ef0bea091611e8057079d070e0e68061004e32fc655862105de31640418865007a00dc7e78cd7005e31aa0b2c27f0382337c0e181c11032346c0668c8f048a01a40b24245838209fc66f83ad0ece1e540e0827f19be033464783ad0ea60a04429815d212105960958ca4810b070413f808519be2064122408584fe0704042816508523372042c085039a0cdc207842d083e315219bd06b085a1e72042c337083e021466b8ce9081e1d5c673440f8ed21d9c308895a881b103466f840f085211da207c40d19be32fc3b4846b19b2132c20785010992206444e44cb881a337c3b482df1f5e33a43ad847790323372235c027195632fc310876b06961da41a290cb0c72095c64286c900ae1b4c40c8c5919ba218c3ad8f7f19d233cc0cc440d8ece0eb4377879487e3009c2fa85f1197509160b28d1b0856070e0e68c5a82cb073421683f0806b09fc0e0803502ca1bbc122416599be206466e875b09ba33a201ac27f038200d40b2949919bd059601a86d30ece482201ac1c104fe06dc66f8ce3006a33640138cab0bea06ec7ba805318a100d60138cab02ca338c66f861b0bea10340b78767038606ec62c8c5110ca1f3401a802902fa335c308860d19ce338437b8659181626b43874035804e32ac62c88650f9a3f3c2fa8767006a3b0c2338ce10e1a05f430584c52332339a206c40d1fda07348358c5b082a3442206cfed066f337c2098cd884ff09fc206910d08d609fc2068263066e0d2c2bb834500ca019c031806102b2095c23b80cf191631f41d7885508fb43445034477819e320a235c1c1081a11dc0338061019e11ac647447784fe4434206446b8826322a22ac57d0aee15c42bd823323cd1036131827f066e0704013847708aa11f42068ecd196a32dc6268cb1085a2b6c2f790090dee218c0ec90590b96132c640440d84c6009c235906b0bea0764297886510c61f3482c8849000200a462b8f75228a103462f452f8dca2dbc62c873b09ba346223ec45504c60cdc3b587670c1a0b1435486ad0dd611f44298c5a88fb003c23e86d304c6009c3b4906b11da2b5c8ef81d90c32067c62c8a9d10ca1afc3e690a718ed) (ReplayFast.packedGroup 6 0x3b6474e8ce519ce0d340a0813d133a24e472890510d521bac153888d1e2608ec3fd493d871e0e34459890f016a25da49cc99d1e1d22b6221831f115a0e3c2b488ed82ba244c3cb48e38b623e92456c8ad12f65052456c5d70bd2238c48981250e5a22b41bb8397100e24e4476493b815e386249cc569122604942eb85e90e5a22b41bb8397100e3d9c0b1800d003624e409d80a902823eac2bd8ce70b8e445449d493986ee49a449c837724d205b44f28717133a3cea456c91302e205cc0b688a9115a236438b839f19ce20241a68f6f0282267482848e386e2238c91988071ece0e341b8893d115649a448b493d9ef249f4461490386ea4102300c3a123ed110e481940f26ba15a40b7800d002a05b404186550886110421d88f31dc63b947478ed31dce1804316805f0a8e14fc7638b649207503c00680152221109e2d0842691e7260c4c5827311d115a61d285688dc71c5c49a45698ad2000c4798161134e15dc3b3857b02b61b8c49d893f0b0e1c5c45685490b4e4ddc2df893d109a153c91e46e38dc6269c2eb85e90ad21d9c39685e502da32ec67381ff075e34b4028935c91e715a40b0876713fe237e24f89e48dc7269c2eb85e90ad21d9c39685e511e6339c46f87910d52240c3718d2c91bf269c2b48767120e000c46f88ff0f26161c2d386551f7a4d74446832111363a8c47249a78ad20cfc3b3817302da0c8c16980f7267d269639f896692c7259c33c8962933b267410382011d3926766d281ff1b6924ee49d89470e3227ba49dc7170e2a24ea4cbc41f1d8507f67548eeb03fa370249fc93f0e2e27fa08fc16f002a007c0b9811f18da048a4c9c6a7287d260e1378275120525860b78171002a006c9c880bd04c20e344b088b092f70e349574973815e249a4b0c96301862552097c077025d256e759813b2095253e1488fba928716d41bb835102de05c4a3492db1022201c4b3892d12570e348cf489986f2226485549259fba49a248fd26912a9226644c87ad28d1247613e89f492271d9c1b78faa91a71d9c1b7865f11a63eaa488c5df002a3ff429647a18f420e7a485c5b5102123ce46f8717120d23be4e0923512dd0b0e161839e91db0ddc7b3926911e9238e1c7838d11522374a0a80af10ed234e1c6828c8cbf0e1c2b4c3611f5510be1c681e704ba0dac1a6829d053e1c3c04d80a100450b66319911c820f066c81040a5820e515469b403f895e127c577401d803a0e247c5922511a60e2400e835d1f5600fc10f82d90c160294345842e814b00fc469821f05b21de440a80a4881f09742078256814b234c01f80a50ad2087c9764569871200749128f8a814b0e2400e8f8b244a234c1c481e706ba007401f92cd043e0b64305865f013e0294348856908d611dc9aa947e8cbf00fc469821f05b2182c4718389003a079c96686a70cbe028423548e38f220012469c1e71f3122e63528792913b12bc24f8a84807f079c00e835d071200fc958834c807f079c01f817f1ec1224e2058d72807f224c1c481e7007e0074966846b0dd63ec2449c389003a079c1ae8565007e4b34235821f0cbe11dc1729364803b05841ae8349004e0b4c09d87670f260d741a4802705a60b543b48767003a00e407c872b2866077a00ec35d0692009c16980ed06ba0d2401382d50ed21d9c00e92670e55223e12e90b5098d00761c4835d0692009c1a5857d0bae50cc00e93550046024c0eb82530692009c16982d50ed21d9c07b872b2866182c37b48818a92001243dd2010295214e2c783d11fa2154c2bc84f690931a9443c481d8b161ffa408c37704d249cc968477f83de3d1a3aacbad0e36127c5dc471b90222e3c0ae8a5106ee1d543bf8bbd10222e3c1cf871b1746125c5d6477f90222e3c1aa815d14a20ddc3bf481984ca2202231c58908c62002408c1610fdb2ee424f8bac8fb7169435547cb897e044429547a58032004c2fd47a1a07e16fa3cfc5a925a11e761aa914a8eff47943aac80725d62eb2399c36f0b4203d48d9471b84c609a41378b15158a1a944084711a24e135a387c1e704ae3e9c47182228e1b09bc9ba470586ee1bee93a814a8dc318c4382827e8d97116c05f46b98cbe18e413f46ab8b0616fa23fc3d5014611fa32ec5b7226918ee021927107d218443be462b8cc2022c22f400f801e505a2fdc00f283d17ae00794628b9b003c93b45c9801e508a2b8c00f25bd15a6007929e8a5f003ca0044dd801e4aea265c00f123d13260079246898f003c9534477801e4a72236c00f255511ae00790d6885f003c917440f801e47ba206c00f22ed100e007923e87e3003c90943cf801e47421dec00f23810eb600791ce8733003c8ef4337801e46fa189c00f1fc10bbe007907e85cb003c83842e3801e411a13fc00f0bd5008e007802284373ff42ec845e838b117c27741c380ce44c20cac927121e247413a92348053161c2d390310b7e0c9ca1440038386065401486450006009c19f8577068a15c40e281db03ae171c1d8816302b2018c444821a838b000c01481c30c8a009c0e281da8473161c2d383bc838b01840e24233a212086e87f81448387000c01481950c8a009c0e181df00ca07162be85770ae215ec87f91091f95070e2e383b10ea507062c588928333226c8584195832a00a400181990ed215dc2bd887b132d06667f681958052)))) (q (q (ReplayFast.packedGroup 6 0x24b41aa858d23b502ee469823b0bca175c48788ef0442003c4c780a712de1a9c4588fab01761afc4bb40bb82de02ec3758ccc8177243c00a801b0dd6115405d84a711d922c6131800d002a22c4041865526ba243c2c684a7130a0574459839324fa0c7c3e08f57126123be11d817102da098c46ac36b0445234e007823b0bca175c0b78171002a05b400d826306d650fc11180a70d4e1bac12d8259072202f2458c16f02da1bc40ec471b91b222fc4588e710b1a4b3c40447058b1a4f32300c70523c908de9028237231d15a639f92d288670c7c4b1426b84d61b3c8c843a385224f52186c36d123906560ca80b3016222aa0cac917015e230a007c767032a0db47d583a5061a003c3cc430d832a0db434d8287287d0ac613a826d121d087647f89db1ef224820cac913056208ec00783a3032a0e3c10e839f100e226c18689db21622482186c49f0619065648982b103290e8e48982b1001e41ba186ce8d12a90ac61d185688477098c04c421d91d225dc7bc89130722243a0cac00f02c5047e1b785a10561003e3c589391226003c1c68391023e1c6c8ff88d4823f0e441b88275073e201c7b3889b12ae25848ff88c2801f057449c891306e2065413a839f100e226c007873721c64614455400f92720e544898371032a0e4c0b7800f023e0c5a0cac8d5124e16d44b9813f84d20b0a08fc275073e201c44d8f6701fa449499988c2801f244c49c839507260c7c4898371127204fc00785d70bd21cc408f85530a9a435209fc3950b4616dc0ca8269073e201c7b3889b22d223f208fc00f0bae17a4398891312720e541c982f9218224e41ca8913032a003c1c9811f0ef224e41ca8269073e201c7b3891306e20dbc0b8816d0456029c47e84a911dd047e4698098801f24e41ca891306e20dbc2c9800d003e1df409f8263051a1a9410e815d0b86171c0a28393061a003c49e839f125603ec4038f67023e12a447e411f86de164c11d8904801f17942ef85d702de003400f85e902e605b416a831701f6047c482800f0cb90c362f285df0bae003400f85e902e605b43a582fb061a0b5407d890521fa003e00781c30866506209fc5e50bbe1b2449c836f122605bc0b9816d12960e3c9d6813f0e6e0bec16a89671156243487183510c01259e13493431c1d04fe489894b071e4eb449c85e50bbe1b240b785c712ce09a409f897b11aa25cc43b497b8d6a3c4c3ac8f0492cf22ac49380c3122d252e49c8395122605741c949398f1e1e2c489815d06e222cc8ff8939071a252a4b1d1ff129524ae0b78171126a25bc4e588bf06a247dc1bc931d100e24ac48a4957a4d2081446a493d863e0e4a49cc90f13164c74459491f815e0b0a488c5870f3923f646a922913ed23e60b9816d06ca0b4a479c3950f2923964d290e2820f0c7c0834705900e3d9c44d87048c8f0d543238fbc91973f34a3348c78b524122456d3e9100d21562a491bc8e8314fc3a087608e0b48148bc918e8d5316a42a484438b0e16fa11dc1710ece244c27890a128c10266221823b0d5222b404c80e911e603dc46388e510aa22a408185b50e09231e47980f7119609bc47c8e0b100e226c2ef85e90e9a1cfc87188c70b8e151c78448f991620ddc91988071ece247a479c15d119715a40b1800501ee04ec465826f11ca23e442a9430919700140b8839f10161ee40748549026a01dc06980a518d6055415c41238a861aaa04cc1230ece1aa41b48fab06e205cc0b682db0e4e22b411d809911ca255c9198807101e3d9c42188cb123e22c2465c15d0a82001204cc1230ece1aa41b48fab02e605b416d870b013222b42b488cb0e7e2202465d41511e60e443c5816291031d84894839e824722b411d812312ce241c705880b0f521aa404c817302da0d9c16d870b269d048e456835501321aa411d817302da048c472826f073e201c404880b11363dbc3d4836705b61c2c98087710eca161c33689630c8a00140ae86f7266e22c2091c6a911fa22b41aa930510161ea44048f6f100e3d9c04c86a9047605bc006801502e605b41b382db0e164c043b087650aba161c3a08645209200140ec815d0106232c2a9893881331aa42eb85e902e605b404c888112221e2c09149118d5202642b4823b110217942ef816f002a006c47e876706d23eac363815d017a096c1c948fd8bae17a40b9816d02471cac09148558a8e23e2223c44703a611123a8c36728e502663548099110113862c38f9a81331aa40b9816d0132048e1b382da8133163c299823b0bbe175c0068015003e17a404c8083024616dc25b84f707ca000c3a68479122202940a7811c824714fc2a589a081331aa4393858f0a6608ec2f285df001a006c49c88fd013215e42709267015250740288404813322b4137823b003e1aa400a81230bbe17a43a884070e4e15a40b7800d02da006c27b8eb323c602a4a098d0f11de02646d38d9710aa36da47ec53f11f924e62c785df02de17a40b68939239522b6354823b115924e68f1874d0cb922b62b4894b115a47fc45948ad8ad2252c45688ed82ba2612456c17302da15241b388ed05b622b4393898f0b0e46f2476c0f7115b50c44be46a98476110c2b483248477110c2b485d70bd20c7c45688e9126224f4489898f0e5a1c5c11d890f11da4aba11dc91306ae17942eb816f02e205cc0b6826703c6) (ReplayFast.packedGroup 6 0x19d44f38675107626443c880c3140920ee33a8385028e0e5441d8f670f8e201c4529469231e252435889e70d6602d4502892f23fe0e7c8f2896904c60d4c1c6890910ba079c857483b8cea0e1493489e68ceb16d433a47ff81ee3dc233ac1610ce91c6e1da853f107e20ea33ac7ff12160ddc1aa887b026e245438d858d076e0ee440e8f6f06ee03f40828907100e3d9c934889b0b8e27541aa867510a6276248ac809120d242e09b83b9076e24547b7881d0e3625fc2c680f712e224cc1ac885326ee2602429c3d10f9e1c2c09d87710cda42ca3ffc13707720edc485838510a61ffc48ac7c1193a25e2429c5950b8e16342c5897112fe214c961888d27ae2602485c90b026e0ee41db8801121f201c483490b8b16243c483890b100d243e2c6859506ee171c48787c7029648a407e8907100e226c33a92c324d22762487c80f120d23ae1bb887a90a725fc429897107a23acc05384fb0af223ac385926d06b64aca485cf67193a275233ac9c30cea45ca429c97f10a625c2483c35523c920ee09b83b9076e16bc29f87ff107623c2146c275051923e647c84970942273247cc9bb0952278247ac3b307721c542c59065244520fe381883f28d5134e38a858b09a523c61dc83b5020a1432474c5b921f9136e1ae907489b313642af84da91cb239405980af1509239659f80b11459237e09d93d101f5237614381830ca2077a46cc70b28b923561e7815891871c2c3b248b3a4ce03dc14b8367063e4bcc169802724ae022445984030aad22ce14b831f25e6455401148ab863e459a0b3c37903c60d4c0b3433b83ce0cec14e8225119e010401146018336180244bc2fd05fe3f8a11bcf67113608da42ec1e706ca09f41118027031648dc9668f8b0aca4ac41cc9473111e058a1c5c38b25e91c6e1db83b90ffd1c0e2af855d0e7a142a371c68d013107062a190ab0382225c2b1884302451ae62c9877c8cef09e46c245eb84a6021c96345e9886214c2235c29d08d5140e28385031ce917960028b688bbf07b4049428d8cee0a322ebce751cfa140c73b45c98c16198404c400d801a1ae2217c00d085d137600688f0899700344d744c9801a17aa263c00d0b9110ce0068702881b003426e4219801a0862201c00d09950dce006837287e3003426443cf801a131a1dec00d08190eb60068402873300341f84337801a0f3a189c00d07790b8e00683ac84ff00341cc4195801a0cda0b9c00d062505c6006885c82db00341714099801a09fa011c00d0045006e93685791d6500560948e6e801f04a40968d52801b00340b6817101320dac111943f002a003c46a86f1243e4d7200ac00f02c2175c2f481730e5a005400680990bca177c00d898f1156339c777832502ba0654459838d121e4f7c49d401b82e6230c006809902ba0dac00d943f0cda10cc00a9251279a417c2c686e2886723644a1894682e7230c00a800d013205c40b9816d1ec20d94336869d11ba0c7c46f82db0e160574219839f0e36201c404889b1ede417c4724433864610cc45948df801a02640b88c0891bb05c400680991f3204ec47c48c3801a026446188d5801a17942eb836b014e264a461c00d013205c40b688d491571c5c49848a9a0923da47ac428d8b1a1e72115c67f10b5003600682810762003c3ca421d816216cc161400d8762003c0068794832b0dac7d5400d850e003200dc0a70d3a08aa006c3b1001a003c00d88e91152241a00dc00d001e098c00d890f115616d40ca82c28037006c4c788d9280a242a00dc01b1ef223dc461400d801a0ec4474890f00373de44bb400d801a057410e400d801e237c131800f0b7a00341d8828d0de6161c24f891711ea0dd48c98f9b122a12ac4cc92b70e2a274a006c00d003602a446f83790b0e3e6c385849f004212ac2a1853d1332274c69e89d69153237447b88a8924f16a440849218b66204248ac9b9093e245248ec5b301623daa48ac5e50bbe175c2f489ff12424a848c989c4845705c40b6836b0455244e7b3889b26664564871490d896e153429546758b6e19d2482c39108a923fe0c1936691fb16743be48ef8e7a443c29f8ee08077077401d81d686130c24181834c91db1de487448d3853a45ea467c27d1f4d22fe1b79446917b394c0938d6a9163051c3dd42bb86a20aea23fc59f08fd10661a892b88517169c145440b8832102a370c1730dc119762a6865c8f9716e43e547a580161e92340c3870d011f3e2c789048b97104c2e546a78b3a51b2110c343044118ae23a862a8cbf0cfc45e446d8d22498a1bec0271955082e1ab820a86e718fc96b42bb86e60aea173c3510f9d0ade1a882e685630df49e1423b87063dea11ac027056d08861a5846c82df0a7c38440bb86ee48ca042c1e72779007e93085be802b08ec0b8817311a602ec00a83a508a900561af826302e205b411180a70442005448a81610561005600a865f0bae17a40b0815b02764eb4396801f119e24fc0578c92803f175c2f4872d094e24d41908084802b005400f816102b604749d686a702de2544253895c82df05bc45f84a7119d05be081816f015e49bc11a8de88d4f2454158c4a712410886131817102da0d7c111813b075e23e205dc23b04c602ec1b5943e8177234c11d80bb044209a4158892688ab1d9c9db42218cda1a6c34e822104d22452110c37904d2)) (q (ReplayFast.packedGroup 6 0xdbc46091b5127a109a285c09d0146008a269c6050c0622fa1ecc59b022e0cdc0b983d8884b152415e43b587ee05ca196c3f711d10af628582bd076a14342c385a707720edc49685a51cd2161c19685bf109e3dbc3b9870b106610940ad84ab11761aac26988c88d57166c25b8930884b03a4212815b0956232445d8d3d0f7916962d285870b4e22b42df45a58b4a51bc4bf45a58b0e14342d383b9076e39a42df832d109e3dbc3b9870b28de129c4b88d3d11c114363b6850d119a11fc8a8450d8b0e24b224cc78d02c50ed628583b509320af224ec26f2081126624f89d8876b0af41da84990f1a22d224cc50d05790ed615e85a7076a264424c89d10b0a1f2224cc3790b4e12744f8849901d203dc4a4835128d2201c4058fa51ece226c3dc944b02621cdc07e85a511b64f64255854f13651696902848d13cd12662cf92c3136612644f3449d87720edc2c18123084a39a442b80e9065a1eb494c839d04de24221dac2bd0b4e0ed4074849d0b4a1094355849f116a12ac171899a9183011c839915f117d16961bc80e90b4e169421289bf11e224dc1a894691f4a201c4058f6711361ee4a2581310e6e03f44dd848d093248144ca88c10a9e4f622d2c5850b49127615e8935076a0af42d388f5093a263247ac0e9084a25fc17188e1895625aa1dac3b508fe1e621dac2bd08fe245c47083b511e223d42c2893726f2201c44d944b1d1a1cdc4a981630b72046425590c10a9e265247ac2bd0b4b169c3e443b586f2109c2d087670b4e11fc1d983b9076a0edc2d2863b1cd240cc6808cfd065a1ac42ad804d208210dc31582630ded238648b85a711c21f242c186aa91c311fc1b781630b72109c051809d066e4df494c89170b4212dc478871d0e464b0ca0d845901322384403889b28963a3439b853107f6008c073829d09562532470c379073651a41a988e08d57127c4ea442587660ee42c184250d550af6285847f057a27ca478c4b70b3624cc393933101ee499c16284fc857b11fc15e816308fe0af446888f111ea27aa478c8f108fe166c497847f127523c623f80e9057a23442da947d11e2257a497c9c7092e2772478c47f13ba11fc05a88f0924711fc3c689fb0942277247ac47f076623d4002887b128123d62da847f10623d9c824895f24fa23c67b28922857b11fc47a893901d211fc1d98379127e16844788941057a20dc4f542bd86a21d9c1bc85b908fe12dc2bf88f9125e0de423f9469100e202c44d87b90262277407e85b1057a3f8a49fc395127d250e3c285b113b924fe23f8796927311fc49c815b130e0de4478894108fe27ac07583b3106d24f693888be927311fc47a837908fe24e45008355073620247b7859b08fe00144a08fbd107e24ee961893a92730de42dc847f127223c4385894128d2202c3d487610e6e1cfc4af81192182153c49dc9a90936277241bc3510e3220dc1cd4939884e168457e88be926b129c4b849338b4212dc39380f71263153c27c492f8a9e26a2496c3b9076e04dc2d48e68925312fc08880ed22b920b6416849291974fd49f748c5901e210c918483f88fe161c2c689c68b4b160c2c289be8a1b127c4f3450b8a1614342d2883f122d21062c388cb1f791f262df88570f5a0ee41db8e6906660cb41cd45a5820a056c2d247bd894e23022d2c49f1189143628587c9076a0ee42d2850d1f8e21442df85870f7a24a4420836f0b4a0ed41dc850d1f8e21442df8585107221f40ad8971093a26349be870b11af1cf43b048b5895e127c4f04841916a1e3425788d68f7b142c2d283b50772143442087bd0f5a04cc06b839e8f930ed41dc85a50a1a21043e49332893b12744bc450b8b5a11fc1dc83b50e7a20fc28589871082056c3e485d511a124ae0ad88d08c770dbc2d0863b084e011c70083e90c1a22fa429c35110a524a646d815b1321245e24f897891eb056c4c348f188fe0012456c84f1066134a43dc0eb10f5134e1d983b909a519d68c7848d240911fe33a816112f211fc24d896a906f20dc26c487b8e32136233ac67508fe245a33ac5c708fe21ec4d6887b08fe0de433a89a30b6e1e2c4d983551f3a0e6c4cf8807096e48f4478487b893621ec0ae88c490f7171c24d854b10f627642db84ad13c21e2c4f388f5120e22b44ea490d8b6e243248cc0030afd245e25684a11335245631e82dc921716d440048f980fa07d2478c15d117522be3d68cd090f716bc478903728b1214e07581f48ceb14fc41f42e782120b9a23fc47f0cea214c0ae88c509421e2c46b485382ba236a1ecc3d9239520fe1bc83b9076a16b439e932d221d19d641f85330aa619d447a847f10a520fe41f867510bb0de41aa8efa907f11fc41f815d119920fe33a8379107e19d423f8f9d10a70574464483f8cea0de41aa883f0b1a0e6c4048f6f02ba12dc33a835508fe23044298eb2907f19d41bc835508fe0e6c4048f6f0ee61c2c7b88fbd02ba03dc457483b8e161dd4336929a8ceb058423f815d116911fe33a878b0f1e0e1423f80b10942263405a926921a224a47b387370e7e201c4b29379071a041c4a2447f8cea1e2c4f0932b12321e3c4bc8275107616d41c285c70b864ddc1cf89d9100e0b0c91e8f67113602ac2bc84bf0296438c93f847f01fa1cdc9738022907719d43c5883b1376030c4e6483b8cea1e2c23088f88ceb) (q (ReplayFast.packedGroup 6 0xd544958933100e3d9c438491191761fa43f1801702ba24c449988071ece2442499c37926ea51a41378ab505522852488c8710662303c64e8a7690e3244450a48038d8221c4401493186aa24ac1988b9f25b629da495cac125b6285245dc0170fc61fa449588ba925b226c3c3918f0b622a02495c355010a05741bc892b073a201c7b3889b125a1ac4491918f121d24be3b49022925b4e640ae8379010a0d54495839d100e249644d8f6706f2248c42d890f840a2a0245dc7e305321fa4492827d03ce22ec496890e91770d5454085b111763e949dc8a4c925b3d9c42d838d0dcd24961bc8355124a24ae13a8a9325b64e6c3aa492586aa0e7440388091ece3dbc491918b181e49a453b4923985e49a454947e98fc6005c0ae87e902ba1354491486d90da200a491c8f71501246e8588c2e857b0af488c4803857a200a48bc2bd21f1209e15e88268fd3245c1aa8a2916761fa4934491786ee0dd45144911993a2baa485ca2915023de450a486f875e388a42dd309193a2ea2107c1e304ce083a0afc15f002d1f8e00b81610fc520ee05780b116751f8e14c80170fc6216c41d8bdb10de29741c28bdb24d21f1c45287c11ede0214567835b231e438c358873f1ea22e2c5f1855307a20e341408655235e066c12c8405089e111481381ed07f20204011486f89362f1242dcbd1092e2f6a41dc29914ba2c8405a8bda8fc70a645f5879b94ba030c5ed45638e6e3fd214cc15d002f005c14c856317d231043cd800516fe0d5461687e315ea09bc9bf83791f4a1ac424d8c071e7619b492f47e3985a021424b8c1c8ac70a64620801717d22d1c61684d586aa06661ba8269072e066440344438d3a029c95b42998fc6161c14c83bf093e129c25584d5181e2fec0428aeb04de169c1bc937528562444407870b0cda210c221408584fa021226ac4ab094e127c2c384d504de2cec6078bfb06ea49947cd8911101e1c2c33688430b4e110e22181230a664a6c61244d58956129c24f858715d62cec6078bfb24ca1a7405392991012203c95b848101d220cc4218c250786150c091856309a920a614e83ce8533005c33f418b84fa079c1b58391246e15940c5839904ba223c07692cd053215eca05467f893e2f6a2fbc0a725b1005e0ad801702c5178e41d8772866b0af41ad884d109e226c7b7918f21c651743ba86f90c4617dc339885a865709bca014289816230c211fc89b21c61cdc7b3933301fa0c5c0d38e3d053a142a0fbc0af070215241954017802e08fc6208a9103ee30fc0618c2c83ef00145bf8a91051207dc5a381e70712021460e858d0dce0cd20fbc1f7152108fe11f83bf893e12bc617423f802e0a2411f8085052b129c24f8c0e847f08ac11f8295077e3d9c48b43bfa4fa4c2458842958b0e1aa4426884f1ece226c7b7927d2666438c7de80fd0e6e178c581423f893e2a02115ca95169602d46184017802e2a441158f6523fe2eca115ca91168e07de05a8c2c802f1e4c1d882bd002e08bc369867f03ee0e1411f8121077e106c2c3835b1fde040c4ac8549093e40cc81882390e721cec339822a847f0e1409b8389045e1b4c16f823f0fc6161c1ad85490d52127c95a9033206208e4426884f01fe1ce439d86730dce3dbc36081e11f7a0a5443747e3893e30c211fcaf9047e1aa418e87c59052213233fc6d303ee3d941df841b23fe0af41ad8587070a25642a4832b206640c424f82390c461ce4339867f21f221bc701441ba3fe2eda1dfd1ff158108fe57c8ab5046f161c20d86a883ef169c54a8a15046e15242c3835b064616fc8de88cd109e29345448f6f052e424c38583be802f005c5148b4b0a9247fc1c285870d524ad48188b11109e03f439b8f6f0bc63ef4581401783ee005c090874f075e39bc778823f24fa040c7b38917176d08fe39f8a4c802f0e0c00b81e303ee0ebc485927d015e1f148688e0f0fc61cdc42f92fb047d242e0fb8cd5070e0e0c00b85a7152a08dc2a4919306b6136c7738a7704724a442aa85590cda49b211bca95147615242c387a6802f2be42a48017142907de15e890b026e0e1411b891b16962a8c35485490b0e0d6c426884f256a40cc81882391ede03fc31187390ce607dc33f8fbd104e1fec8ff87ae846f099c11b8af9122f2134354490b942a099c51449098bc6515c34042c5858a13ea47ac3bd0675238698a904891b7152400f48d186f20d4c85882651eb91e9e3d38fbc919b3d447e6812291931c04460c39904b90aa614b831f055122ee1aa883f9d460e84982471b83ce0e3440293070aca197c0d483bc88ff079c13c8848884b03bc75943b9868638f21dbc4bd25450ece0458022857b109423f82bd076628041dc83b713e620fc2a589a905c6248c3cc43b788fe10941db871b11a120fe212847f125d0ee6212847f07720af21dbc42508fe0af41db83b98a8e27aa1dbc47f084a0ecc50082bd0a7e27cc0ad88f1130e25041bc9379100e226c4a1842508fe0af429987370e7e4f6408c895e8767109423f876d0f2e24ac212847f057a1db43cb854b135214fc4f9854713d60ecc1d883af000a25041dc813b076e20fc1e88db901aa3b8a1dcc47f084a12dc15e85331d6624ba1dbc335026e0ee41db890a916b23ec2bf48ad86ee24923d5c7ab09251f262dc833702b11ef60f581e91cc116967c983a28a1b) (ReplayFast.packedGroup 6 0x11b40aa806d00c214b4294857b097a0f0431d86b70e4a173449e874c8b9b0a5c3a485cc834b16f40b1846b125203cc04d80a1004616e448f813b08da0dac2ad83f70c9605641a0834307821adc38f817f05a601fc03a81a5036e200c7b0464b878211ac2de86b708da18ec0b1892901e6026c050802300c205542ad83f70c9524e63a486428c971c9438f8767089212bc24f84a718261a6c32586f526a61732079c0f3084e0f02079c46d0b7a24fc2ad816308d624a449c83c102c605543b3863b0d6e03cc160871f0e4a1734030806d0892192c3cc4941895e127c2538c12927f16f40b1891f08d624a4236893902aa0f042de87670c761adc07982c10e3e1c9403680610b9a14b449ec631089624da49cc3c10b7a058c2dc891f02b20d0c235892908da0dac35b8ff325dd24d61fa864f088924ce0139326923f16f40b1846b1252045c0a8891f078203ce079842692630de41c18b0881e703cc35b82ef0582115248fc09b126511b62de846b11e21e5a235c5bd08da11aa46ac56d097e2622235c5bd08d61e5a43bc39111a9070607581c088d7247c23586cb8a9e24da235c5a10b7a058c1b586cb028a1adc3cc88770136028419b85a10ece16e41b584b727b223a4391871d126246ac31e80990e9a0e440f3827d08d64b72365c5a10b7a058c1b5813b0d961adc3cc87dd10ee24c63b385b9096e4f64474871d0afe18f43a6816d20a6117480c46cb827616f40b181190222045c0a786cb124a24c4192854901891b2e2de816302a2045c088811924720bbc49a845488db11b43cb45e985de42e2236d299014e167c0b185b90d4a3e8449c8295127a1e6423686cb127e156c24185790bd21202365d1bb0a261ff40b890530d963f0a49fc5b90f9614ac80f92e0927b4a640b189390d4a029c088893ba03e120249ccfa10ece4a642cf85b9096e48e4276857f08b6116419b817302da0fec47449378956127c2538bf0926b431c35b493381420cda423c1e704f2211a485c5b9016e242c1e74931814224b601c842692570fec0d28642924b03ec011809b084d248e25e8708923f16f443b816292231a6c14388ba90ef1adc28985a10ece16e443b890f8032242e25f8e6090ef1adc43b8798918b03ec21348778b4216e434d828710ee0d0c0f581e908be413439888bb0046134c30992830f9122ee0508181044d21de1b582250452060c04d87310bc2117c826484786d64c5a41dce8d171120de24f8a7e8977026c25d47dd8d36233a3cdc29d08a91aee22f85e10bb21d3235bd363117d19fe0f3827d044519c624f84a7179916162c1858514e908361068e8c877f01b4011432b9142064c9f542f78bc217643a542bd873206a412d42b185ee24bc1cc825882ef006c0bb878d02bd0a56009800701f505de0af816102ee0efc0028a91052a3d945bf8a9105622eca14acc3f168e4cac548417782b6057a080c5490201057e00d815f0f160cac00d8295057a05dc5498c2f06ee248c7b38807016216cc9198af708fe19c416145638e321d92195c2bd04ea05dc1bc839f100e3d9c44d8925125a243c358884710ee4ccc87180ab01fa158a162c36f1f42029c35291b8857b2fac0af815d0f350a5614a8c2f092e307a14ac15f0952303c0618fd2840f02c41614199a6621c9c93380f70b8e0b120bbc15d02bf057c5f48799003600145bf8295185a05dc548837724d23d9c403937882ef30b49bf8199168e11b457a826f0d3200145bf8351117e1c2c1cf9243100e20244068fa51766226c3ee87f10f621aec35b91730e7205dc965918700ee01f40ba8c070caa20ea0bbcbb3117e1c2c5a38095084e03a415a820702ee0af4140819b1dad06660028b7f06a2066214ac15f183a125c61642898a8e03ac41b415f8f3219fc14a88bb02be0a24137849f15d50a2600d828906f2169c34c88bf073e201c44d87870d621dfc2a0832b02da127c2558bfb0c964972195c49f1849057e00d82950f3222ec33f832b0b4e23140af82c3121523161b786990ece0cac144839f0a82201c2a4889b2462127c2558e8d0ac22bac59d8c2517f62ea40b3926d071e0a3c9c148bb80361e6433f88bb052911b67d0830d0c26079c1c8845522e21c041cc846d013122ee7d08699010a4a6405388bb04d2127c59d48bb90e2160c24f848109e63092438c549118a0e7a144c379109a215c44d87ad28961cdc1cf832b04de0a24a34838d020e2ad2436c269123d216e14e831a90770a040cd81d889770284011442589761092401c6a10d1e02623f4c71901d64f5237cc73f171519f61c6918286570cac33e46858e7e2ed233ecaa304d22b3a338c671164209d45a4467184d209b45f5441ba632228214cc86d0d090a2639f8ac084570a1c9d8415f90763f1200dc01b02be2fb414c8a95045609bc1348af916964e6c20d422b8036057c5f68299152a006c144887682bf006c0af8a9504563d9420d428d8b6a0ddc146858d06aa1e747cd839d0cfa19c44038f67113632748b9918f0c461be4401401b922222ec3f487e3002e0a641bc887104de2bec4038f67125a1ac449589230036481442d80ab235d006e1aa826f15f620247b78f510fba2a045449243149a24c4336849b14d64adc2a9813b003524c61aa8f511512417c79d870b14760d9c07b9267052e025492282da92570e54369879490e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5963a48316813f12f43a6404f809e03cc0ad80c0809f013c1858165038a153c03f8081084a027a0e2c0f3050a05940e2869d26a2013c18580a701064a6411584eb090108ae8b086e0838b0594185804f0b7a029c2cb81c5042a4a6427589590f25085625b872d0dc2020a0e2c8b922c10596185804f01e60e944c5828506be059410a81c500fe020432a89a30b3605140b980ef12aa07a44c086eb0d2e24bc960809903660fd449c41c58f1a12dc1d2828506be07142cd923901060684929831104560c5c1a383e508da4e8434584fd027608a210ac1650616013c25b80f3074a0a141af87770a9e01fc04089a30b3605140b980ef12aa07a44c091dd125e088c04c81b303960fd43a49360838b1bfc444927882cb0c2c02780f313162504365878d074a0a141af899900fe19540b2856b0aea15dc2dc81c5130e08ac0eb817f042a04ec4c94215828a1aac25d93a122f50716040807f26763f947f3916f028a472c1a683d7042a0c3c0eb4165933212dc0b2852b21fa166c46e416593320e9403f835f0b36056c99d8fe51fce00648b786ab23964b740b281c493331e3425b92390106018c03280670dc208ac296856b07ca13dc27a80f72149264e0b9897f83d2024a4b5d08720e61df246ec63d086a431427a472d807a00e427b46e180c6019c87e43bb893e2a1a185c0f306160a144cf430b809e03cc1d2898b050a0d7c2de83bb0e5a1e34185865503ba06844c9430b814a1bfc18589a303420c5c28a80748617000c46e86e103463fb4296874712d60c2a370c8dd24a60c5c0ee81d513360c4485286f1201e0854370947b0cd51cb6142835f0e5a0a1405286ff134e268a4aec1a30c851cb600180a50f261bfc39683170342268a396c5990e8e1d24401895d0efa0c2c0f5816c8dff046c4d143bb809e12dc07983a513160a141af85bd126e153c37f899d0f1a237432a83bb03ba49040138073061e43f4296856b214a13e409d8998861f01cc25b830f00de149c7f5897f0ad6176c7f2872d09f1267614280a50f261b3409d85990a9e12dc27c84f70ef22674226864f02da43140f591070cd5267603990ef03b91bfe142800703021bfa4ccc549110d05be25e816e92ff16e44bf498d861e14a24bfc11105de25fa37fc3bb03aa193c7f5404f81e616f402786ff050a156c05380a5087e120434e8285014a10fc45c8480930b10dc4c248bb9fda267237fc04f01e60e944c5828506be16f42ad89410caa247c4c68999117601fc4d186ff0e8e1d241de822926ae1bda37fc317062a06cc37f499987ee10e44c9c9a301492636142835f0a2e046c08988bb134602041778f9911be4b144be49858872510a46ac1a1023601fc1fb8074917751141dd404f81e6262c4d288bb050a1a749a883a506be029c05282270452013c0d9834712de0c42027c2850d3a4d4432f83a506be029497a8227045212048b081cb068e07a40278e850f9201fc49e929911aa18dc7f2852a917722ec48f89a30342046c4c2807f126d261603a83f7126d247e079815b133122ee0798285014a26941d2898b06be22ec03f8081123e26141a382ef02260c5418887470e9206cc1de8226930b4b04114892f206a25e248fc0f3134a1e349fb8549093e129c8de8b9c917703cc14280a5134a0e944c5835f132622ec48f8083034208ac188831708da0d1c3458228923f00e40a2856d0ad6247c7338528917702940318889010605140c088bb0ada15ac378898d215226124c9c0f3134a1e349fb8992934b250405389a4934f0fdc0d08074934b25044a880f3074a262c14280a500fe020404f89910a9212bc4728e1e92ff4f944bf8526934712ec4d0c13b11a7044c469499f814e02924cec95d0c6607720b7c74702dd25760ee895d03a9266e0ee81d50c1240924ccc4a7093e29cc8ff8b9c805b00b427c49958a5a12f47d74993894e12ac2a491bd1725264600c800b27521f22268c4d11e0d263e035806103b926360c081d693170ebc079498982fe4aa47cc498780e6423429649859fda149a4c1c0b314fd26060f5802308ba25f2325c92f0c9525fe2bd939f069925f601184bb012525ee96e8098845719441154979a36e0ef24bbc49f09562f024afc97712be29624bbc0b10166287a4b9c445007a1132491c195124525c62b6924e92df046c089809e92d707ac04c4969896e149c03890c092cf3a345d349658a8230324b1c6330a5925862ce84c692bf02bc58e44d19c9a134477a495d8c12195a482c1e712091bfe1a392c08bd31cc437f8526813f17a404f802292b3029c352848092af0ddca3449558452089c02282ee92a702bc0588b3892a312bc2559066929b1a3c28988be929719949d5494984ea09a451649478236044c0114945968202c45174943844e08a40d88da0927f42b45b1871516b924f61b5834d25ba079c368491f8ada3a82351d1cb21461aaa348c2970635192e3518691013117a62f480228b9b0214060446d8e921d1c83e446b88b605ca0d2c1e704f2088a079c5bd08d603cc05383c10d4a4b52079c5bd02c611b40d2891f08d624a407980a10b9a0f0404d8023027605fc35b871f02c616e40ac834306d6192c1fd880326da3d82325c1630b7205641a082d30e3e0d0c829852d26d201d40e690e71ec117360d285bd02c611ac49480f30136028401185b9123e) (ReplayFast.packedGroup 6 0x99414881668f433e4c15a479b8a5214b425e8faf18711df61b686a10c0a1df2349c36d0d4223fa338c1e7071a1e6a2c2d43d082e224a234cee308d236aa29ed23902e6143e8968022894b0d9446743358a921e82193c53d0b4e0dfc3a2850f0abe40c2145c32705161fca193c15b051626e425384af26ee29ea158c3b11fdd0a2e02084a705620c9c25281770a7a160c2de815b066a18ec2aa943905160de445088ef1f8e191438183eb082611145f94335864e12940ad84a700820ac40bb853d0b0a19c43499441246a489c08483348d273bf4913810916a519c62af855d0a1e2e1a2c2c327094a056c253804102ee14f42de88b30b0a1cf414592351dfa22843d4826f0ec226ec557458582b619c2252c3270562010425381770a7a16143c684a50d2627049bb92270212291a349d3771dfa28d22c2d3770b0912969bb8a568677191437888c2864f010425382b10b0e308429e93f70abe0c9c53e833b094a2f5a287ceb90212143a252cefd244e2dcc08488b317490cee1588587094e157c4cf83278082129c610853d020a0e1439e903885630c9c158833b13710ac62d384a700820ac40bb853d28ce213444d88391d7212940ad8b8713821cf48878845179e0ccc25a8e691b7a123c5e642b1894e0104420817728ce21344278851113620cc3d48eb90562056c5c342b1894e01040bb853d02b62d6439e89bf265221149f88761179e2c6c35886450e1603cc45f811f0d26062485e80f303120e3c1b78767056226040cd929303da07640b990b7084d21060bb84a58bce1e3452b4327904e2104253804102ee14f4a3385e7109a213c44d8f6f1d720c9c0ad8bd7170e26dc9948ac903162c6a193ca5714fa443c39e8327094a00a2420c041094e05dc2f3884116b2056c51a4841894e01040bb85e7139a21040ad8bd6939b210453e47a78a921e9a4e5c1ed00450e5e1a88396938f10340a249c58212041452140f384fa0e3c1b581e701e5270e2018876925b0c7c929481b844a206c3be40a18012001c050892c803b0ebc00e49c1852e0c7c97149bf8e323e3a4dec1ed135526060cd8d8504b626bc0f78980904f0e541e047af8f5e209a467c17f03490cee29e873d1a6909860cd826081e703cc4978697077a0e6498140f384fa079c1c7836b119e197c04d80f3069a095c05c833a93771c2c35b450f8e8a143a4dcc04102ed26d61d78e7c930f3ae49948a1c92cb1bdc34d87968bcf0e142f349418a7e24de39e9464866b09bc55e40418a9226d425383350082013c49b835313762af447889b9237924de8fb880711363a3424f8b9c808325042dc804f066a129c4c38119136a24dc02089ba926f47dc403880f1136210ca258737093e24dc49c8964936b0cd4253854928de26d24ddc35306a22aba4dcc58315c10cd619a8670936f0d6c8ca8f5116b222cc5e749418b7a058c19ac94102b60cd24dac49f18290cd63c68987094e013c369822f093e0cd2252c70b09490cd660a8a73136e2b7c2c383350d5126ce7fd86ac93530e543f94801896620020d3c15b0fe506564a589a908bd01061b79053017202dc08c85b9072224a414b81a7125a103434888771e6601043a4819505b526c62d3837911b526be14086c51e6d26b60cd8d8504b607bc89c87490d8d26ae1c69074935307bc12c48c3918622fa4d3c19b1b4236124d2c02701e526665f081c117b1069e3b3836f071a0a5c1a681ed1e6606a40d38195081a22aa4cbc3832781261e2538987093e2cca4c3c941130e129c4cc8587093e265a4cfc15b14f912962d391bd119a46545238a75094a28d24cec35b119926660fb84a7130e056c24f8a72932f1e3460a418f932e117a07cc72901f2063a334c66903e126364c68526932f19a41a6497d86a60d54573496b808e25aa499c2ef12f915be2bc856e859b0b3449947db8a6a1f6a43dc54710f51f8e3b687e289b70e1c26d427186a609c2181c30327b51f761b687dc9327013c0bb4677886a459213dc1e70ced041e1c68106803b09ec00e456986f615a247dc5f3132d15be2b788fa911f0e4444745ab881216aa4c5c36d0d361df24c3c987126d17762c385dc9313161c1aa801e930f379c253804f0b7219c424f8b3315be0dd49198807101e226c42189650742512c2a78b9d0e6e0464860498182da206637588be83d707a40f5845e87433a341d08353103125ee35a8bde92b309d4134826f154d255601b9162925b10342134189832201140208426806f00dc496403d8312185c01e81d881e7079c07949398a9e430248fc17f24824c4c0eb80650bf6026c4c448f5807a0fa246ec6b51b3522e684a8530911312ec09d917a8ef71d1c9ce477789a6195a387ce13019a3592068cd8b01a2352a365c3bd0cbd15de3a387490aed027e04f852c8d573ebc31b90c88bdb0e1c49740f3834e1aac1a6404f81e6013c13d81e70b7a17b436588788bdb013c48f819b01e6013c48f827b03ce0d7c1c4892f0e1e25040ad85ed0dd61bb41cc8d21044a185410189368e1f0e2413d835f207a1fd438781a7134510be13d87f5034e10ba0b2c1a902c91cb64c790808dff1dec3478e608d971a7445c46ab853e06a447a45d38e322a3a2bbc2f512f515ae25b8eaa89fb0fd4318852c88db12f4197430f811e46b2185c5d31f6908ae11486f703d6524a0e2d1bd1619)) (q (ReplayFast.packedGroup 6 0x50f42c284170816342a273c4151e91131e6c18d570a1235e2237d4530e1d0fc62b6914685cb096c12b862f0441090e4d7836708de095c12e86c305ca1ca41f840f986ba26bc121846f04ae09740ce86eb0732061c92580f924f6020a0d3c1a7051507be0f7825c87bb0d744d7824304fe11bc12b825d0d860b94394818707b911be1a384e70441090e1ae86ed1da2096c1a381ef0c6a50cc04c41a7834e0a9402783910b7a1a0405b80b908de0a0c12187530b7511be152804f0d020e4405c80b7259216f40ad81a706ce15c479985d90b3e1e5c34c846f098d1a06152804f034e0a04152804f0b7a069c1b3839102b61e5c9be87250e3e0e6412e89af0441176636286eb12c21e5a2ddd2c90a5d155e083819b208a096a2a0c64f0ca6026226dc15b0f3110ce0cf864f03b90f7e4b0869f01310c9e15f944c813f027c29442d783da42e20fcc4b707bd013e0208871038a005c02740f1864e294a027d37705161b3c926804f051603c43678501063a0a5c1ae926701ee07e4849809d1c8e009c26d8dff1cd607c42ec910b24921a02027c28b0d9e4934280812101e21e3416b8587009e519a16bca53118e286a078c6cf051649342a086cf051614042de80f10f2507e618e829706ba499c07b9093013a391c01381af09b61a040f885d9221503c618e82970b2e0d743b393310e4e1a9c34682d703f203c448484331c1a427400881f109b510ce0d081a30046116c2dd84328a8316f43c986cf0a0204842ab828b0b7a499c28580f724ce4cc439383b1075e1a3423d83f109f615644c28540918f042413382b08d9f1b3c3c683f912811b3e4bd87db109a226c994404f909a226c4c3404182ee233443881c50d9e071446380410f1a013c2c384ab016a300407b8f52809f16a496887c11ede01043c6804f27f2127c255853301ee12dc7a991151802236456b48c7838a1e3440ac8c703ed1b3e40a88f103ee160c99586ce919b21c40e2801711ba071400b80410f1a0eec027898d06b6161c2d385490b7e2134427889b1ede5174466870b106e34f485884ab14cd263624f8a1091bb2054478897b0b0623724bdc4af151923762a485a70b7e213444d90b111ba2a1249bc0731319231e05a83b88d9f02d461443f98b0e160c54743b98b0e160c61541c593aa005c43883b90d9e0fe4354884d038a0e1c14b831d1c7907161fc85490b0e127c0e243f98f1a1a421dcc28b077224dc8ff83f9070e0a5c18e8e3d109a1aa42578b5087f312bc58a43b9a5921d9c1ae85bd07721c9c99886a711e2499c07b868d074a39ac23d809d0a5e159427d80990ab20fe42a0c64f00fe11221dcc9370b520ee40918540877324dc3b3884d1ece231c4bd8583161e0c741dc84da92f724dc2a4832312f621324d8c74903461a024bdcf67118e26c44bd8b1493630e1c14b8e3c92f7030c0e24937895e28b2438c0171bcd1b3e24f8a24802f056c36780170e0f127c58e466f8bb619ba151c7070545138625784e08d9f1b3c00b86f982b61be201dc1d700764f9a3f0c4ab093e2d9a37cc49f16b5139e0c384e68d7f1afc4bd453b8e7a1be2010c53b00411b3e00b815b10e216f414586cf0a921f840af8383093e2f6439e858320611f862de828b0d9e013c2a4849f0706169c5658bd903c6099c2c1812328ca2154426873717121f841c7829720a60464055934b063521c60ad8871009e127c2a48be10b0e169c2df884d11362b2c41d835b116623345ec48718036152419389370b0e160c5c888b317cd1b3e1b486ce807f1d747864017802e00fc4ea46cf8e4e4df43cc403f802e1b3c01f8871093e2a82438c871125312bc24f8b3e90e30d4c1458699093e4cc459c858313611b3e00b87d50d23127c5a04541895e2d1200bc395002e0cd40af44e1893e2de219ac2692469005e00b8335008209a41cf84af0956127c4078b7916ce210c171854116e90cd600b8269066a215c3d6901d07410cd600b826906ea0e541d0858728ce0cd40af43a1893e2dea19ac041093e2dec2708f8909561c2c5ba8d3d16cd008639e9030802f008400b803f872a16f43cc828b0d364c3a010c28b1352005c01085a104d20da43b3869926fa1c2c01f85830d9e0e542a48881093e1cdc4b3838f24ae48d4948815f090624a408c90530a1601ac348403f84d221c2010c3690e4e4cc4933937d0cda0254693803e802f09a400b92351325005e13485bd004248d400b4021893e169c1348041074215240108c2b0b060cd21d0c5b9093e09a41ba84b701ee22cc9338f5300064e9c38584e1175e0e8457849d78d3a4c3a4eac49f16010a6632c829886f71fc48c042ad85220dec15649d3a8be274620e8429085635da007d3f3001e39040958d4e939f18dc04c41018a7e0402350c6a10e4622fa3d0c3510f420e6a0c2c099030a4a924e6c66505c9230e0b6937c8f130e147b3889b240a4ccc05580fd235e1e2446149bf809212022b1c5470ac526ee1758784937314fc40d49b78892156235ac6b52681269e22c816c933f13bc24243b78e3e0eda477cf95072d233e3158daa91870e344d3418986de16848bf818886db1fc43f581e106d9206e39e8f112651103e1a3829b081d0ee61a383b886db0db440d416b851e4a5a0b4c16902d61fea449d03523c520062da8137100248f238dc58f09f10d961b2871a9083) (ReplayFast.packedGroup 6 0x10400b8efd02cf03c43834107964a1acc58e40f18082056c2a480f1093e0e0c2d38041002e059c11b8177132616e40fb937904d20dd4083880715e2158444d88410f0a12ac5d787371802046449c42379dfa07de24f81c117c1059e07887f3093e0a2c1c185a70082005c3b3836f0d321ccc9be816702ee264c2dc84b705c6082422c845b02da0cdc4bb835126f209a482088070ac2226c3c284ab0e6e2b5c9ec8531108246e427683fb172a234c285416785161fcc1b7937d0e16206a078c549093e169c020801702ce0ee407885be82cf1fcc24f828b0b4e010400b82a50ece0dbc9be870b0a2607140bb899303ee048c2df824d17b215844208ba702ce0e3c829828f20c507de0208017093e1fcc36984a70706169c426884f10a2215c44d88330f721ea43d6878726f21af45ec80eb10f6158c988859d026907160278efd17b103c6426885711361eb485893791331013e07584b48083010424f804f01e228dc0e0c5870b4e1e9a078c1f70082379c3c683ba808303c402081c5046e1a42020c3810082264c0bb879f1ece213406080f103821aa405a84ab015e115c5788b7b091e153c2a4826717c20ec470941c181e217ec24f8b39038a07045a045fb902a03c607881f7913a24a41c0879f0f8e229499581f7093e02bc2fd8549132616f40608aef12362544133854f21e6384a1c0c79f0f8e22941c0910e8bf7160c61445dd86d612ec7d345d990064d9a29ac5dd16f512d62c187db096a14d438845a584de09d450c459d805650da2c2c50b256d15de14e89c28acb079c1af864b1a41157e7e686a88aaf251405980af150d150613f84828a6f29c464e8c008a5f260c5134495950e23845d7448f86a22a1c4938b4088f709f47dc437586ea262222bcb31083702d46004417a09a4e5a07cc74501f1103e29b849487f3152497c43df838a2c12027c2a5009d010615280408547039415143dd86d64a640a2859b206a088a115cfa7045508fe1c6823e86bb1d9c37f42fb8b361a8a132c2fb0aed059e1328166866750d40ef431d8e7a454a16ac2d527f608046d142d59d92340c78142d185021e22166d26915bd007e2d3801e8583169490e42838cb61b0422b8874849b048c5744243803a048c55942399ea2290200fc379003d084e7b3889b0ce9069e82584810ef251ea0c2c63d2239041e00e8125120503fe110866a81f3106c75c40298502230200ec1a70b7a058c01482a5003a013a014c029051503c62de849880530b342a480f1049a0a94027802901f20a0c18e85870b521f142df40f981e200a412682a5009e161ca3a8283071203e424f8abe81f3161c2d485bf109a226c8718739109e3dbca3a835b28ba08e4389867301f100a6964824d054a013c141838906ba03fc14b831d1e6600a493380f7212602749c78721213e06141ee8947205100a607885870b4e16fc4278f6f109a226c07f831d052e4b2412682a5009e0a0c1ae802928ba084c385817705aa1e9442281ed00461ac436d4029834e0a940278a130e2a00a439b8106842703fc12682a505a2013a07fc0f10b0e169c2df884d11363a340d3849f149103e644d8f67026e0e143739333231e438c0f080ff0c46327c3d787fa81e3152412680f101f20c74152804f05060a5c96483890582499c849809d020e427c390873701fa251c12181770156084c2af903a8583093407880f90b521e34152804f058216fc193c49f07710b0618e82830f8903e63c691ff093e2eba078c24d0f1a069c152804f05060e241ae80f1052e0c747998327058203dc849938f0e42427c0c2902901f10b060d38a950e7a169c2a483f9151e0b0401084b5109a0ccc734889b107221146de848f150d0c9e0d3824d0f1a0a9402780f1063a0a5c964832724ce02744a3909e864f069c126878d054a013c0788a1b05a30c74141829725921e341c4835d1362066c083909f0ef64af40898947027609fc93f80350a5d03c60788a5310aa0fe407b8f53095629c2078c0f115290b362de81a702c50b06091946715110936145824d0b7a069c152804f02c60e241ae83af07621e4c933809d259203dc99887270d4e23c4971868d08f613ec2fd829b081e15642a0898e849b069c2de8163076216f43eb82c1049a069c152804f2592155c813852e8583069c12685bd024215242aa81a70646105c73b424d87620a9402781a705a216f43c9824d07120d748158253033e15943bf83de849b0b44152804f0b7a1f5c3c9859d25920c8c0d3902707120d7412680610046420404181ed028a15941a682cd0582075c47e868d0a810936152804f05a216f43eb92c9034e1e4c2ce90270a5e1f4419180ab071207740ea824d04b21dfc1a381ed004601b4193873721a22272193c52d0ab610cc4918540849b0e241ae824d0c5e0d347f883268a5f0e241ae831d280e272c4d54417913a040c257875485a30a940278323135a0a9402785bd034e49fc96483230f260e241ae82d111fa17ec3d28c6f033a096c61d933b00ce01fc2ad91f30a590b462de8793054a013c392871f05a23b4412d819f04410b462de87930e3e1c94152804f06461f5c1c49097082e161416844178496067429742d184ae0b941a3822103ae18e4168852d22f6156c20b80228b0b03f40d386b124de227220bc19d00fe0b940ee42d5852e26ac01382d48817))) (q (q (ReplayFast.packedGroup 6 0xb4a17bc55d222507c61a6831b05ee07c23d3c71713711e9602383e88d6b16cc0a5464ba05a3162103c64b040e057451f4017802e1ad23cfc01716f9179600b85e48f13005c45b477f802e47523bdc01717651d1600b8aa48e53005c5154727802e2d3a392c01718211c8600b8b128e3f005c5aa4713802e2e82388c017172d1c3e00b8b8c8e0f005c5dd4703802e300a37fc017182d1be600b8a8a8dcf005c5d846db802e2f92367c01716851b0600b8c3c8d7f005c60346bd802e29b2359c01714f11aa600b8a4e8d4f005c51e46a3802e297a348c017152d1a3600b8bee8d03005c5e94675802e2f1a339c017156d19ae00b8b708cb7005c5af464b802e2e0231cc017170518d600b8ac28bf7005c50b45e7802e2bb22e9c01715c516fe00b8ad08b7b005c57944b1802e12c22d4c0171869169e00b8c328b3b005c6134587802e2eaa2c1c01717b9158600b8b348abf005c5a34549802e2d322a1c017167914d600b8b2289c3005c61144b5802e2a0a257c01716ed12ae00b8a98894f005c5fe449f802e2fd224ec01716d1125600b8b2c840f005c5c08161092a16d45b0886d040e2c1c137939b157112568ff8b56840f16d45b0820716f1101620283f7088911ee2268495089103c613c80f102f64e641b5847a892b154c81a417b84f203c41c6939902f60e648b8840f053e24f2247c4031f3d05ee34b93b481e309ec043836b02f6123c47f80f0891f1a5c078447b83ce4ebc7d344758f560522110c3990442097222bc6032255103e3b4876b01310fee72a81291cf50f6619c8eb687830a1c34e93508403005c9bd41fd84c607f40ff82011b3d0eee1dd8a390e2a29021ddc7170ba50ee63f2870b10963cb479a43a1917e11d41d6438189de022c05442e1802e0b821bac9d313a210b42108f4286cb357c0698daa867703347074327802e4a2218ec017099a119c60b41e5802e3a9478d8f291e56387c24681e485df0f3412d42c1802e4f3a145c0cf01ae352a126c36b05de12ec11142439dd21d74773423986a20b02106c01714f2125c54141c5946e125c51a41c194ae125c52c416d8e7a0e148c44005802e00120b3c017257d048e2d6840e812f005c04b410783c24ef2027c5a1131603cc06e8904804b1afc083402191ae21f443f889b0fe245f43c2401f823a027a00ec16d1c11005e0e0801d002e0de42d3801f093e14d200bc28b004a008400f801d002e05dc17187e0802f0dbc145802526fa1c2c0e08017010a007c00e9235009e09bc55840218a92070400f801d00421f541d0402183820de42d3801f003a00841a988db0b06127c5ba402183820dbc145802526fa1c2c106801d002e02140c48123004205dc2dc85a70676007c5598aab0486160c08c88511a6a1ea439b816680430704413828b004a0dbc9be870b03820de400f801d0042013c2c18b748383048c00f801d0df1048e00e801f0246127c51b41238246005c1458025010a007c00e81c10b0e179c24f817715620d6c3f0854f0abe178a091c01705160094042801f003a048c0e28a391412169c1bc85830a860d4c24e4123802e0a2c0128085003e00740e28a31147228243c685a702462904427835b1ede08e20e2c01705160094042801f003a16a40e0849f16ea267455841c1804a007c00e8de70f1a0e82012c01f003a138200fc28b002e009400f831d0676169c1bc9379100e2024407889b1ede210c8b987370382161c4c4930128ce14cc385817727b212dc08b81732229070601293790956169c403889b22e61cdc00b828b063a0cec00f81c11dfa05dc1b2849f1801007e01281c106a21524193801e8383005c145824d010a00941a88395003a16f40c485a726f23e9440386b111361dfc8b9873703821ccc0fb81c502ee0b8c18e8391067616e43e48337035202e48e6832501063fb480281da838b3bf401241a98722100c0d48fad10520c6a0e0c549038207142dc801705160cec12680250b4e4de4403889b22e61cdc40788430246202c3d4801d010a062424f89670232059a0e2c24d051600941b7937d0e160e540bb849f038907062d3802526f2203c4218123038220da1b2c5b907b224e219dc0b724fd0c763dd8024849b26a40124237951a081453f41f786de230a0e0c8b1004b0704012823703ee1e340ad83ba846f00940fb8237028e1e342d3849f092a1cfc5d74237802e3d9401241f7804a12bc0fb875502b647fc44e41f7804a056c44e8f65002d00961e0802505161fcc1b7937d0e1607dc11b817705c625da11bd471009e2e220fbc017004a0a2c3f986990e6616f40b1897724da4adc2bc857508b604ec2bb840301ce21da027c5490e7a1d8443e8885113620e4421884528ce12243814025804a169c027884d1136127c41d40258b7a1e5c3f980170b4e0a2c042869906de4df400e8189004a05dc0278de720a602dc2dc811910a21ea42a481f6809f048c24f8bd8804b152400e91bb0e16005c2de8501009e442c2aa8acd063a1cf401281ff05023c220fbc70b03124f1c0b3c19b05020e3418d8577006e0cec0ec40f183ce0e34497839904fa079c1c6892f08f606a44d283bd0449010613e8364802f01040ad81670082005c078849f03822d020b3c5a703ee1fcc14580f10082005c0af816726f2203c4218123095608dc171849f165508de24f8b3883ef) (ReplayFast.packedGroup 6 0x46ac7dc81b512c9079606292990dc6059c0d6826906a248b42a141db8b6250b20d6c4970b0503162d0898b0e161a6c13180e9009e04ec425822702ea0dec387853505220acc3f7889b2162160a026c5a9110a169c2a480ab009a1a6c45f80c5000a06b40b182630d3622fc2d080ab029a212c02c946906a209a440388090e42226c148873f22e6159c1b641ad84c62104353814d861a079c1c889050c262322062c0c501bb001432d871f248612ba062c1630d3622fc38580c501d24a6406e816706f20e5c403835105220aec0ba830d029905460af809705cd053692185690a850376213809b0b4221140b180ab0e1e51c40af805907221f22062c2a5064a1a6c45f870b00aa016413e804f1c9501561bc839704720d4440388ef11360a3c48288290b0d01362d4888500aa058c2a486ef000a062437a8325009a025c3a78ead1e6a17d40668d7103723b7c02b8f39048a3dd420389551e4901362a4811f000a0c9438586f504c602ac3b385b9018a109c06e8533009a156c26f84e90116054400380370146086c0a68675108622020a8c4270dde022c08f870b0dea098c05580a90f920cdc22c8341072245ec0fb850b12561cdc4408058809b109c2dc8005023e1bd41b785a1009a010c0d6404d800a153c2898533084e0dbc2d0876702a2002401b80a30892117c026415184c6054404e87c9072220da0a8c0050ffa0c9438580a928920224863834d0722059c39f88810ec233e42df865b0a6a265c43f40dd884e16e42a48189023e1bd41b785a10ece03742038c73035a15ac8db84050ffa144c3e587790dde0a04863850b02ce07946fb834d02a20fec39f8f1f063a395a0d6c767035a516c47384bd08f106b63b382e3070103761b7876701ba14342b784ee81bb15ac41d87fd07f2210c79740c5800a0c9408f86f506de16843b3813b01ba031429981ad07f241cc38e864b1f5e43149b4863d0192213a0d6c0dd0b720dbc2d08767035a00dc35d81db236e431432590950a55076e35d84f30cee425429441ada516113c86284f30f96407a062c11f01ba001409d85b9064a062437a836f0b4202ac3b383330e6e192c14a85132376031427f86e11032011c0d693730a2e11220d6c1ad03b520663b386bb212a03ec298890f08621a6424046e1806e10e435d88b8818b03143e5803701f5192e2dc84b709da25a42bf852b02e60544248c09106990cce05583330e3a13b479780c51f5e43149b4863d0dc244247958edd1e42101c24843338ffa03246e340598b0602cc29a405582c601540678058822f1c3c137863480b3001404b874f064a3bc202ac54901561a342dc80050312016402a800710310156002818906de0c9c2a48055064a39bc08b934702764df472581271abe019403f806703ae473432690c4822f03246d540558a02152419283c71d1e0ccc73780731fd6020c0df80551dca1864203864b1dd101660c483270a02152408b883f064a0f1c747833300e63fac04181bf1dca18642038ee900b2192a41fc189103300dc192833386660f1a346c5b90ece0e444d79373022e044400285a106de0624192868d0f9200dc0ef84d30caa08842f084bd0afe117c34c937d0a1646e2346c36f0ece07b48e2834d218e20621e3c1d503ae00dc1e345a9910a1c1c34680050c720d442d485b1107e1a32442c5a70a921e340ad84aa8fdb056c3534691815e02c42a145a7828e058c2a4878d23fe1c1a2a4c5490fda136c8ff86908a93136c0b184db0d22169c7b285488b4f02d42d3487b8196378243ac27d1fbd143e03f808102e6100c287483798fe029c002826310ea16fc41b853490eb0b041cf8807113620a42a184af2642161a414d0b124861c82413c1ed238a024c12b8fb11f662732273c82709ce20a46bc42119cc63a5a0fec1fd042121c6438812d025234ea438cd93025634e2313c6272245005677380151c95215e8d88d6690ab1f3c0238f7090a307640ef82ff2441213e6dd8da91b72370ca048dbe909b153432e830721f91b6e32d868d0db6253c387484b86f20e0c29a484586d64b921bdc26906a251a4390837b1011210e39f871090830f7c134865a8dc71a0413485608d3f1a7c371483b90763c6c2148f1c9077107420f8f2690730c949c2475f800a196a01dc03b1dd51b5633686d50ebe22fa41bcf790b0520ce18f8cea9053209c2098d7c904f139c21484111af5139e216842b09cd140e2818f248cd319a420f89c88f4b40d416d860d0f49206e30886b88cd319a421084091af519a66bb84151e7d1386321801d803a026219ac6690afd042e0858bd502c21382085c81b183e042c19a8b36821713847ea881b183e1064085820705522e8a40dc4e11faa16d440d84b709c215342db886d23fe48f459b8ba3100e02ec9cd8ae49037138460c881b1746057453d85b500f6209c103407b86f2151c075835126f21c6486e828911f207d4405873b00f61ea4a1b8764904f13840ae8a7b0b6a21b41548b36903713848ff8fd4902b1cf4a1646bb896e12fc07d42f78e2e0d5448388eb05ee2022172c1bf05c9147e28f86bb0afd203e39b87f38d623fd23f2c379224a22bc45347e18b6a0e1494a814a8fb71c5c38a8ab28faf030c25747d5993a150a2f6c5e11bee17b23e2c40f0afd1eee6aa8e77025a390a084c105021229423d7c349004e)) (q (ReplayFast.packedGroup 6 0x1e2c03d414382ca050c16281ad0186052c56b41ad84760b140d68a0c82970de4919880711363d9c13885b526564c2492c814b21c6463c59582b501f1050e0a1823b14e2030c600414380f6057413580f904ea4dd4403889b1ece0d547d486d306f2299c2da88f724b2052c871918f02860ad605582af81fa203a135c3551f5208ec96d8a668477057403d416586f201ec13a8165073e201c44d912502ba299a0b2d1ff01f2059413584a9165105969cd85b506f20e34154819b0476201c7b3889b233e052c8718347261501ee1bc83950bca0d44a34880711364f4c77e82af0d7e16e4253807b216216c408c9053092a1e140b282dd0e6e4732159c0b5094d0abe1ca8005093a0c941a887991dfa4de435f880711360abc35e838f0232129c2d888e3216250b435884950e6e066c14093c8855f3d9c2da927d05a21252148c2a50bca0de41aa839b100e3e742ca836700060e540af85b7052229a407b854d096e22d2148cf67072a078c13ed20501622fe2122c73f269e462443f855d250108ee8f2937906a62ab211ccc9d0baa2fea10dd1ff01f107be07b883283c716d41c28f6711364ccc3c2946b037b03f439b890d02bd06de24e820715fe2ab43c580f0835b09c4533419390e236520a7c1030b0d050e5988b2f1442247459541118b5a205207cc0f9170a058438840f986f204445cd80f9148a241c4038f6724d22e52088c7110f162e6413a8379073e201c44d9125172903e60ae871081bb2e148ff8a5480df06ec07c81bd05fa01bc11c8feb036e06c40c9844f02860d243b3833f0afa0d2c3b5840f0c1a0f4c1eb83db0c22197c06e811d204e06b206ec111066e223c1e780930d621b1c09d86d302ba056c16d804d01ba1b6c47184af113216720a1c2fd00de078c7f2814f037a06ec0c9844d01f21474291844f028611e41d787510649050e0de81bb0326113407c81e305fa01bc08e90271fca053c2918239036206dc7f5814300321654a3992fd067207ba0a1c1432892050497e862b26cd078e0ae814f85fa06f40dd8193089a03e428e8523089e01bc11c8feb029e0f5423c81e302220cdc1e782d683c70bf40db806f023a409c052414f837a06ec0c9844d01f20bf40378239036e3fac0f1844d0a3a148c0a7821b014907be22f866503dd086e6398143223e0cda0f1c2fd00de3f9c08e902702c60e9ca13834d03ce06b6a2480a4832706ec0de81e31fda0bf40378239036203e40c980fd035a1cd408e821b00321cdc11d8161064a4314264423b8d7a1c442da913b209106b617e819301fa056c0ae8005035908e60dd80f9037a0bf403781932516190431f84e7043616e429384b7075e057425386750e06179444c83511f52013210dc0fd023a038c29385a30b6e1af438890490f861fe442182ec83c73fb427341ad8e2219d415b849c81f314840de82fd032603f40d681bb089a078c07c86be83c70bf40ae812081f303e438841ad837a06ec273418b9f0218440b884ef08b20f920b5c597081e026413f84ef1eb505260c5814902d5062e1ac81490a6a212c9bc8efd1f3a20242af86cf1ede16e47de85430aba48b4a1687210e6e046449c849b092905260ad872923fe1c843b687930d2205220b5c7290a6a4de44038f670fa90526394800507be0e1490287c11ece3dbc40394690a6a1e3439387290d22052439b90d082933ef42c685610aba160485586cf06b21c5c3b88729029203f406092050cda1f047b387f1100e255c29a83b1070e0c8418a8e0f051e0d1c157887903fe1d120a4c5610e521c5c1ac82a50eda0bdc0a485350f821f0c1d8836106421fc43dc90d9092a0f440608e1d1c4a383c48082b51bf603a49d292990bda05120a8c73f06fe0a4444d87f726421fec3c182e90e520ec40f09196829b1d040b58dd8822f01b440b41078b6a23aa06ec35506b616fa05cc73f0dcd01ee2538675245a1c4202ac6910e5202cc25a404f8bf6099c394404d8b5222142d38549009a013c2d0807b13161c2c0b180b9073e001440683250f62037402a80e9084e025406c8127050e383c0a78e6e817316844c5870f0e7e02e413e8391000a0c948b890c51de102e6387873f0a6a160c0d6823b050e041c340407b8a9201ec3af870f0b7e045c29a82810171045e387873f03c608ec2c1407b81ba058c00282c10a920de41cb88090fe20c9403d8291022e05443f4814d0dfe125c2ce414d8b720a441cb880d0f6220243f885a10ece12dc0a6857f03161c2c1d180e9084e025406c807d03cb4e3424f414d8b421d9c2dc84b70a9e15fc0a68095084e03a4477870b031722fc08f86872756383a0a6c397101a1ec406c814d11de1c2c45f811f119d053603b80e9025a049c2138e1f079a1eea08bc379072e20343d888070fee0dbc9be870b047203a4213809501b2049c39f8f8280f70014160854927da1dec2c385b109361c4424b871300f60b8c373404f8b5222142d38549009e045c1938005018a098c05c826f058248b42f340b9852200140c486a30b0651c42d8815f0d1a02e41bf873f064a1e1419583c6818b196c1378672809f1684131898b0e16058c06281e50fba013c1c8814d031612bc8b883cd064a196c38f85b1218a0de439f91891cfa04a472b41e5800a2102062c2a50b42262c1318767018a109c0f2830d072224140a682a302ae) (q (ReplayFast.packedGroup 6 0x143b3842702e613cc07784e309d61adc45f811f23ba062434386f10dd6037c08c824102a602942bf8677012242a418484e081bf22fc33686b7084e03a42d080050ece03940ab91c510960c9c06f40e58afe023c0ac40df8aea16e40ab809302ee1e2405281e10a7e125c03b813519b63c1c25785e704161eda05fc0130c760dbc2d08767002202fc21384f309c625ac45f811f0d0e117c2bf815700fe029205fc76d0da6013408a80070c764d1c07986b70d4213a41f2832d00cb1adc385884b003b06dc0bb40138eda1b4c026838f06de1684002937d003a46ec2898065052a04542139299002602fc47381710e0224bc18d819d1bed02fe34c94208027045400380130a260e3c1b7857508e621dc0ac926b00da0184497873109a601d6224866900f50196002836f26fa00748dd876d0da601341c7876700ca15e42ba845b01ca442c03a842701be400c06d829d02b20c6c12480be80eb028c285840300e9039600e806508b61db4369804d071e00148298119017e03944d0850a81cb0dbc9be851323761a643b686d3009a1d9c21380df053a400c124831b02e2120206fc4270d3224ea032c69906de4df42d080050ece01942dc92fd209a142c880873080cb00141b7937d0a2646ec3b686d3009a442c1b7937d071e16843b3888300ca05642bf904d0986037c072842725320d3418d82491bed01962b980650a1601d609d8f5e80cb1a648b0401d8d321db4369804d0b421ccc00e8115021e100c285883c803b03e4399836f26fa1c7434c876d0da601343b3801d0e96403431e806500ea01840b5926d00f61564205815709dd05ae07c869906de4df40b5813b09e613b495b81a9881601ea0b5c5790b42109c23989b709ed01d60ab816b0af2023c05f8173004615dc073406586de4df438e80f90e9618f480690bf0e661a643b686d3009a0e3c3b381590aea49b403d921b0ab2019404184e680cb156403d863d0c7e05dc0088075135e019470f8f2b1dba3c8411e83ed0a85019617a81cd038e17dc0f8401d81f205dc399869908c21db4369804d071e0b7c002801d02b215d4936807b2436156403e81a900ca455c1fe8521222e18cc6a68d7f1afa18646ae8d810cb217bc341823d255a21aa032c76d0da601342638065062e0c6c0e6834713022124193881e83530ffc04184c6803b0dbc9be87230e661c7434c838f0b421d9c0fb8157003a06a40478087133d06a605f8399035105ae93684df09de01ec1ff808308150076391871d003a11640b541f786de4df4391869900d60c6c1a381f7003a3d1c22c86ed0dde4dbc4248049247507de035806d0c9a190c3778849031248ea07cc36f26fa1db4369804d0ece414c08c85b9096e082417180f908b213fc0fb842711a61d248d4850a83cb12dc91c859b0b7203cc1c7811920a614c42bf8991037b023c1df41b78b5a1cf429f918882db16bc0b641ad86ce271a0d0c3a507520d320a5c1fd0bf5050e1bf89ba81f3046482988e9122a4f62010c53f0e7a16b401040dd86fe091203dc07b02c201ec0ad86bd01ba0acc24a40dd80f6056c35e821b00f6056c7b286bc815b167c12f91c7236501ee03d867502ba01ec5e081430f8e229452a8385015a443c0bb40ad80f62f0433a80ad01ba2b1c0ae8a5502861f1c452916d1792021405a8b1881bb01ec33a85b7178202b407c8bc90f16000c0a58bc302ba15341048a5508b6037405890d10e6e19747f18969128e3ff442a81f90cdd052e03d867501f22f243c58bcb17824e244468f6702ba050e03d8c9d14a903e603d8bc10cea05747be40ad80f602b45e08497177d02b60b081e480f701ec0d080ad21c6434445380b10f5a02ec56b40ad847601ec0d08379141a299c8cd923280f706841bc823b00f6283453392330b62201c44d80ad1d4603e2056c379047601ec53385b1035a06845069233100e226c3c386b109aa28840a18a6f0e6e0e3405693e30502066c8c1834703da123c18d40ad828646bc537407b80f61cdc0d6814b03423e5c0a18379026e16d447b81b706621c34456880710122cac7b3889b04724b6c90293330f0e16dc07c80ab015a03f435886231f5a0a0c4868fed17f214c4259881c836f06b447b814b03423e5c56b8a9d193a4b6c7b380f9100e4dd41318600835b052c0d08f9706f201ec56e826f073a201c7b38c0125d2057453841a18342052c11d8a71035a2db400181b71662201410d41b78296068411d841b14e106860db807b034205741aa81ad02862dac51980850b6a204457f41b780f6057442e82908343000c1bc807b036e05fc0de80f902ba201414b831f10664c9487580ed01ee1c2c13593011f3622341318269049a28840d0891284d7162c2c68bf2837b06dc738880711363ae411d8290836f01ec1aa81ad036e06f407c41b7835a07cc0a1807b02ba06dc47b8a32837b4b6c0ae8a32835b08ec0a5837928d2201c7b38537047622640d681bd1442135453341bd847622640d6814314de0de4a3488091ede02149df8a64835b0de4a3488071ece0d4403d827d06f251a4403889b072a16d420c90e3037a23aa0b2c3950222057a0a5c07b028605940a5815d14dd05960b2807b06a20d4c3b381430b6a47fc43680f90f162b6c1038805165d05960a1823b029629bc2da91ff102203e45978bff028622b49cd8ada8297) (ReplayFast.packedGroup 6 0x14c0d083eb00ea3a4411c8e970a0201fc0408247042220847e7802f1b3a021c01187a30065084630f83370666000424b84a111f500ce25f823903423a5c30f83eb0be620844118fcf10d20dcc10886df09523a6482780331c8a036c8f98530848f068474b861f0be608e46fc85cb229a2084411813b1f9e21a47228373006612a482740539d1e08e421f8d5908620684029854f060a0c640ec8253048e214417e831f1cca049c7228047203e1aec3d18530863335640668df8860b08e421f8d5903423a5c2a78e630a921bdc93882e981a63672029c239087e35642188e9303423a5c2aa84eb09d2391474e81270be239946ac80531d2e07640668f7505fa37e41238e9a847308e40d08e9705a2356211cc1a11d2e0bdc1748e911d26418418c8e9d0eae3a7a0d0ce8f0342074c6ac41a18b8e08e474982ed0c9e0e2c21e8e910056014c2a480cd095212840028df903420cd44108fcf06760d742fc85fd098a3a648788e9c83430df431486250c5a3a7c74d8e8304a6091c3cc86c9060a199c0d0438b84723a4c32a82ec859b04ec16642399576399421b840104710b360938e448473356418681271d22437c722420584720e2c0858275073e201c11c838b0216226c1028ade84732b841bc85d30a8e3e74573839d10a62abc11c88071ece05741668a0e8473174c1cf823902ba283c8ff82a915790e762e9839d114a229c3e387ad073e032c0ae9205141d0e762e9878b15be0814085438b8ba61e2c1c5439783c6201a1c5c97d0ba60de41ca839b100e078c0ae8a0e8703175c1c08f210a123cba1c0c5050a050dee37c823702c2296a11bc331151a09d411b839e86630e0414086f9066229d43c58a8f06aa0dec1cf8807113648d45448a7f11c6490c2d886b1149645cc1c6819b235e19f439b93e3068e07b44a3831a87031be43c5838086f709bc1348a13010a289a198c6f908c20cc413782691426289c3c580f1151e292c1aa922d14fd0cc61bc839f10123dbc1bd8a8f066216343ce8fbd14263e6c3368a390e160e2a1c0ca8f144e135453f437b8f161be211bc807113608da0b8c7d302e21c6a1bac6fd139d05c631b8170800f16dc00390fc86e7101c324436d880e0f221b2c40722410d7620383ca8677101c82d4337880e0fca19ac40720f10cce20383ee865b101c258407b884601ea195c4a300f50c7624d807a862b152c03d4313895a01ea186c42100f50bde20f807a85eb10ac03d42ed882a01ea174c41300f50b9e208807a85c7102403d42d1885a01ea0fbc42900f506de0db81f682933fe40a442119d9e0842162c34b0f790b061c48564857b16dc42641e58b32079202bc0570c4d0aee37484568333066400242b7867e1eba0acc15928990ad61ec894285671a941ae429d8b6a0b420cac08f03290a3647b828c8317103c23b40078b1e16dc48684b71ee218f427b8ffd000e062a148c41d00f50a2e2a2807a8507022403a85510a9a0f820f9c1f3137e07f2077c0ef0f3105461bf873f11364bfc0a84143828615742b3877302a222320c7c18f0afd01f603e807a84e34a14192423b82de1d1c8268fe308b6251a0e1c28b0676357a0d7cfed086206c432081c3035e09c411d83cd051604ec9f7423b84e202547f68431036219040e181af050608ec6af428381ae3b9c0958e6e84fb033c6a24271836219040e181af048b09141b2426ba7de091606b942484773fb421881b10c82070c145823b1a7d08f609d81f0847704ec1e681f0847309bc54f42299a9e033c6a1421ba0d24de2105cde1025237b20fcc5790a36147418d41f79e621b7477441f18f7622f4094812b1aa1079638e84b883730dd4227807a836f1b9436c8eec82d7421c40d83e482b3164c00241578af212fc4bf802282a702d42f341498a42447412b413982921c9a08fc37703e904563c087830b620de452c410f8d2a09fc20793ca81eb11b413f40ef8da6013406fc76d0f2d02fe0ae815b0137004c3cb4091819e03546c54089889a139c03d40658ce63bf42df40598eda1b4c026842701ea03bc0748013005200740028059117e047c3438065079e2602032c347071e212c193926b02b24dcc05285a302ee1e2403b853f08d204d40dd87b50636226c39b878480b30d1c3b686d3009a0e3c21380f501de16840098029003a1d9c38e872309da139403285b902ae05dc02c86f5011214840dc807481130c4418d81cd221618f403a405980b20af41104059864e14fc709923500b1019643b80e5066900763b686d3009a0dbc2d0876701e61adc34d884b0e16019421384e501121ef42dc801c81130a1c11440658d421db4369804d01e60dbc2d087670136019429e905303ca04ec036806104ca472c03d807d10ad00a6009876d0da6013431d80bf0122037c014809b0a7900a600980bf0122037c021863b0eda1b4c026838f06de16840028189211e02a4a24815926e6022409d857302ee24bc01488bf023e13e43789087062610fc8e4402986de1db4369804d125e18ec30884e900521db4369804d06de1d9c88590a106e60c9c29f923500b2387a014c029064e14fc39e923500b238da07cc53f103d037e021863b0eda1b4c026838f06de00143b3810f0232100c25d808b011206241a683090272037c0a984ee81bf047c1e34091817e004c31d876d0da601341c7836f0b42))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6406f80d9012a026c49c87970ece0dbc02c90a081371e6404d80be8203037c2cd9053015604642dc84b7071e1d4c072810101b2025410880e90341084608c81350a660c54474850f07ee05cc6a8410180ee01f42a788e9076a07c206fc15b0f32056c0b180050202037c31c801304210a3e3cb801305c104060b1809b05c2058c17180eb06a20b74002810104c609bc3cb828f01e6066c0c482d706f2151c10d93a303e90a3e16e810102c61e5c13182e301d60d441c7800510960c9c48881110e32151c0af87a10436414c4c881750c8a48ec4924101873e202c3dc816305c603ac16e838f02021e5c2dc839f10161ea43dc88090fe203ac3b38013005216841b787e90a8e158c14781350c8a063c03b80750a2206e2080c1630202155409a879700ee01f40148fc885c7037c0b186c10b3a004c24b86fe85bb1b4c02682dd05c61b4c02682dd06b2253c916859c85c7226437342dd8da601343b680050db50b5e2de87190ce50b4675e941111e9063e0fd818e851736ac0648e0e846b0cf419c81d9046a07720ffc59110790566189815883a7155c4af8f9d12a608da0e8d0811ffe1212015c2d10ca2194c01581598656042a015c65105a2152430386050ca6173c18e802b02b244bc1fe87cf18520a2c03e81fe82b300ac303865105a21524329815903a6073c0e882e51acd074e77982e703a507fe2e38d7483a7171c77a41598056194c1688651063a180c30385490902182406780d702b2074c57781ff1ab6422c6fe41d38c06181c053848082b33d0417385c71e8900ae30186070ca20b442a48653063a120430485cf05220c34171802b019e05640e982d7225e171c7a5415982b244bc16e8d4683a707fc0538aee82b3171c75d402b8ca60b8c18686030c0e194416886050b9e074c186831d0a9244bc1fe87cf185205640e785c7005505660ac82070e3235ba0acc159186e1c546b741d383a6073c0e88d6883a7358c0e98ee485cb0bb417a85c71e790b5e148830d0b8e35fa102c20515910b463298312859b479432388070aba496a028c1b900a21202165c54717b10a9e153830d05ee35b2153cd6705a23c72028cfd10cc20142107c5c7037107f6331809283f712442bf41518e7a1a12015c02b1dea0c346b2414f80fa04ca056c49902c615240a8814f000a0ec405687d70d4d02b62a481fb1eca02b20fdc549000a06241d78197015a04dc1c2820104e60d5c0008eeb03fa07ec09d8e4b054e1fac44f86d7231d08068ff8634832f065c38f4151893208042a4414f8932058c2a482010a920ec41c481e71a4242bc358847f059a49bc061939b029d052e35480050d4e050c123804c82871cfc38b8359028502b61d785fb04e60b2c2558679015a1c5c78740ad8bf60b2c255867906ae1c2c3b888950fbe02b404a820f02a102b616682a506c202b40a542cb854a0b2c0c4814a859717ec1658150859b12a435941518bf609cc1d88eeb0e520ec42fd8357054a19e433d84ab0d660d8c47e870b02a2463416641518d520dfc0a8873f10fa0bac36a8782859b0e240cd87bf1c0e075430290e505c90b2e7bc84b481bb151c06e4247894212d211cc55307a2109422281b900ce020428580232096023c16b422d8ef225c210bc3392209084625784970cd5082602a80c1037b0ebc70741a1884e1e5a0cbd1ff0d4d055625b82c4827313bc9ff412b81c64cea08bc0cf022e04ac28385091c5904ae6f88dee822f38c471b85051be901ee043807a817f0cac18e872480f702fc05e405d8cfe0ce443a405b8186179a02bc58f096e43f40de857e80a704e41ef402f8256365a015c2f505223582000c02b1ab2000474a812d1c8a04ec174402b80563a3c017805308823a5c0008e9500ae0c043ad8e9e80af00bc029802b05be3a3c21a8e9308823a5c30f80011d2a399484288250fb206ec8708e82805700bc02984351d26000474a805b1c8a04a473284411d2e187c01588250fb23a3c0378e8300be1d743ad8e9d1d3e425c74d819700ae08bc4308df880b73a3c017805308823a5c0008e950eba1d6c74e90f71d3d014e01780011d2a3a44029843b1d2e17cc3ae875b1d1e3a7474f913303763994741862100b604a472280390596314c74c84670dbe0dcc432886310ce3f3c7bf882f06da1cbc0cb832d098a0b7c11780b301f60c946fc815b27c100ae015802f06660cdc245848900be37e474d8e8304a6402a029c001005e111c747402f80023a5401782e71d2500ce2db8208805f44bc03380011d2a18cc74b807b221a3a42015c0010a7e3a52000c5c71d1e014c748823900023a4c21c8d590056068474b85f3006621947e7802f06ca36742628239087235641668e650a2e1552019c03300023a4c0d08e9700a63a442f9823900ba3a7c28a81171cc63a6c30d837280bb068474b80531d2217cc11c861d06e61d5c36986df1d3a3f6474c4033847200047498439063100060298e9103420fac03a8033045a01840d08e970c3e17cc11c80810422091c43288631f9e3dfc0178d9d010e008c0008f751d364ea42f5822f032e3a0a000c02f1b3a0df4000805d00be16ac8278e651d063a6423080e1216e0dac10b8309069a0554090424783423a5c30f85f304720dcc250833500be3a0c0dd8e8e8423187c2f9882110463f3c434837309521554262836c8067) (ReplayFast.packedGroup 6 0xbc192804d0c66013a026c04d001a00bc23f805500d2211c13c832500ae0b640e14057800a1d9c2ca85b707ee015c035c94d121e2492034c20f0009015e00285b70ece165435084b703ca472c2bf809908ba05ca027c27903b90136002800d005e0c9423f878b009a013c3bb82a6809f01341928633054d0136002836b0c7648e40b5400d800a013c338838d03ce115423f836b125e4e64423827b04f21a4c006804d129a18ec49285c701320184036862f00a501360028671108e09ec9cc847f04f20dac3c5876703ce0e34497804d0292411418b806b00d20dac02b406b839218bc2ec405780c2015c91d406986d609340e481c700af001403a847b02d50036002836b00d2090426e8925001a0af202ac5c70009014e22581a8809f00bc07880850f29013600285b70a9a015a017c161000900860158656803b151c268401b86aa041a009c1d900e60222002c00500d6013435380210e2e00bc00d801d00aa013c1c480130762066c19080971dde033c02940978f7e063470340539c4a35bc06a90e51b890136017801d1eca013a010c01d009e00bc7b28020803b01ac00e814b005d007600e86d3009a00bc1ca806b012e1f8c002819700a60e1493487c30f521f047b780b100260ec438b80cb21a218d40b38f7320a242ac358866d01721bdc1d7864503e61d9409d8f530629014e0358005095e014c065858680a701ac25a804f1eca00ba027c02f02b6013c01783b10411008600e86d3009a0b7c02a8020809f014c009802f02b6013a029c14701821a44002802f076201541d780530136099c707409b8026054a02ac017005d004e017809b002600741c383b101de0c8402a80a7024e029202ac09b003a00bc1d88013064203bc0828055041a02fc99180d702ed049e1e092990bee4ef40d98347062225bc4484105870e0d7c9cc81e7085e1b1449786ca81df00bc04d8013002e00742e6812c81af23544d1809181220a2a04bc02f0a021dfc09080970e9e26d204dc0d7003a1b4c026802f000a01ac0cb83590eda0ec494c85f7010a4ef4074817500a6078404d82ad026e050a04dc09b0d51035e0b3800500d6065c065c01d0da6013401791ff028501ae0ad802f82c6004c07740218956004c383401d89b6058c00b87928037058401780170036056c00e806b024e041400284ab0bf61fb41ad8717004101ae03583b101960c84017807702b614640e140cb81ae056c0b0802f02421dfc158401d875e0a1403e807702b6007432a805b83861cb4122401d850a01dc02d8127048a025406b801c80b700bc0ad805b024201ae06b82b080b70584002828502c2005c2a4802f00ee070c12280a701e2014c42f826d1cdd00be017805b0a9e01f202dc161000a005c357879f075e0ec406b8eee808b01b47ff402f82c200141d8807d019600bc03b815b064201ac0a2805b226e07540ee80452339016e19083b100ee016c08d826b2122423c0cd9088828b01dc01780cb00fa05841d8800500d6005c0ad812d81e20302035c32102b601ac05380c108660b02035c59f06c2056c190812d11a6051428580a300d6468c4c7412d864204b40228049233a4f9c4c781d0825b0c8489b81d4805f0ec4017405b80ee0ebc0f8402f80b61f44096813b01a6035c0178dae825b01dc06b800e81a3033406b8dde81970ec403b83af0196221c09d88ca81970ebc1d880cb027604b2065c0770356032c068412d80ee04b443d93ee80b701dc052846f0276016a056c07708de016e06680d7025a377a01dc27d1aa5005e0ad878f0f1a080411780ad002e1a9484c8548802f1e3c002818902b6080411780ad0cda0e241d880170f1a15242d08361075e016c2fd82730296066c0ea803b00c208cc3278ff1241d016e100878f0f1a15240db827300b506de1d8878f000a062400083af02b6080411780ad0ef219b400b878d0a9216841b08eef0bfe08440308233036e3b4c01d844108763b8c83d8ee4836f094c0df81b68423056c3c78201045e02b43bc83b1075e3bbc00281890002005c0ea8253049219f40cb82ab1c9604ec122420182b6030400b41bd908e0674011405b9eca080200bc78f0f1a15240ad8017045e02b4108815b048e056c02d8273076206f48ff8f650b0d06f605881bc80b7016c2fd4211a07a0eac3fa40178f1e1e340ad86cd0a92005c02a886e83ef023c0438fd0834312fc68b417984d209d45a8411985aa1714102410180563eda079c48307e212047f184590996345a072c54706f21c64144885304360f0c03b86450371037e1cb9378818b049c6cc40b782060c54099409b816a161a032c5f502f1016614881f71ded00a605b928e8027056c009401d9b5604ec72540138f320e3c02c8263018a004c193819b003a09bc03283510bce057c2d888e3023250b435887372791007604d801c8027026c009801d863a160a009c79901be01940af87970232004c014801c81371e6402c80c501be026c137826900ca057c2dc811912721cdc1a8942d0b62150c07985e6818b037c45980e50189019602c826f01be22cc3cc8efd00ca0396079884080b3016404dc28f0f3101663cc80df071e48d4002815f096e16e408c859b00b201dc03e86550a9e24e494581b911d200a41eb83f705f6103c072817280b348d40af839f101a1ec440587b90202414c05581190b72)) (q (ReplayFast.packedGroup 6 0x4dc1aa89071f3a201c7b3816901de481460680cf051905c60a2814b005e016c02b80cb94b229cc543837906aa16347ce839b066220247b78fbd260228dc38580ca829700bc0bb814b26ee015c52c414b82ee05140a594590f8e22948ba414b82ee217402d8057150d05160a58173028a30bc9bb8057150905160a5817302e2005c0a2815900ce015c54285b523fe21b43aa8b3f02ea30a407282a9040d05d600b80df11e2081a0b9c4a9029605cc02b8a7282e7052c0b88017028a09d42da932b11522ccc5ce85b506ee09d41cf82c3100e02ac7b3889b266645cc15787868297125c0a5417191e600bc0a2410982122ed40818a9282d701b40dc416792a614ba0b1c6610d5905867a694931e9a1d0c18b4127824e0bdc77a415d80e6018410a40f1932a03c207fc099073203fa08cc227023102be05880af1665056e52c84a114c1054e143812c82971284085414980723e8a0a2c145021612845e641458952125c5ef4143896e4f72096c1dd035e077a080c4fd25150086010810112c5049e02c8f00800b07dc00241178342001206fc0df000903ce0798004820f07fc002405180a20012082c171000903eea3c800481f308e400240f19a2e0012019c0330009001e003800481df078c00240d785060012065c7ff000902fe486800481731d44002409b8cba001204bc7cf0009020e7b8800480eb51cc00240738b6e0012036c54d000901a62a9800480cf154400240618b1e001202dc78b0009015e0ae800480a71e44002404f8b860012026c595000900e62c88004806f00144a381a08023086420b400d800a00342ca8847033606740088085006e16dc01c93690bc21da4026804f0a9a243c07d404f800a00340ce819b02ba004401b803926d201347f284bd033e431413c88471a2e013c12680fb035e1f3a027c005001a066c008803700724da43b485e10b6e02142ca890e809b00143b485e10b6e02141b5859528e6243c25d4039800a00dc2db8011010a00340ce819b108e0dac0ae8039009651cc25d84bf0a4e01340cf8279077a197c8d5925f1fd90136002836b28e612ec2db85950bc21da4487404b800a16dc7f280608073001401b80110f1600340ce884706d6153401c86af272e12ec07d9472806f0014008800d04f20dac0ae80370cfe06d40d881b300b500de002800d002243ec0ae819b02420674017836b097600dc02583250479012e0cd8121033e06cc9b383bd09820a8409d80e6806f00143c580370073067c13c83bd26ce06d447f83990ded00de26082a10e1239240734011800a00340ce82790336211c017836b03ce05741928039006e15e42bd834d049e24cc25f8010806f00140ae802f04f200340cd819f033a211c025874f061600dc90c854d0aa20f9c041804c806f0014006819b02ba00bc4238279033a067c02593690ed21d3c2db85e10b2a00dc2948fe5023a4a644874037801a066c3a7802f04f200e4192819d06d6149402b8795111200dc0d281b50371012e002832506d6012c0908fe5023a16dca399299009e149c02b80530f29015e0d7867721de077a029c0050ece4a642db85950ad62534487404f800a15342a890550a2e0f8c026c02100e9012e00280110b6e14ac2988551010622ea01cc005001a066c0178325033e067413c836b03ce05742ca834106920a8c18180392006012c0de84bb11be209c486808f0a4217040344039800a09e4423836b02ba51cc94c84bb05421d3400885b70a5624342a88053010600841534011809a057a006c00d005e0c9401c804f00ae195401780110f29015e006802f064a00e4027827900220dac0f38067133609647bb86f100ad019e002800d00aa00e4017832503e209e41b5947313360bba022c0050b6e165468b80450afd018635d852a80af04ec7d3403980aa00e2029d271206a4d9a01cc279000a00bc01c800d06d6057402b805326ce071c0348067102d014e02b800d002200bc1b58053034a029c15d939480a7015c423802f0072057c006805300c2133c8ab91f300d7045c07c4061800a071c02b802f007200340ae807f102e01a202bc005108e00e41b581e702ba096c12c90e5068a51cc11181c70396170c0028061017a3ac42678fff0b2a13c42bf84e5088a06141dc4039800a0034029836b03ce05742ca85b700ae00e435d85290a56019c025888904f2088c7d3802723e615fc7ff825a80af09e4002836b28e605742ca90e5253216dc006805303ce096c12b8f5506820d14444857f00ce2652029c00506d6079c0ae812102564cec13c85b701b6409ca39825b04ae0d148d54011800a00341b5815d0b2a1d9c23f801100a616dc13c8055006e04ac99d80630afe036ca3990811eaa096a01bc00508fe014c13c85b7006e015c4aa84cf0f35015e002803700fe01aca3c843507ea015a035c0050b6e1d9c2ca806a80a7001401783250f1605740af8279009b1d3c090873d1cfa3bc44e282750211004602a8005009a0034017832508fe0dac0ae859500d216dc029877d108e09e40ea806d00e6197425b86310e9a43140f288730d72047400882b280e700142db836b212a51cc10f88bf0ffa17a2036c0050b6e06840f890fd01f501a60af81210e9e0e02029c0050b6e1d9c2ca80530c761974a3c851f0022228a026c005001a00bc192878b009a43bc027404d801a) (q (ReplayFast.packedGroup 6 0x63c06d8f8c82af013c053896f065e05f2008c04f019601fc0408055009a016c008802702fe060c00985791fc64294986806f8af201540db806f014e06f2037c04f009a032c32a81eb00de006448791ad0cca1bda037c36b0976237c03a4013809e4bf44994011809e0dac065807f0102015402681d5049a006425f8117058a0fd411291ad0021003e0278055009a032c32a81f1011206e41fb812d001e0dac037814b03aa076400982ff05e2225c4d190c1056a004410080748297013c1b5806f0196195402a8089037204b41fb8053030206c430a8271134609940ab852a80df013c065865500aa02240dc812d00a6013428e806f03b24e2c138802705f2052c4a3400f809e032c32a8055011206e40968057009a003c28e806f03b2009c024820b0afe11cc0ee400f80b6003c4718d49285d003e02a81f7001e04ec05241f780a6281c0fb8f72841f0fa49ac82d0841b1abc1dc41f981961da40fc865e84170b241638083206905f602a80cb0caa1bdc0be86ab220d082602d80531ef22b4a100ce010f4a407a0eec0cb0caa077411a82c70646361a0ffc04f021e50720fdc4590d1205f208cc481023103ce143822a805b01840164039807203ca003c06d000d07e6033897883570e340d541f7828e257a0dac57b036907ce1408220807b00e42a0402b805600f2080c067020100de00c803683e3019c94541ef80ce24d20f3c6551d09079603391b683c719548e94029872200a20f0c4430195077e034842483ab0a1c2fb41d180d23aca0e5c06123b9072600d8a848387006c57741bf80362cfa0a1c06d028503ee03680fa837b1a7424041b780c213d20dac56d03f106be7ce8a7c835b3de400d41ab83360d9c496831f052e26f4979894682b3032c0ac41a99be638cc0948de2834b082c70f40ef81de03e41bd41a1a1a602e43574127824e36c20bac6f3025905ce2468e2681ff15e407f416d809a06b20b4d0b11445010e2be857908f2512402183b282cf020403f802282bb10d4096414f871a216a008c3bd0d2e1a2c00840db896e016c00c80db02263d4c01682b70a3d052e17981fa829317d40b4412f80362f7a093cdaf0eba36d2081c48d003503be39e8e8081cb3c1478987591e2900160028f6c813300e404c84590a81037e0648db2817f013c0a44003881e0f4c00140b381ca015c1bc946910161ee44048f6f100e226c1a8805300b603bc53e80b301be3ef438b905f02ee15743368fa522e61ac439b80bf01fa040c00d84d524be288a081c315029d03be7b38c9d0035039602b805300b61b4c4b68bd714ae1c5c05980df01de05dc3da887d111a414433680e5062a006c05a80b116363dcc358925e81cb0e142da91890eca1cdc39c861d0bde02fc07e926f0266196403e891710ca0dca06fc53f1dfa2f5c52b871702d902ce059805b00a62f3c60d805700360d4411b80b1059902ce02d82a5098a03ac38c85470d5e015472e805702763ac414a8dd1017a032471a40af815e02ca062c00f01aa0312068c0d10451032e18e801a80b3016409340719c42439484d404180e2022200dc05b00a6006c02b815f008201469bb8a5880834ddc0888355150d006e02a804100a2006c18a807d06f2037c1aa80ca81bf000c1cd81f5101603a43dc9255000d006e00d804080a3015c020805500b601446158173150d0146020835506f23e741cd8237100e47fc47b8ba7053a2ce2020c0530082015c029804f00aa296406f90e321a22294055895f0f8e4ccc07e90fd01ca0fdc02840e5862a0574140846e81bf013c02a8737218225a407e8051062a01f43f0405180a6016c5f091ff171212dc02a8175179a3acc235895a80830b2c5ec805714b247fc5c4805300ae29641c285b500b62f8438a89750da6462439c873b00a221f4446876521564cf49c48b5b0bde2b2c020895f1ee6052c230829880a329642da838523121cdc7b3889b266648148c780fd01561fcc4af401b80aa016c00d80df185603945bd8057150e47fc2da8baf10da014206fc01b0197016c0298057150e47fc2da80df175e21b45bd805185522d0200dc05706aa0de41cd880711363d9c7ce804f00aa006c07e80510206481491e90e3231e02ac25b87370d622e9c7fa816680a30de47ce801b01fa0d541cd88091ede201c44d804f00aa016c029837b21821cdc8b9855d0bc6032a00dc35506f20e6c40587b900aa016c029801b06f612dc06583d11d66110c074813b025e014207fc4bd01fd067e0268fca832f21d412e91c5067a064e054807482bb01b40ae407394b247fc5c4401f80e6007a0c6cfcf2635062603f8088830b0cbc1f4406b814a10d403540c590e2064c0628d40816729cc0598a2282fb00e4241417186f23e720b4c17d20220dca0a5c171028a052c017805b0b6a04dc03991ff02d22f345f08b8906561634033817505962f6438a8185247a200425984651b12118a0c2c145029600bc02d816917c205c45e691ff17120cac0ba8bd90e2a0b2c033858d028e0134418888d20864efc3b78acb16b6119c02084d90182257c0748e351c522114a2d417581de223482193bf159607bc5ad416982e205140a5802f00b647fc2da886d02d230545d78b4102ea30ac06f80ef16f6201c02080bb15e105d6195806702e747fc5d785b510da2d0407282a916f505a60b8802f070a) (ReplayFast.packedGroup 6 0x1b4c7268ed5006218840a4403d8196195402a81b9038e00f2023c055019619540678f008087032c32a80cf1c9d00f602a80cb0caa389c02a80cb0caa033c817402d8196195402a81b90102016c02983250d5e075c0c8830b0771007602980cb0caa45241ea83d302da06449ca40138196195407c927f0afa016c0298251049616ec19286af002645240484013849609443758055019619540dc84810366059c0a0861727260e62008c00f00aa032c32a86f704b600440dc81bb002618ac0484013801e096c065865500aa1bdc00881b9036606ec0408445033a26bc026805b03fe004c09d81410286065c1a0834505a6146c1064013809e032c32a8055002206e404091af135e015c02d85df00ba059c0b691f5097e1d34025819e8023013c4d7804d0c1a103c07a80110afe12dc25e83e924e207cc023833900e9004602d862b02c61294006400f8036013c00880cb0caa015400981b903ca003c35886f700ae013402d802d0286010c0ff91f52186007471081c700be00f41b382db11560d243a68f8500fd017e065865500aa111402686d3192638d47158e3b1bca146c71f915a807b016c029893f077622b4092803c8087004c01681430022032c32a8055037202040f2800f0d621bdc02b805b00a618ac03a80b9069e1abc9f3805f025601bc49f83bb115a00f649087db155100b600880cb0caa015400981b901020794202800f0d621bdc026813b005a07fc02f845b02da4f9a016c04f02760044065865500aa004c0dc8081001e1ac437b804d005a025c01e8eb10d7646b42bf848d18ca0354642403d809e004c0658655001e1ac437b8011005a025c09e805300ae04ec02a844503ca1014026805b01da103401e860f0086024c1a3834306964aa40c7851b063e12cc49881d300ff014c0458a070b6602d48ff807f08a62c2a045c0550196195470992871c2901fe02d8053140e04dc90280b523fe1f0458b881d161d01be70c80d51b21010e00880cb0caa015400981e5080a003c35886f700ae04ac063831f1c4100f6356816303f900b602d91f52186182c1e24011809e032c32a8055002606e4040844503ca101400786b10dee01340f3868b002207e44878525049a071c0b94013809e003c35880cb0caa1bdc30680570cda010c054803d009a016c00980f5005a10d4037857f096e49c4052406f8c1a18ac8d6816303d20f72016c04f001e1ac406586550dee183402b866d008602a407a803d01ae23d4041806f01f6026c86280db2151004e027800f0d62032c32a86f70c1a015c3368043015200f402a805b07ea25cc0098579220e18ac0c280b90059004e02780cb0caa07c403f805507ea25cc2ed800f0d621bdc30680570cda010c054804d00b604e40098e21011606ec97840a98196103c40983f51915010e02d80530196155c4af837906aa0e6c40481d31ede0f4438280ae807b013c0658655001e1ac437b860d00ae0154026813b008e04f401e804300de0fa4238810f07ea07c4070852d0e6e040c045c05308fa1224708406f809e1834026805b01960f4425b89b28087013c06586550dee183402681e7044605541f4403d8196195400786b10dee00f406d814a807b011c02a80cb0caa471c9f382c70151003e02a80cb0caa003c03f806f007a071c0458049008602e48e380a981523882021c04f004e013402192fd0afe142c25b90348153032c02a86550191022e007803d038e01bc065807f0102015c02a8655011602a4064c13b238e032484d40a980aa016c02980cb0caa050c058801d140e1abc15f82cf257a40ba045c0cb03ca02a409d808a8153038c36885d10cca199c0c8809302d9022e02780cb0caa015422281e5009a388c0d286d10a3a475a01ec04f00de032c007808100ae0154026805b0caa00f41fa843500be037c09d80a90286022c0ab86f721860074809851d0351055e02780df00de003c065803d07ea10d402980570276050c026805b27761b442e891d70e56147400e81571ee6281a0abc0551bd6384c0948dde803b015402980b10a5e281c00e40df809e003c065803d07ea01bc02b804d01be1b443b586650cce4bf4049816681bf014c07180df0162281a095c05b0aae47d402a80530af2058c2e481cb016214bc50385470e2a3c1a071cd8f01aa385a063c055023a0c2c7f1405f809e032c03f808100a60154026865503fe116c22c86d10dee09fc315823b02da20e201ec04f00de032c007807f0102140402a86550da61114070852901f614b408b8579097a083c285803d0c3218dc31f8ec1018e348c02f8337104621a42458e390bea0dca063ce2f1dfe031c6e540e1809e032c32a8055088a01fc040804d01c20f441e980e30226251c854823b0a16041c04c86eb12b9038e02780cb00fe020402b805500b6014c32a811d025624dc00c852703ae3a9c264832481c3032c32a8055088a01fc040805700a6083c04d90a9263e04747f28325289202e2037c04f0196003c03f808100ae014c026836b002201bc0ea824d01c6038408982c5072608940c786eb03f2204c21a8d1480df013c007801101fa0dac065807f010201dc02a804d00b6009c0bf8183002615e406d806f0d5e4e840f093dd031e03a41b88859270e228206dc04f009a032c040807f004e004c2bc817f038e00441b58055086a441c1838157206a)))) (q (q (ReplayFast.packedGroup 6 0xa1c000817700a6032c32a87750ede0ca43858dd9123e0c7c5214009800205dc029800f035a0016004805700090026004800102ee014c29f800b001f4ddc02b8a0a80170a04000805500a6032c32a86d300161d3c29d8f091e9e09dc3f387cd001e0a940bf80651d95003e000874f00aa014c1928f2e8017016c0bd40098036015c000817700b6014c0658655000a002453181c106b603ba004c0b100024c8c0bb4005800205dc0299377143d000602d805300020a1c14080050036002402b800f143e2a6c1c29269092e1f0458d8f6f00163d4458f400f80ae006c0028001050e014c05a8f791415002600d800500020a04143805b00a60824593400580ae00140008281050e098c02d801b043a28bc4688a1a800b013c1aa80010196001400d8057001224e439b81da80170004379801d0196077c2c240098036098c10e8008800b03f402b800104c60e7c403889b1ece1bcc065865506f2006c35a8009000a3e6c2c6800b24da077c1e8816b08b6059a005c28102d100260b8837a800b1c2c0008263073e006c40587b906aa020c07481db0eb204c2000c00100121f440278057000a12dc004800100aa032c07d893904620112002c0010196002c0078011086a015c00240138196195402a909b01aa090c0134011809e032c00780810002007400487d10156015402d80f1022e027c296802327fa18fc39b801100ae43441bd801300aa032c32a82430a8e3c1a009c0550196195406a8070802302ac00981c700a60c9403b801b0052483c1b8940d01d2434497b837b26be2282007c04f001e000400e8009001601ec3e8805300aa032c32a81f1011206e409681e300060f4c19280f501321bdc08383f127760a6c12a808d00460ae4073400f8016000400e800900f607ec3e8805500a6032c32a81e7037a121c07891fb04e2054a005c0010026013c000801500121f4400d801d00aa0134065865500161bac36286c304a603c4016800f061606e429580810af612fc48582030bba00440c3825f038e00aa005c00900021f4402980550196195437b800b07ea00640dc8175001e183493883250492093c20782b901890066065800b07ea195437b8001002a002402d8081086a006484791f521861d3400f8031006a01540658655006e3b6407281271df2222c78540378196195401b80d51ba900de02a875b01aa374201acf1701aa376a018c055019619540188035007e3c2201ac055019619543ac87571e0100c602a80cb0caa00c43ac875701aa3732018c0d500aa032c32a8dd70eba374a015c055019619541dc40279dde03546e2401f8196015432a81bb07710066027804d077a07e49e54015819619544a5830f0ded002600080090027015c060400f9126032a005c0550196195422282d101110026000801d0336003c047800b0012008a005c04f001e15e4228819b071a0004055805501961954005803702260fac1fa852b0036065439b874704fe1bdc35885b1105a1e02007c001003a003c00c80570179003e027819b071a000400e8055009a032c32a800900460f3c04381ed0036096435886eb0d8a00b42ee8107001e06e42228011004e071c2bf851b0a3a4682008c04f00a6013402d80cb0caa185c0eb81a1096e15fc01a84970409003e0008087020e006c05580cb0caa00ac81a81d7063e125c0598f730389002602a80cb0caa002404081b9202e0762000c04f003a015402680cb0caa003c0098001071a066c6c28347069607b42bf92fd036a25cc0114001809e003c4d780110dd6004c01686b100ae007402a804d01961954185801f037207fc0408031023a008c0f685df027624e4065865500aa06e400d805b00a600540e381bb064a095c15283710002125c7b9837b035e070200ac055034a033c00a4031809e032c32a8055003e06e4040804d0026003c4d781ff00221bac016830b00ae007400c84bf25fa14ac19f865f1fca064a00fc00f135e00443758013005a032c1e9804f001e26bc00886eb002600b430880cb07b600ac185801d00aa014c32a9035003e006425f84c90a4e0c940ae401f801e26bc00980110dd600b406583db00ae007402a801f023a008c21a85df027602b4237803b02520342016c04f009a03fc3e2402b809e013406583d7096e1f12009c04f001e00443618057003a01540268053019619542bc857d005a00ac009845f121e002408e80c70a5600c421a83e9025a041407b83248063013c02a85790056007402b800f00221b0c2be804d0026243c08e852b018e0dd43758f55005a0fac228801b0d62014c04b8031023200f42d980b10f56327201ec54706f500c6065865500aa06e40e380908057013c2be8579001e004436186eb00aa013402d80cb0caa06ac1c6819b1b0a085c1a381ed031e03e4357816f07320f4c30b802b0372071c4a38160805b013c2be8579001e01540658655088a441c294802d035609ec02490a8805b013c2be800f00221b0c4d78057003a01540268013121e007a00ec055019619541fb81888027032c32a800f01f249fc042857908a2004437586b10036015c02a8013003a06e4222848100ee02040b383eb027600b4152857101ce03f4292803d000216c4018837b092620ac3dc8547026500c62d984748003006c058837b019e032c32a80010062010c02384cd1ded00c62a380550196) (ReplayFast.packedGroup 5 0x2c40019335001a006a001c007094200f418e80b11ee64cd4109801b100e004400f8025071a001c058932302ee019c86887371ee61ac4154819b002e098412d8fad227207340e781130005007e1cf802d12ae0aa400a4017828e4f8c813800500124204462400d800e02c47b9800d004a0104007400d800e32747b3880701624c8c0bb90d10e6e030c1cf890712ae098c00a8017001a05fc9a68832802f4e6c01a400d852e098c1db8803063e068c89c9102800f011c0038017001a4ddc0bb400d803e00340e18acb04ea33448ff85b50586201c55f80ab1ece226c9999173055e463a006c767001e11fc00688f1014200840a385b523fe01cc5d38b9d04ea334418985890586201c033803101563d9c44d802708a24ccc8b984bf126603f439b92e6804347fc00d401f828e16d400f812f005204fc0df401fa3fe16d49958b1d161a33444038f6711364ccc8b980fd0e6e0c4c0028067004e14b47f184bf097a0fd400f803c800f00bc0238049007201f418a8767028e012c1a9826f0176201c406880b023e1ec43dc80e9026602dc21380fd012a01540108007062603642868029003600f402c81b9039a08fa025c04900720c4c0974049828e05dc69780508073012401e812f028e01cc9958b1d071a0e142da80670ece00240d5819b05962f645ad80eb0e321bec8c480fd0e6e0c6c0a78fe30a5a001414f83f5003f019c00f869f0a1600e2024c067007a02ec403889b1ece16d4013933322e612fc25e80fd0e6e14b41fa83f70d3e142c1f84047805e0042020c7670021000e02081b9011207c41ea851d000602fc011404180c60102021c04f12310006000810880430004010403f8002056a01ec001028900ee0008150804b00040124037809e0e8201ac00102f100ce00085a48063013c400402d80022562015c001129100a600088e4804f013c91e401f809e0eb200ec04f0a55006e00087548033000453040158002081a009c001021500460008794801f2014006400b800205fc25281ef11da04eca06818a80130f443b38d3d03de269c019400580ce046c9734001800a00041aa80088003002c002800102ee016c77e937700ae2902005c00506f200040bb85ad0a7e044491a873d26ee4624194834f04c61c2c669800b063e22ac09d80128017016c02b8a52801300040b24005800205dc02d8053000a4ddc02b8a62800b0024143800102ee01540658655000a1a741e0805703c20dac053929913ae173407981bd212a01aa002c00906d6015c002800102ee014c994838326ee1e9c44f88a114ae28c47b787f90f5216340bf800b0cda4bd409d8833029a290a005c0570012)) (q (ReplayFast.packedGroup 4 0x3a403684b70ade010a005c0050022000400a8351022205dc004c00900790006002819911e22704034815f02421d3c01d80011a6100160088057000600140e08003000a002c00984970391002e0018005001600ac1bc84a900060e7c403889b224a29ca005c003001a1d9c005800f006648d40d581768017000c1bd80050c7600341b480170036056429c8177003e00cc0bf869326ce1a3c005401f8006008200dc00304ea12a49218a72802f000c1bc801b19a2201c44d8026801b000c02b837b0a8e007c00b80eb0e320de409180dd26f21e84429828902ee2024405807d00f21fc43dc87e902620a4c07e810d001a1ecc2c4818c802f000c00a87e5146d00160018767003e009402b837b0052151c1cf880b0f7248d40bb8055005a0014074813b026204d407e80770202005c02284bd0d3e0fc2002c0570052109c469809d0146008c00287370e9222043858036805b000c189831d0391009600f8057004a00a6001803308fe00aa012c003003e0e7c403889b00ae0de4012801b004f449452440258006007c1cf880b0f52201c44d805706f6151c39f9243022a1d8c36c81c88043490c0e4401f80ae000c01f401d80d20f440e8822d09f5005e06680d31b19003603387a9106a135c25993c70039001e1e88069034d000e01780070942) (q (ReplayFast.packedGroup 1 0x7409d80068013000c0e08001800a000413a8011001248d40af400980120c4a000c00500c200441b78001002a0d44005831500fa0de408881f502ee) (ReplayFast.packedGroup 0 0x5e015c00180050002006400880090626)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33045 : (runProg 6 (evenMask 217) (s33045,get4 s33045 0) p33045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z4703,Z1111,Z1111⟩,⟨(R Z1814 u103 103),(R Z5766 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z7088,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3860,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1234 84),(R Z5286 u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z1973 u104 104),Z6116,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2754,Z7390,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z515 12),Z4352,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1396,(R Z5513 u103 103),Z1396,Z1396⟩,⟨Z2189,Z6541,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z7667,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4531,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5643,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z6865,Z2329,Z2329⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z5225,Z1141,Z1141⟩,⟨(R u40 Z1831 40),Z5805,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2579 49),(R Z7122 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1299 93),(R Z5423 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 (R u8 Z2040 8) 40),Z6248,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2778,(R Z7512 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R Z561 u76 76),Z4402,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1444 84),Z5536,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2232,Z6644,Z2232,Z2232⟩,⟨Z2982,(R Z7698 u28 28),Z2982,Z2982⟩⟩,⟨⟨(R u84 Z970 84),Z4566,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5675,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6950,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,Z5245,Z1172,Z1172⟩,⟨Z1860,Z5855,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z7176,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4219,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,Z5448,Z1343,Z1343⟩,⟨(R u109 Z2128 109),(R Z6408 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2810,Z7535,Z2810,Z2810⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4451,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1489 93),(R Z5564 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2254 60),Z6724,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3009 60),Z7736,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z1026 84),Z4598,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5709 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 Z2467 128),(R Z6987 u28 28),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z5264,Z1200,Z1200⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z7285,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4319,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5474,Z1376,Z1376⟩,⟨Z2170,Z6476,Z2170,Z2170⟩,⟨Z2853,Z7625,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4496,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5604,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2301 45),Z6819,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z1042,(R Z4635 u103 103),Z1042,Z1042⟩,⟨Z1759,(R Z5730 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2515 113),(R Z7042 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,Z5209,Z1116,Z1116⟩,⟨(R u40 Z1819 40),Z5781,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2552 113),Z7092,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,Z5292,Z1242,Z1242⟩,⟨(R u40 Z1983 40),Z6132,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2763,Z7494,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z522 12),Z4363,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1403,Z5521,Z1403,Z1403⟩,⟨Z2209,Z6556,Z2209,Z2209⟩,⟨Z2942,Z7671,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z925 84),Z4536,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),(R Z5655 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6889,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,Z5229,Z1145,Z1145⟩,⟨(R u40 Z1835 40),(R Z5819 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2589 49),Z7130,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4194,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1316,Z5429,Z1316,Z1316⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6352,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2782,(R Z7517 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z569 12),Z4407,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1469 29),Z5542,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,Z6664,Z2237,Z2237⟩,⟨Z2992,(R Z7713 u28 28),Z2992,Z2992⟩⟩,⟨⟨Z980,Z4571,Z980,Z980⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5681 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2386 45),(R Z6960 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R Z5250 u103 103),Z1186,Z1186⟩,⟨(R Z1867 u104 104),Z5960,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2651 u20 20),Z7206,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4227,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1348,Z5455,Z1348,Z1348⟩,⟨Z2145,Z6428,Z2145,Z2145⟩,⟨(R Z2835 u127 127),Z7547,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4463,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z5573,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6736,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3045,Z7776,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1030 84),Z4604,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1733,Z5713,Z1733,Z1733⟩,⟨(R u49 Z2490 49),Z6994,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1209 8),Z5270,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z1937 40),Z6052,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2726 113),Z7310,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨(R Z1382 u28 28),(R Z5481 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2176,Z6488,Z2176,Z2176⟩,⟨Z2867,(R Z7637 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4507,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5612,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6830 u28 28),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u93 Z1076 93),(R Z4644 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z7055,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1120,(R Z5214 u103 103),Z1120,Z1120⟩,⟨(R u40 Z1823 40),(R Z5791 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2556 113),Z7109,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5298,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z2770,Z7502,Z2770,Z2770⟩⟩,⟨⟨Z551,Z4382,Z551,Z551⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨Z2956,Z7680,Z2956,Z2956⟩⟩,⟨⟨Z934,Z4547,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5661,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6898,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,Z5236,Z1149,Z1149⟩,⟨Z1846,(R Z5826 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z7143,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4206,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1330 u28 28),(R Z5435 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u40 Z2051 40),Z6368,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2787,Z7524,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4426,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1474 29),Z5549,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2241,Z6692,Z2241,Z2241⟩,⟨(R Z2996 u124 124),(R Z7719 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4582,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5688,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6976,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z5254,Z1192,Z1192⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u84 Z2667 84),Z7235,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z365 8),Z4235,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨Z2156,Z6444,Z2156,Z2156⟩,⟨(R (R Z2839 u103 103) u127 127),Z7559,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),Z4478,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1501 29),Z5582,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,(R Z6753 u28 28),Z2273,Z2273⟩,⟨(R Z3049 u124 124),Z7825,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1034 84),Z4615,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z7019,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1216,Z5275,Z1216,Z1216⟩,⟨Z1956,Z6064,Z1956,Z1956⟩,⟨Z2742,Z7336,Z2742,Z2742⟩⟩,⟨⟨Z495,Z4332,Z495,Z495⟩,⟨Z1388,(R Z5486 u103 103),Z1388,Z1388⟩,⟨Z2180,(R Z6512 u28 28),Z2180,Z2180⟩,⟨(R u128 Z2877 128),(R Z7641 u28 28),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4519,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R u109 Z2316 109),(R Z6837 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z1091,Z4667,Z1091,Z1091⟩,⟨Z1788,(R Z5753 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z7061,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z5218,Z1133,Z1133⟩,⟨Z1827,Z5798,Z1827,Z1827⟩,⟨Z2575,Z7115,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z263 8),Z3879,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1286 93),Z5305,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2035 40),Z6188,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2774,Z7507,Z2774,Z2774⟩⟩,⟨⟨Z557,(R Z4391 u103 103),Z557,Z557⟩,⟨Z1411,Z5532,Z1411,Z1411⟩,⟨Z2225,Z6596,Z2225,Z2225⟩,⟨(R u60 Z2962 60),(R Z7688 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4558 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5668,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2361 109),Z6925,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,Z5240,Z1161,Z1161⟩,⟨Z1853,Z5838,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7159,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4214,Z343,Z343⟩,⟨Z1336,Z5439,Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6388,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2802 63),Z7529,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4438 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5559 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2246 12),Z6714,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7728 u28 28),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4590 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5698,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),(R Z6982 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R Z5260 u103 103),Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z6004,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z7254,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4246,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1357,Z5467,Z1357,Z1357⟩,⟨Z2160,Z6460,Z2160,Z2160⟩,⟨(R u40 Z2846 40),Z7575,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z776 u77 77),Z4489,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1507 29),Z5599,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6794,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u84 Z1038 84),(R Z4627 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1753,(R Z5725 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z7029,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3830,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u84 Z1228 84),Z5280,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1968,Z6092,Z1968,Z1968⟩,⟨Z2749,(R Z7347 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2185,(R Z6525 u28 28),Z2185,Z2185⟩,⟨(R u49 Z2895 49),Z7649,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4523 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5628 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2322 109),Z6849,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z1101,Z4694,Z1101,Z1101⟩,⟨Z1801,(R Z5761 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z7083,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,Z4704,Z1112,Z1112⟩,⟨Z1815,Z5769,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z7089,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3861,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1236,(R Z5287 u103 103),Z1236,Z1236⟩,⟨(R Z1974 u104 104),Z6120,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2755,Z7489,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z518 12),Z4354,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1400,Z5515,Z1400,Z1400⟩,⟨Z2197,Z6544,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z7668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4532,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5645,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2330 45),Z6867,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,Z5226,Z1142,Z1142⟩,⟨Z1832,Z5807,Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R Z7124 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3884,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1304,Z5425,Z1304,Z1304⟩,⟨(R u40 (R u8 Z2043 8) 40),(R Z6252 u28 28),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2779,(R Z7513 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R Z562 u76 76),Z4403,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1450 84),Z5537,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2233,Z6648,Z2233,Z2233⟩,⟨Z2989,(R Z7699 u28 28),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z971 84),Z4567,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1640 80),Z5676,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2382,Z6952,Z2382,Z2382⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,Z5247,Z1177,Z1177⟩,⟨Z1864,Z5874,Z1864,Z1864⟩,⟨Z2626,(R Z7177 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4222 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,Z5449,Z1344,Z1344⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨Z2817,Z7536,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4452,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2255 12),Z6731,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u63 Z3012 63),Z7748,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u84 Z1027 84),Z4599,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6988 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z5266,Z1201,Z1201⟩,⟨(R u40 Z1925 40),Z6024,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2714 113),Z7307,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1378,Z5476,Z1378,Z1378⟩,⟨Z2171,Z6480,Z2171,Z2171⟩,⟨(R u40 Z2856 40),(R Z7633 u28 28),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4498,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5606,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2302 45),Z6820,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u29 Z1044 29),(R Z4636 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5732,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z7049,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1117,Z5211,Z1117,Z1117⟩,⟨Z1820,Z5784,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z7093,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1245 84),Z5293,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 Z1984 40),Z6136,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2764,Z7498,Z2764,Z2764⟩⟩,⟨⟨Z531,Z4364,Z531,Z531⟩,⟨Z1404,Z5523,Z1404,Z1404⟩,⟨Z2210,Z6560,Z2210,Z2210⟩,⟨Z2946,Z7675,Z2946,Z2946⟩⟩,⟨⟨Z926,Z4538,Z926,Z926⟩,⟨(R u93 Z1582 93),Z5657,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2335 45),(R Z6890 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,Z5230,Z1146,Z1146⟩,⟨(R u40 Z1836 40),(R Z5821 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2590 49),Z7134,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z4198,Z300,Z300⟩,⟨Z1327,Z5431,Z1327,Z1327⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6356,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2784,(R Z7519 u28 28),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z574 12),Z4408,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),(R Z5543 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,Z6676,Z2238,Z2238⟩,⟨(R Z2993 u124 124),(R Z7714 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z981,Z4572,Z981,Z981⟩,⟨(R u80 Z1649 80),(R Z5682 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2393 45),(R Z6971 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3335⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1187,Z5251,Z1187,Z1187⟩,⟨Z1868,Z5968,Z1868,Z1868⟩,⟨Z2660,(R Z7227 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z359 8),Z4230,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1349,(R Z5456 u103 103),Z1349,Z1349⟩,⟨Z2150,Z6432,Z2150,Z2150⟩,⟨(R Z2836 u103 103),Z7550,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),Z4470,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),Z5575,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6737 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7777,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1031 84),Z4606,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1734,Z5715,Z1734,Z1734⟩,⟨(R u49 Z2495 49),Z7005,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,Z5271,Z1210,Z1210⟩,⟨(R u40 Z1940 40),Z6056,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2731,Z7311,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z475 12),Z4327,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1383 u28 28),(R Z5482 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,(R Z6496 u28 28),Z2177,Z2177⟩,⟨(R u128 Z2868 128),(R Z7638 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4515,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5613,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2313 109),(R Z6832 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u93 Z1077 93),Z4655,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5739,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z7056,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨(R u40 Z1824 40),(R Z5792 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2557 113),Z7111,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3876,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1260 29),Z5299,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2003,Z6160,Z2003,Z2003⟩,⟨Z2771,Z7503,Z2771,Z2771⟩⟩,⟨⟨Z554,Z4384,Z554,Z554⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,⟨(R u60 Z2957 60),Z7682,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z936,Z4554,Z936,Z936⟩,⟨(R Z1604 u127 127),Z5663,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2358 109),Z6901,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z5237,Z1154,Z1154⟩,⟨Z1847,(R Z5828 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7154,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4210,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1331 u28 28),Z5436,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨(R u63 Z2795 63),Z7525,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4427,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1475 29),(R Z5551 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨Z2997,(R Z7720 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1018 84),Z4583,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z6978,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨(R u45 Z1873 45),(R Z5988 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2670 84),(R Z7241 u28 28),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4236,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1354,Z5462,Z1354,Z1354⟩,⟨Z2157,(R Z6449 u28 28),Z2157,Z2157⟩,⟨Z2840,(R Z7567 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z757 80),Z4479,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1502 29),Z5589,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2279,Z6767,Z2279,Z2279⟩,⟨(R (R Z3050 u124 124) u127 127),Z7835,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4622 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1750,Z5720,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z7020,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),(R Z5277 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨Z2743,Z7340,Z2743,Z2743⟩⟩,⟨⟨(R u78 Z502 78),Z4334,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨Z2182,(R Z6516 u28 28),Z2182,Z2182⟩,⟨(R u128 Z2881 128),Z7643,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5623,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z6839,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z1095,Z4675,Z1095,Z1095⟩,⟨Z1789,Z5754,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z7064,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z5220,Z1134,Z1134⟩,⟨Z1828,Z5800,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z7116,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3880,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z6192 u28 28),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2775,Z7508,Z2775,Z2775⟩⟩,⟨⟨Z558,Z4397,Z558,Z558⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨Z2229,Z6632,Z2229,Z2229⟩,⟨Z2965,(R Z7690 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z967 84),(R Z4559 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5670,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6946,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1166,Z5241,Z1166,Z1166⟩,⟨Z1854,Z5843,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z7160,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4215,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1337,Z5441,Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z6392,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z2804 63),Z7532,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4442,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1485 93),(R Z5560 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),Z6715,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7730 u28 28),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4591 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5700,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6983 u28 28),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z5261,Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z6008,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),Z7262,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨Z2162,Z6465,Z2162,Z2162⟩,⟨Z2847,Z7576,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4492,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1509 29),(R Z5600 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6796,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u84 Z1039 84),(R Z4630 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1754,(R Z5726 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z7034,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3854,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1229,Z5281,Z1229,Z1229⟩,⟨Z1969,Z6096,Z1969,Z1969⟩,⟨Z2750,(R Z7348 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R Z509 u76 76),Z4344,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨Z2186,(R Z6528 u28 28),Z2186,Z2186⟩,⟨(R u49 Z2908 49),Z7653,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4524 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5630 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z6850,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z1102,Z4695,Z1102,Z1102⟩,⟨Z1811,(R Z5762 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2529 49),(R Z7084 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z4715,Z1113,Z1113⟩,⟨(R Z1817 u103 103),Z5772,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z7090,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z218,Z3863,Z218,Z218⟩,⟨(R u84 Z1238 84),(R Z5288 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1975,Z6124,Z1975,Z1975⟩,⟨Z2757,(R Z7490 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z519 12),Z4356,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1401,Z5516,Z1401,Z1401⟩,⟨Z2198,Z6548,Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z7669,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4534,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5653,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2331 45),Z6876,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z1143,(R Z5227 u103 103),Z1143,Z1143⟩,⟨Z1833,(R Z5817 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z7125 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1307,Z5426,Z1307,Z1307⟩,⟨(R u40 Z2044 40),Z6272,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2780,(R Z7515 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R Z563 u76 76),Z4404,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5538,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,⟨Z2990,(R Z7703 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z972 84),Z4568,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5678,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2383 45),Z6956,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,Z5248,Z1181,Z1181⟩,⟨(R Z1865 u104 104),(R Z5910 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z7203,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z354 8),(R Z4223 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1345,Z5450,Z1345,Z1345⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z2820,Z7537,Z2820,Z2820⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4455,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1492 93),Z5568,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2257 12),Z6732,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u63 Z3018 63),Z7749,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u84 Z1028 84),Z4602,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6989 u28 28),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z5268,Z1203,Z1203⟩,⟨(R u40 Z1927 40),Z6032,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2719 113),Z7308,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4322,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,Z5477,Z1380,Z1380⟩,⟨Z2172,Z6481,Z2172,Z2172⟩,⟨(R u40 Z2859 40),(R Z7634 u28 28),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4499,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5608,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z6822,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u29 Z1050 29),(R Z4642 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1761,Z5733,Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z7050,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z5212,Z1118,Z1118⟩,⟨Z1821,(R Z5789 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z7103,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),Z5294,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z1987 40),Z6144,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2768,Z7499,Z2768,Z2768⟩⟩,⟨⟨Z538,Z4370,Z538,Z538⟩,⟨Z1405,(R Z5524 u103 103),Z1405,Z1405⟩,⟨Z2211,Z6564,Z2211,Z2211⟩,⟨(R u60 Z2949 60),Z7676,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z927,Z4539,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6894,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,Z5231,Z1147,Z1147⟩,⟨(R u40 Z1837 40),(R Z5823 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4202,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1328 u28 28),Z5433,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z6360 u28 28),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2785,(R Z7520 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z580 12),Z4414,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1471 29),Z5546,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,Z6680,Z2239,Z2239⟩,⟨(R Z2994 u124 124),(R Z7715 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z988,Z4575,Z988,Z988⟩,⟨(R u128 Z1650 128),(R Z5683 u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6973,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,Z5252,Z1190,Z1190⟩,⟨(R Z1869 u104 104),Z5976,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2661 84),Z7231,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4231,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1350,Z5457,Z1350,Z1350⟩,⟨Z2151,Z6436,Z2151,Z2151⟩,⟨(R (R Z2837 u103 103) u127 127),Z7552,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4475,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5577,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2269,Z6741,Z2269,Z2269⟩,⟨(R (R Z3047 u124 124) u127 127),Z7789,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1032 84),Z4607,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1735,(R Z5717 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z7016,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1211 8),Z5272,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1943,(R Z6057 u28 28),Z1943,Z1943⟩,⟨Z2734,Z7317,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z491 78),Z4330,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1384 u28 28),(R Z5483 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2178,(R Z6500 u28 28),Z2178,Z2178⟩,⟨(R u128 Z2871 128),(R Z7639 u28 28),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4517,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5615,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),(R Z6833 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R u93 Z1082 93),Z4656,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5741,Z1770,Z1770⟩,⟨Z2522,(R Z7057 u28 28),Z2522,Z2522⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨(R u40 Z1825 40),(R Z5794 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2558 113),Z7112,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1278,Z5301,Z1278,Z1278⟩,⟨(R u40 Z2032 40),Z6180,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2772,Z7505,Z2772,Z2772⟩⟩,⟨⟨Z555,Z4386,Z555,Z555⟩,⟨Z1409,Z5528,Z1409,Z1409⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨(R u60 Z2958 60),Z7683,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z958 u20 20),Z4555,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R Z5664 u103 103),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6910,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,Z5238,Z1155,Z1155⟩,⟨Z1848,(R Z5830 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z7155,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z4211,Z320,Z320⟩,⟨(R Z1333 u28 28),Z5437,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2084 45),Z6380,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z2796 63),Z7526,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4434,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1477 29),Z5554,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z6704,Z2243,Z2243⟩,⟨(R Z2998 u124 124),(R Z7721 u28 28),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4584,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5694,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6979,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,Z5258,Z1194,Z1194⟩,⟨(R u45 Z1879 45),Z5992,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2673 84),(R Z7243 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4238,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1355,Z5464,Z1355,Z1355⟩,⟨Z2158,(R Z6452 u28 28),Z2158,Z2158⟩,⟨Z2841,Z7571,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z758 80),(R Z4482 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),Z5593,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6768 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3051 u127 127),Z7844,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4623 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1751,Z5721,Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z7024,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,⟨(R u8 Z1221 8),Z5278,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1960,Z6084,Z1960,Z1960⟩,⟨Z2747,(R Z7344 u28 28),Z2747,Z2747⟩⟩,⟨⟨(R u78 Z503 78),(R Z4338 u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨Z2183,(R Z6520 u28 28),Z2183,Z2183⟩,⟨(R u128 Z2884 128),Z7645,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z883,(R Z4521 u103 103),Z883,Z883⟩,⟨(R u29 Z1555 29),(R Z5625 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6841,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1096,Z4676,Z1096,Z1096⟩,⟨Z1799,Z5756,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z7066,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z5223,Z1137,Z1137⟩,⟨(R u40 Z1829 40),Z5802,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2577 49),(R Z7118 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3881,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1292 93),Z5421,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2038 40),Z6200,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2776,Z7509,Z2776,Z2776⟩⟩,⟨⟨(R Z559 u76 76),Z4398,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1440,(R Z5534 u103 103),Z1440,Z1440⟩,⟨Z2230,Z6636,Z2230,Z2230⟩,⟨Z2978,(R Z7691 u28 28),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z968 84),(R Z4560 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5672 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6947,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5242,Z1167,Z1167⟩,⟨Z1858,Z5845,Z1858,Z1858⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4216,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,Z5445,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6396,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z2805 63),Z7533,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4446,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1486 93),(R Z5561 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2249 12),Z6719,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7734,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4592 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5703,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R Z6985 u28 28),Z2435,Z2435⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,Z5262,Z1198,Z1198⟩,⟨(R u109 Z1917 109),Z6012,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2694 49),Z7275,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4314,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨Z2164,Z6468,Z2164,Z2164⟩,⟨(R u40 Z2850 40),(R Z7581 u28 28),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4494,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1527 93),Z5601,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z6811,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u84 Z1040 84),(R Z4631 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,(R Z5727 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z7039,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3858,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1231,Z5283,Z1231,Z1231⟩,⟨(R Z1971 u104 104),Z6108,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2751,(R Z7351 u28 28),Z2751,Z2751⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨Z1394,Z5501,Z1394,Z1394⟩,⟨Z2187,Z6533,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z7655,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4526,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5633,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),Z6863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩,⟨⟨Z1107,Z4696,Z1107,Z1107⟩,⟨(R Z1812 u103 103),(R Z5763 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z7085,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5208,Z1114,Z1114⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z7091,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1240 84),(R Z5290 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z1976 u104 104),(R Z6128 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2762,Z7492,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z520 12),Z4362,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1402,Z5517,Z1402,Z1402⟩,⟨Z2199,Z6552,Z2199,Z2199⟩,⟨(R u113 Z2939 113),Z7670,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4535,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),Z5654,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2332 45),Z6887,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,Z5228,Z1144,Z1144⟩,⟨Z1834,(R Z5818 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z7126 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3886,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1315,Z5427,Z1315,Z1315⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6284,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2781,(R Z7516 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z567 12),Z4406,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z5540,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,⟨Z2991,(R Z7712 u28 28),Z2991,Z2991⟩⟩,⟨⟨Z979,Z4570,Z979,Z979⟩,⟨(R u80 Z1644 80),(R Z5680 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6959,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,Z5249,Z1184,Z1184⟩,⟨(R Z1866 u104 104),Z5956,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z2645 60),(R Z7204 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z356 8),Z4226,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1347,Z5454,Z1347,Z1347⟩,⟨Z2144,Z6424,Z2144,Z2144⟩,⟨(R (R Z2834 u103 103) u127 127),Z7546,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6734,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3041,Z7761,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1029 84),Z4603,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6990 u28 28),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),(R Z5269 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z1936 40),Z6048,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2720 113),(R Z7309 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4324,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1381 u28 28),Z5479,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2174,Z6484,Z2174,Z2174⟩,⟨(R Z2862 u64 64),(R Z7636 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4506,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5609 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2305 45),(R Z6829 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u93 Z1070 93),(R Z4643 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5736,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z7054,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z5213,Z1119,Z1119⟩,⟨Z1822,(R Z5790 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z7107 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5296,Z1254,Z1254⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨Z2769,(R Z7501 u28 28),Z2769,Z2769⟩⟩,⟨⟨Z550,Z4378,Z550,Z550⟩,⟨Z1406,Z5525,Z1406,Z1406⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,⟨Z2953,Z7679,Z2953,Z2953⟩⟩,⟨⟨Z929,Z4546,Z929,Z929⟩,⟨(R u93 Z1591 93),Z5659,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6897,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5233,Z1148,Z1148⟩,⟨Z1838,(R Z5824 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z7141,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4203,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1329 u28 28),Z5434,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6364,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2786,Z7522,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4415,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1473 29),Z5547,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,Z6681,Z2240,Z2240⟩,⟨(R Z2995 u124 124),(R Z7716 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u84 Z1016 84),Z4576,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5685 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2395 45),Z6975,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3368⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1191,Z5253,Z1191,Z1191⟩,⟨(R Z1870 u104 104),Z5980,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2664 84),Z7232,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4234,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1351,Z5458,Z1351,Z1351⟩,⟨Z2154,Z6440,Z2154,Z2154⟩,⟨(R (R Z2838 u103 103) u127 127),Z7553,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4476,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1500,Z5579,Z1500,Z1500⟩,⟨Z2270,Z6752,Z2270,Z2270⟩,⟨(R (R Z3048 u124 124) u127 127),Z7821,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1033 84),Z4608,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1736,Z5718,Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z7017,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1215 8),Z5273,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1949,(R Z6060 u28 28),Z1949,Z1949⟩,⟨Z2738,(R Z7332 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u78 Z492 78),Z4331,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1385 u28 28),(R Z5484 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2179,(R Z6508 u28 28),Z2179,Z2179⟩,⟨(R u128 Z2875 128),(R Z7640 u28 28),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4518,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5618,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2315 109),(R Z6836 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u93 Z1083 93),Z4666,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1786,Z5745,Z1786,Z1786⟩,⟨(R u49 Z2523 49),Z7059,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,Z5217,Z1131,Z1131⟩,⟨Z1826,Z5797,Z1826,Z1826⟩,⟨Z2574,Z7114,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z259 8),Z3878,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1281 93),Z5303,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u8 Z2034 8) 40),Z6184,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2773,Z7506,Z2773,Z2773⟩⟩,⟨⟨Z556,(R Z4390 u103 103),Z556,Z556⟩,⟨Z1410,Z5530,Z1410,Z1410⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,⟨(R u60 Z2959 60),Z7685,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4556,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5667,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2360 109),Z6920,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R Z5239 u103 103),Z1158,Z1158⟩,⟨Z1852,(R Z5833 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z7156,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4212,Z340,Z340⟩,⟨Z1335,Z5438,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6384,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z2801 63),Z7528,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4435,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5555,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2245 60),Z6713,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2999,(R Z7725 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4589 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5696,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z6980,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,Z5259,Z1195,Z1195⟩,⟨Z1894,Z5996,Z1894,Z1894⟩,⟨(R Z2675 u124 124),(R Z7246 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4239,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1356,(R Z5465 u103 103),Z1356,Z1356⟩,⟨Z2159,Z6456,Z2159,Z2159⟩,⟨(R u40 Z2843 40),Z7573,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u80 Z759 80),Z4486,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1505 29),Z5594,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6772,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3054 60),Z7846,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4626 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,Z5723,Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z7025,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z1223 u20 20),Z5279,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1967,Z6088,Z1967,Z1967⟩,⟨Z2748,(R Z7346 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z504 78),(R Z4340 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1391,Z5495,Z1391,Z1391⟩,⟨Z2184,(R Z6524 u28 28),Z2184,Z2184⟩,⟨(R Z2889 u104 104),Z7646,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z901,(R Z4522 u103 103),Z901,Z901⟩,⟨(R u29 Z1556 29),(R Z5627 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z6842,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z1099,Z4678,Z1099,Z1099⟩,⟨Z1800,Z5757,Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z7082,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5224,Z1140,Z1140⟩,⟨(R u40 Z1830 40),Z5803,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2578 49),(R Z7121 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3882,Z283,Z283⟩,⟨(R u93 Z1293 93),Z5422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 (R u8 Z2039 8) 40),Z6212,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2777,Z7510,Z2777,Z2777⟩⟩,⟨⟨(R Z560 u76 76),Z4401,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1441 84),Z5535,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2231,Z6640,Z2231,Z2231⟩,⟨Z2979,(R Z7695 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z969 84),Z4563,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5674,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6948 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1169,Z5243,Z1169,Z1169⟩,⟨Z1859,Z5853,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7168,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4218,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z5446 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6404,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2807 63),Z7534,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4450,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1488 93),(R Z5562 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6720 u28 28),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7735,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u84 Z1025 84),Z4595,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6986 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z5263,Z1199,Z1199⟩,⟨(R Z1920 u103 103),Z6016,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z7280,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R Z5473 u103 103),Z1360,Z1360⟩,⟨Z2165,Z6472,Z2165,Z2165⟩,⟨(R u40 Z2852 40),(R Z7586 u28 28),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u80 Z813 80),Z4495,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),Z5603,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),(R Z6818 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u84 Z1041 84),(R Z4632 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,(R Z5728 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z7041,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3859,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1232 84),(R Z5285 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1972 u104 104),Z6113,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2752,Z7381,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z513 12),Z4350,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1395,Z5511,Z1395,Z1395⟩,⟨Z2188,Z6536,Z2188,Z2188⟩,⟨(R u113 Z2927 113),Z7656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4527,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5638,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6864,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u63 Z3229 63)⟩,⟨⟨Z1108,Z4702,Z1108,Z1108⟩,⟨(R Z1813 u103 103),(R Z5764 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z7086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33045 ok33045)
