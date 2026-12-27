import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s22754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711505823563816) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 105564391079976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 882795697320525860) (lf 140750441922748) (lf 140750441922748)) (node (lf 8389501029) (lf 1153030368606601272) (lf 8389501029) (lf 8389501029))) (node (node (lf 9740205152083657170948) (lf 13087014990) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1044936279962452104) (lf 105564793733166) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1744981) (lf 1130534363923857512) (lf 1744981) (lf 1744981)) (lf 2056427)) (node (node (lf 15944596496389) (lf 116558433779736) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 9298113881832055013440) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564376728) (lf 1153049057083326472) (lf 14564376728) (lf 14564376728)) (lf 3309861)) (node (node (lf 48932092846103) (lf 10469769244) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 828747553117241358) (lf 516123) (lf 516123)) (node (lf 1892515) (lf 135251071254566) (lf 1892515) (lf 1892515)) (lf 3285391))) (node (node (node (lf 872488965) (lf 864785697394393132) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 783720899605282860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 1130537658029604902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407344877742) (lf 8560262136579375169606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 24740957888523) (lf 16912449603) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 1135002771931267118) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 6051171642093026263048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249042624)) (node (node (lf 99516071190661) (lf 7084306414808068325404) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 138546787385422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 8781325797102559870990) (lf 1728667) (lf 1728667)) (lf 3178809)) (node (node (lf 828746454143238280) (lf 783713201815928862) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 9932333076) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 127556637229126) (lf 7852564517) (lf 7852564517)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 864790088797028387) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 864785691690139692) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1130522266879852612) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329415253) (lf 1153052362329145452) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537246853) (lf 6641584554839210524696) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 12080234548) (lf 131403384971431) (lf 131403384971431)) (node (lf 122610110881991) (lf 127552476479496) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 47832447000599) (lf 6715398554930970476572) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1130512367248523272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 129752305074196) (lf 16980353181) (lf 16980353181)) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 954849988058923038) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 1130512368188047382) (lf 16980123837) (lf 16980123837)) (node (lf 7449927751) (lf 17181802604) (lf 7449927751) (lf 7449927751)) (lf 783715955561054232))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (node (lf 7046766601) (lf 11543511084) (lf 7046766601) (lf 7046766601)) (node (lf 1941701) (lf 1062958374113345606) (lf 1941701) (lf 1941701)) (lf 1135041811574325428)) (node (node (lf 96217938911371) (lf 810731501045317656) (lf 96217938911371) (lf 96217938911371)) (node (lf 532521) (lf 7896161326730020814902) (lf 532521) (lf 532521)) (node (lf 9076798001593970114710) (lf 7969876220142187741192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211543)) (node (node (lf 118209782145171) (lf 7822284264148849655836) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719529) (lf 891797947766325260) (lf 106115288719529) (lf 106115288719529)) (node (lf 193520556818524) (lf 8707836062781040951318) (lf 193520556818524) (lf 193520556818524)) (lf 3440987)) (node (node (lf 999903581552459926) (lf 6715398561528040243240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 16845930564) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1153040262869221412) (lf 1908841) (lf 1908841)) (lf 954870333855924252)))) (node (node (node (node (lf 1138821) (lf 878301994170105896) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 92365419823144) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 1062939682415673380) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 1153052358839484472) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268778629) (lf 116554675683395) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 954858784151945262) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 1130534364192292972) (lf 64327135043605) (lf 64327135043605)) (lf 14020088509751603462204)) (node (node (lf 29139004465157) (lf 10201333784) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 1135012667535917120) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 9003083039456151584776) (lf 761931) (lf 761931)) (lf 3227943)) (node (node (lf 10330573028832560988180) (lf 7084306415907579953182) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 1130512367651176462) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 129754720993336) (lf 1990851) (lf 1990851)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 107213927219244) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 810742496161595436) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276495052932) (lf 1130511270958104632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407344877742) (lf 1153049061244076102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1206988890263601156) (lf 6641530511643681980440) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1062952877763674276) (lf 819754094670823476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002017000365523092) (lf 6051198663690790535176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 117108525670533) (lf 756690505747988508) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 138552693194836) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 127552879132686) (lf 1810525) (lf 1810525)) (lf 3391803)) (node (node (lf 972878684850667656) (lf 98966650126366) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 1130512368053829652) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 17181491270) (lf 15638241477) (lf 15638241477)) (lf 3506557))) (node (node (node (lf 1105927) (lf 98962489376803) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 105564659515436) (lf 3825541159) (lf 3825541159)) (node (lf 57729259986953) (lf 1130533261996294212) (lf 57729259986953) (lf 57729259986953)) (lf 13724904574675183108148)) (node (node (lf 25840603750411) (lf 92369177608216) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 9298113875234985246772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 135249057988616) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 84023517546404981246148614) (lf 7895990175650529263644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 1130533257969762312) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 17181081620) (lf 794719) (lf 794719)) (lf 3293511)) (node (node (lf 990895282651873428) (lf 116558836432926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 1130533258909286422) (lf 12684992669) (lf 12684992669)) (node (lf 6912794663) (lf 17181868148) (lf 6912794663) (lf 6912794663)) (lf 864780748853870616))) (node (node (node (lf 11208351879) (lf 963875879145439267) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 98967723868206) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611397) (lf 1130537660177088582) (lf 15906611397) (lf 15906611397)) (lf 7986667575)) (node (node (lf 1171597) (lf 819738701508034584) (lf 1171597) (lf 1171597)) (node (lf 12282405043) (lf 12214599734) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 7969885227341442498568) (lf 48934106603545) (lf 48934106603545)) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 9298023790048298139676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 1044920335097200652) (lf 106115288703129) (lf 106115288703129)) (node (lf 827427) (lf 108862657576996) (lf 827427) (lf 827427)) (lf 3375457)) (node (node (lf 319523) (lf 6715425583125804515368) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 16846094424) (lf 12953575583) (lf 12953575583)) (node (lf 15638249700) (lf 1153055656032239652) (lf 15638249700) (lf 15638249700)) (lf 1134996726765027356)))) (node (node (node (node (lf 1138823) (lf 107213658783784) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 117659019165736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1130512369261789222) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598572) (lf 8781541999571487998020) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 756688309476966532) (lf 1135023662652096579) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772016811) (lf 1135002771931119662) (lf 15772016811) (lf 15772016811)) (node (lf 134704738771155) (lf 1130537662861443182) (lf 134704738771155) (lf 134704738771155)) (lf 9335178535360133824700)) (node (node (lf 99516071190675) (lf 7084261378811794538524) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 14227767368) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 129751768203276) (lf 2056413) (lf 2056413)) (lf 3162411)) (node (node (lf 119307280507029) (lf 9297915704756752678942) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 1130531059349127182) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 118760409858116) (lf 7315726437) (lf 7315726437)) (lf 3342709))) (node (node (node (lf 4630683653) (lf 810743601377476654) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 9297969755648862617644) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1130531062167699512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893033) (lf 1153049062452035672) (lf 893033) (lf 893033))) (node (node (lf 95118293049483) (lf 85772107743256) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 7822284277342989189172) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 8781316786604770230280) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 7822122132367603810436) (lf 6641602571436743295004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 1130481580922486792) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 8781388847497343172622) (lf 8389369941) (lf 8389369941)) (lf 3408193)) (node (node (lf 1286299) (lf 864777994706092062) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1130534358286712852) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 135254426697816) (lf 15906676901) (lf 15906676901)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 963864884029276204) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 1130537660042870852) (lf 57730333745161) (lf 57730333745161)) (lf 139104664461525)) (node (node (lf 43433863667727) (lf 774702704026288152) (lf 43433863667727) (lf 43433863667727)) (node (lf 3154485289) (lf 864791189248278582) (lf 3154485289) (lf 3154485289)) (node (lf 122609976533143) (lf 8707601867903835865096) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 87421443301511) (lf 7896017197248293535772) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542185) (lf 140754333794312) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 107762206408726) (lf 6376054815) (lf 6376054815)) (lf 3490127)) (node (node (lf 10551816850382935736334) (lf 1134993975838244894) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 1130538756467507222) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831)) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 13086867528) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 7896026214343152943150) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197523471) (lf 1130531064315183192) (lf 61028197523471) (lf 61028197523471)) (lf 135805928259798)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 12885491776) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 9002902895471056437256) (lf 53332287332377) (lf 53332287332377)) (lf 3359007)) (node (node (lf 7896026205551489900678) (lf 963856087936253980) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 1130534357749841932) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1892581) (lf 135250937036836) (lf 1892581) (lf 1892581)) (lf 3490145)) (node (node (lf 1368227) (lf 98967321215016) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 15973179502) (lf 1581121) (lf 1581121)) (node (lf 15638249640) (lf 8560262118987189125158) (lf 15638249640) (lf 15638249640)) (lf 86866653634590)))) (node (node (node (node (lf 1335443) (lf 878297596391964716) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 6715398563727063498796) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1062940781927301158) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 1153040265016705092) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 1597536) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 9298113871936450363438) (lf 3020201997) (lf 3020201997)) (node (lf 119311307415701) (lf 140754334629998) (lf 119311307415701) (lf 119311307415701)) (lf 1720439936224313406)) (node (node (lf 117110136283283) (lf 86871887822876) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 14227767374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 9002749775282748817420) (lf 2056415) (lf 2056415)) (lf 3424565)) (node (node (lf 101715094446217) (lf 7822194193255813709854) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 1107970730014720014) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 134153572876356) (lf 7852630117) (lf 7852630117)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 95668451147822) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707362447522) (lf 7896026213243641315372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 126457193447558) (lf 1130538758749208632) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577896691) (lf 1153056759033544792) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 711652310450946072) (lf 11611119757) (lf 11611119757)) (node (lf 7449468943) (lf 9298023803242437673012) (lf 7449468943) (lf 7449468943)) (node (lf 103366625961301253300994070) (lf 101164197019656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3416479)) (node (node (lf 7822230220957885309060) (lf 7822194192156302082076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 1130494775062216712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 8707538824106122330132) (lf 16980353237) (lf 16980353237)) (lf 3178821)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 1130494776001740822) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 135255500439656) (lf 1892455) (lf 1892455)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 107214598111286) (lf 2617434119) (lf 2617434119)) (node (lf 7046766629) (lf 116559775957036) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 140754334285892) (lf 1663115) (lf 1663115)) (lf 1135041812513980628)) (node (node (lf 11745222795) (lf 9297933715856727310360) (lf 11745222795) (lf 11745222795)) (node (lf 532527) (lf 12214403126) (lf 532527) (lf 532527)) (node (lf 8191327264458147414166) (lf 9002758780282980319240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 118207768879239) (lf 7822239228152575868956) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 738675560435449868) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967038111) (lf 135249997512726) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 774711499716657192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 12349300792) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 9002902910864219226148) (lf 16577781959) (lf 16577781959)) (lf 1134990677303123992))) (node (node (node (lf 9740061028098481635332) (lf 1597512) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828755251310133384) (lf 864786791201767470) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430150867) (lf 140754334449752) (lf 14430150867) (lf 14430150867)) (lf 135805122822326)) (node (node (lf 7748434236364146507923) (lf 963853888912998424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 12885540928) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564376788) (lf 8781623031379431981064) (lf 14564376788) (lf 14564376788)) (lf 3522847)) (node (node (lf 31337759301653) (lf 116558702215196) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845361676440) (lf 698140415144149006) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1876131) (lf 108862791794726) (lf 1876131) (lf 1876131)) (lf 3342691)) (node (node (lf 29140078370853) (lf 9297978760649094119464) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728441) (lf 2097179) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 1153049059096592422) (lf 15906726091) (lf 15906726091)) (lf 10940039198))))) (node (node (node (node (node (lf 548875) (lf 783718705078321192) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 9298023796645367906344) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 891802896575283236) (lf 140750441922744) (lf 140750441922744)) (node (lf 8389500973) (lf 1153040264211398712) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268778631) (lf 1597518) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 9298023799943902789678) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 1108013062084804712) (lf 64327403610181) (lf 64327403610181)) (lf 2072701)) (node (node (lf 29139004497941) (lf 963853889584152600) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 117660629778496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564360344) (lf 8781713103371979554824) (lf 14564360344) (lf 14564360344)) (lf 3326245)) (node (node (lf 31337759285257) (lf 138548935098396) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 882790748645785614) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990891) (lf 17181229094) (lf 1990891) (lf 1990891)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 107213927022636) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 95669054717996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 1107976778201088038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407344877742) (lf 8781623065464292442182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 24740957888517) (lf 16913031292) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304812884133) (lf 138550143057966) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117540287063797563540) (lf 6124958618387998687240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2105536)) (node (node (lf 117108257235077) (lf 756690504540028956) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 16912449614) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 91268994875406) (lf 2056395) (lf 2056395)) (lf 3211577)) (node (node (lf 972861642219094152) (lf 783713203023888414) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 1130494775867523092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 129755660517446) (lf 6778560549) (lf 6778560549)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 864790095440904244) (lf 13221666949) (lf 13221666949)) (node (lf 2751782949) (lf 7822284272944942678060) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 1044942876092203076) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727329415221) (lf 1153055660998295662) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11610988677) (lf 7084306412609045069848) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 1135006070466002996) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653084887) (lf 129751499767816) (lf 135804653084887) (lf 135804653084887)) (lf 3178761)) (node (node (lf 30238650327059) (lf 7084333436405832597532) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 1130522262853320712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 130851816718356) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 121506572181645) (lf 10603839518) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1130522263792844822) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 135255903092846) (lf 7449927719) (lf 7449927719)) (lf 810737553325326360))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 1135001672419639340) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613965) (lf 1130533262130511942) (lf 1613965) (lf 1613965)) (lf 2023543)) (node (node (lf 96217938911367) (lf 7896017195049270280216) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474180087848) (lf 116560447045686) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1777753) (lf 8560172030501967134728) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 100615985488007) (lf 7896071240443822080028) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 1130512367516958732) (lf 106115288719513) (lf 106115288719513)) (node (lf 193520556818520) (lf 91270471270436) (lf 193520556818520) (lf 193520556818520)) (lf 3490139)) (node (node (lf 999903581552459918) (lf 783718698971414568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 13288824902) (lf 516127) (lf 516127)) (node (lf 57731139051561) (lf 8707908128071660404772) (lf 57731139051561) (lf 57731139051561)) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 92369916067880) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 11274928168) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1130504672680280102) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 1153056756886061112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342520453) (lf 14228414548) (lf 11342520453) (lf 11342520453)) (node (lf 11611234443) (lf 963865983540903982) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 1099008061853302892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224719085)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 138551351017536) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765570287955020955674) (lf 1153052355618258952) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3260711)) (node (node (lf 10330573028832560988168) (lf 756691604051656734) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548443) (lf 972862741193359374) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 135252279214136) (lf 1990819) (lf 1990819)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 11543085091) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 7896017206044386557996) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1130512370469748792) (lf 1630279) (lf 1630279)) (node (lf 7449976937) (lf 1153051260267364422) (lf 7449976937) (lf 7449976937))) (node (node (lf 10537246859) (lf 7084252369413516525592) (lf 10537246859) (lf 10537246859)) (node (lf 1062944631225090188) (lf 100067638165556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 6124985639985762959368) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195139)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 14362083414) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 129751902421006) (lf 6510321749) (lf 6510321749)) (lf 3522875)) (node (node (lf 972878684850651272) (lf 7084369466302363254814) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 1044920335634071572) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 127557845188696) (lf 15638241445) (lf 15638241445)) (lf 3539325))) (node (node (node (lf 1006706695) (lf 98962489499700) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 9298023798844391161900) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 1071964473856475204) (lf 57730333745221) (lf 57730333745221)) (lf 139104664576213)) (node (node (lf 43432789794827) (lf 9297915701458217795608) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176664260750) (lf 12080382004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 17180983304) (lf 135804250415255) (lf 135804250415255)) (lf 3326217)) (node (node (lf 87421443301523) (lf 783712103512260636) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 1130534357481406472) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338079) (lf 8707601874500905631764) (lf 6510338079) (lf 6510338079)) (lf 3342663)) (node (node (lf 990895282651873420) (lf 9298113863140357341214) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091053) (lf 1071941933532561430) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 17181884534) (lf 16040927463) (lf 16040927463)) (lf 83567716098072))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 7084369475098456277038) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906414733) (lf 1107994370387132486) (lf 15906414733) (lf 15906414733)) (lf 13798700558169410289718)) (node (node (lf 1171593) (lf 100065759117336) (lf 1171593) (lf 1171593)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 8560181037701221892104) (lf 53332287348809) (lf 53332287348809)) (lf 3391773)) (node (node (lf 7895918115861830975622) (lf 963856087936204828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 1130531059214909452) (lf 101716973658265) (lf 101716973658265)) (node (lf 942183) (lf 118758262374436) (lf 942183) (lf 942183)) (lf 3408225)) (node (node (lf 352291) (lf 7084360464600666636328) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 15570526312) (lf 12819292335) (lf 12819292335)) (node (lf 128108541542568) (lf 8560118003799113007142) (lf 128108541542568) (lf 128108541542568)) (lf 756694358199435294)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 11275075624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1130522264866586662) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1153030369411907652) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 14362001475) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 7896161322331974303790) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1108016358136594459) (lf 117112149942421) (lf 117112149942421)) (lf 210014640652382)) (node (node (lf 117108257235091) (lf 711654508266242076) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 14362001480) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 135249326424076) (lf 1810587) (lf 1810587)) (lf 3244337)) (node (node (lf 101715094462601) (lf 6420241643651337650206) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 1062934733740933134) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 819750800632234030) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427527) (lf 7084369473998944649260) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 1130533261190987832) (lf 127008023044231) (lf 127008023044231)) (node (lf 202317522370664) (lf 9003074076237361938520) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10537246853) (lf 6346391613663047041048) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 7896071253637961613364) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 8707538817509052563464) (lf 65426915254295) (lf 65426915254295)) (lf 3293443)) (node (node (lf 7822230220957885309074) (lf 6715389547731715719196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 1130485978969063432) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 1153040261392826382) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 1302683) (lf 864777995108745246) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 1130537656821645332) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 17181638744) (lf 16443547845) (lf 16443547845)) (lf 3441023))) (node (node (node (lf 1543626759) (lf 1135006073083625524) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 94564443078700) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123517960) (lf 1107993270875504708) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 139104664461493)) (node (node (lf 9961448981879698046982) (lf 7895981166252251250712) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362461229) (lf 7822284278442500816950) (lf 4362461229) (lf 4362461229)) (node (lf 135804653068439) (lf 8781388844198808289288) (lf 135804653068439) (lf 135804653068439)) (lf 3293453)) (node (node (lf 100615985504407) (lf 98966515908636) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 698136016963354636) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 108861718052886) (lf 778319) (lf 778319)) (lf 3342675)) (node (node (lf 10551960965571011592206) (lf 138549069316126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 11007123492) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 8560118002699601379364) (lf 16577847527) (lf 16577847527)) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 116561319460936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 819750796135940142) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920488879339946054) (lf 1130533263338471512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 135805928259766)) (node (node (lf 1543675923) (lf 9298023787849274884120) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1135012667535720512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972287513) (lf 1153030365385375752) (lf 48933972287513) (lf 48933972287513)) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 10469621788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 1130537656284774412) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925349) (lf 17181212708) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 1400995) (lf 7896026211044618059816) (lf 1400995) (lf 1400995)) (node (lf 4362575929) (lf 16846274670) (lf 4362575929) (lf 4362575929)) (node (lf 15638233256) (lf 8781623047872106397734) (lf 15638233256) (lf 15638233256)) (lf 954849988058832926)))) (node (node (node (node (lf 1597587) (lf 810742501865848876) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 7084333445201925619756) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910847266882) (lf 1130533259983028262) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449960527) (lf 8781695121958818873412) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 138549404860512) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 963865984212058158) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771093) (lf 1130538762775740532) (lf 134704738771093) (lf 134704738771093)) (lf 2105596)) (node (node (lf 86321931657349) (lf 9297870667660967264284) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 14362001486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 8707836057283482812428) (lf 1826971) (lf 1826971)) (lf 3506485)) (node (node (lf 119307280490633) (lf 774706003769131038) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 1130538755930636302) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 135253084520516) (lf 7315693637) (lf 7315693637)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 819749696624312364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 140754334187576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880275) (lf 1153052362060709992) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286285) (lf 86871619387416) (lf 1286285) (lf 1286285)) (node (lf 25841409253391) (lf 12080185396) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 107761266884616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251)) (node (node (lf 1237015) (lf 7895981168451274506268) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 882790748243132424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 90169885884436) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 10478020865789331144716) (lf 9298023791147809767454) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 1130504671606538262) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 17181769832) (lf 7986815079) (lf 7986815079)) (lf 13087014947))) (node (node (node (lf 4764917767) (lf 100066497658934) (lf 4764917767) (lf 4764917767)) (node (lf 31338833158153) (lf 9298113870836938735660) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663173) (lf 1130522267014070342) (lf 1663173) (lf 1663173)) (lf 1135041812513980596)) (node (node (lf 10671480967) (lf 7084333434206809341976) (lf 10671480967) (lf 10671480967)) (node (lf 4362444841) (lf 963870381587415094) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061571222) (lf 1153012773199069192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178773)) (node (node (lf 118209782161559) (lf 7896026204447548293148) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 747682759690207244) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348696) (lf 17181098006) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490135)) (node (node (lf 122606218043535) (lf 7822194198753371848744) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 16845832248) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 8560262117887677497380) (lf 16577781927) (lf 16577781927)) (lf 878294296783290396))) (node (node (node (lf 9740205152082650513412) (lf 138551552344136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962468516) (lf 7822284274044454305838) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16309199059) (lf 1062977065811017832) (lf 16309199059) (lf 16309199059)) (lf 1112522164304265398)) (node (node (lf 1220629) (lf 10201186328) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1135012667535769664) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374647448) (lf 1153040260990173192) (lf 119311374647448) (lf 119311374647448)) (lf 3178789)) (node (node (lf 48929945346069) (lf 9298113862040845713436) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 1130485979371716622) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 127554489745446) (lf 1925351) (lf 1925351)) (lf 3178857)) (node (node (lf 88253503491431971867082756) (lf 864783492666884136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 2097307) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726059) (lf 9076870032243798425638) (lf 15906726059) (lf 15906726059)) (lf 10603749406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810740295393411107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 963862685005971496) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 1130512369127571492) (lf 140750441906360) (lf 140750441906360)) (node (lf 16980484331) (lf 1153049060304551992) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342520455) (lf 138546787237955) (lf 11342520455) (lf 11342520455)) (node (lf 3154485291) (lf 95662746697774) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 1130538761970434152) (lf 48933972254741) (lf 48933972254741)) (lf 1711436585662906428)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9298122889031309770816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 9003074032256896827400) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 48932092846101) (lf 6346436652957855711262) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 1130511268139532302) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 107764488110136) (lf 1925315) (lf 1925315)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 107213927071788) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 6715425585324827770924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674949) (lf 1130538757541249062) (lf 15369674949) (lf 15369674949)) (node (lf 16040935598) (lf 1153040265150922822) (lf 16040935598) (lf 16040935598))) (node (node (lf 9887652997285959254020) (lf 5829873772398985314328) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 7084369478396991160372) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 8707502788712033533960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249042624)) (node (node (lf 117110136316053) (lf 7822176177757792567324) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 107761669537806) (lf 1663131) (lf 1663131)) (lf 3277113)) (node (node (lf 972878684850667668) (lf 95668115193886) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 1130504671472320532) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 130855172161606) (lf 15906709733) (lf 15906709733)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 107214463893556) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 7896071249239915102252) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 1130531062973005892) (lf 57730333745223) (lf 57730333745223)) (node (lf 64329148440629) (lf 1153056760509939822) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 11611119757) (lf 7895963151853741735960) (lf 11611119757) (lf 11611119757)) (node (lf 855780147877691534) (lf 7896161325630509187124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881943) (lf 130851011411976) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 47830836371475) (lf 783712102304301084) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 1130531058946473992) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 134150351650836) (lf 6510338135) (lf 6510338135)) (lf 3211591)) (node (node (lf 846763051944411276) (lf 1134993975838097438) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 1044920335768289302) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 17181818990) (lf 7986798663) (lf 7986798663)) (lf 878300893584719896))) (node (node (node (lf 13355786375) (lf 107215269199936) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 138550008840236) (lf 101716168335525) (lf 101716168335525)) (node (lf 1810573) (lf 1071965573368102982) (lf 1810573) (lf 1810573)) (lf 7986896983)) (node (node (lf 783713206178758790) (lf 98966247473176) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 8781532959386884407304) (lf 53332287348821) (lf 53332287348821)) (lf 3326231)) (node (node (lf 118208171532423) (lf 864776896805077020) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107875993) (lf 972862741059141644) (lf 101717107875993) (lf 101717107875993)) (node (lf 193520556802136) (lf 101166076067876) (lf 193520556802136) (lf 193520556802136)) (lf 3539291)) (node (node (lf 8191210140077751713934) (lf 783718700582027304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 16845946950) (lf 12953575607) (lf 12953575607)) (node (lf 7047028777) (lf 9076870031144286797860) (lf 7047028777) (lf 7047028777)) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 107213658587176) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 116559507521576) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1130511269750145062) (lf 614467) (lf 614467)) (node (lf 15906676909) (lf 7969885260326791331908) (lf 15906676909) (lf 15906676909))) (node (node (lf 92919001325701) (lf 14227767363) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 95663954706478) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 1130537662727225452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445872513900345000124)) (node (node (lf 83418980840614172431630340) (lf 6346391615862070296604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 639048) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827037) (lf 118756651761676) (lf 1827037) (lf 1827037)) (lf 3309863)) (node (node (lf 84122774184073) (lf 756691605259616286) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 1130522263255973902) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 17181376568) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195253))) (node (node (node (lf 4630618117) (lf 11544059948) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 810742497369554988) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 1130522266074546232) (lf 47834058006599) (lf 47834058006599)) (node (lf 909421) (lf 1153052359779008582) (lf 909421) (lf 909421))) (node (node (lf 11610988683) (lf 702645109988229144) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674252) (lf 864790089333997620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 7305577260705321746440) (lf 1761367) (lf 1761367)) (lf 3219847)) (node (node (lf 117110136283269) (lf 9297915703657241051164) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 138552827412566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 135249460641806) (lf 8389402717) (lf 8389402717)) (lf 3350935)) (node (node (lf 237595) (lf 819742000042917918) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 1130531059751780372) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 129756868477016) (lf 16443613413) (lf 16443613413)) (lf 3359103))) (node (node (node (lf 1543577607) (lf 107214464090164) (lf 1543577607) (lf 1543577607)) (node (lf 7046766631) (lf 11543314476) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 1130534361507938372) (lf 48933166948361) (lf 48933166948361)) (lf 139104664576181)) (node (node (lf 25840603750407) (lf 6420241640352802766872) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 1135006070466150452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 6125057697579801018376) (lf 135804116164807) (lf 135804116164807)) (lf 3178765)) (node (node (lf 100615582834835) (lf 95667980976156) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558569) (lf 1130537656016338952) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054863) (lf 8707836061681529323540) (lf 6376054863) (lf 6376054863)) (lf 3457353)) (node (node (lf 8117414155484147122316) (lf 117658348077086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 1130534358420930582) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 6789149506826970382372) (lf 16577798375) (lf 16577798375)) (lf 107212584845336))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 819750794927980590) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970471896088716) (lf 1130538759688732742) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 135805995245751)) (node (node (lf 1155209) (lf 9297978751853001097240) (lf 1155209) (lf 1155209)) (node (lf 16308936883) (lf 105558351347776) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348761) (lf 8707754990291166740488) (lf 53332287348761) (lf 53332287348761)) (lf 3490077)) (node (node (lf 7896026205551489900690) (lf 10469572636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288604825) (lf 1062934733606715404) (lf 106115288604825) (lf 106115288604825)) (node (lf 843843) (lf 127554355527716) (lf 843843) (lf 843843)) (lf 3440993)) (node (node (lf 417827) (lf 7896017203845363302440) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 16846225512) (lf 12819292319) (lf 12819292319)) (node (lf 128108541542568) (lf 1153022670817132582) (lf 128108541542568) (lf 128108541542568)) (lf 810734798842003486)))) (node (node (node (node (lf 1335431) (lf 1135014319756378152) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1134999473396383784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1044926383417786406) (lf 1663171) (lf 1663171)) (node (lf 909391) (lf 8560262135479863541828) (lf 909391) (lf 909391))) (node (node (lf 2885787659) (lf 1135024762163740739) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 954858784957300782) (lf 3020251149) (lf 3020251149)) (node (lf 134705007239381) (lf 1108016360619688046) (lf 134705007239381) (lf 134705007239381)) (lf 210014640521278)) (node (node (lf 99516339626131) (lf 7822131141761518780444) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 786504) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 17181016076) (lf 1827027) (lf 1827027)) (lf 3195187)) (node (node (lf 119307280507017) (lf 6641602572536254922782) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 1071941932995690510) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181)) (lf 3277175))) (node (node (node (lf 9463472261) (lf 864786796906020910) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 819749695416352812) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200121538) (lf 1130534360702631992) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986913395) (lf 9076870059731589120088) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 6715326495137909162008) (lf 11610988677) (lf 11610988677)) (node (lf 3154436111) (lf 864790090944610356) (lf 3154436111) (lf 3154436111)) (node (lf 65426781003799) (lf 90169080578056) (lf 65426781003799) (lf 65426781003799)) (lf 3326211)) (node (node (lf 7822230218758660702340) (lf 7084324429206577840156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 10402988040) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 1153049057485979662) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 1269907) (lf 7822284265248361283614) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1130538756333289492) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 129757942218856) (lf 16443547813) (lf 16443547813)) (lf 3473791))) (node (node (node (lf 2617368583) (lf 864791188308672547) (lf 2617368583) (lf 2617368583)) (node (lf 3825541157) (lf 11543363628) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1130538759554515012) (lf 1663051) (lf 1663051)) (lf 139104664330421)) (node (node (lf 9961593105863866925062) (lf 774702705234247704) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 385069) (lf 105565330604086) (lf 385069) (lf 385069)) (node (lf 135804116066455) (lf 9002749773083725561864) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 118208171548823) (lf 7084369465202851627036) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 10403020812) (lf 31339638497305) (lf 31339638497305)) (node (lf 6375989279) (lf 118757322850326) (lf 6375989279) (lf 6375989279)) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 6641602578033813061672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 11141341222) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 8781532974780047196196) (lf 16040911047) (lf 16040911047)) (lf 13087473688))) (node (node (node (lf 1122313) (lf 117660831105096) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 100067235512366) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339945998) (lf 1130534362850115672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 135805928128694)) (node (node (lf 10134659219) (lf 10201137176) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 954868679756595264) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 8560262102494514708488) (lf 53332287234073) (lf 53332287234073)) (lf 3440927)) (node (node (lf 1253401) (lf 1134992876326469660) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 1130538755796418572) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1990885) (lf 101166210285606) (lf 1990885) (lf 1990885)) (lf 3539297)) (node (node (lf 1466531) (lf 819747497601056808) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 16510050422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 9002983976757023670310) (lf 7449976939) (lf 7449976939)) (lf 963857187447791646)))) (node (node (node (node (lf 7158066364012550996100) (lf 878300894926897196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 783720897994670124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953868501719538221060) (lf 1071947981182058534) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449731119) (lf 1153052359644790852) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 138546787385411) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 117659421818926) (lf 7315234829) (lf 7315234829)) (node (lf 121510330671253) (lf 140754334695542) (lf 121510330671253) (lf 121510330671253)) (lf 17249042624)) (node (node (lf 99516339658901) (lf 6346436651858344083484) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 1135024762163740750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 1153040261258608652) (lf 1728715) (lf 1728715)) (lf 3359031)) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 140754333843470) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 17181474884) (lf 7315693605) (lf 7315693605)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1135002774548742190) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 891820488761327684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224480056519836713138) (lf 1153055660595642472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1417357) (lf 9297870665461944008728) (lf 1417357) (lf 1417357)) (node (lf 61026049777679) (lf 963869282075787316) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748167) (lf 108860778528776) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 30238650343447) (lf 94568469331996) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072797) (lf 107762072190996) (lf 2072797) (lf 2072797)) (lf 3227973)) (node (node (lf 10478164998020038606868) (lf 10603790366) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 1130511268676403222) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 134156257230956) (lf 7047274567) (lf 7047274567)) (lf 711652308504789016))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 963864884700430380) (lf 3825541129) (lf 3825541129)) (node (lf 1663117) (lf 1044943975603830854) (lf 1663117) (lf 1663117)) (lf 1135041812513849524)) (node (node (lf 11745222791) (lf 95667712540696) (lf 11745222791) (lf 11745222791)) (node (lf 368681) (lf 100062001217590) (lf 368681) (lf 368681)) (node (lf 9076770979996205891734) (lf 1153022668803866632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195157)) (node (node (lf 100615985488019) (lf 100066027552796) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974313) (lf 882790748511567884) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401457348696) (lf 6125057705276382412822) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359067)) (node (node (lf 855771350710796430) (lf 774711501327269928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 13153894427) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 8707836070477622345764) (lf 15503777959) (lf 15503777959)) (lf 783715955829489692))) (node (node (node (lf 79791760605869319544422404) (lf 117653516173347) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 7896071250339426730030) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (lf 2072827)) (node (node (lf 15944596496403) (lf 1134990677303214104) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864357) (lf 7896161332227578953792) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311374647448) (lf 8781695088973470040072) (lf 119311374647448) (lf 119311374647448)) (lf 3195173)) (node (node (lf 31337759301641) (lf 117658213859356) (lf 31337759301641) (lf 31337759301641)) (node (lf 499739) (lf 10403037198) (lf 499739) (lf 499739)) (node (lf 1990887) (lf 129753513033766) (lf 1990887) (lf 1990887)) (lf 3211625)) (node (node (lf 88255274378863047984037892) (lf 7896071247040891846696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 2097403) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 1153052357631524902) (lf 1941613) (lf 1941613)) (lf 1134996726899245086))))) (node (node (node (node (node (lf 1106053) (lf 810740296400142376) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 11274879016) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 1044925283906158628) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 1153051259327840312) (lf 15906726061) (lf 15906726061))) (node (node (lf 92919001325703) (lf 963886874261880899) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884478223274941366282) (lf 11677532206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327403610133) (lf 140754334580840) (lf 64327403610133) (lf 64327403610133)) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 9298122867041077215256) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 12885688384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761939) (lf 1153051256106614792) (lf 761939) (lf 761939)) (lf 3211559)) (node (node (lf 48932092846089) (lf 6715371534432717832222) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 891797947900542990) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 127555697705016) (lf 1925283) (lf 1925283)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 94568939520044) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 7084360466799689891884) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295801989) (lf 140754334040102) (lf 14295801989) (lf 14295801989)) (node (lf 16040902830) (lf 8781695123058330501190) (lf 16040902830) (lf 16040902830))) (node (node (lf 1206980094170578948) (lf 6198808653873847435288) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 846771849111306380) (lf 7896026217641687826484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9002984002601856041108) (lf 9002650693891923230728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162371)) (node (node (lf 99516339626117) (lf 7895963154052764991516) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 14227865684) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 118756785979406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359035)) (node (node (lf 7969822186296669536392) (lf 810734800788160542) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 1130511268542185492) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 135253218738246) (lf 16443580645) (lf 16443580645)) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 98961281540148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 864785692898099244) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 1062957274601717828) (lf 48933166964745) (lf 48933166964745)) (lf 68727329169461)) (node (node (lf 1171471) (lf 756688306724732952) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 116560312827956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 134149546344456) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 47832447049751) (lf 7822203199355556839452) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 1062934733338279944) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338127) (lf 135249863294996) (lf 6510338127) (lf 6510338127)) (lf 3227975)) (node (node (lf 990878240020267148) (lf 7896161313535881281566) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091061) (lf 1130531059885998102) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 135256305746036) (lf 7986798631) (lf 7986798631)) (lf 819744752580083736))) (node (node (node (lf 10134610055) (lf 105558351282211) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 810743596881182766) (lf 92919941079177) (lf 92919941079177)) (node (lf 1941645) (lf 1130534361642156102) (lf 1941645) (lf 1941645)) (lf 7986798679)) (node (node (lf 9597722761) (lf 7896026202248525037592) (lf 9597722761) (lf 9597722761)) (node (lf 92487031301390908245950482) (lf 9298122883533751631926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603593) (lf 1153029265873731592) (lf 48934106603593) (lf 48934106603593)) (lf 3424537)) (node (node (lf 118209782210711) (lf 105563585773596) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703145) (lf 1130522263121756172) (lf 106115288703145) (lf 106115288703145)) (node (lf 843877) (lf 107763145932836) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 303139) (lf 95668786282536) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 14496235547) (lf 12953575599) (lf 12953575599)) (node (lf 13282128667113555558440) (lf 1153052357497307172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 92369916264488) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 963862685677174824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 891803996086911014) (lf 680003) (lf 680003)) (node (lf 16980484269) (lf 8560181070686570725444) (lf 16980484269) (lf 16980484269))) (node (node (lf 11342651529) (lf 14228676692) (lf 11342651529) (lf 11342651529)) (node (lf 11745452171) (lf 11677581358) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632852) (lf 140754334613612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513899808129212)) (node (node (lf 86321931657363) (lf 6715326497336932417564) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 963886874261880904) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 127552744914956) (lf 1810643) (lf 1810643)) (lf 3326247)) (node (node (lf 101715094462613) (lf 92369580261406) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 1044920335231418382) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 3228021))) (node (node (node (lf 2483200005) (lf 1135001672419213347) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 98967589650476) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 1044936279022436408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909417) (lf 1153056757825585222) (lf 909417) (lf 909417))) (node (node (lf 1155211) (lf 7895909108658213191704) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 864790089736650804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254343) (lf 8707529810309797806088) (lf 65426915254343) (lf 65426915254343)) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 6420241642551826022428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 16912449632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 17181032462) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1062934734143586324) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 130856380121176) (lf 15906676933) (lf 15906676933)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 954857684640317484) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1098986071620747332) (lf 57729259970569) (lf 57729259970569)) (lf 134706483601589)) (node (node (lf 43432789794823) (lf 7084324427007554584600) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 7305649318299359805448) (lf 135804653068487) (lf 135804653068487)) (lf 3195149)) (node (node (lf 118207768879251) (lf 9297942725255005323292) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 1130538755527983112) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1153051256911921172) (lf 778327) (lf 778327)) (lf 3457359)) (node (node (lf 1302559) (lf 10603986974) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1130537656955863062) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 7969741127546529169444) (lf 15638257863) (lf 15638257863)) (lf 107212585041944))) (node (node (node (lf 13355901063) (lf 1135012667535679552) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 7822239238048180518958) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556239) (lf 140754334302278) (lf 61028197556239) (lf 61028197556239)) (lf 135805189939383)) (node (node (lf 9530605704) (lf 864774696573861912) (lf 9530605704) (lf 9530605704)) (node (lf 12282388627) (lf 963875879145504832) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 8781541966586139164680) (lf 53332287332425) (lf 53332287332425)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 954848888547295260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084382990303170461848) (lf 1071941932861472780) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 106994141370981130044981282) (lf 129753378816036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473761)) (node (node (lf 1351843) (lf 810740298346299432) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 15838961772) (lf 12819226783) (lf 12819226783)) (node (lf 128108541542568) (lf 8560181054193896308774) (lf 128108541542568) (lf 128108541542568)) (lf 819744752982736926)))) (node (node (node (node (lf 1597575) (lf 783720904101576748) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 138549740404776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1130531060959739942) (lf 1728707) (lf 1728707)) (node (lf 909359) (lf 8707836088069808390212) (lf 909359) (lf 909359))) (node (node (lf 9597722763) (lf 786499) (lf 9597722763) (lf 9597722763)) (node (lf 7315234859) (lf 116559910174766) (lf 7315234859) (lf 7315234859)) (node (lf 134704738771141) (lf 1130538762373087342) (lf 134704738771141) (lf 134704738771141)) (lf 210014103650366)) (node (node (lf 117108525670547) (lf 711654509474201628) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 963886874261880910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 8560027917512914272268) (lf 1827019) (lf 1827019)) (lf 3391797)) (node (node (lf 119309428007063) (lf 7084324430306089467934) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 1130534357884059662) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 130855037943876) (lf 7047258149) (lf 7047258149)) (lf 3342711))) (node (node (node (lf 10000343173) (lf 95668451000366) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 7822239236948668891180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 1130537659237564472) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986896979) (lf 1153052360986968152) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155205) (lf 7084261376612771282968) (lf 1155205) (lf 1155205)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 91268592222216) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 774704903049543708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 16845438984) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810645) (lf 9076870019049658892302) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 1269899) (lf 864777996316704798) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 10403102742) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 130857453863016) (lf 15369543845) (lf 15369543845)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 864791194952532022) (lf 4764852231) (lf 4764852231)) (node (lf 2751766537) (lf 7896161321232462676012) (lf 2751766537) (lf 2751766537)) (node (lf 1925323) (lf 140750642962500) (lf 1925323) (lf 1925323)) (lf 134705544077493)) (node (node (lf 10671480971) (lf 94568200896536) (lf 10671480971) (lf 10671480971)) (node (lf 385065) (lf 9298023804341949300790) (lf 385065) (lf 385065)) (node (lf 9076798002144061571270) (lf 8707610875103090622472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 100615582834823) (lf 819740899323330588) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953443865) (lf 16845471756) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 130851950936086) (lf 778271) (lf 778271)) (lf 3424597)) (node (node (lf 10551960982613777399822) (lf 7084324435803647606824) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532543) (lf 16845684774) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 8560181053094384680996) (lf 16040911015) (lf 16040911015)) (lf 1134996726496591896))) (node (node (node (lf 40134926082057) (lf 589891) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 864786790799114286) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438002440724053245970) (lf 1130538760896692312) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1112522164304265398)) (node (node (lf 12013723795) (lf 1134990677303164952) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 105559559356480) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 8707836055084459556872) (lf 119311441764505) (lf 119311441764505)) (lf 3490079)) (node (node (lf 13745439023113) (lf 7896161312436369653788) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495894168) (lf 140754333827084) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876163) (lf 107763280150566) (lf 1876163) (lf 1876163)) (lf 3162467)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 16846340214) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040960235) (lf 1153040263003439142) (lf 16040960235) (lf 16040960235)) (lf 86867861594142)))) (node (node (node (node (lf 1089541) (lf 819749693805658147) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 7822203208151649861676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 1130534359494672422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040935654) (lf 1153056757691367492) (lf 16040935654) (lf 16040935654))) (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 11677728814) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 5460875831733246869512) (lf 134704470204565) (lf 134704470204565)) (lf 17249042624)) (node (node (lf 117108525703317) (lf 6420223628153316507676) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 786510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 1153049057351761932) (lf 2056403) (lf 2056403)) (lf 3424567)) (node (node (lf 119309428007049) (lf 7084333437505344225310) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 1130485979774369812) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 118760544075846) (lf 7852564549) (lf 7852564549)) (lf 3375485))) (node (node (node (lf 11074117765) (lf 819754099167117364) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 864785691287486508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1130512371275055172) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007157) (lf 1153056760107286632) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 6420223625954293252120) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 98962489589812) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 118756383326216) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 47830836387863) (lf 9297933718055750565916) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 891797947497889800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810589) (lf 118757188632596) (lf 1810589) (lf 1810589)) (lf 3293509)) (node (node (lf 10478164998020038606860) (lf 1134993975838048286) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 891797948437413910) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 135255768875116) (lf 7047274535) (lf 7047274535)) (lf 878296495538143256))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 7046897705) (lf 117659287601196) (lf 7046897705) (lf 7046897705)) (node (lf 15906463941) (lf 1130531063107223622) (lf 15906463941) (lf 15906463941)) (lf 1103514964915290292)) (node (node (lf 11745353871) (lf 7084360455804573614104) (lf 11745353871) (lf 11745353871)) (node (lf 532525) (lf 12214452278) (lf 532525) (lf 532525)) (node (lf 9076798002144061472918) (lf 7305793433487435923464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277077)) (node (node (lf 118208171532435) (lf 864776895597117468) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1130511268005314572) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457348696) (lf 8560027923010472411158) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391835)) (node (node (lf 999886538786652302) (lf 94569274638376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 13154607172) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 9002983975657512042532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 107212853280796))) (node (node (node (lf 9740205152083657170950) (lf 6443089987) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1044936279962468488) (lf 864786792409727022) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430134419) (lf 1071984265065775208) (lf 14430134419) (lf 14430134419)) (lf 2056435)) (node (node (lf 29139004465171) (lf 7896161310237346398232) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 116561118134336) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311374647448) (lf 9076842994153359736840) (lf 119311374647448) (lf 119311374647448)) (lf 3227941)) (node (node (lf 48929945346057) (lf 9298122869240100470812) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 747682759824424974) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 130853024677926) (lf 1892547) (lf 1892547)) (lf 3309929)) (node (node (lf 88255274414891845003001860) (lf 864783493874843688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 747687708499165220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389501035) (lf 1153029269094957112) (lf 8389501035) (lf 8389501035)) (lf 1134993975838007326))))))
set_option maxRecDepth 524288 in
private def p22754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1c1fd4f818ba209bc04045698ad2159c7bfc32504450c2e186830b074517162e28f6b00ff07a403f4f7d8b9e1d6a7bdc57f0b020072199c33307453de6205832b1eba3dc47b5cf6b0e913cd602885c48f2f1cb43cb423d83e208f2040c5a90bdd01fe2e38f34800301fc00080809eef0cdc11e4eed8812009c210418f831e3bb27b9c5cb0c453c862088f728e773c8439d4f7583d2171c19582229ee7010c2144f7183d217241114ef78ba23bda7b7c2b504413db615980e48b8b102c2e284af08611e4e3bf85e68e0b0c9417f87050f251d1675f87449ed71d9c3864f698b22179a7b3c5d30cf6160c31444bf898a12fc2934f65856e08827b1c6110b06196226fc4090b3e120c21044dd89ba145426f4edb80e23b6a7b0c48508413c5e2d984971e2d39ae2088e6a9ebf0cac3c94f5d8b8a12dc2184f5b9e8a01443bf807d0d931d9c364443b832a018404843418bb2019421d433f867e0e3c1a04f578b4e17ba3c9c1e91ead1b663c986d89eb3002c00381689eaf16fc02c8222886b104c21a46e383d203cc0bc83250446052438587810dc50c860358438863b0c841c3831c9d7b01c475e4f5582aa156426d4f53823e14ec2524f51898e10d27a7c5a90bd105c60b88ab9076e289a0b8c3ad074e0ea4518416d82e2004c0b64f4d9b9235cc1808d489e9707bc01f820e9e9323941ab8ab69e8f03d409746618c8e25e232ec6610aea19727a2c5bd0bcd3d0e2db82168927124c2934f418c72196a79fc6390b66196a79ec3eb06713cee2c5801c853f15c42b9862083fb079c015829f03f91ece07a81348cf319f434f46758cea15f433c47a187061e843cf472b87ce3b4a38fc7b907061cdc395432f865e1ecc3cc871e839706c40e5447b88f618f23c6c79d0f193ce60f9828b00393c760288f1c9e6f394c1b6812e9e6b0c9c1114f3387ce0fea798c2b30c453cbe2e4842f881610ba796c40b00ba10c2795c04f00ba33c2794c2e907453c9e0f885d70b193c9631386c29e4701ec37ec6fd1e431e7436247138f261c4a78fc6270ef53c76205842f1e3701ec3a1c7430f361b0a78cc28905891d5e3cc87569e2f104401d84288c77163433f863b0a4d3c562e585ea8f431ebc393420183ce3ad410046b98f421ae43b5855e883f102420f4f138f361d0a788cf111af6090c6b64f1184b209346b14f0f83ce07f2786c2c50c453c2e2e585e88e0b0d64382879b0e413c2632a868c9e0f03d40984e6f87da39ba782c1af07b604f40ea4f03835e0f7c06881d68c971944325858c9e031dc43b9873283c306cc0f046ad8a5613bc2ad468f8a7a1a3a09cc67d0d1a1a3c31c85ad0b1904ce099800b027110160f780390b6a0c441388214880710141c284028d57001435686aa887b01bc21e4eff8ac23bf634b8efb9cb21da2373c7990dcd10f620984d50bb210f277cc5ab04d217b277bc1f1066a09b411e475b88261d6a77ac49b09f93bce17883a29de30ba419d4eef9dca1c8a776c0f502dd1c963c08724886f104c21b4eeb882207bc022801c9dd311e429346dd8f3a1b72773cb97172a149a39fc7670e7d3b963ce86fc886f132421b4ee38b9e3b7a3adc4c908751c0e0208315026919de26386768d6f1adc381409d836e0272378c75b0de13b8620984369dbf104c21c4edb88263b6a360c6f90ac21b043ba4ed79dae1bc2733c61305951d3e733874e9dbb17dc30f4edb8bba10e211fc1f1047d3b6607a81689daf1ebc3b44ed58252045c00e41238226048c00e4ed385120b2a0e4c53b03913b4629b84a29d9f104c21e4ecd9d721582765c36d1d353ade0d88eb69d9307c42ee823e9d8f0efc2004ec588f212a2761c73d0da31e4c36846df8f021b7a760c67d0d1d3afe3ce873a9d7b177411e4ebb8d521daa75cce610ed51d6e3d7879e8eb31dcc3ad46bb8d761d62756c1b11d593ade29f83bf03953ad639f87670e013ace29e846c9d630ef47484e4b8a7e392a756c5411d593abe39d879d0ef93ab61e681ca9d5717dc3084ea98e321e643d24ea785120b1a752c5cd0bd117ce2b886728be317c42b885f29d4715f42c1861e9d4315c42b9861e9d3f1afc3d447ad813e17f474847878ba619ca3c1c7ad0f5e1e0a35ec6bd0f0d3a0e1da8e829d3b39643cf4e9b877a0fea74cc36d07f53a5e1b48e509d2b0d0c1cb82ce9d2707cc0fa83a29d230a241564e8f8e0a1e6c39c4e8d8cfa0f2c30786908e2339ec1fa46eb8e621aa63d186ea850f1aa438882869d17080c1e182a68e2f1e8c38b4e89882a105c2934e87861239fa742c0fb0c7e1292741c5350c061a1a740c2e91cff0a241e183a29cfb06b429a81bc9cf739843984e79878a04747234e778396071c1e281349ceb0d940d44e738a6a1a12738c125035539be0d9815303c139b62d385e89cd716cc2144e698df6189e3cd87048c4b18942bd86268e6b1b0439a47778d521ddc2b74e678f121ed255dcad9068e2aea732c0f50039078e0d981e29cc711e42524e618f461e8272fc72f1cbb1ebc3784e5b8f6e1bde3b986f69cb31ebc3d64e57813e0ab272ac50908e9394e1b38e5187760fea727c3c3055139363d687af0e5d392e0d880c50792072a376c5470a96270a35fc6bf0dd939262a38560839306c408f81c89c8f06c40e44565835a14bc1d581bc8ac706bc2a583d503a914162b285050ac5) (q (ReplayFast.packedGroup 6 0x40de020820ea06b04ec331833ca067089c162503186c217c2817c06f1dc10ffe1f2836307fd1d0e02784470b9201f43a184309fe3168c7f8502d8b5640ae01c82129ddf400c17e8eee8387012c03c4137807a04dc0d881c30a4d39960338e64a05317241104f239e463fc2813c6c900011c0e24d8702a04b00947919018a04701ac7d34f6f89123dba7b0c4ad06463d82810cebf203f009c807479580d21e5280ec5bf0bcd0bee1df83fa83f70bec0fd44c18b6e130280dc6fd03fd4036020900c9d9f15640f14315808216d418a821489a3134476750198b2e3fc280bc3e51d2d4056013807c8b07160c2b9865ea0270084808c04b00f513060228428897b130425e85268f271b243c9500f8b2a107a7ecc0451fb139ae0218e6a9fb309a47ec4f658b863d92806c2730b56402e1878214a01301c4771500385fa400a803c06f1dc540162e78320a00716840ff50018b46107a7ffc2e906793bbe77783589ffb1b7c3854ffb80f63c9411045ef8b9e17ba7fcc5d10bdd3fde0368fd89feb018c0484ff38d4e1b340544ff180560a647874fef80620bec0ff4fed80b20c941114feb8eae1d4a7f4c5b504293f9e17483eb06793f9628684da9fc715c476f4fe187863a42731c1251cc53f7e0a780f893c7093415a89e29fbb01840c980909fb70f9c7294fd98ba216ac7ebc23d0476085474082129fab16dc10a4fd3877a0fec1c882ac9fa316dc1094fcf8072083a4f9c345067e0c944f94fcd823a0f147e5c53f1c8d3f263be8ebf083d3f1e2df825304413f1616185d7047d1e561618794893b016c24e4fc386c60fea7e0c3e507f91d1e2af86b10ed510be02b842f05721d1a7dfc2e9062d3ef6178847a9f770a442c64ec38b36024c016829d01523b0c20f4fb9894204d27dbcea11e293ed636a80d29f673a8c33d4fb18d5215927d7c38903953dfe02c8f7e9f5b17547674f9b8b2a179a7c4c77b1e893de608c80f89edf167c2104f6184463dac2184f5d856a0882392c72500091abe35780d49eb717342f74dd387d207726e6c3ed03b91e66545814714d91b663cc8dd3049a3732357c6d90d5d39ae24f8e6a9e5f01947704f1f88b20272602cc03180a149a74ac3eb1d290d264d7834913513c2e359870c9e13015415a85bf044139de7b58f709ba316942f442f7852a0bdc1c1474b8e963cba3d7c3eb06751e8e055801c8f3b3a8478547979d461e5a3cdc5cb1db91d2e3a5870f04411e6612f82491ba11e562eb823a8f131b7c002478188923d6a3bcc1b11ced1dce2df8f1e8ee301747c4476780963e6a3b2c04f1edd15a602c85688ec701747bc476188163d723afc67d1e1106f60d681bc83a306bc0e841d7835e075a0fdc1e703f507fe0f381fe837f06b40df41c1835a07020ddc1ad0375106e204841a883b102420e44238812108a0ecc1af03b107560d781d483a706bc0e9422583d2089210ec1e9043910c62058430844307a4110421f83d2087a39bc44b1ec11be639b86f88ddf1cdc37747158ee61c523a8c7730ee11cb63b987508d6b1cb435a46cb8e5a1b2a359c7670d651d263b387488da71d9c369474d8f121d3238cc7990e311ac63d186b087071e8c1c147298f5e1ca238ec7af0e391d763c0879485cf1e7417346cf8f3a1b3a353c79b0d4d15be3bc856e8a171d9428547538ec2142a394c75d0a151c563b1850a8d631d7c28544778ea611da1c1c72907050b9e38a82e6800b1ac400246af8d5e0012353c6a700091ace35980048d6b1ad40024f638d1616b47b14f8783623e1a217c057085d3dc602e8f709e6b111c79a432188260c827a1c1ef1e8511ee33f847a83fb16740fe4f2f80ba3cba347c67d0d1d3c0e2aa8f029d370f9c74d443780de10da3adc06f0eb53be62e88ef881f306d407c463d8cfe18f211dc1f1047508e60f88238838b06c40e241c78362071a0e6c1b10399085e0f78216842b07bc10a421183de0842109c1ef042508de0f882368d1b19f434642f383ea0bca107c1ef041d077e0d981de83cb06cc0f241dd83660772348c67d0d2139ce1dc8e729def01b477b4ec980e23b22746c53d1d193eae1cb839106750ac60a5801c85570aac1c482b09ec300c47b04fa980ca3e9e2ea8ede8683104c26383409d030fac740470f8e5a1c3a7bfc2511efd1b9631a84b706561b923cbc5d30ce11c1612887048dcb052433587970dc93c7e128807f1e3e179a7d2c5951e890cde0f883370bb608e27bbc1f11eed3d462ec8f509f471dac3aac7a30ea93e7617a810c9ec310242ca8f60893b102c7ce4493893a124a7d0c1e9057a0882210c40908413e7e2c985e6844707a41114f7f83d216fc7bf4f9d896210c27b2c1e91ec93e6e2df8f6e813302642934f9980d63b3a7bbc5db1eed3e360cc8f8c9f2f3c9403c4f958e1e15bc39687789efb01bc7be46e380b21b8a252c53709493e4e2e784398826019421c4eff8a923bfa7c8c4ef12011b563cd86d49f1f066c7c6c03701213c862d48f208f231c3c324872d0f213c8624c8f208e4f1ebc39383829edf07a41258f6e8c7318e43384f8989623e22217c5c108e210ba7c4c40b049e17247c483251ee13af60f88ebc9f1719ac3cb870e8957063404844a7894e143c25545c580ba1712214c41108513e267b584308e8f035436c87469f0f14ec0e34f8587120b127c1c3e50672) (ReplayFast.packedGroup 6 0x11847d38b3b089e11243634b3b967e110459d42e385c62d663178bf08f27039407747678c5e3192171cb5905c62cd46028021003e09847d38edd0b72175c607804f183201ec5c386c30c4e1d9a389c5d50c3d1b1e7d38c3c85c7007c2fb8b3516b2301401081b7036a3bac2d8826100a201ec36286c70d921b3c389877f0f263d142c98c4f18ae06dc0d9868b0c221a9414983f1061e0b8c7b68b828f272cd45ac8c0504c200843c94c05836e06d47758b5d0c5e2dbc0138fa71f8a2d825accb35003e18bc6028b5916de00947d38b611f8a11845ae4fc580a2098403d86c51d7e403a602c62f166a09847e28c0500a240945e94fc59f4e2fc2602c2610bc2149428d85130a423014812862f009e012c0268c65181e2e1c5df87951f8a0cd4140442f812611c42174c9584b24062611cc950bae174c6114c95992a176c60e4ff980a210c27bdc5f71e4d16ee2dd85e69e7708341534ec3836a06dc2c48f3a98c3014412d8c609917093c630c18700f92eae0da81b71ef52db62d48ff88dfb1bf403c401f803e2fba5a3c04d02ee01e2187c0930151007e187801f168e2cd2052cbe308822faa00fcb5516da0c3c00f8c8b219a01440528631171e318415982c3182a092c2e4822118321c1c2218ee5188607f40228c06814b0144205829d003e024c3188ec3188601140218c071756079c12b81fd0df61bfc38086a70da21b2405280fd00f13b0e2218ec2a19b3e9c3188c5ca19718c45f54f4f8b963d3a645cb6d0b9614942898f4f08d92d1e2928513168d311e2a590a8981331840774b6d8c5a2fc25a3c03b08d9206607e86b2861f311c187838b073a0ab429281b50726144c0db846d082200740f882c718c231ec40c8c09168e2db2604c299053a302263dcc7b05720ad460e4c7b8a4a146c289852116fe0adc7734c61836e06cc0724c478a4a06d428981b7188d2d1e5ad8b5316b20ad414d8818861f0c3c29281b50a2606dc5a3829b053a2d64623ceeb08d930660db81b301ca0acc7fd4b478a4a144c5a3846c97ff0eac5d7c3d507e92e4e5c98259049a2ffa5c9cc07048630525a3c38b073a0ab40db81b5082200748658b93168e16042bc824104b2090c2f68c14972706dc0da8eeb17a52d1e0db81b50822007440085870b023bac1c98b4704fa03ac8628622968f16042bc85e8861f432c0da81b716da3064187801d03de15e42c08c0904863b7c6308b470e0e3b9480c85e918f52d1e0db81b30b9201745c9430f87160e7415690cb18322db40db81b30822104c6238c61005a172402e830f18120a642d182431e1e2ebc37d430f9832104c630805d0b921044623802d0aee06dc0d98213042e09041878c7b04ea2d1c221807b0d862ebe3138b939eba08847b68b92861f090460c841318c21044623802d088216541878baf0e7e107a5d7c70d1e1203ac5c9430f8822311c2098c61088217841208c1900ba00b45a3827f061e0c4403d8baf19161b1475f8f6ea19714940da8513036e07c400e841108d91e4e02885bd0b2a1e4c03d4819836a06dc40c881700391d7e29c83c70ebd0dbe095811f06dd4326113836504fd431e092836b034d43160f981f10589430e297904aa1833ab401e8ea882cb057c0b2801ca17f15240d6852f0d61194e14782ca8c9b1934329858ca17b0fb42ac816703c142ee2be85710cbd42e61f6815303b942de2ac815503bd42d62ac815503c142ce1f6816303b942c675d855ea15f3aec2b050ad83ae3b5c28245b38b6639ac21490ab81820732854c1d721373b5c2af507b879a1a32830c54120f53aa62a0909a84530e241c2822920c10c1e7548306a13f150484f50a7845209e2166c365045a09e2164c2cd07220b22852c11f1f0d422e1e2908aa147185472250a187d6089c7d5cfab058d427e08e909aa13b02ec756509b879a391a84cc3cd1d5a119c34750978176071a84ac3e7058d08e62ed8238a12711fc07c509187ce3a620ecc55707c619a40ec47a580d208da247c48f0f49423e30b908d87c6155c34b508b823a0712844c5b10425413e07d904ea10f0f9c74b4699877641120ecc1470d32396c0ec4e67818e399a842c5b10421420e11382c6a103084483fc5b50b621a4275bc0bb1d6d41f63128e3aa0f70f347604757879a0722247c757091d41e61178f3ca0ef0f5c34a505f8aa6417a7e1c3e51f851d661d986470d0912ee3ac84baa0eb0d841fd507384060bac18b5071879202e40e2810f0236020c0478f3920b502b605a80aca0df15541f1905ea0db17442f4506b8c2e1a5a056c0ad003941a610182788b5f16bc21447838f0618ca833c0690595419623e80f8a0c708bc830c0dd0589417e30a8696a0b702e40e282ad054e046c82d505d854e416e2d88214a0b30ee429a85fd0d0d415e1018318a0ab0ef4822505388f21362828c0b91d59413e31f831a838314d40e05047824a0c6a7d9c0bd05591c6e2e98fb28e3319a417290468d13396c0eb43058bb210d20e0c2e50766191c08583050e361c6435f87a503821a2404f85fd0559413630e8696a097040c0de44758d2e1d3c23a50498256391a38ac7150f6d122e3ab848aa08f1c7c34c504587ce1002821c3e7059512462488526a08319a434a503f8216070281ec36d080540ee06f82ca8eb31d643db44398bb210e281cc5b5042139461f2835b1ca1))) (q (ReplayFast.packedGroup 6 0x2d9c5b2852696d30e441c282a896c30f140e44771812600a43b84b5d8aa204fc0ea4b558abe3bec34a4b5387d640ca59dc15307da0ce259ac397070e080c1544adb8a6a06fa3c0c53f03951a3e307868e88d300fc152821688bf117c23485268b5b16b47bd44e9804e16543c085bd0b2a3d14013877d0ef63afc789842109d23fe24f1c04f1f8d211601d8090901b018407a818d02dd200609f8141135d146e0da81b70a351e26345869a8ecf0c040ff47638656217a31ec06701c90e4e1b6827881ab017c56d40738c7a01cc0328c01170501ce0398b350ec603545f7839d07261184233801f00c6017c162876700be2df23b3c0631e362f5404289e28ec703545f546d780ba1b5a3a5c5c900ba189c798822081ab035431e80850be118f60398b34885700cc2d18f0e81ab2fbc31e8bef0b4a2eac2f4407397de03540398461180901ce5f780730b9e374206acbef00e6169406a85cf0bd103565f18bef01aa11842338c0881ab2fbc2338bef00e61e6c02880d500f61b0c31385a50e9641b42158c1918f640a23a5c05100f61b0c313801f00d22fc47b28bd48daf17243a5463d800e119c00f45218b463fba28dc1ef007e0072217c5951f9101ce039846717dd01ce00f807300d210bc40080d5003e01cc034842f17de1b5c422851b0a4200843178b6e8a43007c02480d500f61b0c3138fc7056e007c02480d500f61b145f784612042312a28dc01f00922da460a8c7f0042313a217c6d717de21140398bef0bee007c03380690dae012406a842f0a362d846078bbf004201ec36186271f8e3d7c1598bd918d5146e06a801f00921b5c039806900ce2fbc2fb842f16aa0354010807b0d8a1b0c3138f13176e2fbc2fb87610a363f1c1598bd920421184629451b8c262fbc6118edc885f31745b48c15178a00842e4876300f6320c3618b9317b101ce36b807318ba2e1c06a8b6117de203480986c30c4e3c24607863d0ecd01ce36b801f0092035421784490b7a01cc28d802100f63c7436186c91e261dfc3c485210c5e2e52290c06d16f2184c2904789803e01b45f784710a4218f45e545258bae187a290c0490ec2148410c8c2317de118476e8c4a8a4303547d2451b889203545f78b530f121b1475f84611812403c5ae407397de01cc2308c0880e70e4c1ce82c500ea007c03985bd0892012406a8bef0a4a146c2898521036601ec36186271e2610c42568b8f16fe3d947b88ee7064617dc0b68b3b17b22e6259dc07b0d86189c59d807f1716065c5c04b8f8892007c02480d500f61b0c3138393073a0b1406a84491e12189460c442f803e012406a8bef16d22e3c0108bdf00f61b0c313842f178a01b460a87658b921d92217cb8f16d2007c36b8075027601cc5f78bdf085e31fc2eb8edd17dd2036227880c97bf112422184611885200660a862f18391e268098b548daf007c035807501dd1b3e7668686873317dc19bc5d50c4503565f7824118ca0cdc3c483991806007c038824118ca0cdc1cc8c03003e30bc3c4806900da0e7428d83930a42098462e8bc5171e1b3c06a8c3d059631fc2708c8305722f7a367cc5d08e231fc31ec5d71db90e661308257180d0cde4008b3481ab17dc6328241073214843c48c2f04c2095c62e8b8f180e01442d88c03003e2da400b80070042024c793821504260c44149863d066e0acc06a86cf0dad30be1308c2e98cb09042f84c03807e300a61ec39d07260cdc8338f76980716c4152821295b7039c00f49a194e2187456d4799857a11c43cc89a09803001c01a801e97bf12dc5454bd98ba6188a400c0ed003e018c12085f110012e4e1598627044117be13985ee8dab092c15a817d064a070c792821c8adb39a47874143848e01ea069c1e90daa189c110821d01a615b40a186a697072eac76f4b5b8aae075a5acc06901c9276629a83b90d0d219672f83f4908b2fac2278449101b118461e480197d609345ea47898496098460a46cf8d9e0c3a3b8c78902191bfe23082ac85c73abc7cf40a5888e1dc200fc01f05c61184052839d07160e4c37f82a7040e0814101860703de09d41388bab1d86163420983fb1e3621144328bd9011e0d4c3e646ff803e0b8c23080a5036a06dc37f81ef0b6200e41338275042e00742098461073a0e4c0758b7d058a394c78d8bd5056a2e0a37fc01f08c22f7c171801f08c202941208b55005a2f4c14c8ff10dfe1b441878800901700cc2d18c651fe120060758b7c814b3bac2f882e3073a0e2c05281ef03e20a9c5c988011802202c14c80eb03e22d6c1c990c516a60ad4401480b8b0207bc76f8c031015029679a838b073a0b8c4068039054e3bac2f88f6d16aa2f7c14c89d9014a3e9c5ac4f6d80722f4a79ac2e3101a00e4775825917a5203677581b7036a0074406857705c6093412c825f1e6a0242601c44118053cd65d58bd317aa2f6410a835f0479203620985f1101a3c6e0528bde9dd717c45f54c659d6a107a600cc0116b9315e2fb8f7298030a6460041fb8dfa07ea20ec73b0839313e03d8f251ec91b1e0278f971ec90b8e17186c717d530be12e8c2e98332d6c60e8c0f085e2dfa604c021004e2d72363c6c7003e16941ce8393181241b41634c0597be110c5f14b83943a0b7c53b4b3f84ae3fc2363c2e30d8e2faa59dc0511e363cd2363c79b003d0b8e00f82e316b2) (q (ReplayFast.packedGroup 6 0x17a413d503f86d6082404682788a670ec4299903e990708dc641806d0341455e0d681af122d455682f8b1e818314fc08d80c09677053459d43d9850a0f628a9c36308053c262ac8f089f2f0f247cb515186a22c1a81cd039210a3d2c5d590370a39030606081c694cf299c1a38a72a29f0eb4343463b8bb218ea898c285075e0e0a74ac0c71d293fde1f5822707c6155c5c18ff7067517de75585f7226145361e583a2a297109c02351498bfa0aaa87bc3e321ed451e178833aa28b089c1f5904ea287089c1f58ea6a0330f5c80c5141a26a1a5a89fc5810b0e187a89ece5d1cb2399a89dc69b20a941d61f290748d1f0f2c3475139a22e3a7c3ac5135877244d289bc35321b6301289ac7b10f72318673e8c60a26707bc0f8827a8187081406182aa951b185c30a8a8ca26315c43104e9987d23a62197c141065d44be1f483bd08013c2e2058f0a9d2b04ec33186131d2944b633a85dea257173c2c6416787da059a894c2271d293c2e02e8f0b17d5449e1f5822706c2449c37b87b7171e423433186131f55449e1b083e30aae2d6c0ea80c7027644965a98397170539f61dc8e7c96770bbc5c143d987b2185c2a78718865f0f74334832f17010cf685c8153067a2cea891c2a7223716c488d5121845e0b1288fc2ef074544762d58214a23700e410a51198b560aaa73ec6a91cc239f417f8e72a22f0ec4299810b03794456398911387a20fd23d6c3b90a6a1aa473087ac9ccf0f8c7334c4f87b6313a888c5710cb51eb656d87ad0d0d443e1ee905ea21b1aa40de4fd5808a3f52885c5a70cb544263d486bf1809441e15682a9220b00fc7f45103807e00f418b510195d219a459550e5a1ca1cba87fc3d720bd04c60038130a1fb155c1f181d4a1f70f1c32a85390d212dfe1f18b7e96b70f8c5ad4ed1884e04b4768451d8a6e11b428e84a8a1f343cc01c831689e713cc4844f359e6a2c1a87bc3f51cbe412266dc3bb1e6509461288cdaa1eb184c06382c8a033406434b4689a11a0f8c2ab8688a1e70c5c8738212a1e316c430850ef8b4a43b62f5857b8af618420b1c16302ba0072875d0e900da0b12645c67f191543a616582c50baf175c11e4ee98a6e3ba2093c53f078a049a37ac46b0951062637a86e703113f462ab83e31cba39647e850e7862e16d418d4c5385d2314a414c3190b6220a2872ce59171d438e2d88eaaa1c339ec73941678ab2059c0f250df8d7e1eda836c3e91d2d0cf6836833ca1bb1a8c3af50db8dd60fd286cc53321b111d62a98474a1b304140de507982ae41e281ad035160d0c2633e83c306120aa428983110d21435e2bf85850c3d006e007801b0261004600882369fef198c09d8ff6a1ab0ee473e50d38d36100a7f7c3e30aae3fbc846504f87c6413a868c2e90671433e0f0806703c5433672c8b80a1571a6c200507b856e370a838c397054d312e29d8c4aa0db176c034823aa0d717343394d638aa20f8c5c081471fdd0916122825b049e358a122ccb7048a32d2833cdad1b5e18ac6d5504f85120b1475380c70c26413c5ad505780c608f2827ce5b211941362438684a097153c60444f3962a13cc5934c658a763192824c5571e093b260038236847308e4764823700da1372820c3ad0d0940d64848357142519e633c8bfca067198c5c7502d8d460f1c3474e8984060aaa09cce89027140a62a9904ca04b065c0f0501998c21ee2809cedb09b9400675e84dc9fef2e3c7f7ce5b03a93f465c7903503a93f26287851d08d93f1e0fa8ec29f770f5c7dd4e67a11a399c5ad4fc59d3e2b6a294c5291cf13eee3cf87ab1f4b2dfc63042b182a20ac27cbc0c503893dde0a590649ea713dc23c8f529ee714d43434f6f836a0bac73f4f6d8a6a0ee47b681bc81c3038c0704127824e42aa7b6ce9f1ce53d7610d8a129ea3196418d4f43822a049c00e4f3595d20d3c4844f23863a2f142534f1d87a60f544d14f0982ca0782775c39707120e747434ee7872e0e2418c40e181c2007276ec111003920a618c831b0082084a413c82710521632761c2eb00393abe601831e9d0f3a4c7dd83a299170bb41d142af855e0c7a184c3c30611320e031823698ff0a241e180731d0e0a9a63dc55503ad31ae5fd8e8086130aa418483a298cb04ac0e64b938a762e4a630c73507e931761ea81d698a70fb41d14bdf878a2f7a627c1470aa20752625c3c30256310e06281cc987b0a3c5a942af872e0aba617c2890551308e12b8f22983b2de483844e9888213a2363c24b0d8d1b5602786d49833013c6454c15888e3182607c2691fed30261f0906a980f164c2dd47678b421d9a166c08705992d1e0118b46980b0ec48254c018786415a5f8c0551eb911de207847685cf07b4173428783d60a1a382c1790e092e3e2ab8b8e97030f745c04adb87722b6a5f7c03320012fae02e90288eb314c43ac4be380623dba268c5d509a12f7e29d904897ab0934784476188263d4202dc05b0ec12f2e1df81c888d316c42344bc5808a3f425dfc54120f52ede13a902c975701147a14b99a0de3bec7244b9587d242d25c9ce470396025c76a4b8f87c61a525c5c3b90a6a1aa473081bd209e39ca5c3c3c7024a195418d4b83844e3cf25c0c54f208116ce29f85b296ff155c72e8e5903aa0ca434a4b7d8a92157a5bcc0b921152dbe05d90a496cf1514297855e96cb) (ReplayFast.packedGroup 6 0x99c60b820b178e19fc0758b91056a01545f8821d00fe16e419184d51909082e34080591fda0c947b285b9043a3cc4640418da3963c4c313827104ce09043408395073616ec3be8ebf031a0ce410585bf17aa10f4218867f0a32147c5dd8b7b1786017c10f8bd108362f0426c805d0cf63d942e98bcc88371a0429183a10a3214440f784130bb218ec2cc85b10b6a2ef45e4841b179d087e5e185190a3e198c19385c509b6087c5e082b71f5a2f3221ecbd50b7e10f45dd8b7b17b62f441938f71043e2f0415b902317992f6e1a08bc100ba2fac6ba8f65056612b47b38bcc887b16fc340843180b23fb47af82211eca30d461c82b317b10636120826704e216ec3be8ebf086216e42df818d239910c612091cb0c4e19fc21e820b04460c8c26484310bb2135626a867a88633c4c12086271eca088c1918221056619d434084ad0862474a264c27117b609048e5862700fe2fda105c26717ad06361cd839504ce09c460d833b082600e4340867f0a22147c0f785990b1a30342da820b18422f8c5d1880d031a03d42648fb89837104c34085230742146428881ef0bb20d0431d8599182616c42da8c0d1836106c610443da39e10f48e851d397b2319a8e8c26717ca01745eb51cf84ce09c48e78bd717b60c9c5fb51cf84ce09c41cd839506762b628e5c27504ce0904138877b0b762fb22ccc6810cfe07bc20885b70b19106e2cc8483083516ee340867f03de16ec20987730b6e16342ea8631238b18bc7cdc46119111dce20986810cfe07bc3b9858d0b7217547cd8f9f8c5e31323c4c62f19111dce2d885b50ee616fc3188c1a8ee718c47cf8c8c8b7747142dd91cd0c4a0acc61d91cb1f3e18c43b98c6318d21e2463747739f3e18c48b6870d0e9235d42568773189231443cbc78918b11dce02e8f9f0c6216543b987971b7e32743c48c9a987719f434d8c3aa39b16f42df8c10a397304467d8c0c8b771a0433f81ef082216dc2c685b90ba616ec31891c988c2306a2ddd1c90b7618c461985c508c2318a619c4611b7d16ee61c85bb0b2230ca8e4c6311f3e441478b91c788c232328e2d1c50c5e319a8e2c62f0c62322467d8461189930ce2308c32a20b118463946d7856e1b5a787c5950b263142712c29b1e1d33ee2ca84411e8933ce30b8efe99cf0edc30186ce8f1b152c296916e8e43041486a8ebb2389062609e8f0506960622100c5a3040115ae18891048957018401b84aa8ad3339c67d8cf2899f0c941ac8721099e189c2b444cf8e461c843c686270ad50c1626783049c272fc418787098da21c2267dce13089a3892673cce719f6110c70c4ce7887e111c6734e8f80423a3a0a1c02502853cb60278e8f849601ea6bac5c91e5915ae324856b1fd935962118e8f044932e66b28d75048e32e28e2c4e516cd470e29b846ca38314dc25042018402108a098c013026146fe05e82aa9d6b3ad42114fa39f461572784c3e91e1146f609e83db21350abe1e18203055d3ae629a855b1d7239ca197c2e5065d411e174835f208d46ee1de8fc2a373173c21a51b79df61412328c6090ca21a4238fc2850e3e3022247c7590c8e123a8dac3b1037930560128c14a1e70eac8794b3b86ca2cea7bbc1131eed40a61f090288ecf00bc3b350c38762430a268c06f09a10e2e1ce80730bfa0e2c15640d380a6034a38cc3dd0e31416e1e4905a93e704ec4f946e580ba1b92367c52d0d9d46ce1ee8a6aa1b70eac86d51b1914e13b44934efd8a923bf42af4f9189ea3e428d7c3191cd60c5a8d6c3b70d0946ae1da81bea1bf437c2b250f3876a43ca86dd0db037d193e088864ea3530f545ae4e5797162b6c1cb8e5695df139457751a785d205ca76bced70ac133d62ee858c99d31dac2b04ce19c1a33846748cf4a34b0ed40de519b83de466a8d1c5410d2146861eb8efea33f140425150f38772292a175c00b05d604648794c65878a31927bcc47d1ef111ee176847a98a706cc629519d9e86391a70ac3ab037d38367068e15088638828cdc1f3055133a62208ce89c1b11242278e0c8c9f11fc32750d182b643428ccc52d0a562c028cbc669160546564e484e51399464e1e3864d0d212d562a48b54a3230c9c4fb518fa3062eba8c6c13b213546260f7918883a7152c36081d2841308240234fdf816e00727bcc2eb1ef13d462d8902a8c9f0bac7ef447b8c9e11ea24acf5109da13d45894491892a12428c5c52d0a5e14ac4bd4edd807a3b728c4c1f104f1461e01b8edd01214616175831ea2d326e48b4898ea3070eac1d483ad127d3b5e76b81d4a137152c84d81d4a303232427a8a06964b2c9448284e5120145fe27884f5162145f6033806921a13b0e7498ec3074545ee15c82b51afd45e63a885609be70ae415a8df2a2ef15f42b88658a2eb22ec27889c88f0302ec3c051738a96075a8b8c54b07aa45be2b08ed703ad45b61268beaa2d72bfc2778af0a2d30d344d7516791e213c457f516590ca075a8b1c54b03a542a628780f89ee7152c1ea90a89ea3241427588f49ccf439c7a84b2589da13c4592471d9cb2397414483eb1ccd07461ef81af03a10cb629c864b0d190aee1dc86a91cc22b6c7b9809f2291074672e871d0e4e074415d832c9d3b3a7434351098a6a4424741516185ca44c2198c3a306620b128afc5a51d5545762da865aa2b702fc08d81c4a2b3)))) (q (q (ReplayFast.packedGroup 6 0x16c45f686810c6218bc30f8c8880ff01fc5f2421f8d0219fc2098cf480ff01fc59b821f031a09a45f6421f831a0904340867f0b7a112410f84110b6e3c9c1a08f6923890d0610f824108921dfc364805100f600842318b56843f1124120821f004e10bc67d421f843e31442da818d0cfe18c4624862f189a0b8e86b8f7a843f2f84120821f0892407a10fc4490b7a0b8a0c7c67f031d06365eb807f031a2cda0c7c5d9098e19c20c6c18d09ae0d040c786270ef610f422482410c621c34364804f1d1e1a0433e821f180e2dcc2c98c8c843f0d040c78241087a1124027818d0c5e18c438686c91d1e1d246ba84ad043e16ec33a85d306ba1e242348b708b771a0433e8dbf16ea164e15290f0843f1a0430f821f192d13262ca844f1dd910f61a0843d08c218c463183fd0f1110f60c684d7031e189c3bd83410b7e3c3c120843d089e179a21ecc3f04170ff47cf418f809e0d040c68241031e113c224843d06ce278c1598625041510f67b2843d187e0ff4626443d975610c61cf838d08790cde2c88593238d063e0c6867f0cfa13241a084310b7617140278241031a0d04218877f0d921dec7898f6517aa16fc111832313c60acc6268b850bbe3d7c5de8067066e30fc6ba84ad031e01ec0118ba6866f1a0419b45df989a1a045ec8c548b8b0d0421885bb20421df22ddcf0f0482407226bc67f0cfa1326188915c886309040278f650b320d040c682730c6210c42e98f9a886318c40278f650b323e6c2ea859913c60acc31285de87fb1a041cf83950baa408c7864341831a09cc5f64327864e118c5b54327873e0e3404f86fe843f19fc3388673095a0c8c385418d831a01fc13f418d899230ec0c6807f071a14641ca839b0a3e07bc2d586e5043e17342e5833b064e16ec26b834107fa10c42e288f515b20d3c57845c58cfe0e3433e839b09ee064473345bb86822b645898669193910c655d8af0864f0e6c1ca833b03de16ac3728327098210c43718c6c8863111c1a0839f071a0e6c63c8f21092e1184231831b055a2eaa193c3410b8a31ba10fc1ef0b561b942648c3b031a01fc340867f072a0e6c2cc858d0b763044193821f0dae0cec2188c6c8daf19fc43143278cfe0c9c33886730996056c3ae8c5a864f30441ca839b067631b419388588b7716ec22187910dae0e6c1ca833b08620d0461346d78482309486b8c970c2a1b5a3c8c5bb0886090433f86710ce612b4265815b06461c2c609875d830e1f52385ce771ae916ee120867f181a17242dd8c550ce219cc25684cb0646087c7b88f6b1ff116ee3858c0c8993132461d818d00fe07bc5a285ab0b7616643ae45bb96720e7c1ca839b0b9a172c19d8b4f058e16ec5a5475d8dca2d0459c86810cfe16343ae8b4f0f22087c431c4cb0ce11e462e4805d048219fc3388f610ce51d7659c870b872a0e6c33183270676218a372c6810cfe104c895466b8b9e09fa264c07f0bc209fa194d1c918190c96340871284e3113c80a418d87360e5419c807f073e146428f827f031a09c42e585cf058e13841948c39184a2f4464b832509910ca61ca839b067219ac19486e3873e0e541638c110b76319a194c39f072a0b1c3718bb9183e0ca425b89a08dc70c9c37184c917991b8e19384b715c919ae1cf8395058e0e6c19c8c0b177630ac61a8643865612dc5e145c598b2110c5a8427183de0e6c1ca833900fe09fc2d5818d0d0219fc2cc858d08260e6c1ca833904e217143218b4f18da110c62a464390c60c9c1958bba8b8b2ce46088443181910c6193886286830e341ca867d0dc509c628c851f082613841cd83950672216443a8669187230941928bd0843f087c5a18c5b0886310210fc21f167a111c61f421f887e11345a0418d8cfe41aa03fc26704e201fc0c6821f086210e41a0839b072a0ce428c851f09b219d21a0c3410b8a16642e98b7a8b8b0e6c1ca83390b8a11045de8c0d18520c94606839f0cfe0e543c382c7099231322e2c39b072a0ce433f862f0f0e319a218c21f031a01fc138826704820e341ca867d0b8a10c4321866b18de1b8e1fd86a08cd711045f046438a32147c2708039071a0e6c2db84c11e2e120424c831b042e3e5c3218c39184a2f445da87051935190e1c6839b063647341ca83390c86302c5dd8c2b174a30dc19584b701e61b94553810312b5190e8e68643177230445d18c21065212dc17f8aa68c870c9c3218bcf173e2f042c982ff0c6a1e447b846439efe1c2c3ae8643096e31a43828ba88c870c9c33e86e315ce2a9c3358643176510c628c851f09c20e6c1ca8339083610c462d8c2b18222f04636832509662b925e1c2b714e12dee3178bf28b8b01947d38271031a0e341ca85c4843f087c21b807f043e01840c68b7b1786112c5e4cfa71f3d2f0e3178fa918e92dee1ca821f0b321754138818d071a17161fd820b8cfa1a7410545bb864e132615b8a74843f09c403f818d0992087c5f244c98b76130424c84c88b772f8426ac44117c9132601c839f071a0e6c2db8f170636085c21ec0bd0dfd10c622286312209106e20d8441088a310220dcc5b089630fa10fc44517d1082e3178c98831b09d45f6407f84ea0634105807f18bd082e0c682750482472c3138267182e3c4c02e8beb1ee235d47b282b3064613242568f67190101fe0c682750482472c31382711862) (q (ReplayFast.packedGroup 6 0x131c6c98449197611146c88431090a027c0dc801b093610ca248c70d0e022f5464a84719aee099c6b344318822067c0478d8504be2042187c879098e12442218441198203b443c84c70922110468786830b0a15dc1878293053a18446da430f90f2124422084c7088633040758d291a1e00b421f85850afe15dc2c4830f0da21cf4218876b0f0a1414413888108e236dc31986230bfa166c7f0842322722132218ce61086239cc2cf8422892321e420984c71b42112c6cf8be508223c6c3418577082a162426a863f0cb212442a18eb91131135643c8413098e368422588990a0a1dac354843115b6223c04f8432898f15fc2bb85e88867105420884170a6e12a423680fb0bfa10cc86a44af86be4342243c1eb03da0e0a242c8990a6a2b6c354876b08d310ec2b0443d87ae0fd221dc547110510ce74f89d888631aa473090d5091239ca217c63f083703ec7b643fd8a8e21c21dbcfc513b10e862448422843f1654227821f1dd90e6e0318f8c809b0134012817d04b601f21a0c655208d0cee1db86030a5a1a1a193c3271aa612cc6d34327896212bc6ac4325864a34f42418d44864b121c2428d98862b100c1fd83c10d35082e12c82551b0d063e50985e5162901960c7806480ff0ee438889d880e3067c0484065864e01942fe831500e201fc62f8b450c5a0e8203fc3411682082c5db4071862a0194193807100fe0c9461f8c5f0812166c2d5833b201a135c5d48c6917c61ce42f585b90b9617342e88c6718da30442fa863503d21dda19dc32700fe0e541cd8c2b07fa17342e88c6d18220cec127919087fb0c9c03286810c5a187c633432586820c541928c810c5a01921d0cfa917e50c563188064841f0adc4f14065864e019461f8c6300fe0c545a08f510526300c5b1802d041e317c038900f0e7a1b4418780eb17110c5603f8c0316c600b41078c5f00e21a043178c670a4a3044807821f8e763cb2032c07100fe1a0433f81ef08260d0418a8c4518fa300c2d88b6b043e16340168c170b72175464082b706862d1401c8065085e08521a1c24b009e3fea18ac6810e260c5476d824d17ad0c567cf807103de0c543c485b1043e1dca18ac77b0c4e1df475f841300e201fc34085230742146428881ef0c5e322460185b116e2087c31d802d183e325c7af8bcd086e31d439b84df06290cde0288023030601f2193c18d064e083c6438c9918b20cdc3188c8e866f1654038807f0d0219f460190f116ee0a4c016841f0e721cf431386d1061e2e743ca8625184e0acc8b643278c5e0c9a194c04120150c9e107818d190d0c5664883151761082e1cf838d041501c6038820f80fe17c20c6c67d0d3501c65f68071031a2f942248b36841703b4156418d80e201fc1cf838d01da2f940c6844117c21bfc5e2418d80e2063402f806300c201fc00b820b0be22f1a105cbd717ca0e541cf82c50d0219fc28c839b0a3e07bc1058b910b5616342e685cb068613845cd8643172d082e5f28395073e0b141ca851903ca1a0433f839b0a3e07bc5f685ab0b1a17342e5834309c21e645f9418d807201c403f818d082215dc2bf82150416106c2f68c7118be10fc622420b812215fc1c6839b07fa3d5c5f684d508222f820c6c39f0a46063407684c6831b01fc01c809102ea01c4340839f0a4619fc1c68519072a14441cd851f03de0074078818d01da03ac10582f5230e03e40c9814d21f2439c87482ad0b1a320c230841b041e316c6388b6518822e346168c130b9637cc016809304920af60f48f0a841f083c6088b63171230fc5d481e900aa10242428770841f10fc5af8b85181a2e9c6148029012607a415a82491e1501c603882bd00fe00e4032809108260e7c29181ef01da03ac04e801d0416193c797420b80fe0e7c1c6820f042a16c4156418d88763e3c07c4071831a0d040388c45068201fc1938bc480071e2c3c787770da2000c0544071831a114419b8261082601fc34085230742146428881ef00e216dc7ea85990982087c31d82f50baa1204105862f18ea325c24b8c910c6a19243c586271ebe10dc5e6420b865218ac60f4071841630340388bc8841708641054337831a104c34085230742146428881ef0b1e178c2c8821f0c760ca419b8f0f0f2e312219bc07f072a0e6c7ea84c1066e0c4424b833b185a464463b42bd831a2cf40c7c07f08622f120c6c4130d020e7c291867f074214641ca8511073607bc204843d0b2a113c0c7821f0c7616342dc85d5031a0124037806b00ca10cc5998343059e2cc459c8b4f16960cac15e81e914e229b4112861b0cca3e520c6c43d089e07bc0c7821f089611a459c867f0d02104c2c685d50a32144429183a10c762d3c5a1807f072a0e6c21b8b3306860cac5a58b39073e0e54163824d031911a60f7867f0d02104c2c685d500fe0e7c291839b0a3e00e4109846908763e3c07c801d015a131e075809c88d318bc63a43fd9f1e067c18d418f887a112c22785b50b6215c42ca840906423f8c024806f00e201945998b3916862d245a68b310b7e0ff45a585f5057a11a40c78b4e88d307a431a832b0ade1c3c112443d86822fb2217c1e905ea02440ba8409073e148c1cd851f01d603b45c88b6b013a015400e918701e203e45d6877108761214638434183de16ac372418d856e278203fc07f031a09a40f785dd043e) (ReplayFast.packedGroup 6 0x7c4006801903de204c13c83931e6e1f8c3e8884f0b0e15e408186111a810e4e0f881ef07250b2e2c386d90b1607bc6888d891ade0b2c885881b05fa36f2413c60f0796466a411c34710451ebe0f881f50f5d2096047918890470aec88a47c987ae1d6473d84de8f871f0c1a583470f911f0e3e1834f1085207614d882c90331a8c76042cb853a0a646b740bf870a0ce2058c3eb05120b2c0d883c907460bbc178851b016202fc00e408d811a081413c48158caa398a408c5cf1f3120261138ef08fcf0b2c17182c48fc3183c34d47df9d7a0ff22d6c2ff19bd164e17481b70cfe01942c985ad06311f6e43281d486370ba41af831a8fab04fc276909a8f9f0fbc06f81dc8f9b13b42af47c583c6433c38744db8a8a1dc20afc47f02be136a3dfc4ed16cd1ae629586b90eb1146e144851a8f770a24769851b858a3a4428d82a689af0eac26b81e68f4739742b1479987ae1e5e1d38535226d1e563548e6121aa3a14342456d9cba3c0a123c3d716a9088e0128247009e15b411142a185420a8c1d1479184963d923c7c29d01511e2e04b803d001d1e260f1838503951e160358ee08ee314ac2af4157a1aa1dc456d414d829a055c338400f801e39923bbc00f1e111dce007919c8ebb003c8c94749801e3f1a39ec00f1d850cb6007832c8e77003c76e4737801e3d0a0b1c00f02c50ac600782b081c3003c070471f801e3a1a388c00f1dd51c3e0078b928b5b003c2d64165801e0592091c00f02451936007864c8e17003c76a40ad801e02b2382c00f18391bfe0078f388c97003c7934649801e192a2c6c00f0b190076007801c8007000c324461b8a5a152430d448f8a62123a375ce5920511b961a391128dc70d3c87b46d98b4a18420a1c04f02851b5e0c68bfc8da3185430b8a8a8b13185c30a8a8485530d4c2c4401f85122d4c1f583a3170601cc03385fd003e0aa20dbc00f07d60a241748e811ede06dc1c59103003a45f489046b3872e0e2418b4671801e02bc7ef4659801e02cc3d14643919218ee4f883531401146e00785b11ef5007e007851b003d1076013841d00f518ae3158cc1049635ea315c261049a32da311d0291cb63c0a2fac35f1fcd0b9e17387268b6f037c85c457f8e5e2eba2bbc60f21f515be351868e8abb3ec43b5452581be0fbc76944df874e0d4c1fa441587de40ea209c54908231214604437b8ab203f2007c879001e1a8c20941e7875610f2007c00f1c9622642a484150822079c3f3853d0c1e14bc23685611106027c3b586150d523bfc1bd81be88d314bc20b443b8a92302220bc3e119e50ff61f38ea684ab02e4153400f84aa22640078eb707fa079c297843b0ed21dac72c86a9082e1efc861881d09be03ec41281bd06f6417a20bc89907fa14bc12a8eb703ce10ec3b586a90a72104420b83b5235606f404f80fb095216dc43c868b082510ee234889887fb3adc3f34255801e0ff412a852510e50ff600785250f99095644c8eb70ade10ec00782550aba1dac35485250fbe208c18ec3b521b10956271831d0be908fe36c825504b2090c6f5401787c21c7a007c017001e006e34d903c802f003c1b6808f0afe15dc00b83c121223f0c11f85e904fd003e44c8eb7001e152400d87b70ea2158429787e68037443c441400f8afe005c00d83c11f8608f42bb85eb001e084c78888088037226400d831d104621ec1fe8ce680372264271801b104621ec1fe85ed8a5a161635c833a803715dc2bf85ed0b0a184486b8eb7003617946db862d1b69186e35c86868b270e7c2c945f590e613c43e645e381be059a288c3bb0a21177e1ee8efe8bab0ef474c40fd81be03f22e2ce9d211916ee1c48335058916de20a84112385006e3ed801b1029166686580728b2701941544591876a0a740df4589a352397c5d744138822104c6ce456f8a5e14ac3f045258a060c72291cf0107e9147e278855d1d7643620c4c107031107361e681cc8a230d6c7e044e18a7e425a26fc411082e195429c84a889af1bac0de44c785d20d6c1f283388827104c6d484c7088236ea26ac3e11df9124675f8bee848b091465c44859df6156a0f3c1e7114511c6725861088a309641218df088970fa4767443387ce3c6218ec31d08961114219857f0aee10442f48d928897104421984131b1d10ce18e843f0896104c2638da088631674712442b853610aa203c3ef21690c7618e84c71b550c7620384110639101e2098d9e863b11046c8430f9c1a111c228844d1c1d0bfe21f844519c5080601982008417112c67541e98a960f6c76b41e780361f9a07ec3ef03c5006e43c857f0aee104c00b800f0822131c78d830f17c2363c6c98449088a32ec6c88485003614143b586a91cc2435473989d9005218fc07e8175033e06546c28d510e0a35dc0f38fd720ae359c191820b1ddd079e208830f0826363c43c84c71b26111400d85050ed61aa486a8449197636442428e6113b239cc31f80fd033e36140ca8d510e0a35dc17f80fb04ce0aec18e829d103903f62fe802901f6027c20884131b1e101c00b800f012203ac692829d00ae024c24881e70d6603fc07e87c5055e1efa0f3c1e903ce11c200dc485061e10442098d8f10f2131c6c984451b22112465d8407002e003c3dd80eb1a4a015c049843101221f3c248801b1a7a00a440c401b90f2104418784131b1e))) (q (ReplayFast.packedGroup 6 0x39c5ea8d2c8057172412180ed01d6344c69682990056384a0a1c1431e4a0f42310c3cd234517ae1b186748b330c447f445878016001c0b7422f80723fd20dac1b5015a0e2a058c3eb218a0a24162822f0bd602c476985870b32184c2c98b53017a0e2c1d183bd0c42059c85c8681142e194446188c10c96231a340c92112520f5c0b491b11df9194629a865113d627bc4f683d709da3bf2328c5350f3230144ff865113f919ce86186519d761efa325c3d70a924502310c3eb218a0a24162822f0b3217ac05e838b07460ef45a98a0107d64314144859316a6188450b83eb218a0a24162822f0bd602c45a9892b07d6431414482c51da6161c11785990c262d4c1ea83231fde42347e887b7226a1ba439786f7100a201c56d90d503ce2d6c04980f3005205e41ac80530e4918861448b53131d17ae1f58289058a3b4c33f86811d42192a2ccc3eb070e0bbc17880ad0f75164e1f58289058a08bc33e83cb0b2602b40da911e8b270f2c33e83eb05120e2c77987ba8b0f0f0c2c945818ed215822bcc3ab0e5e1cc472e86a90ac605ec0de456d96f2416a150c0650541148e27b881485530e9c15443a180620e8217fc44705fd134e0278e8e865f0d2c197442f80ca3f621ecc065181d0f46027879082bf15640af4341878e0d021cdc26b07350e7e29e865083e70e440f941398cfa04e2198c3eb06610e4e1d783d8859f153c38c4219843227ca165c3c50ee507d60158c2283e70e7c388416b89ea14120b4c52d142d035619a82ce80f3148c2af40198ada1da200ac3cb0c1e3eca006c82d03e607d400683bd233617f4039801500f2006200ac3bd03e607bc15380c5113e07cc0f783bd054e027c8cd85fd076e1f8a006c82d03de46fc006882d0bfa21ac06a8079002903562fe807303e607d400a80198cfa453200ac2cb0786213c16c81ef03e609543f1883d10720b844ec85eb10061ea441986bf0b320d9440e400d801a21ac41681f1227e0ff2006c82d02d207cc0f782550fc607bc1d5800d002a2ebc39787310e66397435482bb0ea2209c3eb889b0a5e152c2b1856502f6157a00ac827075607bc34887fd05761cc421e400d801a0b84409400d868a07bc0f982550d220fc42bc81f1001a005400c81f523121b5c1e88393025e2d4c00f87af1e7a0f2c3fc80e701aa3d040b584cb094e11e415584d308bd0f461a281f50786007c3e84169905a05a40f781f304aa1f8a0b4c69105c2161c2c081f103e605a41e883eb0c3e0b1a1e8c3d1068a1e821e8c3d10756209c44d87c10ff905a61d581ef03e61a4417081f105760b2c3798731070a0f0c162884f018e17ac21783d102d110be34881f103ea10bc4128f3d0fd6203c09d9162885f0d145d7842e8bd70eac4114255879209521e9c3d3175d162e5ad82b921190b2e0f981ef017a0a9a0b4c7ef22e6216a03cc8210d4607c46c185870b0201e434886211b8a0adc2f54079904201e434782ca80f307c46c180790b02005400c858b07d619cc0b48dcb0ec6356a03cc6d900f117ae30a883680f305d42c3858103e200540f78d831ae617ac047827d1996013c01280790d8e1b0c6e2874b1dc636a22f5c5870b0215e42f58dbb0c5e187c6e2482187820914307919a903b16042bc85e92265205e2a490ae8ff31fe43f147d18fa20d3c42f48098aa641da3fcc89f111644e4427442f8b0215e40f881ef05c21fac1b2915886330d744044317863210bc18b47a1904a204a1e9c72f1cba39643e143d187a20f4c3d0869110651fa62a58f048fbb14b482047c7a1c20fd23e1cb5b21ea42323e0c54b0a5e0fd48bc87328f430f541e887ee8d2307c40f983ef1061196e72c86298a921a5a2ccc7c121861f721fcc4f10ee107362a081cc87271f0c41f885706a61f1a165c2cb102e0b7c41a42cb85aa0b644104245848a0fe41f382cb06ce0e4a165c24507ce0b2c1c9c83b105a0b4440942cb87f20e4c122838503ea07bc165831887f309141fc83e90ff10fe612283f907ce20ea1fcc599048a0f9442f8245079e213c0d783f88b3309141e785570de6075c1f385870b0207c4314917a8a27187406881d887f30b94898882c871b0a143d04245848a19f41c690aa87270d9c89942cb8b0239b2122c24503e607d41e083a30a2601cc2fe86910b0239b412281f303ea0f042cc83a2848b0b2c12287e9105a21341dd83bf0726210c3e8860307f10e4e12287e9109a0efc1dd8843105a0b2c2c0857903e2162c0f7819f06da196c40e88130726129c0408f10903b15e42c5865b03de03b440e484d905a0b2c0f981f5074607bc14d8bd29087003400c8199025d1fa641683fb108607bc0f8823f048216042bc85ea87f307bc42983f90fd1210e16583bb077e204c3f1884f104a003400c812f03de0fe43e8481d853a0a6c68c42458596091440e43f982060fe240ec1ef105a0a6c6b943f9853634ea122c2cb03e607d412283a303de20745e9424587f2210c0f781f104890e4e44f8393109d210e1fc9189102520c606f82c4859701cc1658e929037373c1268dda85970b2c36cc581048215e40f781f10bd63c421c9c64711150b2e1c988130776206c2c381f103e6162c0f791330596442c36c80e71b1235bc6be8dbd058a34ac17e82b51061206e1df83bb001a00641fc8f37109e15e42c5865b03de3d321c9c3bf0776) (q (ReplayFast.packedGroup 6 0x1a62968e4880cf1a746e2405f840e30ba02dcccb0496360a027c3ad0dc501361068748807337d43458df680571d1402d402380a6024c3574001804636e40008d9b0056113c66484411b4e3ea4073402b804636e40158cc904c201343bf86c90ef6189c01c8da70002366c0158cc9004e008c6dc90111a5a408c1908dc30bba083c6c040398002366c0158cc9004636e42748cfb1b621df475f84c9090200e2026c0011b36008c6dc85951e8a179c6d380231b7216fc03840398b7a01443bd877f1e261b247fc8271095a05d427f402b805600e4503402b807201346d3802b1b02099c6b880231b7200046cd8cfb09221df201cc0231b7200e412c8d7080730904026802b1b02018c0118db9000200e412f80691b1636c42028fdd07360c9c253832509ba2c3a026c02b00e100be17790928057008c6dc824d0002366c0118db901d634b42ca8bd50c4e1dec80e40238be200ac664802300ce3602015c0231b0200046cd804d1b1600bc2218da7005635c42d585ee805f01346c580231b02013c0178d710b5609cc1e88f151b85013e0118d8101a61c3436487071d7e008c6c0804d1b1600046cd900d04e6351c5f18dc70ad6134c689404d8046360402780011b36009c127802f1ae2017c02687070e1a3afc3648c1900fa36c40ba818302fa351c6ac80f50e06371c2cf841e80bf00046cd802700463604221844d1b4e36c47be900500be3562026c0231b02093c02780011b36009c02687410d9601ea026c0231b02093c02780011b36009c04085670b3608840268dbe8103000420f8d9a80bf1b54696404d8566008c6c08c5720f500be04080238002366c2e885f1048209bc134826d199235c46c580270046110c2268da71b623df48028d591a5a05f40e186c51dca400c7368dc6804700046cd85f104d235c401184910d89008e0118d470002366c2f8826f1992009c1368d8b04d235c412081f1202201346968d590f16202c68940238002366c2f8826f1992009c1368d8b04d235c4120818300461c0436481c31a5a165c22183368047096c2904001800233240178db900463e046c0402380be008c0178db91e4236c40008cc9014a12ac19384dd1ab200ac6b8900d1b16092410c40a5805e36e40008cc900cf09d4069405f800207d46644001805e36e40528d590002401c6d34001804600bc6dc805f1ae240346c58bf5008602946ac83d91b02093c07a8f211b62061c0f78bf7088e050c69680670f16003c689809b004200043a186c3095a189c7b8832302e6076c24984c08287017c6b8802f1b722fd40118043014a35641ec8d811e4236c4223900d1b16093c0c38765204e1c32052c023005e36e47908db100be35c48068d8b030e01d409d81a90286369c26e8327014a3604134825d1189050e011802f1b723c8402f8d71201a01d409d81a91b62362c0c385a900863b8c8048e6b0852004c6c08dc70902093c26782f51756392c097405f805e36e402f8da72012020202fc257004600bc6dc8f211b62111c0288025005636040a18d5902fe01f436286c31dca3c4c24e85c11b8605dc02f8d2c82ef0b0c62b84311b7d050e0158d81004600bc6dc8f211b623bdc6c581431cd6371a0a1c5a1004a305417e825b2035034e0158d70810300ac6c040719db63602034c24104be01c2011c0231b7200be3188c328047351c0178d2d00d2369c7c98cc9004640246c0802b049635c40228ee3098201bc2408d5902ee03cc36a8b471b161b1413986dd1f3a4472034c02f1a5a351c2318d130052017e02f8d8108c6344c04985a908c236fc3c786d30e0218b46e18f15048209a40fe8d7080bf118c68985a90b9211846df829d1c26090478a862d1b8500be6a3802f00ce017c0348d59199236040158d71004603cc0bb8049000e092c260848101a6362c1398081223a172c17a8dc3021a3ff47b2402f9a8e2fd40178d71085e36040fd827504e633246c580d38046034c363814283f716742e5808080e301c46c5402f9a8e00ac6c08463200a344c6d38299005e3e04664825700a22db41368d8b03f6034e0c381831b623c846a3402b81a633240158da703eb3e4c7d48db901cf18bc6e140d38056369c01280e71b360e646dc85cf03ea11346d8875b200a3564696834301a6344a0fac3991b72039c6cd85a3004a013c0158da703ea344c1a184348733039c6cd802b1b4e18c4232862f1b7e0acc1cc8dc281cf013c0158da70486039c6dc864b1eca2f546e190231a59192e01287071dca32542188d1308d636fa2cbd0051b4d10d68028d2c868700ac6d38243086a10c41a14465809e090c22789e30c4e165a21ac2b5009e2fd45fb86fb0e02189c3648221202216e42268db108ba10d423284bc81a700cc15a82431fe2024c06986fa81cf00ac6d390051a5a090c7c984631992344c012829901ce050e7a78dc281cf170c709402b81ce050c0158cc90886366c7a7859d9b8618b4619434388ce36fa0a1c64b01ce172402e80250ca2344c0fa83430b3a050c1598dbf18ae370a328c24308c6366c328873917dd19462e4805d0c4e3d941108dc305661892073cdb90ca2090c07386311b7e11844058d9a8ca336e4224864b80563322073cdb91a26039c22084631b35039e689805d0486039c66485970c4e1d940748d2c8b2f0094361807a81cf165c1218f890c4e) (ReplayFast.packedGroup 6 0x3fa42504425884a4702043c36b0406021c8534159874e1b920a7c159029d132658c84f111f512e61a984f100f1053e0a7801c896718946fe41358026001c09a44aba1fe2c6a24ec22706ca451a24cc3791fa103de07b82c486972c941a544938d464262248c3eb2105123e2ed867a891b0eb473e8bae89170ec40df44738792456a235c69b1d8d098e3548e5684a3098c12844358cfe3bca034d02912e1008e034802282af01a40ab400580d20012217c0690d69107e03486a6881f01a4355433387ce0ef414483331d35041608181051589103629a8c048817151c58d44098a8e25c21ecc2fd15790f4e297897e877f0efc1d2c3e721550e563d6876a87030e1c19e406d8f4a08dc0368dd286fb396481942fb87ca0d8417d43178786080c1748316869713f46d940f781ee01b40b7425784ae0cde31691a085fb18548d042c780a6032413ac6a904e90ad61ef80d10f190a8631f84a484eb01a41dc853521aa06fc07980291fe5096e29a86e90f3e16444ec4069912e1524034852f081e103485f8ce8843b0c4472741f1851e058a0f2c35b19b5050e1d581470aa21f6a08fc5f91d8101a6034889682370f24621407b8ab2050c0f240698fca047c0f8807b023e07c408d81f107a6047c03481f1054209d4204840b1d523ab4860810f043a42dc04b801d00d6363a10ec5490ff606bc12d876b04390a8644884f109ca1f6444a82a107ae0f8c20f42a18542221213ac3cd05fa16cc19b81cc83e301a4450811f0eae1f4c27a887680f71f4c278888c80d3047c034807a8237224c272888c80f7224c27684eb03e214b42a48893023613b405d807a8237103c20681af0e2a046a0f8c7cb0393138405d853f039101ee03d90a50f790726060810f0695046e1f182b480f71fd427287f280d307c42a4852d081e103403d81c91ea60e141d2863f216a1a143cf87a90e521d440d780690fe101ee0f8888d00f63f3413a85490a5a103c2068729023509d60d787fa82371e7c3ac885080f701ec85b811b021e11420f8c11f0fa613c4446868317be09d43fd8559217a07c4430869f10da0dcc1a78d8c84eb1524296840f081a06bc39485808133156423c853b0362077c0f1878902860e5404c411f912e09d408f407b82aa42d485b807b071e0e1406d8e47215207ba13ac52d081e1524206874706fa186c1c0862d1df9047e13a88930fca3adc08f412ba36e41ba08fc8a1023e225c3f282c710da0f6409585050ed21dd472c8735085e43fc423442f87ae137c3e943d98a0a03ec3b58755111a1024207852b09190bf60218e6b0b5e1882163cea90fc9047e3f282fd07b221b413a8893112e152407d87e5023e2e5444687fb035e0b1a20fc7ff172a21ba1ecc89707e215243f28275081e103421783d91d52107c448852b0e8e1a7c5fc441f9d5213dc20f43d98a9203ec08f83d9213a22421ecc409081e0f62217c409081e2254754875701f60f64443412b88f214ec32a90fb02561bd4632441f8d3e36ca19bc46b0c4109d63f283370a7e2dbc05d8e791d5a1384060810f069610bc3fb889d083e222442581af04e910be07d842f086a22821a5c1cb070a11440ee878902a20d2c0b9445181b61142232d0b90686114606b801c886b103c3f9848f0fd910be2a280fb035e10bc1638890885f06bc206840f0a5a1d1a20fc54d10fd09d6204840f081a14c4323827487b314ac7d1848c858f1024207840d0a560b1a1e9c52b11190cde19b87d2878b0d0c1f6853b03ba078c0ae851703de08bc1cc434381b642ca19bc7e5078a04fc44b8545068612b475b886d066e22343fd81410276228443083d31b990cde204840f081a14b41d6874707b20cdc5ee8be702f212645d043d3879a3aa40b2806b07a50f66207840d00f20e043a343d38812102c6c784991b3d0f1644b840b081e151425c86bb0eda14121ccc0d31f0d0d2e28b822e865b036c19641f1877e0fa40f84343912e0d0c295854f081e10343a34343890212b419bc4fb17cd0cb606b80d309c10c9e091801d064b109c25142b5856a12cc5c7432189b2176419042fd9d522282161c32305850b2e33a8000858f3fac24642c38cea19a400042a1a0be1d3c2a982a0856b06bc207840d0a161be40ea42b1875a2eba150c40b081a1854239427589161d4a138c3bb1e51088e195822284d3114440d4267a1f61954757424f9c0a34041278df884bf0fac11382c707a60e5c1a28ff684bb397472c858a84b7103420786b084af0ee4367424b8c3a11d2124c3c901723a42122c24506960d3c55b424591ca0d1c478422f83de3ebc04e422195962c9c3238b2e843b1bb42b0421982a642e40d080d701b6048a107c3e1040f187477f41fd81be0b220fdc2b500aa08720fac267045d00360068592836b00340da414d801a05320f8c00d0f8906de00681b683df003432c41db801a19c2007c00d001d070e0068776830f00341654183801a1d720bfc00d065905f6006873a82ef003439b4163801a058a0b9c00d0561038600680e08273003409c4165801a1c3a0a1c00d02c9048e006812281cf003432640d3801a1c2a056c00d015902960068648810300342c6401d801a007203ec2a10425016602c8f74808b01142cc407b838a071c1c2850d03c1003603d800d048901ee03d886a801b0a4c006407b85be0032038c3c50f01))))) (q (q (q (ReplayFast.packedGroup 6 0x13e40d245998a1e1664484472b86220c522ccc1bb002a0a2c1c8860f017a0aac74683cb1d223f0c7e98ecb080a166402280ef000e3acc2f880e50a2e063c5ca9025220219d43c28cff061e2c52287c56f0375077e85b864f08a105f60b9850f0a1a07840ef838f01b611440be80f88e4b3c7c00e42cf8342023c87c4285875e0a14167471981b2194a05fc387017d187e177811320c9079e87281e68b7f3edc77b81fc866b192c3d84331811e39d20ddc1bb14c10bee10d8d7e83771c6417d81bb07d2394c198860d06f600443128ae9151a35fc7ae8a9e86630bec728871885f714f40dd8719078206cc33e85bf1e660dec06f87cf0c1a0cc483a8335052242040fe861f0b963c4450941bb94c206ec2df87190782424439241bb94c2273c0dd83e312122ba482486f70f6e45520ddc7191ca21c6417d85bf1596449c39582dd075e0f8c49481031412185482f87b10f6a1aa435e81bb053a063c319472b85ba231a17dc71905f61c9616e8a128e332c1c16f8a608e2b0f1c40c471197564214236470d846218e22e0c70d159516fe16a8a9e8273182409c4541879a150483f85be859b0b3414585c086430c8485b42ed872e0bb43f3460d8cea440400042cf8c3a0b3a2cfc0d7011e17040d04219811e0d9410c4111851204442b644738512167a043c36b010d04461e4847301720714385810f0d55021e04381110c191ac61448e91054e446c077468b8d1620a21bec37d0d61167e3e785b707de037c0a581510d8602b4385408d844e2cec2cf836501191c3e041801c8e1b4544509408d81ba0364046801c810f0a24043470b811e03ba2e0c11102420072043c0870b811c1e1b291248b43080c1b585a083db0b8416c89e4800b001408641eb83d607b439347038c2a076237cc6150b891bd630b87828dd7031c23a427d96b209f2372c2d905aa233a371c8a706a222a236fc3b90f290d36465834d11d9050e1a381428dbb188c47746d98bca23221bcc3790d5e0dda36ac9050da70b0c47545ad99c20c3c2d646bb8d7622fc17088da8d770b6416b88c282af03cc0ab45078a5a453a0a0c4ed0a920f7433481410a0e2d5225dc1650d761f3a0a0cb81028212ea359c73509bd0f16147801c82cb0d0c1e280d702ca0e640698387016607bc0b19064845f184c850422d8a8a1f320c3c2df132504160828951020e25da0aec0df01fa0d0c3e7850d0a2e0574117818682ef02e41ae82031d161acc1458177010a08b483441f183e2314a365c35713f11b2617e8a288d8f0bf4561433187ca0cc418a44bb8cd212ea219d0cd0ed10b8e06f83e9077a0a2474d872b08661b0c7518ea105c6099461746c5901a03ba0f1d19715a9071e1f681e303ba14340e346c381be43ac3e746bf970225048148972838f0d0c1e2815d03de1de40778037038d1aee86087b31d511ae64dc83e30fa9131e1ef87d4857f26940c0c61d138505e61d5852f0a960f540c0855f00f205e484d427184e20afc26346b5869e2572358ce591cba43f43e1813b20011abe1f58f288b230f2414480b90b2104a61448254822f04a408b86ab81b2037400e46a787d606c41e482890172092421a85910fcd1a768b391bd15a915e616f893283030eac34e8579175e1ba40c087a28d3b15941d58579030a2eba348c37722d23632321c3791b1a190c1aa8f488d03443c4c3467f97322b0233dcb9914a913c62788ac68c17263c0fc899c8313152c0c443099ede0c242fe860b00e631fc64580ad01ba1f9a338cb99146919ae30c89c48cb313bc35c46518a921214349464d8436277a0c4c4f10311192e1f091608c93189434d8dc48c4326f427a88ba843f365c6bf821f198916c65cc8a8e8abb45fc7c888f482f305e42ae42f3800e0bca0a1c3db0285099e1e3826680fb16c403e45798a5e15e224ec3eb093918361e1907289b7139426d45478a8e339a138c3e504e10b0e25682c28b3f0a245a9431987d60c621d0c59f0741181e1d587c68bf30f543ed41b7878606da2f9c52d075a01e22f7c52f075601e22f3cb9914f117761d5856502f22eba2e7c5471385001636f800480f70d1403d45c9806e03ba2e0c0ad1d15026629d8559013202cc3c445bf842e010401f81cc84c7195425441678c2a177a03dce6100f500463d2801080f74164131401182ce004403d421f804e087a2dec6ff054d0bce005820505e516ce2d2911886eb0fa45ca90bd06ea0fea2d7c5750be501ee0b38ec900f516863598e8a8b3b00ec01b84a28acf14b4297898288733b6c2b341619db610e419f402f82c200ba2b3c66b04ff09fc2b3827884a736ac128c62f1b5d093e127825119ba094c6f6459785120ef482e8eb08b2b143428b846c8b27408c3ef4591855a16c4153451f8a5e147a291c55f0dd61da200cc0191c91109629c85228307195c21241398a7a060a08fc11f0271163629689828b1714ac4bc45818a5a14bc4b4456b8a5e14ac4b0432182aa15641908f548acf16ac2f4448d8ed61dd439a848c808700ec02181a28aa70ab415580410dfd15362a5916e8447171c2d18222848b15341228ad48aa323742a7c4f1152d153612288eb06a62aaa290ca75069e2372179c2f30afa08f2285c3d70ed23e943ba44ff8a1e3f9227dc5031b6513a630686070101137e1eb84de84a3094412744d387ae0f848d944cf9faa) (q (ReplayFast.packedGroup 6 0x604189814f06d2434a0a7c42506d202ac29140b38ed61aa43b48e5d076a46ac0de809f046902ae327811d211602ac05981ef029e020c0d044c988aa06041898eb70baa14b42d084e3056a132423c85370bda179c45645ed89ea2c322f3c43b0dbe1ec22d0c52d0b41175675b85ed0baa423c3db86f71e062c8c2eec5770bcd175675b85ed0baa03442ee8eb70a9615dc32445ed8c82034433585ed09c6423c2f389730f6211e432a852f0d52129407d81bd076a2952335c64101a219aa2eec5dd12e919ae209852f05aa24da324c599082119061ef854b03ae1bdc3db908e8bdb0b5453245e78c4613222eac3df0a9642b22a8c7690a09148e2cc84168303115418980110302148a103c0890e1d0606103868303021922103c2070cd61922103cfcd084a153c1b483bb07f60f3c10389c28a47115418980110a463adc2a886210825148e16a8eb70a4615dc2ea45239d6e45d429185dd8a5e104a291c5cf1226245429585228bab11a448645a18a96157c12e87688b3314bc295862312dd15f62c083df0a96311c2af909b01a21dac4af8afb10ce1aa487981568aa314b4297891a8a9f14bc295891487a714b41e945218f6240a223ac52f07be152c84d8c470abe014c064876b1cc23a0c13a445588160c4c22a807112ce14bc00c8af888ab004418982d9137110ce1308dba86b3311c0688af8863b0b6416a8996862701ec53442e789d614b42f6855b0866286214bc4ef0bd908d607d8312841f142c2b040e787aa0eb42a581af0a5a139426d85f321361da43b582db028e051473083590fba141c3918641052e0b9a03dc0e700f6083c00889a51d6e25342a58369077614b474b838f171633a203dc20f01ce00444d28a8105be288c5bc80bd129a01ec11a8a97024a168417089e680f70f0c1ea854b0a5a157c2f7807b0ed5055e02981570379083e0738011134a2a8c84f820e86270da41dd81d503ae04ec06381a1059e020c04483971e3e1d22002c029000908d62778a8681cf29a400880e71d6e2694107c94d0a5e16c2093c3e51fa10456296852b1531039e00880e7024e2a041078c4b022a2372107c8dd134a083c2a889a50a960f5455185f306ae14840bb89e6824f2a0416f8a2281cf039c05e860f1d1201c454086bb022b083c4d240e7a1ba0c7429e87150c0a0f1c351868d01ce43747e583130a9e0f5c4d284750a96045409380bb046a0fe454b42358a961da472e8e590ac61fa40eb813b08aa031c8198fff067e0e4411a87248a9f267c53d852b0bcd0c762a885050ed21dac3ba8e5d0d521cd418e89a50ac611d42ee84f385be24ba18ec8db143629ec18e894288eb0b7c466445585be2862107c179129900462058011041e29a48368a80841f00442058a6915020eec1f490ab11ba01c41f4820f129a11d422a8a2288eb0fa472983bb21f61d7c23a84f305d20d6c34544758cfa06cc2cc44558a9e14bc2a4855f0ed61aa418e8a9684971304773417d8afa4442008c01102fa11d41f083e90e7644bc1de85d5017a0fec34d87e11d1a46fc2028fd501de3acc063845504962b0239dc0110e7511d61f0854902fa004439d83bd07d20fec89781b3017a2b04814861d0f6e1a6c3f0867d1d1a46fc20280ef018e11d431e84950aba11542ac8ee88e770b54517438187023f0a0bec01108162ada008c40b002241b40be472d85aa28d2168c2d112751cae58186bf89d62bc20bec6a3065a18940be86750a1f078c0efc6171c8905f60be81df0a1e138c2b585490a462be231ec7510e5a39542ad45c989ca25e2008c40b0022172431e83e90b3e083c16a893c8c8f19a44ae42d185a2249a31eceb70b9301c44b345b592e646dc814420f9d1a183c39591be8023083c008459f87d20bee1dd90aa8023102c47d852f15f20fa43128e530b3e2c6c50590bd0022185c17d8ade8b3f0f8427686171df916662ac8327089604b408c8450841f14bc107458b8c3a14bc77f440b8b16102c534458b87e21a8c312840b1b8a1864560450f89ee077a22fc45f151113ce54e8497858629d2205c07105b2253416c840a88bf2a642a38a1e881714bc17e8a8e86eb14bc17e8a90864f14f4193432d87da0ba485c835f02a60cf41a1859e864f195487d847908be3b12183c545081501a635f806882fb39e484580b3015605f20efc1df0242077c0aa80890345061629785491dfa4064314818521bd099652c84ef1499087e297858a842b12542808db2807b3d1c01e85c8838723a43348902837714dc193414d829a187c0ed417b9e961c42097c7590c8e042c18340f98196014c13a4099865a0262061ccef19fa11046724041870e03e2007c1bb0796183c746850f237e00541c8800f06220fea007c1bb0a1e0054145828d07220f2c05e860f1d2214f45468625237e4144746859902ea04bc7e9840501de036c00784f3014a01047ea83751f92467a020c361018609cc13281c31dc244b2007c1330082127c0078eb30a2e0782097c1bb002a0a2c746860f237e16d41e580bd1d222a3431290510b3205d439d84810e8610140778b5901ca18f40098007025e0854139817b092e087c6db417b9b5e350c0bd8d568e8706ec287801507220f2c1fd473b83760f2c05e860f1d222a34312859909e705d428184f31b5d003633e800d1d0203740da41ed83da29fc16b89fe8e6f) (ReplayFast.packedGroup 6 0x3863e781510296037c0ed80ee8057076c385400d80560bd403b80e1001a079434f81e50cf231aa070c13902321a9401582f500ee02141e18289017a038474582ad0bfa0ddc6c688f1069a0fcc2838fbb11d504e601582f500ee04b61448014823300ac17a80772276336c1f383c3051219f41844085825a0bd403b802b02321a6c82a83c3051202f41c58e8b054e0194357837902722f7c6c6808502f21ad2042c14f161602144b3414f8b02152c8de855f15ae0e544aa41398aba00ac17a8077017a0e2c1e18289054e019435781190d364154096813907ae3a2c2a5814f0a5a17cc8de835713ed053e09682f500ee00ac08c869b20aa0f0c14480bd07160a9c03286af02723a2c1bc8b290a56140c8de86cb1c0504e68cc869c825b0bd403b802b02321a6c070c2f500ee0384015905507860a2405e838b1d160a9c03286af0d210466144902d1d1a183c10e8cda81e33bf45aa8c471d2a426a042c53709ea138c296849508f21b7c0428ad881bb2e6457d40858de61fa2039cb9911a1018e5cc8ad080a3255407b8a32805701cc10a807105ea01dc04e80e10056138c2ae86210a6e1d7c11a84790ace060c0288063010a08247bc8119005e04ec25180ed08c207a468a8dc1053a19c2031c5f12302024403183c480a301c401580730aba1d7c2b380e10c420bd403b8ccb00a20904240809d01e2031c06e81d3041204ec7bc40f1999634bc077804b08c63674226841c80a317c42199180805700ac039821501c201c417a80770d3213ec23c8bfd0ebe14dc6d98bfb013a0acc07580ed0a0a34bc68a876b012639840288241010a08240788f79023210dc26584bf1a9236a423d845708b600a415e84a91b06195c115808080a317c46dd8051049a09646c181f51ae501462298a0705fe1b640bc89fb13ae151c501402b85ea01dc03982151b66038427d802b01ba031c6658bfd0ebe14dc2408bfb013a04b412082091ef210dc25f8da908b601446ce8443083904b6282876b1cc21da472e85f11b7609845ad82fe8057332c29b848117f62ff412880ef1b8211742318ee9097e12f46ce84c31ab636a4013859b0002110c0158420814f1c24053407386fa04e417a807701c204b424a8072825b04e429b8479061e138c34d90fb0caa1184250409d851e036422c80af013901ce0b68f79031a053c34d867507760f9c7ed8cdb21f60e7c23d85fd0c0a02040398267025a0c2c147801d058208cc2e583c51422140418f42678caa05b47bc82670a02129c18f8d0d178a297c14c8d6a84cf43ec13381db01ba0bb2187c2f500ee0c3c7ed86a2861f0bd403b818d027203840a7869b07760f9c66d90fb073e17f42f88073064e3de420c812d06160a3c00e80dd04a20e6c1e285050ed2397472c87c3061d106632a90fb0a6e11847624327a1f617f40398f591fba0c9c76c80dd04a10c9e32a8479064e1314252420983b60074213812d01160822160c0dd058104e62ae813887a7176c26e413982720df672886a2827304e4070816d09fa0bd403b86a31fb60c7c1e941398d461a6c09c82f500ee39447ed80e10a0617c41be8dab078a098412c8cbf03ea35aa1e2cf11205618aa1bec549141a1dc43b48e5906fa0c3a09cc5710ae604e218fcd5510021b4a187c68113150bfe4c8833b13090b0682182c9046607ca0c2c3d7030909c6886876a841733842d6830f05fe082a131c2c9058a172c0f942538c2a2bd2109c3c521d1053e86e869e81ef0ed429781bc81c303840a784ad0429038e3188dba81c31a8c17a80770366063407b821304e20fbc07185371ef20384096842703c21454131869a81c7053c2568b2509fa0bd403b821301c603dc33a8d55000212dc6cf8fad1022094a109cdd301ef0bd403b80df0776053c25682f500ee0fbc72980710832394434d858701ee084c32a90fb21120c7c406825188ce03ba109c2f500ee0fbc0a784ad1ca203dc2c38e530d86336c2df84fd164a3c1c6d5821305820942109cdab07de394c1dd81fd1d42084c318831f1ec636b2229c92d1246151c48e40f7872e03da0a7c14f05ea01dc1f7837b1ca6394417183d394be0b74508414f829e0f4c35282148833037c1f781b305120f0c29280bd1916146a1e9c2f506f601da1a5c28907863cea0a7c2f500ee0dec0a7423588f23b4203bc0771ca2004405982351176358c47542b58a8a1584296890a855f0abc4e54235816601dc189801104690abe19d8998846b08d41ef8b5d0dee1edc82542359ca205044d7407781660c4c008834b046a01dc16c88b711e60ad4477407785b213b47258581098e08b44dd89110ed61dbc39083b90d5239843a689b5037a06fc343868501f6027c2fe863f055e14744c48419136201dc2f28452869702cc1898011046a1b941a583d305b216021e9c4c706390d2e372831d17be0f7c5ae8e5d0ed2131c26d852d23320b4c52d4235816612b40a7c6a3046902ce189801108aa053c059834b06d2100c34d8e97072200521a5c34b139a3adc1e980190992125458e887d08e9132675b89708697273482885770bba1b442cc84d4816700441898455029e27342648eb7016624ec297852281670f7c2a5834b0a5e02cc2b044c9862611540a784c88a47006452844c9869614bc24a841286973adc16a893a846b1d7c1a54181843624720a7c4550992))) (q (ReplayFast.packedGroup 6 0x1d4416a86ad147d014e0648549035a10ec3d887b70ea2014c066ca430c962b4a064c3b1035a29ac50d8a7b14f2134c172910f0f621aa41c182950a6502ce2a28408814324bc0fc891e80f70b6427940538ab61ab4577405182720382002c00d01ce2d84028852f000a0bd405080111231014600282f5014202cc008805109d626f2028c2f50142069a002c2f5014202cc002805300f612b402882d30e55014617a80a1016600142758a4c800b00340738b61000a014c02882f5014201ec2c082d304110016073800d16c20bd405080b30a8a157c3b586a900f60f7c84d81450ed2311c06680c901a2014c02880e7090200340ba811d07be0bd40068175126e43cc11a81bd037e20bc002411d85a615f2029c05105ea028403d83df001a039c09280b3095a00445e583bb06d2014c271856704ca0694047808305d6469c87c4053801a039c5e580510ace0bd400683690776039c050807b07be049484d813b059e0e3c1fd405185ea028403d80b3023a014c028812705a61afa093c2f5014202cc00680e70682358c51e405385ea00340738b61023a028403d852f12ce0b4c49e405185ea00340738b61023a0d04050807b07be12040598545095a05d4623855f213603243b4876b028e3974354812705a6255402891ab0146014a093c00d01ce2d841a081571265047600680e706d22e1c1c7831481cf0bd400680a10022049c0738fcd1231039e08e82f50142052409380b3001a05d47e68979130624f40738966823b0bd405080b302f20bd4006814903ca028403d83df024e02cc256909b0276051c0b6811d202e25720f2c5292315052617a80a100220524093800d213e24620a4c12705ea028403d800d0292427c0f2852b0ad60b4c49c41e585ea028405984ad024e003484f822b029201ec1ef8c4701a20794169895e83cb0bd405080b3095a049c006909f045601ec1ef8c4701a224da0a4c0a1024e003484f821f05ea02cc03d83df03ca0f9417484ad045600341b485450292157a0f2c4ad0456087c84d814712b9049e17a80a1016612b40088127232a14bc0d3c41300f5049e17a80a10166049c0bcc4eb09ca2c42093c2f5001a049c29780a101662d9c3b586a9234a03ec256807b07be426c09d816d05a60d620b6c3690e6d049e17a800d014202cc25681e902ae01ec1ef852f188e03440dc821d0ed2049c16c8a40824f0d7c174812682af0bd405080b300f60f7c297909b028e311c0688a3482933f443b440a182920b7c00680a102f1052605081e4821b023c86340a1829200345b081a7014204341a0835f05be24f4104918307aa152c17a800d024a12040ba81570abe138c791863f14ca1a140b682a10f3d055e104918307aa152c3b4876b1cba1aa42b181d702ae2992086c0a105be028417a800d02922d84109918307aa099c0d3854b090205d41048a65058204342b181d709c605b449e81579056055a109c00d057a0522086c54b021a09d42af410d8ed2397413040a1801a05245b090870a9602841a085810ac20524006908701420d041098a48814300340a48b61210e259c297800d210e05241338a4916c2152c050872b0abd02863b48e5d01422554627896281431dac35487691cba152c24082f5001a05d41da81bf037a028c05082ed00a7075c0ea805301e6043436d841f10aa051c4344267834e099c16f8298854308d43d1416d801a049435486ef0e621eac8c787dd068a05b214cc2e113bd099e006814916c2421c212858108f213dc0928a4916160a643d48751001a421c15642359cba06bc0eb81eb02ad069e006814916c2421c092836b011e08d415e80d905420b7c2a582090582158c09d81a709c62994133893c81b30dac1748227167641e481f801d01b230f2150c5810a962924150856085db0f6c56a42a18ed60a84730833b160a051c56b42bda10e437211ac00d011e0dac0a48b610a96049427b8425046a069c09d82bd0ac60b7c160c2090d810af6006908702922d8421282a1055b152c2c085608543152c3b4876b1cba39842b181d507b62b5c4aa8e8314650a6615091ac851f158413ac52f127905260068fcd029109960d581a109c64632130c2611479084e3b58e6106762c2a0c1c52d0a56296a0a4c119030605244ce41d3948613945224149830609940c1893d0306074c1e38149042509866278a5e82930eac2a5852f0abe1dd439a8baf068a1dac35485651c2a00a47b980930ed239742b180f301f604ec02982b3001a05d41478149095a09d4130414982921b84415840e851f0eac2854261903e08ca109c21303070b7c08c8261030509d617483eb063617d4386833884c30b7c130852f001a421c5cc8af8846b0fac11a4261801a421c4b341d383a607940e9893d03a629648c581d304c2084c133854b19d20ee43548e61209a06f2133c3d50772152c0d7855f1ee6426c3b580530d52121c0df809304e909860e98a6484b3151c57641d383a6096416f8b0a84b3074c16f82518a8e2be211ec54715e908d611384ae84672e6487e802316b508ae2e4897c83d307a452f421d96ce136c49c421383a62922104c52d0a5e24fa0f4c4e514b1079608c899c83a7421c0064179823205e20c1c00d02f3421c4dc416d8c7e3c8a0a7cebd07a608f208cc00d023204e63e78151029616dc06f83ef0112023c1094119801a) (q (ReplayFast.packedGroup 6 0x14ac4b691170d521dac7248b0c825f011c4e48017008e13bc4de411f800a011c4d4821f0cfd04762a582710abd005e00c8eb7000a005c34d812f023a19746e481790cc2047a08ed18b023904be00c80170d3640f40239153000a24644d483b513a6263c0fc8349025e272200bc0191d6e005c0bc8019028e0b544a64147878242440a2c2dd1255005e00c8eb7008e00641e080170a9e0d8c79984131349005e0028047003226a41d783c1123226bc2a481ad05ca005c4d2909105ba263a093ceb70031047e2a5918b13062ca48589116823b152c2c28ace80f3152403c40f7879a4184302817e80f30f5c03c4019803200145b7909d024e15248cc80f7144e292c5218ecd0eb103de00c909d024e03dc128818081ef049c00c8b6f213a04742a484e1021e030405d80050d561c2c07b9037023e196450181f90d4a35ca093c0190f020e24270810f0182427405d8b6f024e0f5416f8183028a031c2a64127808e0064270810f018202ec0a3809d0d56049a0a2cf1f024f007404180ee823b2c0411e8a4280330474093852f0032031c1f1854c823b04740a6412792ce047608e8019024e031c2979170824f04740a98145008e173c068411d8032049c0bd811d125e188c49b417b818e24f42a583d503ae1bdc3db8e5d0e5e00141d482db12a605644ae892b211a184c12f415f811e4322068c52f035a15843b587750d521cd42b280d11c29055e8b882b9234101ee31189728033057c0ab807b02f624d450d852f003229020bdc15f00f605ea0c0c2d5150505ee16a8a8082f3152c297855f0826028a0afc07b1492057c079815681ef096457940f3856614bc2a5856101471da472e90fd0ed61aa429783b501ee46ac05180f302db39740d783e303d608ca0afc07b12cd055e0a6807b82ae01ec16f852f0cf501ee0ab82df000a24c403d854b051d055e16f815280f71da43ba8e5d0e6a158c0ac82e100f5054e023899c829b011c4dc414985be0b844ea407b827601ea0a3c31d030d051602380051351049e023891880f701ec09387070af1049e16f891c824703cc119411f800a2ac455c8297144d038629b852708b206ea068c3af07ae0bdc21e40cd85b22532050c197062901b6275866901a1014623e84a4808f014400281c9008e004405080b300da2a74572897d1636297c0d680e080db014400280a1016601b402380110cea033408f872d20521ec4730833b1479047e34186690d3618940ef40cd94ea0ecc5c085450a5a1ec473086870c060b9c50e40a18a6e39bc85c834302a6086428b80d7029a187c0bd801d024602248a5406d80a201b40508b2d016713dc06640a180a20014023806d154600440e4898315d606b41f082e517021ec48988a6480db02840028051008e00440e4862505b201b41f080b3172a0f043688e990c521ec416881ad15ca192c52f40b38d4602cc08f406d85b2001402880470c4a00440e484ad0cea047c1e08e9900da049c51e82dd13ed049e09381ad17021ec432586690c2e19346fd41278cd2185c6498dfb0726060208fc6750d46143a059c67d0a6e06cc05940c9870e3dda050c00500a2011c06480a1023e2e5454e411f8cfa14dc0d98a7d0d4602ca050c051000a011c0648625095a19d408f83c1073e3a641088a75039200140288047002202842978669151e03442758a868143251432380a10c2a379208fc4ad0cea18943518a7903c6428a064c67d0a6e07240d983f10d46125c06480b38ab242d40aa84f708f213647aa8ee9070a176408f40478a6e03f43e780df02720274059851702a2052c0b9819103b6109c023870b0e2103264a48a7d01922a2a066c4790641032629782fc816703f43e7809d0a2a05440a581ba80831454020405183920142034c005145d014e857911680a3014400880690a5e0ec40598e6f02a60fb42a1805306c60324271855f0ed61aa40de80fb0342023c1c040c987da0332029c0b300d20144093852f00a600441d8852f152e39bc2a1815305a6293c30e901909aa0d44271833113b502ce03481ad00a2004409380b3172a03245708a57162e038454940c9824e0b0c57140b3835a0044059814514f6032457a41458022051c1a38144828f152485a83cf071e055485b852f09ae17bc07d84e32126051c0d140b3802206b40598a7b14862bf4569828515e902ce0598a5705a62a4a059c0b3028b28dc1698a6e81672e04726815880d301440938939128e01a44ac82c312ee2e54169896080d3049c028894712720b4c4b080690166462a093c0510022049c88b86a90ed614ac0a28b95060e15820a2c011222e1aa43b587310dd239641d8852b028a014c85a83cf02aa42dc1fa83450a9241dc5be866309c6057c0d48147811211420a2c011222e1aa43b584db0e620ec429583070abe138c277805307ae0fd40a2835102a60cc4502414582b229c41698a38824f049c028852b00d22532093c96700a201ea08ec2d31299039e1a3895c81c30cd481440d18c2a1942066c153066206a419e808905de1192034c05100d210ec3d88e61019a24e419d897a819b10ec3d88e6100221d6416a893e80d32e54028822b00d202ce1e08fc280d302cc24280688193033429040538a92014c85e8a8107c2185c34b87b70ea20b540e9855a80a7152400881ad0192014c85a83cf0c2e1a5c3d887b7019a) (ReplayFast.packedGroup 6 0x3adc0038011008e00a41bd8e4b01cd00a675b80070051011e00380b3005322ec478815312150046023802902d602645478011153a253485e852f0c2a177c53a4011802219cc065894481333adc014816b008e004407d84df0e621aa4861894d02d600a402380110c4a05e42a4909d1c961a846e286d102da02641eb845f022a05720bcc16b09da00a402380110a0a1dd439a84df150105ae003816a82db185453c416b8052237207dca81005303ec0238011005205ac2da816989ea25b2014ceb701f6011c008816902d610ec01487b882d70f8486186e90c2e196a0b4c625213a1a8430b8dc481f7011c07d816b000e152421d87b70ea21584008801507c2142429788af02d2112c30b86ea82d703ec16c83e1000e23bc2c588aa81f73adc0038e4b0dc901ee295815c808f01ec4d2804700f603ec1f0807b057e3bfa023c007008e01ec4d4816b0a9201ec0b68eb7136640a43db87510a0a13d44d8416d874e0d4c15f901882d7001c45d807b80f60c4c2a5816d02d6048e297812282d705ac03d894c82d701ec0b683130a9605e41d384df06a61ccc80c875102d616220bcceb714f229dc27a812a82db01ec00388dc80f711a403d415784ba1ba203dc15700f505a600388ac82af0b643118eb702ae185c576908d09ea46da0aec3a70971055e75b80070db9048e85790c281f714bc48c40c58a5a15141d3835309da08b47cb80c50be61dac07d837f0e2e3984181868703ee452208fc3891e3d046e00488b28233046c08b86a6800b001451585471579039e46989070a8e23e2072d0c30d521dac297811e81c3174419f40d18d52122a067cd5d049a357a066cee1205e01ac0ee40cb8c4a02cc008867309da001c06584ad0cea033430c86470a0238d2066c32f1281032e31280b3002219cc00384ed0686032c30c84ad0a023b84711842d12d9032e339894c8167001c00a80110232239200ac0150d0612b400380b18d36085200ac007002a3adc84e8e4b11e60b7c46c4015802a12b4042c0070929005600a80850a5e02c200ac0b3000e005447940b38d46001c34788d711e2151406888b08163151425680070ab614043b48e59087602c41e0890a81632e0425688dd11d623ec47a87cf1e6641d436c842d205e40c47104085800e22c2036cb0b0552274a022c77500531acc4b34015800e22c41eb890b002a0ad2011c007117500561d8876b18c21dd2003c00900520a2400a8023000e14bc57882fd161900a601180070a5e105c54340238012008c1448029002b0ef400a83a48053152400480230566001c29785610ed21dac3ba8e5d1cb21aa439a804520de1c740148b7f17fe2be2014d0fd0a5e2b5442e8e150aca00a40914045800e14bc004847313720bf44e14023800e008c02284690a5e16c44d240458a9200248dd83bd000e14bc5ca8e99008a104427582d7142101165478a7500da2a72011c019000e14bc0118045082e2a02022c085008a102a011c019000e008c16c8549007e0dd2042c9b905b22692011c549000e14bc54080850821005e00b8022810b1cac059916a808b152429781570ac21234551401788de033c0658729085e12d431b847680170d7c0db4007800e005c004800b0d36006e81e8ec7072215b2005c00b129a001c2b384168017002c00d854b0012001c08889830766001c0048111002e260c1de91bb212225cc2b39055031a0f9c8438289017a3ac41c586b1054e165c2fe83a30be225b42c980c722363f54042868704160ff43d484e30c2618f200dc00902220572005c009002e04448438952800f05a40048017017a3a3430791bf000e0c447e94007a0a219f405e8e8d0a7a183c34791bf002a0e2c3128fd307ee0a2c1b684051fd201142f880ef0016001c7e4846d01ca145c5ca902501c208ac83340178012392c4b38017003602c42c68169019902c60b680090a960e9c8b88561018e0b843ba8735175e0d1405880e682d304b4004401b82d205e42968019003505e60b4816d85fa0b644a24169801205762398918802f005c4a94153875a14b42a583370d9d005e0a980170816002414483c3017a3a2c1c582a700ca1abc0ae82e102d105762a582fd12ea255c1d6820e82a700241e580bd0c1e3a4420540178012005c48c412f87d63eaa093c15d0975021610682f280ef02d41a540698b6e0cb2029c1750109011e17a8076807f14bc12b401b929e0b644b440198ade002200bc4730021002600b852f0032152c2b0876b0d521da4004800500360ec48da848b021203fc20b816c80372e6451440198012054a00bc0090032005c5e5893c8013006401f801b007e00641b68017008e0014004403f803200fc00b80530a5e152c05140539796051201fc05300320db481e8017008e001434d8009862a0f041f38009007d014e02385f100d21a6c0298dbb0bca26f2034c005008e006400b89a9078214e484085f1131e26f4305812e80a715246738990807f023c14082790ba20e7c2f44009811e0f041cf82170012001c01f8792802f005c52c8127002e05e4034854b0a56014c00b893c82170ec40854179808e005c4ce414d9f2613720a3c1f9025f17946b6410b8a56042c08e40f39c2e35342448e32802f006475b8017025e051c2978b9901e60b545444147802e25e2051c561082e028a08fce491645005e00b84ef023e)))) (q (q (ReplayFast.packedGroup 6 0x152400a8029005a004400180230bc600fc00a852f00122abc0b38aa480470054297800900a5000e00a854900520ee4011851f005a14bc0048011002e1efc30d87690ed6180c30085ff1cb21aa47308045037a2b6c73985250202184c0c286931082199c33280028047005429780070012008a014c009159e004401680470f9e04ec1bd803901be00542978007001204b41e08f33068a28bc1da80291c921dac3b686a90dce06fc04f80ef00ea12540c54047802a14bc00480470d8e2ae2029c3d91565011e008812d008a002416f8ab6808b005429780090d92289a01cc02d000e002400880b306f6238a016c02d001226a2016c0150a5e2e64014c0091581008e02388de80330ccc1714015801200a44a940098012006400a80230a92138c29b852f010a11e40164023804600642a481228047001c00c80152272240200ac01900460024072852f000e00442a488f709d6241c2b0876911fa39645cc910f117a178c00a402d8dbe33a2011c0190a5e008c40b90c28047002400c852f002204b4003802306f61bb401686210a5e028a016c0730235008e003849500110066004802902d2006200bc4ed0165005600388b5002a0dec4734009805a14bc2a4855f0ed61aa48618769076206b400b8009000e004401c83dd05ca3bf43938613050610540114039916a0dec36a402d802e0024014801100be00b40a0897d06f60112016c90f06f6256c32382ca802f00b42a581af00220acc29783b1021604742af810901fe1da43b5801701a1002602980110566152400481ad0a5e0ec42af87690ed61aa42459117236a042407f80172186001c01c88ba80a714f400882b30a9200240d6852f0762157c3b4876b0d52122c88b91b5021203fc00b809f218602740038023002a037c1bd80fd11fe1f3c07785150a0216740b140179cb239741f18b5b21fa42345c781eb002d0026004802d00a5018e05e8eb080bf001c0148011114a00541bd88ae80a7001c008804500730dec058402d805204ac4b9400980520044096800900720f040168053008a0dec49d87cf20ea3ccc4b585bf2072051c4934053801200e41e0839f002215242a883e30cfa0fac72e8e59227a1a543e18397073a0a4433182310e3e02947de402d8022002429e809d000e00a4256802d01be03f43e785150a0200f41928162805b00440968039008a00a40089127028a24f2004c0190022001c0148133001200b4022837b020a13f469f402d805a00440048029025a449c029805f0a5624e416e892480bf0f8c003801116aa426c07886630276140c809405392760b74493402d801200642a48029002200b42f1896307ae014a016c01900be001c014854f005a244202fc54900520f8c4bc8967043e0572029c02912ee01ec4b140458052246201cc019005201142824019800e0062016c3d7074e00a4008824700f23bf4331834506a608bc3714009801200a409984ad005213f44bc8019020e34fa00cc0291161002600884ad00320f0400482891d1a183c85d910700be18e424e865e8053018c01c802901763adc008809d005a014c84e806d02ca1a843c08399010208a41a7835713d101b67258039005a00a4029806d05be2652036c03905be392c84e8039005a00a402981531461018e016802900a613c475b802900a600b484e8e4b02e2018c01c801107ae091c77e80790cc6184c1a2834f0292428416f8a2480c714ac2968ac880733adc016802900a600e475b802d0052014c84e8ab90a5a15242af876b1cc2392c19d8a26807313d4556402d807200a4016835307e20044031806d0d4202042a484df0e661d442b085050a5a13d44df4081817602740b2878109c236341cc822906dd01b604c802c80c700e401680290022152426f872f0e6639643a883f900da0dec031406d805a15240148353074e406430983f100a605d4008909d0d4201b41f780df03ba1e042708d8d01ea0e2409a80d502dd01b684e80290a9200b426f87330ea20fe43988e610072272c4e380c5055d018e87f89c0807300a40168353074e2ebc3978e590a9641dc33190190c2600441ea9165018e17e409d83f100a61a8c1f881750c8636348948372805b3adc01683b30052004405d80390c3617f43018a4907923a42016c01100da0204031802d0052029c56b89bb027a3fbc30a8afa814f00a402980bb039a05d43518373048a00e45df849b1c05018e036801100c6020684e808080c700b40148063135626d44d986150a56177a031c063031204f4073406395a614ac031402d80da00a40ba8011005a049c040c37b160900b6040802900221a8c01c8b0b0176027419181b9056603dc5df9061039a16e4118863f093e126c08b80d3009200b201cc4f515e100b670c8d1d007234cc049802d014e0892040c9b90102466406e4081805205d48b386a300a62efc83085832176182404082f115fe0f8c00883eb0a92014c0ba852b07f203c43b48227093101b6014832f00da427456b406d80da00a40ba80fb002101b6065848100520cbc27684ad00a605d400882b30d4601b45df90610d1e03dc1e685410c7e16e4118809d01763f2c0698ef5093e012468e8de10072386401685a31ac9032e01481750022032c07dc1271615032e01480cb136a04fc073c2531fdd032e014852b0d7102661f88492808f0bf44704029a13a) (q (ReplayFast.packedGroup 6 0x18c01d80050a6a0ee4728800f0d36454c08280a1023a042c04c80910df1028e341913a81434424014409382fa3d5a048c603020d022e1f5906280cf170c7d040618c2e423c7f78689058e1ec202bc5f102ca36ea020c16b20f900f606982d901cd007605a82e105ba03da002c00f000d000e00183e9001e007400280df06f61f3c01d8587007a0184048869b062a10041358f84807b000c1f4800506f6033406f800f003a00fc07784630d36010201dc7cf01be0fa4007869b062a16ec2004035801e1a6a002c00f0d3618940b58003001e00fc8978403000a38b401a8e3b0076390401e82731bce0a6c014403d81ca061201dc1471ba100d622086311c3a11847204005800a3b7c77181471c7618c47204003800600ae0b580668043045c16c813a8007003c35082b307de037c0508ea11d46000c14482c50fce3b6c149801d007e073c05e91bf03ea3be401a8d351c52347c68080570126008401d80a8800700ac05180a1003a032404e800f015e3a8475580df0d4203f43e7837b007a000c1a18163016e03bc2ca808b1089000e38d80c30c0636fc6a782df0006040c08440a381be0fbc00e837b038e077427080bb0d890286015801d007e10540fe83891db61e04292800f0d42028c71680a10193032c16f893c814302bc35080c30c060282061c10b01ee1e640a140a193b239043d384610d7a38742208632805700ac309816b0a4a028405140af822e0b7c07f40a38c2a002416f80f881430fbc034c00f05f500ae007859f0056019a021c04300d1019e312806680d3050416c80f680870b5416f80a28057003c350802b1b8900ee7da86cc806b18c471586310892341a015cea31d42037c1f786d7036600ac1448e7f1d021f9c59a86c280571f3c07e85170a1a3a84007801d007e3aac02180610056024401d803508d900ae3e780fd09a20dec7518ea101be0fbc00786d70d42022c015806901420b145a9826b091e052400a8e0a81430e240f981f10ba600547178e39088a38fa034c26f04c5010e3e780fd09a20dec06f800f0d42007401f80ef08c60106280856880570dec280401d801e007402080690086189423981390f9e421c0a8814b032e1a840158fb70bae093c05a4043808241b40c380a0808300740218139011e02240ca819b033e05a41f48dd307f6078402084508087010c0508625080e0482050c06702d60fbc06f87cf0ca603bc05b817280cf003c0334043803a003c02180b7015e05cc0508dd28087007400780ef008602862288b9507d21a6c27c80c90801010e01f80ef01be18940b58b9507d2033400e8043084e13e2021c3e9001e02840f08595008637440a387e1225d010e06180430892110c70d40439c4e113c708401d807e003c07a8b95080e055485b83210d4205ac31280db01ae11fc71b8207003a342c021844d1c3903d607a800f0d36060a015c0df005506160a082dd01cd039616b82d501c9060e81e9153080617ac0b2818281eb03d4090c1c900f103d600786a1007e01a40c28187035639c40d480f502420544817817308a2076c2b48f1f1cd6092a0c3c139011e05a20c2c36b02ca19d40c1c0150be238fa0c0c02903f200620a3c5710af5011e34f804680e304140ba814702920d1400683530032060400683530032003c0038175028e0524014807100c6096c72c818305a6005a0c1c319012a198c4044181801e001c1748c010786080c0bb863f1f7e106c0314179801e1a9205ac0d305be0392026c3c307461cf402680b502f105fe8bb8f5682f70b5c00b4179870e41c20b8c083011e08ea0b7c0a31e060022001c003038505b60018f1c82d7000c5464169800607b20b3c00304410596001818e82bb000c8ab41538006299a0a4c0031e69051e0019034828b000c45c4143800623520a0c003144104fe00189a28277000c5504133800629ca097c003155104b60018a948257000c52e412780062caa091c003122d047e00189ac823b000c4d3411b800626da08bc0031611045600188488217000c516410980062ad2083c0031599041600189088203000c51d40ff8006298a07dc003133503e60018a5281ef000c52340f18006283a073c00313c9039600189dc81bb000c4c640d5800627d2069c00313fd03460018a148197000c4b240c580062c82059c00315b902c60018a08814f000c4a540a580062a6a051c00314fd02660018abe812b000c58f408d80062742042c27f0be1020610183c31d160b347df407b8006183203cc06b001901d629a83ad17fe436c303807f0e5e1cc42ff86a921aa042417c8727012a02a436682d9050d01ce07c81d480df172c097406d811e03b4891406b85be003c00c806b12fa2cb41eb9135095501ae00c8063000601ac530847305b22a7a035c003139e29840a182d915d22a7c046871d008a1cbc5ff406380062602007c003001d017e2ab8c5c80a714fc0f7801d023e072a023c003044219746e440458006170201fc003162900e60018ae8805b000c509402980062982011c003139d00660018aca802f000c54f401580064402008c003164d00360018b068013000c57b400780062cba002c06b00de374a001c003000e0032001c011005a000c00b837b0052002400a8004802f1f3c07e85190366006200ac01500520ee4004802d0022000c00b861b0bfa180c0318a2e8007) (ReplayFast.packedGroup 6 0xf0c0534037806e3b6c0ad84f720a6146426e866d001e454c03b800f1e7e442c02a80c3011e011201bc4f708f2056c19f80bf0cda19bc02e90530a1a146400783ff00ee3cfc885915d0946030c11f8059006e02d203bc10d001501760ad84f702c206a202cd159000209ea02ace051bfe036c700404b81720f24094859106520712024c3e307ae046a01fc5f1000217a2019ce1d1c5a037c68540138c5a3712000c01301da16cc013801300021694007808f00621a940388e068063003c86940138b5216940098edb014216ac2d291bf004f003c0148603000d004e0008012804b026c04b846c802715c413f400180261694000826d1af9004e2d385a5000236f404482410b1e169c2d285ab04ee00c40009007237212b41368049004a00cc013801308461ce43138bf10b8e00fa009c2410b4e16942d5827704da00c404480490002401c01284810912004c6b080fd1a71004e0448489090209042d385a50b5609dc0188001200e46e4256826d009215c476f8025006616a402580131bba352c0ce813502620c343c0404b8df6189c02c803f9b7e1d846d640138902009c2b88edf002612b42c78b3f03fe0bd4322803f1b7e0c143b084cd18e603cc68d845d026d00fe2e38076806732cc6828cf70ec236fc2e3863500ed00962ba858f007e334466b8cb31a0a00cc24184230e72189c02a81fb00b2340c19187871b7d00060248089006209b413b85ab048202bc0128cb5196e10ac7348000804b16ac01280351ae50096024804b0112009c05782410856009438081750e7e017404440018ae215d45f881fb0b8e0c8c33b8000815f02240188573015e00fc31687131b5d02be04482770b56169c2c78241196a32fc66384830066033a024c08900624014024803f1a4e00c405b900504da348c31680ae816f40142d28d2a815f00c48038049011240142d58761019a0a7c6988d211a6e0a6c1114049811200c4802826d04ee16ac2d285a70ae2163c1208ca319423294653803308561bec38086270e7e3b7c024842307423d942418c9f019a03d2044c0310b5216942b98d950c5a1c4c6cb4025804a1bf42184031811216a40188d8e811316a413b8031197602dc31685a90b5600c40448241015e1e746ea40af8b52009414d84310df6189c3b28d2501d216cc014408984da35da018c03101be09b46bc803101be16ac12080890f3a36940578e6907a102262d28089006102be2158d68806309dc0188cbc80bb163c057403181ae00c402e827704da32da018c7390df600c413b85ab0b4a163c12080f7006610ac2118cf7090203f60ce850281ef09dc65a405d848216ac13b805d01ae00c43138beb1eca0acc14f8cd301eb00cc13b85a50b1e090414f8cf91a06067421587010e7e02be21184810a0500c613682770b5616942d3824101ee00c407a80af19e2336468284311e561bec3138beb1eca0acc14f8d0881ef32b46558ca9195e017401984310df6189c5f58f6505660a7c65840f581ea122413b85ab0b4a333c67683010536080207ac489006209b413b85ab0b1e090421187390e82189c35b8767199a01745f58f6505660a7c66940cf9d6a10c2066d00504da1e7416440b784ee16a42d280a0815f376406f8cd4815b15544ec86f11e0902866618d950113037c6d140578a22018c01080af0085002e28880570be20594702807102d2002c00e405786b60d7402b405180a205a2042c08700d501f600180a1004501ee1b28227219202142e685cb2141002604c80b3068e002203bc05906563e2a028c2e907860e2c14480771fc20fac03e82a6808f423c06e402f82de046a00ac2df00510046016800f00220d8c00a869f00220d8c00790bd033200bc041835f0326067c1a2800d000e008c02380630e0a01447e781810cba059c6f4404783ce2ffc02386630e6211e4066405183de3e1a00ac01106be0d8c006806b0e0a03da008c19f005a003c00a801b06d23f3c03d80510cba059c0c08127002203d46ef405180f600541b4801b005a064c0cf81990112129c0288f2f0be202b2028c199033e020c11b85d707ce1c640288206815b3f3c13481651f9e03b405684610302033c68b8de309620a7409540ad9bde090c6eb4089805a005400d83691f9e003c0be905701263c4203dc07b016e064c0cf814c80f7064c0cf8083029e00541b4802d00363f3c788401586e200740078083011200b40c9819f03320f0c03d8015015a3de48c2817f1e2100560cf8193001e03f47bc864f09823cbc34f8675002a38bc71c80d71c3d01ee0a7807a81fb081c04e816881ef0b6c01440cd89fe033201fc44d007d03d6273803e81cb111c01f40df888600fa06dc441007d035e21f803e81030dac040406b87e201aa033c53b0231015602a8066819b14d436f40cb823a02340a28797024503261dc838d1d0501b630a80b0806f00dc0768083024a044c2a986ff00d902b605685bc8187082c01f40b78b5e3d6a039c55507aa01cc62e40af86ba0c5a054c63b06ae0d5408440a7898246ba051c535014e14c45b7812c803700d400d83bd208a005c1de83ff00720ef4200839108060da41a2912f001e411481e83ff00c602540118019005a001c0e0861d0a26086c008812709ee08e4259404d836a0132050c13d0071015e35280568077003c1f3846b0076024605180048077))) (q (q (ReplayFast.packedGroup 5 0x1fa01ac5a5079202e402d900d038900ce8df82730079007e0098045003e0164139803305562da414480e9058900ce00780070052004c022801f0c0600d46e0401f8006003c2fe85a5003e034406e806d211a1ec473089d900c6012c238805522be17ec84a401f8b4a003c00f915f0c2217ec84a8048803f003c00f913b0011007e3cd91428027004c023827900ca00c4019805f054a0a8c10280ef00121aac177801e80bf003c87190f10bf601262488008806700c40098c57001e1a84023827900920a940778461200a05ac019405d9c120adc6f640498062010a023c0130bfa01142f0800300ba300c077805f00923a6c07386f5008d017e063800301ba003c06885fd01a602d4725806313b21e7c72e805e80bb004c2d28045001e00c4876800301ba034c1ea800f01a217f402d806305760edc379809f01de031c63d80b080b7003c238828d04a901260248013802609e402cc0450059004e01881790b5617a42e580131b81012600790ee808b003c34d805a8023000c00840418c460312008c11d0f922722004c005001a0eb40088003001e1a8400480430c4a05ac0b482d9027e028c2e285fd0c6246fc020820304e6054c70440098006008c00682df05c201640248011008a00140d7805d016203e4088808700c6002403a809880bb06bc1d6906f0f621edc3dc84870dee1cd4158807302b20d1403180ab0222042a02cc005001a00440228003023e02cc83782e105be03540808111010e018c89a812e80930034008804900b20b8416f80d500ba040202cc2d9026501260068003009201640b582d9014a076409f405980220164024800d00060174035807701f21c0c07d407785be0032035c2df0255017608880848093031c02e8059001a0b7c0778049017a010a024c00d002202ec035808700910166006805900ed01760068011011e017403bc2e101e10176008808f00b3003400182e11ac6037202ace4b0039013e00180228093000c07d81011ac604aa022c003009100460078003020a00340118007009e00e2005c00b00aa1a8c1f283148017056c0088059001500462f8836500020112005d15300160594047807b0055002e00786d70022010471e815f0016059a02cc00f22a61b5c008815b08f213dc03b91c1084e14dc1988461099e46fc00e405586c61a8a022c03701c217a201bc5f100023a92008c011001e00dc32e90170d3d00de007815b09ee1a7c80b803b06c63e0c0d4817d02e1004601b836506c600441af800f0cba024c0be84f702ca38c46808041003a03941448e2901163b7a01bc037001e454c32e86d705d2002c06c808f087205ac31280430066) (ReplayFast.packedGroup 4 0x1c8a2871d015215fa005c007017a003474583911ca600340058007001e0024350817700ad0036005817b0059002e04e800b000e0a2400483eb011619e40264007805e003401d801500c6009c0008003001e001c0118095015a00e200ac00f001a0efc017400d802a0032005c3e700d10006082801900160004001800f16de3f34060853f0176392c270810f0036007c07786ab0bee0a7c214801d042e009413e401b80163f345b780190035007e270810f0182020c075805280370004007817902ce197471e862f1c85006675b800b820a018c001815d0016006c014801900760b5400b401980320da401840198006008c01c83db003600a4007800700320b94064801707ce007c1b68314803f00a416e802c8017002400f800b017a0204028400b801601e200fc01d0002057c021401380c614d41dc800102f236ec071862f0b89000600085d1007d00062f88013011e09dc000800f0bd2172c34d8021003e005c02e840300e10086007869b0806002200fc013000209dc2f4803700dd004e0108eb7008a00b40318013004200141dc801f005e006c00b834500060d841b380230032041401c807d05ca10340e886e8805f005c16a80288043007c021801f001e0084009801f068a011400180330bfa00d403189d90f3e3974017800302da)) (q (ReplayFast.packedGroup 2 0x600b80010006003c020808c8003013c0028eb700c6002c00382930012001475b80630002055c2064009822a0182002c009000a001c001800d0236004c0d883c900560a241f5904f049210d411884e8801b00ac1eb8009000a002c003800102ea000c007800d0022019c065400d800a0eb400080090016) (ReplayFast.packedGroup 0 0x140008091000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22754 : (runProg 6 (evenMask 217) (s22754,get4 s22754 0) p22754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h72 h80 h88 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u102 (R u72 Z2069 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s22754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4254,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R (R Z5370 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),Z6362,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u56 Z2745 56),(R Z7704 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4632 u103 103) u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1041 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z470,(R (R Z5039 u60 60) u124 124),Z470,Z470⟩,⟨Z1327,Z5736,Z1327,Z1327⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6873 u64 64),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3495⟩,⟨⟨Z575,(R (R (R Z5184 u60 60) u112 112) u124 124),Z575,Z575⟩,⟨(R u29 Z1475 29),Z6126,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2514 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R Z5426 u112 112),Z959,Z959⟩,⟨Z1736,Z6440,Z1736,Z1736⟩,⟨(R (R Z2835 u120 120) u127 127),Z7776,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z255,(R (R Z4723 u60 60) u124 124),Z255,Z255⟩,⟨Z1128,(R Z5579 u112 112),Z1128,Z1128⟩,⟨Z2183,Z6734,Z2183,Z2183⟩,(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨⟨Z499,Z5077,Z499,Z499⟩,⟨Z1359,(R (R Z5830 u103 103) u112 112),Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z7064,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3581⟩,⟨⟨(R Z612 u80 80),(R Z5227 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4425,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R Z5456 u103 103),Z989,Z989⟩,⟨Z1821,Z6544,Z1821,Z1821⟩,⟨Z2952,(R Z7845 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u102 Z291 102),Z4939,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1187,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1187,Z1187⟩,⟨Z2220,(R (R Z6787 u16 16) u80 80),Z2220,Z2220⟩,Z3339⟩,⟨⟨Z522,Z5103,Z522,Z522⟩,⟨Z1411,Z5996,Z1411,Z1411⟩,⟨(R u109 Z2365 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3641⟩,⟨⟨Z696,(R Z5285 u103 103),Z696,Z696⟩,⟨(R u93 Z1530 93),Z6260,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4503 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6582,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R Z2998 u124 124)⟩,⟨⟨Z340,(R Z4983 u103 103),Z340,Z340⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5687,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩,Z3424⟩,⟨⟨Z554,Z5141,Z554,Z554⟩,⟨Z1444,Z6066,Z1444,Z1444⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7378,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3737⟩,⟨⟨(R Z773 u80 80),Z5328,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6312 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2628,(R Z7551 u64 64),Z2628,Z2628⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4268,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z923,(R (R Z5392 u103 103) u112 112),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6382,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2777 102),(R Z7729 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4655 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1070 93),(R Z5559 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,Z6676,Z2156,Z2156⟩,(R Z3183 u61 61)⟩,⟨⟨Z476,(R (R (R Z5048 u60 60) u112 112) u124 124),Z476,Z476⟩,⟨Z1335,(R Z5745 u112 112),Z1335,Z1335⟩,⟨(R u45 Z2299 45),Z6878,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3501⟩,⟨⟨(R Z588 u16 16),Z5197,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z6136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4352 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R Z5435 u103 103),Z968,Z968⟩,⟨(R Z1762 u100 100),Z6496,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7786 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4908,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1143 u88 88),(R Z5593 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2187,Z6750,Z2187,Z2187⟩,Z3318⟩,⟨⟨Z503,(R Z5083 u112 112),Z503,Z503⟩,⟨Z1370,(R (R Z5850 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2329,(R (R Z7076 u16 16) u80 80),Z2329,Z2329⟩,Z3591⟩,⟨⟨(R Z616 u80 80),(R (R Z5244 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),Z6200,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3878⟩⟩,⟨⟨⟨Z88,(R Z4449 u112 112),Z88,Z88⟩,⟨(R u24 Z994 24),(R (R Z5461 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1828,Z6552,Z1828,Z1828⟩,(R Z2970 u60 60)⟩,⟨⟨Z314,(R (R Z4949 u60 60) u124 124),Z314,Z314⟩,⟨(R Z1197 u88 88),Z5636,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,(R (R Z6791 u16 16) u80 80),Z2224,Z2224⟩,Z3357⟩,⟨⟨Z536,Z5109,Z536,Z536⟩,⟨Z1415,Z6012,Z1415,Z1415⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3649⟩,⟨⟨(R Z720 u80 80),(R (R Z5295 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z6276,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4529,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,(R (R Z5518 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u102 Z1967 102),Z6592,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4997 u112 112),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u93 Z1281 93),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2246,Z6849,Z2246,Z2246⟩,Z3451⟩,⟨⟨Z559,Z5146,Z559,Z559⟩,⟨Z1451,Z6078,Z1451,Z1451⟩,⟨(R u49 Z2494 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5340,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7565 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4296 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,(R (R Z5405 u60 60) u124 124),Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2782 u120 120),Z7737,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z191 u100 100),Z4667,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u93 Z1083 93),(R Z5564 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2165,Z6692,Z2165,Z2165⟩,Z3209⟩,⟨⟨Z488,Z5062,Z488,Z488⟩,⟨Z1348,(R (R (R Z5771 u60 60) u100 100) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩,⟨⟨Z595,Z5206,Z595,Z595⟩,⟨(R u93 Z1490 93),Z6148,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4370,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,Z5441,Z980,Z980⟩,⟨Z1789,Z6512,Z1789,Z1789⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7822 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z281,(R (R Z4918 u60 60) u124 124),Z281,Z281⟩,⟨(R Z1147 u88 88),Z5601,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2198,Z6760,Z2198,Z2198⟩,Z3323⟩,⟨⟨Z507,Z5089,Z507,Z507⟩,⟨Z1388,Z5960,Z1388,Z1388⟩,⟨(R u45 Z2335 45),Z7091,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5258 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z6220,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4459 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R Z5482 u103 103),Z998,Z998⟩,⟨Z1838,Z6560,Z1838,Z1838⟩,Z2989⟩,⟨⟨Z320,(R Z4958 u103 103),Z320,Z320⟩,⟨(R u24 Z1202 24),(R Z5655 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2233,Z6801,Z2233,Z2233⟩,Z3375⟩,⟨⟨Z543,Z5121,Z543,Z543⟩,⟨Z1424,(R Z6028 u64 64),Z1424,Z1424⟩,⟨(R u45 Z2395 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3686⟩,⟨⟨(R Z745 u16 16),(R Z5305 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z6288,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),Z7495,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4560 u100 100) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z5526,Z1029,Z1029⟩,⟨Z1996,Z6632,Z1996,Z1996⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z406,(R (R Z5009 u60 60) u124 124),Z406,Z406⟩,⟨(R u93 Z1293 93),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,Z6853,Z2255,Z2255⟩,Z3460⟩,⟨⟨Z563,(R Z5166 u103 103),Z563,Z563⟩,⟨(R Z1461 u124 124),Z6088,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5349 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z6334 u16 16) u80 80),Z1606,Z1606⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7612,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5419,Z936,Z936⟩,⟨Z1712,Z6430,Z1712,Z1712⟩,⟨(R u56 Z2797 56),(R Z7753 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1107 24),Z5570,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2177,(R Z6700 u64 64),Z2177,Z2177⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z495,(R (R Z5070 u60 60) u124 124),Z495,Z495⟩,⟨Z1355,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2320 109),Z6956,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3566⟩,⟨⟨Z605,Z5215,Z605,Z605⟩,⟨(R u93 Z1494 93),Z6162,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4402 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,Z5448,Z984,Z984⟩,⟨(R (R Z1814 u100 100) u103 103),Z6528,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2921 113),(R Z7832 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4932 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 Z1158 24),Z5606,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2211,(R (R Z6782 u16 16) u80 80),Z2211,Z2211⟩,Z3331⟩,⟨⟨Z511,Z5095,Z511,Z511⟩,⟨Z1407,Z5980,Z1407,Z1407⟩,⟨(R u109 Z2361 109),Z7183,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3632⟩,⟨⟨Z671,(R (R Z5265 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1510 29),Z6244,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2575,(R (R Z7477 u16 16) u80 80),Z2575,Z2575⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4476 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1002 24),(R (R Z5491 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6568 u64 64),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u72 Z329 72),Z4964,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2237,Z6815,Z2237,Z2237⟩,Z3385⟩,⟨⟨Z547,Z5131,Z547,Z547⟩,⟨(R Z1437 u60 60),Z6046,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2421 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3719⟩,⟨⟨Z750,(R Z5317 u100 100),Z750,Z750⟩,⟨(R u29 Z1564 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),Z7536,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4115⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1036 u88 88),(R Z5534 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6652 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z455,(R Z5030 u103 103),Z455,Z455⟩,⟨Z1317,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1317,Z1317⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6865,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3467⟩,⟨⟨Z568,(R (R Z5175 u60 60) u124 124),Z568,Z568⟩,⟨(R Z1465 u124 124),Z6106,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2510 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3774⟩,⟨⟨Z894,Z5361,Z894,Z894⟩,⟨Z1645,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2713 113),(R Z7622 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4258,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z920,Z5371,Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),Z6366,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u56 Z2749 56),(R Z7717 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z172 72),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1042,Z5540,Z1042,Z1042⟩,⟨Z2150,Z6666,Z2150,Z2150⟩,Z3158⟩,⟨⟨Z471,(R Z5042 u112 112),Z471,Z471⟩,⟨Z1328,(R (R Z5740 u60 60) u124 124),Z1328,Z1328⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6874,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3496⟩,⟨⟨Z579,(R (R Z5190 u60 60) u124 124),Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),Z6130,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2515 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4332 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R Z5428 u60 60) u124 124),Z960,Z960⟩,⟨(R Z1737 u38 38),Z6442,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7778,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z264,(R (R Z4724 u60 60) u124 124),Z264,Z264⟩,⟨Z1139,(R (R Z5584 u60 60) u124 124),Z1139,Z1139⟩,⟨Z2184,Z6735,Z2184,Z2184⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩,⟨⟨Z500,(R Z5080 u103 103),Z500,Z500⟩,⟨Z1360,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3582⟩,⟨⟨(R Z613 u80 80),(R Z5230 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),Z6184,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4426,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z990 24),Z5457,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨Z2953,(R Z7850 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u102 Z292 102),Z4941,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1193,(R Z5630 u103 103),Z1193,Z1193⟩,⟨Z2221,(R (R Z6788 u16 16) u80 80),Z2221,Z2221⟩,Z3351⟩,⟨⟨Z524,Z5104,Z524,Z524⟩,⟨Z1412,Z6004,Z1412,Z1412⟩,⟨Z2382,(R (R Z7198 u16 16) u80 80),Z2382,Z2382⟩,Z3642⟩,⟨⟨Z715,(R (R (R Z5289 u60 60) u103 103) u124 124),Z715,Z715⟩,⟨(R u93 Z1531 93),Z6268,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4504 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R Z5501 u112 112),Z1009,Z1009⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6584,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z2999⟩,⟨⟨Z343,Z4985,Z343,Z343⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5690 u60 60) u124 124),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2242,Z6842,Z2242,Z2242⟩,Z3427⟩,⟨⟨Z555,Z5142,Z555,Z555⟩,⟨Z1445,Z6068,Z1445,Z1445⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3739⟩,⟨⟨(R Z774 u80 80),(R Z5330 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6314 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2644,Z7552,Z2644,Z2644⟩,(R (R Z4178 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4274 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R (R (R Z5394 u60 60) u103 103) u124 124),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6408,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2778,(R Z7732 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4662 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1076 93),(R Z5560 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2157,Z6678,Z2157,Z2157⟩,Z3195⟩,⟨⟨Z478,(R (R Z5054 u60 60) u124 124),Z478,Z478⟩,⟨Z1336,(R (R Z5750 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6880 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3503⟩,⟨⟨(R Z590 u16 16),(R Z5200 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1487 93),Z6142,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4357 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5437,Z969,Z969⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,⟨(R u56 Z2841 56),(R Z7790 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4910,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1144 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2188,Z6751,Z2188,Z2188⟩,Z3319⟩,⟨⟨Z504,(R (R Z5085 u60 60) u124 124),Z504,Z504⟩,⟨Z1380,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2330 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3596⟩,⟨⟨(R Z617 u80 80),Z5247,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),Z6210,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4451 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z995 24),Z5462,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1832,Z6554,Z1832,Z1832⟩,Z2978⟩,⟨⟨Z315,Z4950,Z315,Z315⟩,⟨(R Z1198 u88 88),(R (R (R Z5644 u60 60) u112 112) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2225,Z2225⟩,Z3359⟩,⟨⟨Z539,(R Z5110 u112 112),Z539,Z539⟩,⟨Z1416,Z6016,Z1416,Z1416⟩,⟨(R u45 Z2386 45),Z7210,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3651⟩,⟨⟨(R Z721 u80 80),Z5296,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1535 93),Z6278,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4542 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z5521,Z1023,Z1023⟩,⟨(R u102 Z1969 102),Z6594,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4999 u60 60) u124 124),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u93 Z1286 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z6850,Z2247,Z2247⟩,Z3452⟩,⟨⟨Z560,(R Z5151 u100 100),Z560,Z560⟩,⟨Z1453,Z6080,Z1453,Z1453⟩,⟨(R u49 Z2496 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5341,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7582,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4302 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R (R Z5409 u60 60) u112 112) u124 124),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2787,(R Z7740 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4683 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5566,Z1095,Z1095⟩,⟨Z2171,Z6693,Z2171,Z2171⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z489,(R Z5065 u103 103),Z489,Z489⟩,⟨Z1349,(R (R (R Z5776 u60 60) u100 100) u124 124),Z1349,Z1349⟩,⟨(R u109 Z2317 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3547⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨(R u93 Z1491 93),Z6150,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4374,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z981,Z5443,Z981,Z981⟩,⟨Z1811,Z6516,Z1811,Z1811⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7824,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z4922,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1148,Z5602,Z1148,Z1148⟩,⟨Z2199,Z6774,Z2199,Z2199⟩,Z3325⟩,⟨⟨Z508,Z5090,Z508,Z508⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,⟨(R u45 Z2336 45),(R Z7157 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5260 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z6224,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,(R (R Z5483 u103 103) u112 112),Z999,Z999⟩,⟨(R Z1844 u40 40),Z6562,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2990⟩,⟨⟨(R Z321 u8 8),Z4960,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1203 24),Z5656,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2234,Z6802,Z2234,Z2234⟩,Z3378⟩,⟨⟨Z544,(R (R Z5124 u60 60) u124 124),Z544,Z544⟩,⟨Z1425,Z6030,Z1425,Z1425⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7298 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3706⟩,⟨⟨(R Z746 u16 16),(R (R Z5310 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),Z7516,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R Z4564 u100 100),Z139,Z139⟩,⟨Z1030,(R Z5527 u112 112),Z1030,Z1030⟩,⟨(R Z1998 u40 40),Z6636,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),Z5010,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R Z5715 u100 100),Z1304,Z1304⟩,⟨Z2257,(R Z6855 u64 64),Z2257,Z2257⟩,Z3462⟩,⟨⟨Z564,(R (R (R Z5169 u60 60) u103 103) u124 124),Z564,Z564⟩,⟨(R Z1462 u124 124),Z6092,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2507 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5357,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1617 24),(R (R Z6336 u16 16) u80 80),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7614,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5420,Z941,Z941⟩,⟨(R Z1733 u38 38),Z6432,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u63 Z2801 63),Z7755,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4702 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1108 24),(R Z5572 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2178,Z6704,Z2178,Z2178⟩,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127)⟩,⟨⟨Z496,Z5071,Z496,Z496⟩,⟨Z1356,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z7017,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3569⟩,⟨⟨Z606,(R Z5217 u112 112),Z606,Z606⟩,⟨(R u93 Z1495 93),Z6164,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4410 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R Z5449 u112 112),Z985,Z985⟩,⟨(R Z1815 u100 100),(R Z6532 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2933 113),(R Z7839 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z4934 u60 60) u124 124),(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1160,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1160,Z1160⟩,⟨Z2212,(R (R Z6783 u16 16) u80 80),Z2212,Z2212⟩,Z3333⟩,⟨⟨Z512,Z5096,Z512,Z512⟩,⟨Z1408,Z5990,Z1408,Z1408⟩,⟨(R u109 Z2362 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3633⟩,⟨⟨(R Z692 u16 16),Z5266,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z6252,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3954 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4494 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1003,Z5492,Z1003,Z1003⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6576,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u72 Z331 72),Z4968,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u24 Z1212 24),(R Z5681 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2238,(R Z6817 u64 64),Z2238,Z2238⟩,Z3412⟩,⟨⟨Z548,Z5132,Z548,Z548⟩,⟨Z1440,Z6050,Z1440,Z1440⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3722⟩,⟨⟨Z768,Z5320,Z768,Z768⟩,⟨(R u29 Z1565 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),Z7546,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4128⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4584 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1037 u88 88),Z5535,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2115 109),Z6654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z459,(R (R (R Z5033 u60 60) u103 103) u124 124),Z459,Z459⟩,⟨Z1321,(R Z5730 u103 103),Z1321,Z1321⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6868 u64 64),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3488⟩,⟨⟨Z569,Z5176,Z569,Z569⟩,⟨(R u29 Z1468 29),Z6108,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2511 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3793⟩,⟨⟨Z904,(R Z5365 u103 103),Z904,Z904⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2714 113),Z7628,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4261,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,(R Z5376 u100 100),Z921,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),Z6368,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u102 Z2768 102),(R Z7722 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4643 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1044 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2151,Z6668,Z2151,Z2151⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z472,(R (R Z5044 u60 60) u124 124),Z472,Z472⟩,⟨Z1330,Z5741,Z1330,Z1330⟩,⟨(R u45 Z2297 45),Z6875,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩,⟨⟨Z581,Z5193,Z581,Z581⟩,⟨(R u93 Z1484 93),Z6132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4340 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,Z5431,Z962,Z962⟩,⟨(R u102 Z1755 102),Z6444,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7781 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z268 u8 8),Z4904,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1140,Z5587,Z1140,Z1140⟩,⟨Z2185,Z6743,Z2185,Z2185⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨Z501,Z5081,Z501,Z501⟩,⟨Z1368,(R (R Z5840 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2326 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3585⟩,⟨⟨(R Z614 u80 80),(R (R Z5232 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,Z6192,Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4432 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z991,Z5458,Z991,Z991⟩,⟨Z1826,Z6548,Z1826,Z1826⟩,⟨Z2956,(R Z7851 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u102 Z293 102),Z4946,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1195 u88 88),Z5632,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2222,(R (R Z6789 u16 16) u80 80),Z2222,Z2222⟩,Z3352⟩,⟨⟨Z525,(R Z5107 u103 103),Z525,Z525⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩,⟨⟨(R Z718 u80 80),(R Z5290 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z6270,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4516 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,(R (R Z5506 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6586,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z352 u103 103),(R (R Z4988 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2243,Z6844,Z2243,Z2243⟩,Z3430⟩,⟨⟨Z556,(R Z5143 u112 112),Z556,Z556⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7400 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3741⟩,⟨⟨Z776,(R Z5335 u112 112),Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u56 Z2647 56),Z7562,(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5400 u60 60) u124 124),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6412,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2779 102),Z7734,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z181,(R (R Z4663 u60 60) u124 124),Z181,Z181⟩,⟨(R u93 Z1077 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2158,Z6680,Z2158,Z2158⟩,Z3207⟩,⟨⟨Z483,Z5058,Z483,Z483⟩,⟨Z1345,(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2313 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩,⟨⟨Z593,(R Z5203 u112 112),Z593,Z593⟩,⟨(R u93 Z1488 93),Z6144,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4358 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z5438 u112 112),Z970,Z970⟩,⟨Z1770,Z6508,Z1770,Z1770⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7793 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4913 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1145 u88 88),(R Z5598 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,Z6755,Z2189,Z2189⟩,Z3320⟩,⟨⟨Z505,Z5086,Z505,Z505⟩,⟨Z1381,(R (R Z5860 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2332 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5253 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),Z6212,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2553 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4452 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z996 24),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1833,Z6556,Z1833,Z1833⟩,Z2979⟩,⟨⟨Z317,Z4952,Z317,Z317⟩,⟨(R Z1199 u88 88),(R Z5645 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,Z6793,Z2229,Z2229⟩,Z3372⟩,⟨⟨Z541,(R (R Z5112 u60 60) u124 124),Z541,Z541⟩,⟨Z1418,Z6020,Z1418,Z1418⟩,⟨(R u45 Z2393 45),Z7273,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3656⟩,⟨⟨Z722,(R (R Z5300 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1536 93),Z6280,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2603 113),Z7490,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4543 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,(R Z5524 u103 103),Z1024,Z1024⟩,⟨(R u102 Z1975 102),Z6596,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3041⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5000,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u93 Z1287 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2249,Z6851,Z2249,Z2249⟩,Z3456⟩,⟨⟨Z561,(R (R (R Z5154 u60 60) u100 100) u124 124),Z561,Z561⟩,⟨Z1456,Z6082,Z1456,Z1456⟩,⟨(R u49 Z2497 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5346,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7587 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4308,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R Z5410 u112 112),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7748,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4687,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1098 24),(R Z5567 u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2174,Z6694,Z2174,Z2174⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z491,Z5066,Z491,Z491⟩,⟨Z1353,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3555⟩,⟨⟨Z600,Z5209,Z600,Z600⟩,⟨(R u93 Z1492 93),Z6154,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z5446 u103 103),Z982,Z982⟩,⟨(R (R Z1812 u100 100) u103 103),Z6520,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2895 49),Z7828,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4925,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u24 Z1154 24),(R Z5603 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2205,(R (R Z6779 u16 16) u80 80),Z2205,Z2205⟩,Z3327⟩,⟨⟨Z509,Z5091,Z509,Z509⟩,⟨Z1394,(R (R Z5970 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u45 Z2339 45),(R Z7162 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5261,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z6228,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4469,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1000 24),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1871,Z6564,Z1871,Z1871⟩,Z2991⟩,⟨⟨(R Z323 u8 8),(R Z4961 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5660 u60 60) u124 124),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2235,Z6803,Z2235,Z2235⟩,Z3382⟩,⟨⟨Z545,Z5127,Z545,Z545⟩,⟨Z1427,(R (R Z6042 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u45 Z2397 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3708⟩,⟨⟨(R Z747 u16 16),Z5314,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2613 113),Z7527,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4568 u100 100),Z141,Z141⟩,⟨Z1031,(R (R Z5529 u60 60) u124 124),Z1031,Z1031⟩,⟨(R Z2001 u40 40),Z6640,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z5725 u103 103),Z1307,Z1307⟩,⟨Z2260,Z6863,Z2260,Z2260⟩,Z3463⟩,⟨⟨Z565,(R Z5170 u103 103),Z565,Z565⟩,⟨(R Z1463 u124 124),Z6096,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5358 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6342 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),Z7615,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4320,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(R Z5421 u100 100),Z957,Z957⟩,⟨(R Z1734 u38 38),Z6434,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 Z2807 63),(R Z7765 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z244,(R Z4703 u112 112),Z244,Z244⟩,⟨(R u24 Z1111 24),(R (R Z5574 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2180,(R Z6712 u64 64),Z2180,Z2180⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z497,Z5073,Z497,Z497⟩,⟨Z1357,(R Z5826 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R Z7021 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3572⟩,⟨⟨Z607,(R (R Z5219 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1496 93),(R Z6168 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R (R Z5451 u60 60) u124 124),Z986,Z986⟩,⟨(R Z1817 u103 103),Z6534,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2942,(R Z7841 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4935,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1167,(R Z5626 u103 103),Z1167,Z1167⟩,⟨Z2217,(R (R Z6784 u16 16) u80 80),Z2217,Z2217⟩,Z3335⟩,⟨⟨Z518,(R (R Z5099 u60 60) u124 124),Z518,Z518⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7192 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3635⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5274 u60 60) u100 100) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),Z6256,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4501 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1006 24),(R Z5494 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6578,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u72 Z332 72),(R (R Z4976 u60 60) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5682 u103 103) u112 112),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2239,(R Z6838 u64 64),Z2239,Z2239⟩,Z3413⟩,⟨⟨Z550,(R (R Z5135 u60 60) u124 124),Z550,Z550⟩,⟨Z1441,Z6062,Z1441,Z1441⟩,⟨(R (R Z2457 u16 16) u40 40),Z7307,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3733⟩,⟨⟨(R Z771 u80 80),(R Z5322 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6309 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2617 113),Z7547,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4134⟩⟩,⟨⟨⟨Z165,(R Z4625 u103 103),Z165,Z165⟩,⟨(R Z1038 u88 88),Z5536,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z460,(R Z5034 u103 103),Z460,Z460⟩,⟨Z1322,Z5732,Z1322,Z1322⟩,⟨(R (R Z2291 u112 112) u124 124),Z6870,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3489⟩,⟨⟨Z573,(R (R Z5180 u60 60) u124 124),Z573,Z573⟩,⟨(R u29 Z1471 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2512 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3794⟩,⟨⟨Z906,Z5367,Z906,Z906⟩,⟨(R Z1654 u88 88),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2734,(R Z7629 u64 64),Z2734,Z2734⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R (R Z5379 u60 60) u100 100) u124 124),Z922,Z922⟩,⟨Z1659,Z6378,Z1659,Z1659⟩,⟨(R u102 Z2770 102),(R Z7726 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z175,Z4651,Z175,Z175⟩,⟨Z1065,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1065,Z1065⟩,⟨Z2152,(R Z6672 u64 64),Z2152,Z2152⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z475,Z5045,Z475,Z475⟩,⟨Z1333,(R (R (R Z5744 u60 60) u112 112) u124 124),Z1333,Z1333⟩,⟨(R u45 Z2298 45),(R Z6877 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3500⟩,⟨⟨Z585,Z5196,Z585,Z585⟩,⟨(R u93 Z1485 93),Z6134,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4350 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z5432,Z967,Z967⟩,⟨(R u102 Z1756 102),(R Z6448 u64 64),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7783,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4905,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1142 u88 88),Z5592,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2186,Z6745,Z2186,Z2186⟩,Z3317⟩,⟨⟨Z502,Z5082,Z502,Z502⟩,⟨Z1369,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2328 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3589⟩,⟨⟨Z615,(R Z5242 u112 112),Z615,Z615⟩,⟨(R u29 Z1501 29),Z6196,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3877⟩⟩,⟨⟨⟨Z87,(R Z4439 u103 103),Z87,Z87⟩,⟨Z992,(R Z5459 u112 112),Z992,Z992⟩,⟨Z1827,Z6550,Z1827,Z1827⟩,Z2965⟩,⟨⟨Z300,(R Z4947 u112 112),Z300,Z300⟩,⟨(R Z1196 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,(R (R Z6790 u16 16) u80 80),Z2223,Z2223⟩,Z3353⟩,⟨⟨Z531,Z5108,Z531,Z531⟩,⟨Z1414,Z6010,Z1414,Z1414⟩,⟨(R u45 Z2384 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3645⟩,⟨⟨(R Z719 u80 80),Z5292,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1533 93),Z6272,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2590 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4521 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R Z5516 u112 112),Z1018,Z1018⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6588,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u72 Z380 72),Z4996,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1278,Z5696,Z1278,Z1278⟩,⟨Z2244,(R Z6847 u64 64),Z2244,Z2244⟩,Z3434⟩,⟨⟨Z557,(R (R Z5145 u60 60) u124 124),Z557,Z557⟩,⟨Z1450,Z6076,Z1450,Z1450⟩,⟨(R u49 Z2490 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5337 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2652 u60 60),(R Z7563 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4294 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R Z5403 u112 112),Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2780 102),Z7735,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z4664 u60 60) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u93 Z1082 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2159,(R Z6688 u64 64),Z2159,Z2159⟩,Z3208⟩,⟨⟨Z486,Z5061,Z486,Z486⟩,⟨Z1347,(R Z5768 u100 100),Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3506⟩,⟨⟨Z594,(R (R Z5205 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1489 93),Z6146,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,(R (R Z7444 u16 16) u80 80),Z2522,Z2522⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4361,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R (R Z5440 u60 60) u124 124),Z979,Z979⟩,⟨Z1788,Z6510,Z1788,Z1788⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7796 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4915,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1146,(R Z5600 u103 103),Z1146,Z1146⟩,⟨Z2197,Z6759,Z2197,Z2197⟩,Z3321⟩,⟨⟨Z506,Z5088,Z506,Z506⟩,⟨Z1383,(R (R (R Z5866 u60 60) u112 112) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2333 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5255 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6214,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4458 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R Z5481 u103 103),Z997,Z997⟩,⟨Z1834,Z6558,Z1834,Z1834⟩,Z2982⟩,⟨⟨Z318,Z4955,Z318,Z318⟩,⟨Z1200,(R (R Z5650 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2232,Z6797,Z2232,Z2232⟩,Z3373⟩,⟨⟨Z542,Z5113,Z542,Z542⟩,⟨Z1419,Z6024,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7286 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3684⟩,⟨⟨Z724,(R (R (R Z5304 u60 60) u112 112) u124 124),Z724,Z724⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨(R u113 Z2604 113),Z7494,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4547,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z5525,Z1025,Z1025⟩,⟨Z1993,(R Z6600 u64 64),Z1993,Z1993⟩,Z3045⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5004 u103 103),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z5711 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,Z6852,Z2253,Z2253⟩,Z3458⟩,⟨⟨Z562,(R Z5165 u103 103),Z562,Z562⟩,⟨Z1460,Z6086,Z1460,Z1460⟩,⟨(R u49 Z2505 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7599,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4314,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R Z5415 u60 60) u124 124),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7749,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1099 24),(R (R Z5569 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2176,Z6696,Z2176,Z2176⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z492,(R Z5068 u112 112),Z492,Z492⟩,⟨Z1354,(R Z5817 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2319 109),Z6953,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3564⟩,⟨⟨Z601,Z5211,Z601,Z601⟩,⟨(R u93 Z1493 93),Z6156,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4390 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,Z5447,Z983,Z983⟩,⟨(R (R Z1813 u100 100) u103 103),Z6524,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2907 49),(R Z7829 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4926,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u24 Z1155 24),(R (R Z5605 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2209,(R (R Z6780 u16 16) u80 80),Z2209,Z2209⟩,Z3328⟩,⟨⟨Z510,(R Z5094 u103 103),Z510,Z510⟩,⟨Z1395,(R (R Z5972 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7168,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5263 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4470,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1001 24),Z5488,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6566 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z2992⟩,⟨⟨(R u72 Z328 72),(R (R Z4963 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5661,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2236,Z6813,Z2236,Z2236⟩,Z3384⟩,⟨⟨Z546,(R Z5130 u103 103),Z546,Z546⟩,⟨Z1430,(R (R Z6044 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7303 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3710⟩,⟨⟨(R Z748 u16 16),Z5316,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6300 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2614 113),Z7533,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4114⟩⟩,⟨⟨⟨Z161,(R (R (R Z4579 u60 60) u100 100) u124 124),Z161,Z161⟩,⟨Z1035,(R Z5532 u100 100),Z1035,Z1035⟩,⟨Z2107,Z6648,Z2107,Z2107⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z5019 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,(R (R Z5727 u103 103) u112 112),Z1310,Z1310⟩,⟨Z2272,Z6864,Z2272,Z2272⟩,Z3465⟩,⟨⟨Z567,Z5172,Z567,Z567⟩,⟨(R Z1464 u124 124),(R Z6100 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2509 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3765⟩,⟨⟨Z883,(R (R Z5360 u60 60) u124 124),Z883,Z883⟩,⟨Z1639,(R (R Z6344 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u113 Z2708 113),(R Z7617 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4235 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4321,Z35,Z35⟩,⟨Z958,Z5424,Z958,Z958⟩,⟨(R Z1735 u38 38),Z6436,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7768 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4722 u60 60) u124 124),Z247,Z247⟩,⟨Z1114,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1114,Z1114⟩,⟨Z2182,Z6731,Z2182,Z2182⟩,(R (R (R Z3313 u112 112) u124 124) u127 127)⟩,⟨⟨Z498,Z5074,Z498,Z498⟩,⟨Z1358,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R Z7026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3575⟩,⟨⟨Z611,Z5224,Z611,Z611⟩,⟨(R u93 Z1497 93),Z6172,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,(R Z5454 u100 100),Z988,Z988⟩,⟨Z1820,Z6536,Z1820,Z1820⟩,⟨Z2946,(R Z7842 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z290,Z4938,Z290,Z290⟩,⟨Z1186,(R (R Z5627 u103 103) u112 112),Z1186,Z1186⟩,⟨Z2219,(R (R Z6786 u16 16) u80 80),Z2219,Z2219⟩,Z3337⟩,⟨⟨Z519,Z5100,Z519,Z519⟩,⟨Z1410,Z5994,Z1410,Z1410⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7195 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3639⟩,⟨⟨(R Z695 u16 16),(R Z5275 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z6258,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4502 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1007 24),(R (R Z5496 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 Z1956 102),Z6580,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u72 Z334 72),Z4980,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2240,Z6839,Z2240,Z2240⟩,Z3417⟩,⟨⟨Z551,(R Z5140 u103 103),Z551,Z551⟩,⟨Z1442,Z6064,Z1442,Z1442⟩,⟨(R (R Z2458 u16 16) u64 64),Z7314,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3735⟩,⟨⟨(R Z772 u80 80),(R (R Z5324 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2626,Z7549,Z2626,Z2626⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4631 u103 103) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u88 88),(R Z5537 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2122 109),Z6658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z465,Z5036,Z465,Z465⟩,⟨Z1323,(R (R Z5735 u60 60) u124 124),Z1323,Z1323⟩,⟨(R (R Z2292 u100 100) u124 124),Z6872,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3491⟩,⟨⟨Z574,Z5181,Z574,Z574⟩,⟨(R u29 Z1473 29),Z6118,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3799⟩,⟨⟨Z907,(R Z5368 u112 112),Z907,Z907⟩,⟨(R Z1655 u80 80),Z6350,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2736 56),(R Z7696 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22754 ok22754)
