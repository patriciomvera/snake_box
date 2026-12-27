import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s38575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 891809493309505558) (lf 57349)) (node (lf 10268885140) (lf 6715398548333900709904) (lf 10268885140) (lf 10268885140)) (node (lf 2056363) (lf 963875879145439272) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 137999715598372) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1122313) (lf 107212047712272) (lf 15839313990) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 6715389545532692463640) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 8264961095818015064110) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241481) (lf 138004548599878) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365063) (lf 116559171977256) (lf 7305793449980110340134) (lf 87420906365063)) (node (lf 25841409253391) (lf 10469310492) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436383245) (lf 116561118134336) (lf 5436383245) (lf 5436383245)) (node (lf 17114783975) (lf 891787497708126216) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339658901) (lf 15033172035) (lf 1044942872669519940) (lf 99516339658901)) (node (lf 134702322458773) (lf 9371720695450234617886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 85221681070094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 96766553161742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3440993) (lf 108862657576996) (lf 1335435)) (node (lf 103914386137229) (lf 9371765723749927010320) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 6715398563727063498796) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 138000521805862) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 900827138058944536) (lf 135255500439656) (lf 110510650499205)) (node (lf 31338833174537) (lf 6715425574329711493144) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 8265105211006091182126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8523735147) (lf 76974940848136) (lf 8523735147) (lf 8523735147))) (node (node (lf 1224988445433233416) (lf 11678277678) (lf 134152230699064) (lf 1224988445433233416)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329702032) (lf 123159530176596) (lf 123159329702032) (lf 123159329702032)) (node (lf 2089211) (lf 1062958372837965832) (lf 2089211) (lf 2089211))) (node (node (lf 17044108140563) (lf 684626310882066448) (lf 1071986467645800528) (lf 17044108140563)) (node (lf 93696104730989123407855654) (lf 9371756724247253647390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 738675561106538518) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178789) (lf 127553281785876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 130853024677926) (lf 9463472261)) (node (lf 999903581552459926) (lf 702645107438092312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 138001998282822) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1098975077108449316) (lf 1155085)) (node (lf 11745452171) (lf 8265006119719660945432) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 7896107282434980642868) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317522337872) (lf 9127264264) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 936828446616682632) (lf 1144013272338382900) (lf 130853695766616) (lf 936828446616682632)) (node (lf 105564995960976) (lf 105563585773596) (lf 105564995960976) (lf 105564995960976)) (node (lf 64327403610133) (lf 1130493675550572552) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718431) (lf 114358605185036) (lf 17114718431) (lf 17114718431))) (node (node (lf 118209782161559) (lf 6715317483540607893520) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 123155906297886) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 16845684774) (lf 1728715) (lf 1728715)) (node (lf 3424565) (lf 891794094777892884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 15570108472) (lf 2617368583)) (node (lf 55528894341157) (lf 86871619387416) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028280) (lf 8265096202707324796972) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798631) (lf 130852286480440) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293082253) (lf 900806791725080606) (lf 1099008062457282596) (lf 95118293082253)) (node (lf 103915728511141) (lf 6346391615862070296604) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 8265006136212335362102) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662517) (lf 792724803009429512) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509587) (lf 954868679756505152) (lf 1044949469739221048) (lf 46731190509587)) (node (lf 29140480991253) (lf 810734797835272222) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1098963530357309448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 1099008060846669836) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301653) (lf 819734300642836496) (lf 31337759301653) (lf 31337759301653)) (node (lf 516123) (lf 864790088797028392) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 2056280) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 10067050518) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3490135) (lf 1107982275423682582) (lf 548871)) (node (lf 237595) (lf 8264925050528321617936) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 954873077803057192) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 1130512369127571492) (lf 843843) (lf 843843))) (node (node (lf 22541666230281) (lf 10939924496) (lf 127557308317776) (lf 22541666230281)) (node (lf 100617059360903) (lf 7895981166252251250712) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 7896071250339426730030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 138002668650576) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 123158389325864) (lf 8781541983078813581350) (lf 96217938911367)) (node (lf 11142328842320922066958) (lf 1144000075715117084) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 182524299477004) (lf 7896161332227578953792) (lf 182524299477004) (lf 182524299477004)) (node (lf 16577781943) (lf 129751499341832) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 17047249022) (lf 936857580050448454) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 7379481342685233922078) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 1130493676355878932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375389) (lf 1044931880103510030) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 15839035428) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 8265006115321614434320) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 8264925065921484406828) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819))) (node (node (lf 7379382255801213173892) (lf 954870333587488792) (lf 135255903092846) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 8264952076524132401176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 100067638165556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735087) (lf 792711608869699592) (lf 8523735087) (lf 8523735087))) (node (node (lf 1225023080250834952) (lf 1144021519413788718) (lf 1044942877501489220) (lf 1225023080250834952)) (node (lf 8781505959783715651750) (lf 6715425576528734748700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329702032) (lf 139653010145376) (lf 123159329702032) (lf 123159329702032)) (node (lf 25502318652) (lf 1062963870396186632) (lf 25502318652) (lf 25502318652))) (node (node (lf 47830836371475) (lf 7084234350616960499728) (lf 1071986469256413288) (lf 47830836371475)) (node (lf 135801968418983) (lf 9371765731446508404766) (lf 135801968418983) (lf 135801968418983)) (node (lf 778267) (lf 137998776074262) (lf 778267) (lf 778267)) (node (lf 3326245) (lf 738671706507608084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 13288996934) (lf 10000375941)) (node (lf 303139) (lf 6715317487938654404632) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 105564659515436) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 130853695766555) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 954870333855924252) (lf 1044925280483213348) (lf 24740957921293)) (node (lf 1417261) (lf 9371846792941266337816) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 123157382692916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662547) (lf 9127526408) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 12215148598) (lf 134156257722484) (lf 1204243)) (node (lf 3691405331) (lf 9371810766343270563868) (lf 3691405331) (lf 3691405331)) (node (lf 12544308434414017740820) (lf 85221278416904) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089153) (lf 135249326424076) (lf 2089153) (lf 2089153))) (node (node (lf 100615985488007) (lf 9371648630159615164432) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 9371900839435329765406) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 1269816) (lf 1663131) (lf 1663131)) (node (lf 3211577) (lf 129752304648212) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 16509747256) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 9371657641756916432920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304816) (lf 9371954890327439704108) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257863) (lf 135250333057080) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 963857187447791646) (lf 96768164036646) (lf 774698310208405636)) (node (lf 130304812916909) (lf 7084261378811794538524) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747652) (lf 116560447045686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1103514964915290292) (lf 747672310840082440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 1144021520621748288) (lf 15838412856) (lf 46732801155093)) (node (lf 64325255864341) (lf 10603528222) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 10403020812) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846103) (lf 954842291477217296) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548467) (lf 963869282075574312) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1933467) (lf 17114587351) (lf 17114587351)) (node (lf 3260741) (lf 135249997512726) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 891795195497594902) (lf 1204357)) (node (lf 1302683) (lf 98965710602256) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 14362001448) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 963877532305375248) (lf 135253889826896) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 6715398552731947221016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504451858498) (lf 8265042160611307880494) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943787) (lf 138005084799064) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206245908618) (lf 864785690750451747) (lf 1071986464827228198) (lf 783713206245908618)) (node (lf 97318524510351) (lf 94568469331996) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223377) (lf 9371909865326282195008) (lf 6510223377) (lf 6510223377)) (node (lf 140204310323383) (lf 7674728314962298044424) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 1144030866671910996) (lf 129755660353606) (lf 117110136283269)) (node (lf 31339772796967) (lf 8264925058224903012382) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 1130511268542185492) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490077) (lf 82473304375316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 11812519974) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 116557896908816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 138004548337702) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609028) (lf 1143997876691820568) (lf 7305658340891777351716) (lf 900803498022609028)) (node (lf 10920940896786378424328) (lf 100065759117336) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259987013) (lf 9371765743541136310324) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712696983726) (lf 82472499068936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316511015049) (lf 900818886352986164) (lf 108863463030854) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 9371954913417183887446) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 1062977064535916552) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301523) (lf 7895891089861657165840) (lf 87421443301523) (lf 87421443301523)) (node (lf 855784546461073558) (lf 8265006123018195828766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 137998776336406) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 8560027921910960783380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 1933488) (lf 13221666949)) (node (lf 1351843) (lf 7895909108658213191704) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 9371810775139363586092) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 138001863180344) (lf 7449944167) (lf 7449944167))) (node (node (lf 1946263557) (lf 1144021518205829148) (lf 9076680879959936892964) (lf 1946263557)) (node (lf 1351104630041640972) (lf 139648178307096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729796874249) (lf 9371900851529957670964) (lf 57729796874249) (lf 57729796874249)) (node (lf 16309182643) (lf 135249057988616) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 1044942872669356088) (lf 12013707411)) (node (lf 12148170899) (lf 123155772080156) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 891797947497889800) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227907) (lf 129754184384524) (lf 3227907) (lf 3227907))) (node (node (lf 6715326495144419672198) (lf 6641539514444890226704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511025036863824265240) (lf 810742494416699432) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832803997) (lf 16845930564) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 1099008061383540756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 127556503011396) (lf 13355786375)) (node (lf 810742502000967812) (lf 864774695634141208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 7822230230848925761582) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 138001863344196) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1098975077242667046) (lf 1171471)) (node (lf 130304812884109) (lf 7895918118056491204636) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249747592) (lf 7896161326730020814902) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13798732086116386390102) (lf 882802293115224072) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 83418980840614172431630340) (lf 954873085252239432) (lf 891820484265033796) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 6420241643651337650206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164807) (lf 85221547114508) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 107761669537806) (lf 3244303) (lf 3244303))) (node (node (lf 48932092846089) (lf 6641602564839673528336) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 900819985864507432) (lf 1564851) (lf 1564851)) (node (lf 53332690018385) (lf 16846323828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 7305649325995941199894) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 91270471270436) (lf 1204359)) (node (lf 10478020865789331144716) (lf 7084369458605781860368) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499757) (lf 1008922871206674472) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 1098968479434702884) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 774702703288090648) (lf 16375513176) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 7822203197156533583896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 139649654702126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307833233580) (lf 1130537662458789992) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9346855575561) (lf 963864884029186092) (lf 11811881016) (lf 9346855575561)) (node (lf 131403519221927) (lf 9371720694350722990108) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 139651399532616) (lf 5436416017) (lf 5436416017)) (node (lf 16577896681) (lf 8781532959386884407304) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230218758660702340) (lf 1144037461594194016) (lf 9003056051943247773766) (lf 7822230218758660702340)) (node (lf 65424633258023) (lf 7379508364282998194206) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972287513) (lf 1130537656821645332) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440927) (lf 107762072190996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 114360350015526) (lf 4630618117)) (node (lf 105014031999119) (lf 8265096187314162008080) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 9371756731943835041836) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 878296495806578716) (lf 96768029556772) (lf 13624254603)) (node (lf 7181033515) (lf 9371765728147973521432) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944145) (lf 1062931984558505992) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697043081) (lf 963869282075697204) (lf 1044949474571255888) (lf 114908697043081)) (node (lf 106114751766673) (lf 100066027552796) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 792711609138135052) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985504407) (lf 702640709391581200) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 8265042151815214858270) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827027) (lf 1107970730551590934) (lf 1827027) (lf 1827027)) (node (lf 3457325) (lf 96766955814932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 13153894456) (lf 1543577607)) (node (lf 1351717) (lf 6346391613663047041048) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 16845045816) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 783713201077731358) (lf 1044925280483475492) (lf 95117487743115)) (node (lf 97318390292645) (lf 8265105198911463276568) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564565) (lf 738665111585325064) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 900825483422752832) (lf 1044943972181000248) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 8265105201110486532124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 137997836812296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326211) (lf 936825694213242892) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551489900678) (lf 7822131135164449013776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 954858784151683112) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 13959913552) (lf 8523620447) (lf 8523620447)) (node (lf 3375425) (lf 10066788374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 98966985793588) (lf 135253084520516) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 963853888912687128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1130517868967493702) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 98966985670696) (lf 91265371144230) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 783712100156768284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128656485138570) (lf 9371909859828724056118) (lf 128656485138570) (lf 128656485138570)) (node (lf 13798732086115580952630) (lf 1044931879700856840) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516339626131) (lf 14227767363) (lf 9002902928456405270596) (lf 99516339626131)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 122609976533143) (lf 10403037198) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522833) (lf 127552879132686) (lf 3522833) (lf 3522833))) (node (node (lf 10330573028832560988168) (lf 7822194185559232315408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466539) (lf 1008906378532012072) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 747687708499165220) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342663) (lf 747680005273993238) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 96767090294806) (lf 155653)) (node (lf 84122707067016) (lf 7084333429808762830864) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056347) (lf 1008911876090232872) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 882795697320525860) (lf 942181) (lf 942181))) (node (node (lf 13745036271623) (lf 878296495001272336) (lf 130855172161606) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 7084324427007554584600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 9371765740242601426990) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 1130537660177088582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387271) (lf 116561319460904) (lf 882796792335859750) (lf 96216999387271)) (node (lf 61026049777679) (lf 954848888546983964) (lf 61026049777679) (lf 61026049777679)) (node (lf 182524299526212) (lf 117660629778496) (lf 182524299526212) (lf 182524299526212)) (node (lf 17114783959) (lf 936823494652919816) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525703317) (lf 15033983072) (lf 129755526135876) (lf 117108525703317)) (node (lf 846776247694688404) (lf 6641611579735509680158) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108003719927611542) (lf 1107970730014720014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 891809492772634638) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3473761) (lf 114360215797796) (lf 1597579)) (node (lf 846763051944411276) (lf 7379562399781945344016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 91269867438118) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 10939990040) (lf 15973843054) (lf 110511187370117)) (node (lf 57728185999399) (lf 7084360455804573614104) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 9371909855430677545006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449960495) (lf 792710509358055432) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035389073414974177288) (lf 13087653934) (lf 135251742343224) (lf 10035389073414974177288)) (node (lf 131403384971407) (lf 7822203199355556839452) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027391120) (lf 139652204838996) (lf 14027391120) (lf 14027391120)) (node (lf 2056435) (lf 8781541966586139164680) (lf 2056435) (lf 2056435))) (node (node (lf 30238650343447) (lf 6346364587667236257808) (lf 1099008065410072656) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7084369466302363254814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438467608) (lf 1130493676490096662) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195173) (lf 15838904340) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 135251071254566) (lf 10000343173)) (node (lf 999903581552459918) (lf 6346382606463792283672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 16845766744) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582155) (lf 10940022812) (lf 882795691481956388) (lf 24740152582155)) (node (lf 15772016811) (lf 9371810764144247308312) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 9371846808334429126708) (lf 57729796874309) (lf 57729796874309)) (node (lf 24696914000) (lf 107761266884616) (lf 24696914000) (lf 24696914000))) (node (node (lf 936845489248256140) (lf 1144013269854871604) (lf 135251742343256) (lf 936845489248256140)) (node (lf 105564995944592) (lf 7822284264148849655836) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718399) (lf 9395961868) (lf 17114718399) (lf 17114718399))) (node (node (lf 100615985488019) (lf 7084252365015470014480) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558569) (lf 139648580960286) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 1441819) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 936830091722686484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 1933368) (lf 4764852231)) (node (lf 88255274414894044227608610) (lf 7822131139562495524888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223011896) (lf 9371900847131911159852) (lf 175926223011896) (lf 175926223011896)) (node (lf 6912794663) (lf 138004682096696) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 10940039198) (lf 96768163774502) (lf 95118293049477)) (node (lf 97318390243469) (lf 6420178592157042720796) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 9371810780636921724982) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547861) (lf 747672308692598792) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801122323) (lf 963875879145439267) (lf 129756331376696) (lf 46732801122323)) (node (lf 64324987412517) (lf 819741997224230942) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 1130537656016338952) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3514795) (lf 81373390077966) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346069) (lf 864770297587630096) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 900818886352863272) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 15570526312) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 127553416003606) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 936831191234314262) (lf 77978150488493595035746308)) (node (lf 253979) (lf 9371729694952907980816) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 963880277192015912) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 90170356072484) (lf 942147) (lf 942147))) (node (node (lf 40133852274697) (lf 9664225296) (lf 15839395920) (lf 40133852274697)) (node (lf 127005875364007) (lf 8264916047727113371672) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 8265006131814288850990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726091) (lf 1130538760359821392) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 139648916504616) (lf 9002902911963730853926) (lf 6420178585566483398790)) (node (lf 11142328850567594852366) (lf 6641602571436743295004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 8265096213702441074752) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 1071931485487300616) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 963886881576763476) (lf 8560226107782356140102) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 95668115193886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 1130494775867523092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391773) (lf 1071953477867782158) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3195235) (lf 130852890460196) (lf 1089541)) (node (lf 8117414155484147122316) (lf 9371810759746200797200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 9371729710346070769708) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 137999850078246) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 963853888912908312) (lf 135256305746036) (lf 900799099506311300)) (node (lf 57727112224777) (lf 9371756720948718764056) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7822239241346715402292) (lf 1646665) (lf 1646665)) (node (lf 140203773485231) (lf 7305550239107557474312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724190736521) (lf 819754099167117364) (lf 129755526856772) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 1044909887320686600) (lf 25502318652) (lf 25502318652))) (node (node (lf 47830836371463) (lf 7379382255796850196496) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418967) (lf 105563719991326) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 1130511268676403222) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3162487) (lf 13960085584) (lf 11074117765)) (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 138005085290612) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946296333) (lf 963877533110681628) (lf 129753378390052) (lf 1946296333)) (node (lf 24741897609229) (lf 116558433779736) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 139650057355316) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 12214362166) (lf 891820483057057848) (lf 1543675923)) (node (lf 7717969971) (lf 109961632350236) (lf 7717969971) (lf 7717969971)) (node (lf 134704470319301) (lf 137997836550152) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114603713) (lf 1062939681408450572) (lf 17114603713) (lf 17114603713))) (node (node (lf 118208171532423) (lf 711647908646338576) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 8265105202209998159902) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 2056248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277113) (lf 891794095985967124) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 108864805060676) (lf 9597689991)) (node (lf 99517413499013) (lf 783709901133512728) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 138005219033144) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523466) (lf 1008913529518686238) (lf 1044931881714122790) (lf 774704907479523466)) (node (lf 130304007577741) (lf 7379409283991684235292) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 117659958689846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 13423108168) (lf 129757942186040) (lf 46731190509573)) (node (lf 64324987297813) (lf 954849988058611742) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 16845471756) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260681) (lf 91268994875406) (lf 3260681) (lf 3260681))) (node (node (lf 31337759285257) (lf 1008885487810969616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 1008905279020367912) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 2056428) (lf 14967038111) (lf 14967038111)) (node (lf 3293509) (lf 6125057705276382412822) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8560181045397803286550) (lf 1335429)) (node (lf 1269907) (lf 7822230214356251344912) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 15033172008) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 138004548321316) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 1008913528579162128) (lf 15570108504) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 7084333434206809341976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027664485213765386246) (lf 116559910174766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9224444023324234301610) (lf 135250333057112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206245908614) (lf 864785690951942188) (lf 107763951239224) (lf 783713206245908614)) (node (lf 131403519221931) (lf 7822194192156302082076) (lf 131403519221931) (lf 131403519221931)) (node (lf 663569) (lf 116561655005256) (lf 663569) (lf 663569)) (node (lf 140204310192311) (lf 882780299661443080) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6641530511650192507012) (lf 1144031961552699459) (lf 1098987168514900038) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 9371729702649489375262) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 1130512368053829652) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522845) (lf 90169885884436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 11140530214) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 117657408552976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 7822230229749414133804) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1071947981182058534) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 1143997876692082712) (lf 747687704002871332) (lf 1138699)) (node (lf 1400875) (lf 7822239225953552613400) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 105565196386356) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 792716006916276232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 12080930868) (lf 1071965574777389126) (lf 114908697059465)) (node (lf 106114751783085) (lf 8264952078723155656732) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 698136016694919176) (lf 16309215443) (lf 16309215443)) (node (lf 1720444884563640414) (lf 1071986462813962248) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834835) (lf 8264825971336519286800) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161190) (lf 9371810767442782191646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 1130531059885998102) (lf 1810635) (lf 1810635)) (node (lf 3457321) (lf 1062939681945321492) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3309943) (lf 15973351534) (lf 13221798021)) (node (lf 1368227) (lf 8264843990133075312664) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 7822320301741961707564) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 108862053597240) (lf 7986815079) (lf 7986815079))) (node (node (lf 3020005381) (lf 89620801191966) (lf 891802892078989348) (lf 3020005381)) (node (lf 1351112876580225036) (lf 7896161310237346398232) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 129755525972024) (lf 14161191059)) (node (lf 16308936883) (lf 139648446742556) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1130512367248523272) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 129751767777292) (lf 3260675) (lf 3260675))) (node (node (lf 7895918115861830975622) (lf 7084261372214724771856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511056563710483300376) (lf 1008900880973791272) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123160135106716) (lf 13288128539) (lf 123160135106716) (lf 123160135106716)) (node (lf 3506491) (lf 90170020102166) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 15839297604) (lf 10134610055)) (node (lf 1026919682631049378) (lf 900803493189976088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1130531062973005892) (lf 16577781959) (lf 16577781959))) (node (node (lf 17043571204103) (lf 95668450738216) (lf 1107982276497424422) (lf 17043571204103)) (node (lf 6936768500368374268044) (lf 8264852999531353325596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 8265096208204882935862) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13798732086116386390070) (lf 891809492369981448) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 86321931657363) (lf 963880284506996808) (lf 8560181070686570725444) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 6641602572536254922782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 137998105247756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 108861181181966) (lf 3408145) (lf 3408145))) (node (node (lf 10330428896601853558792) (lf 6715389541134645952528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 12214255656) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 16509747227) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 8560027923010472411158) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 11812503588) (lf 1335431)) (node (lf 1279038238836817932) (lf 100065222246416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 499741) (lf 1008923970718318632) (lf 499741) (lf 499741)) (node (lf 1990887) (lf 1130537657895387172) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 810737553325326360) (lf 16509747288) (lf 110510650499207)) (node (lf 31338833174565) (lf 7895990173451506008088) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 7896161322331974303790) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906717868) (lf 1130538761970434152) (lf 15906717868) (lf 15906717868))) (node (node (lf 44531361898509) (lf 1008900885470511148) (lf 127555160834104) (lf 44531361898509)) (node (lf 131404458762415) (lf 6641611578635998052380) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510223377) (lf 7896161336625625464904) (lf 6510223377) (lf 6510223377)) (node (lf 2023657) (lf 7674737322161552801800) (lf 2023657) (lf 2023657))) (node (node (lf 7822230220957683957892) (lf 1144037463741677664) (lf 1071986466974711878) (lf 7822230220957683957892)) (node (lf 65424633258007) (lf 98966650126366) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287234073) (lf 1130538756333289492) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473695) (lf 108861583835156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 11140792358) (lf 2483200005)) (node (lf 122606218043535) (lf 9371900831738748370960) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 11812429880) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 1044931881579905060) (lf 11476787339)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 9371810779537410097204) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317522337872) (lf 90169080578056) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 114910844559501) (lf 963877534721294388) (lf 129756332163152) (lf 114910844559501)) (node (lf 105564995961004) (lf 7822239228152575868956) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734814781461) (lf 10402988040) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884494345342271550) (lf 90169349013516) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118208171548823) (lf 6346382602065745772560) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 9371846796239801221150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 11007123492) (lf 1827019) (lf 1827019)) (node (lf 3359023) (lf 891809493175287828) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 13288128568) (lf 2617319431)) (node (lf 29140078370853) (lf 6420178589958019465240) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 127553751547960) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 810737553727979550) (lf 129753378652196) (lf 95118293049483)) (node (lf 97318390292621) (lf 9371909843336049639448) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 105565330604086) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852433461) (lf 8560027915313891016712) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 12886237248) (lf 129755660206136) (lf 1220629)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1044920334828765192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 1062963870664622092) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 8264852992934283558928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499739) (lf 1008901980485435432) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 16846028880) (lf 6510338079) (lf 6510338079)) (node (lf 3408193) (lf 107762206408726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 1335363) (lf 114362497499206) (lf 13355901063)) (node (lf 1368103) (lf 1008889885857480728) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 108862053744710) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961448974183116652550) (lf 98960543219752) (lf 1044926379994841126) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 810733698323644444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436432453) (lf 9371954895824997842998) (lf 5436432453) (lf 5436432453)) (node (lf 17114783987) (lf 129754184351752) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670547) (lf 14362001475) (lf 936856480538820676) (lf 117108525670547)) (node (lf 103915996881045) (lf 7822194193255813709854) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 16845488142) (lf 135804116066455) (lf 135804116066455)) (node (lf 3358995) (lf 15838855182) (lf 3358995) (lf 3358995))) (node (node (lf 84122774184073) (lf 8264916043329066860560) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 1144014369366392872) (lf 1466523) (lf 1466523)) (node (lf 193520556769360) (lf 1130494776941264932) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375437) (lf 7231871356900223533078) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 129754184466454) (lf 155655)) (node (lf 10268885128) (lf 95667175669776) (lf 10268885128) (lf 10268885128)) (node (lf 9224227824150015983770) (lf 1144019866924613672) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 1130511269615927332) (lf 827459) (lf 827459))) (node (node (lf 22541129293831) (lf 878300893047848976) (lf 135253218738246) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276696404162) (lf 105564793733166) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 1107994370387132486) (lf 1925227) (lf 1925227))) (node (node (lf 96217938927759) (lf 117660831105064) (lf 891803991590617126) (lf 96217938927759)) (node (lf 11142112669538808283150) (lf 963856087935942684) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 182524299526156) (lf 123158187999296) (lf 182524299526156) (lf 182524299526156)) (node (lf 17114783927) (lf 74772696727560) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190661) (lf 17046986878) (lf 1071964470836396100) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 6715398556030482104350) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553853078) (lf 10403086356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408153) (lf 936845489046421518) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3490145) (lf 11006574628) (lf 1335443)) (node (lf 990878240020267148) (lf 105562780467216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 7822203208151649861676) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 137999849816102) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 10201096216) (lf 16510713974) (lf 110511187435657)) (node (lf 57727112241161) (lf 98966247473176) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 9371954891426951331886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 1062926487000285192) (lf 8523735143) (lf 8523735143))) (node (node (lf 1225023080250851340) (lf 1008901984982138926) (lf 891820490170613828) (lf 1225023080250851340)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097808) (lf 123159664394326) (lf 15034097808) (lf 15034097808)) (node (lf 2056427) (lf 936823495189987336) (lf 2056427) (lf 2056427))) (node (node (lf 47830836387863) (lf 6641512492847125954576) (lf 129757942186072) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 100066161770526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210304249880) (lf 138000521674774) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260709) (lf 134150351650836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1441848) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 6420169582758764707864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 9371765739143089799212) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 138004279984232) (lf 15906676933) (lf 15906676933))) (node (node (lf 1946263563) (lf 10469531676) (lf 891802890870915108) (lf 1946263563)) (node (lf 15771984011) (lf 7822320290746845429784) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 116560312827956) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845489248256136) (lf 878307492667850806) (lf 129757942775912) (lf 936845489248256136)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 1130494775062216712) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9408965512754617893054) (lf 15838838796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532435) (lf 85771570872336) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 7896161313535881281566) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 1441947) (lf 1728667) (lf 1728667)) (node (lf 3424567) (lf 81369766494228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 15972810808) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 7895918115857467949080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 8265105209906579554348) (lf 12953575601) (lf 12953575601)) (node (lf 16040927463) (lf 134150821412920) (lf 16040927463) (lf 16040927463))) (node (node (lf 6346382602072256233604) (lf 10603749406) (lf 882802295128490022) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 6641539521041959993372) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547829) (lf 7305658325498614562824) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 963875879145463872) (lf 1107999865461932088) (lf 29139004497941)) (node (lf 31339638464533) (lf 864777994169024542) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1107970729612066824) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 82472901722126) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301641) (lf 900799095143464976) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 12080021544) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17114603743) (lf 16846225512) (lf 17114603743) (lf 17114603743)) (node (lf 3178821) (lf 15838920726) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1044917583901818902) (lf 1106053)) (node (lf 221203) (lf 6715425569931664982032) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 1008916274136809512) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 137999715860516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926016521) (lf 13087408144) (lf 130855843250256) (lf 40134926016521)) (node (lf 127005338427527) (lf 9371720692151699734552) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276495052932) (lf 9371810776238875213870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 138004279394392) (lf 15906726059) (lf 15906726059))) (node (node (lf 711647915559436422) (lf 139651063988264) (lf 1062963872409452582) (lf 711647915559436422)) (node (lf 11142328850567594819598) (lf 6715389547731715719196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 663625) (lf 9371900858127027437632) (lf 663625) (lf 663625)) (node (lf 140204310421687) (lf 1107960283043135496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670533) (lf 1008922877850550356) (lf 1062963874556936262) (lf 117108525670533)) (node (lf 1098981675319459988) (lf 7822203200455068467230) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106603545) (lf 96766955577364) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440925) (lf 1107982274886811662) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3309923) (lf 134151425392676) (lf 872488965)) (node (lf 1302559) (lf 7822320286348798918672) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 6715425585324827770924) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1044926383417786406) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 963877532842246168) (lf 792724804888477732) (lf 900803497552822404)) (node (lf 57728185999369) (lf 7084369463003828371480) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 7896026217641687826484) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 639585919782993928) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97316511015053) (lf 864790088998453300) (lf 1071964475265761348) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 9371909876321398472788) (lf 14430150867) (lf 14430150867)) (node (lf 3113020) (lf 129751499603976) (lf 3113020) (lf 3113020))) (node (node (lf 47832447049751) (lf 83572547584016) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 7822284265248361283614) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297153620230170) (lf 891797948437413910) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3211559) (lf 7305649324896429572116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3211639) (lf 1441880) (lf 13221601413)) (node (lf 352291) (lf 85772107743256) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 7896071249239915102252) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 138005219508342) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020038157) (lf 1008895937198424092) (lf 1071946878650089508) (lf 3020038157)) (node (lf 11068316684945203691532) (lf 117657945423896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 7896161325630509187124) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577880275) (lf 15838806024) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 13087719478) (lf 936856480001851448) (lf 82814444134824463330082835)) (node (lf 92487031301390908245950482) (lf 116558702215196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 882790748243132424) (lf 117112149942421) (lf 117112149942421)) (node (lf 1843393) (lf 1062940780920094732) (lf 1843393) (lf 1843393))) (node (node (lf 118209782210711) (lf 6346391609265000529936) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638497305) (lf 9371909846634584522782) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 13153894427) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 1062958373643272212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 114362363281476) (lf 10134560903)) (node (lf 125906229502117) (lf 810731499300388888) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 1130512371275055172) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 1144003926154002462) (lf 129754184597542) (lf 774704907278172292)) (node (lf 130304812884133) (lf 86871887822876) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 123157516910646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826975260759) (lf 1062940780651659272) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46732801187861) (lf 13422362691) (lf 134156257230904) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 1008893184392364062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 11812323342) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 1143993478645350416) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 1144013269854748712) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 15973179502) (lf 17114587295) (lf 17114587295)) (node (lf 3342661) (lf 738672806019235862) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 936831191771381782) (lf 1597573)) (node (lf 1269899) (lf 8264952072126085890064) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 17046683688) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 734173610880778264) (lf 1933400) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 7379481339386699038744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 117659421818926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906717924) (lf 138005219033176) (lf 15906717924) (lf 15906717924))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 108863462883384) (lf 783713206178758790)) (node (lf 105015240155303) (lf 7895981168451274506268) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223433) (lf 117661166649416) (lf 6510223433) (lf 6510223433)) (node (lf 9372058511608756486326) (lf 8560172030501967134728) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822122132367603810436) (lf 1144031966183538774) (lf 1062977068696666182) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 6715425577628246376478) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 137998642118676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359007) (lf 11812372500) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 107763280150566) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7896017206044386557996) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 1130534359494672422) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 878288799225069596) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 3154485291) (lf 7896026202248525037592) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 7822284277342989189172) (lf 48933703852103) (lf 48933703852103)) (node (lf 139654017663150) (lf 675614714654539784) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 114910844559503) (lf 12080144436) (lf 1107994371796418630) (lf 114910844559503)) (node (lf 97318524526737) (lf 9371756723147742019612) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 698139315229851656) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 1099008060578234376) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118207768879251) (lf 9371630615761105649680) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161174) (lf 109961766567966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 138004548206614) (lf 2056413) (lf 2056413)) (node (lf 3375405) (lf 9076536755975767752724) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3342711) (lf 16376004724) (lf 1105927)) (node (lf 1400995) (lf 9371648634557661675544) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 7896107278036934131756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 138001997414456) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020136461) (lf 774706001822973982) (lf 8560181053094384680996) (lf 3020136461)) (node (lf 11068316684945203691532) (lf 8265096191712208519192) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 9371909858729212428340) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007157) (lf 792723703497785352) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1144014369366499382) (lf 936857579513495608) (lf 12013723795)) (node (lf 12282388627) (lf 7896161312436369653788) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 1130517864806744072) (lf 134705007206549) (lf 134705007206549)) (node (lf 3285391) (lf 1062957273594757132) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551489900690) (lf 7379409277394614468624) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 864786790262095912) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 13288824902) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 91269531746326) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 130855037943876) (lf 11208351879)) (node (lf 1026915284114751620) (lf 10200875032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 138004548583492) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603766799) (lf 107214061027368) (lf 891803990382542886) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 9371657643955939688476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 876619) (lf 9371900852629469298742) (lf 876619) (lf 876619)) (node (lf 13798732086116386258998) (lf 936845488643768328) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 99516071190675) (lf 1008916280780783688) (lf 1062958376864497732) (lf 99516071190675)) (node (lf 99517816152213) (lf 6715389548831227346974) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 138004548124684) (lf 135804116164759) (lf 135804116164759)) (node (lf 3457297) (lf 114358739402766) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 7084324422609508073488) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564827) (lf 954863182198259752) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 16510050422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 9076536757075279380502) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 11006312484) (lf 1597575)) (node (lf 1279055281468424212) (lf 7822239221555506102288) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953559221) (lf 1144031961552699432) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 819738699561877528) (lf 15839592552) (lf 110511187370119)) (node (lf 22542605918217) (lf 8264925054926368129048) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 8265096203806836424750) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906668716) (lf 138005085782132) (lf 15906668716) (lf 15906668716))) (node (node (lf 44531361898505) (lf 1008913530458210348) (lf 15839133752) (lf 44531361898505)) (node (lf 131403519221903) (lf 6715398554930970476572) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085524113) (lf 9371900862525073948744) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007273) (lf 891787498916200456) (lf 2007273) (lf 2007273))) (node (node (lf 7822230220957885309060) (lf 5756068777307456864272) (lf 1044949469739286608) (lf 7822230220957885309060)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 10403102742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490079) (lf 114359142055956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 127554489745446) (lf 4630683653)) (node (lf 855771350710796430) (lf 9371954874934276915216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 100067101294636) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 16845766712) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 878300893853155356) (lf 129754184581156) (lf 13624270987)) (node (lf 11611234443) (lf 7822284261949826400280) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 109963242962996) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696963176) (lf 91268592222216) (lf 24696963176) (lf 24696963176))) (node (node (lf 114910844559497) (lf 1008905283517022260) (lf 1071971072335528016) (lf 114910844559497)) (node (lf 97318457409680) (lf 8264961085922410414108) (lf 97318457409680) (lf 97318457409680)) (node (lf 64327403610181) (lf 16845438984) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783983) (lf 11812306956) (lf 17114783983) (lf 17114783983))) (node (node (lf 100615582834823) (lf 6420169578360718196752) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 16845668388) (lf 2056415) (lf 2056415)) (node (lf 3457327) (lf 129754184450068) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 13959299128) (lf 4764803079)) (node (lf 55528357437477) (lf 6641539518842936737816) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441187619047702584) (lf 139649520484396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 138004279394360) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 810734798842003486) (lf 1062977066414964772) (lf 86321394720901)) (node (lf 130304007577771) (lf 9371954879332323426328) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 7822284278442500816950) (lf 114912455614601) (lf 114912455614601)) (node (lf 13724904574675183108148) (lf 1062939681140015112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15944596496403) (lf 12885450816) (lf 1098987168514752568) (lf 15944596496403)) (node (lf 31339638579237) (lf 9371954881531346681884) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 138004548091912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3416479) (lf 129751768039436) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 9371657637358869921808) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 1144009971319816232) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 720923) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 108861718052886) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 878287698908119056) (lf 13288276038) (lf 13356032135)) (node (lf 30239724216359) (lf 1143997876691861528) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704851525) (lf 7822239238048180518958) (lf 5704851525) (lf 5704851525)) (node (lf 13282128667113555558440) (lf 138001997561926) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365067) (lf 107214463729704) (lf 129753512607782) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 819740897712603164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436432397) (lf 109964048269376) (lf 5436432397) (lf 5436432397)) (node (lf 16577880279) (lf 1098975075229401096) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 14362894422) (lf 8560226106682844512324) (lf 117110136283283)) (node (lf 134702859460773) (lf 7895981169550786134046) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 738675560569667598) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195157) (lf 130851414065166) (lf 3195157) (lf 3195157))) (node (node (lf 84122707067016) (lf 9371720687753653223440) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056371) (lf 900825483422728232) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 138000521789476) (lf 15101321425) (lf 15101321425)) (node (lf 3457357) (lf 8560036930209727168534) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286727) (lf 3424599) (lf 1071953478404653078) (lf 286727)) (node (lf 10268868744) (lf 7822203192758487072784) (lf 10268868744) (lf 10268868744)) (node (lf 1548349) (lf 13422362664) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 891802896575283236) (lf 942183) (lf 942183))) (node (node (lf 40133315338247) (lf 9663963152) (lf 13959364688) (lf 40133315338247)) (node (lf 88859811120685952352403462) (lf 7822194189957278826520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 7822284274044454305838) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1630363545428901930) (lf 1130538759688732742) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 96217938911371) (lf 123151745089571) (lf 8560181054193896308774) (lf 96217938911371)) (node (lf 11142328850567594852390) (lf 1008892084880736284) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 182523896823820) (lf 139650862661696) (lf 182523896823820) (lf 182523896823820)) (node (lf 16577781975) (lf 1044909887320424456) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235077) (lf 17046683715) (lf 1071986466840494148) (lf 117108257235077)) (node (lf 1098981675319574676) (lf 7084333437505344225310) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 16845537300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424537) (lf 96766553423886) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3514795) (lf 127554355527716) (lf 1597587)) (node (lf 990895282651873428) (lf 7822284257551779889168) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 7895990184446622285868) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 13087473688) (lf 134156391448686) (lf 684626317392527492)) (node (lf 31338833158153) (lf 7896017195049270280216) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 78074452492296) (lf 7449927727) (lf 7449927727))) (node (node (lf 1225023080250851336) (lf 1008913530592428078) (lf 107763951403076) (lf 1225023080250851336)) (node (lf 7010555477762724118670) (lf 9371729701549977747484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329702032) (lf 139652339056726) (lf 123159329702032) (lf 123159329702032)) (node (lf 3113076) (lf 8560226073697495678984) (lf 3113076) (lf 3113076))) (node (node (lf 47832447000599) (lf 6715299469142098378768) (lf 130857722298456) (lf 47832447000599)) (node (lf 100617327796375) (lf 8264961087021922041886) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 85222217941014) (lf 778315) (lf 778315)) (node (lf 3309861) (lf 135249863294996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13154779204) (lf 13221568645)) (node (lf 1335331) (lf 6641530511643681980440) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 7379562415175108132908) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 16846258352) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740152582149) (lf 13087506460) (lf 90165859516452) (lf 24740152582149)) (node (lf 8633859947400709554314) (lf 8265042148516679974936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 117659824472116) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248239752) (lf 900819985864613942) (lf 130857722839150) (lf 936845489248239752)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 138000521560072) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089185) (lf 130851279847436) (lf 2089185) (lf 2089185))) (node (node (lf 118209782145171) (lf 7822122127965194256400) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772715033) (lf 8265096195010743402526) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 2056368) (lf 2056395) (lf 2056395)) (node (lf 3178809) (lf 1044916484390191124) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 16375513144) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 8264852997332330070040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559217) (lf 9371909854331165917228) (lf 12953559217) (lf 12953559217)) (node (lf 16577798375) (lf 138005084799032) (lf 16577798375) (lf 16577798375))) (node (node (lf 702640716170477700) (lf 13087522846) (lf 891809494383247398) (lf 702640716170477700)) (node (lf 103915728511117) (lf 6715326497336932417564) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 8265042165009354391606) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443416757) (lf 7674593206973476683784) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190542357) (lf 1144019866924638272) (lf 127550328864824) (lf 46731190542357)) (node (lf 64325255864357) (lf 900806791724859422) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130538755527983112) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 792716007318929422) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 9664004112) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 954862082686615592) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 1933339) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 130851950936086) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 129752438865942) (lf 1138821)) (node (lf 1286299) (lf 7084360451406527102992) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 14227767336) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 954870333050617872) (lf 134154378182736) (lf 79791760533807327459983364)) (node (lf 127005875298439) (lf 6641611576436974796824) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 16846258264) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 783720904101576748) (lf 1062977066549182502) (lf 783705509597364358)) (node (lf 97318524510375) (lf 7084324429206577840156) (lf 97318524510375) (lf 97318524510375)) (node (lf 794705) (lf 8265105220901695832128) (lf 794705) (lf 794705)) (node (lf 140204310323415) (lf 7305793433487435923464) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 1144030862041055299) (lf 1044943972181147718) (lf 117110136348821)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 137998641856532) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473693) (lf 882783598196326414) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 135250937036836) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 9371846788543219826704) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1130531060959739942) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609030) (lf 1008913529116033048) (lf 747687701855387684) (lf 900803498022609030)) (node (lf 10920940896786378440712) (lf 7379517368183718068248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933166964805) (lf 8264961099116549947444) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654017663206) (lf 81372987424776) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114908697059469) (lf 878307492533633076) (lf 936857585956028486) (lf 114908697059469)) (node (lf 8781505959783715618958) (lf 7822230220953321111580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 9371954912317672259668) (lf 16309199059) (lf 16309199059)) (node (lf 25502318652) (lf 1071931485487562760) (lf 25502318652) (lf 25502318652))) (node (node (lf 84023517546404981246148614) (lf 7822104113566684741648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 85222218203158) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 738671708655091732) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 15570698344) (lf 11074183301)) (node (lf 417827) (lf 7822122132363240767512) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 107762541953080) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888517) (lf 1008913529384468508) (lf 1107975676205924388) (lf 24740957888517)) (node (lf 1351112876580225060) (lf 123155503644696) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 48933703852041) (lf 8265096207105371308084) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880243) (lf 130851011411976) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 963877534855512118) (lf 107758045659192) (lf 10134659219)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319253) (lf 1130511267736879112) (lf 134704470319253) (lf 134704470319253)) (node (lf 17047486656) (lf 936845488912203788) (lf 17047486656) (lf 17047486656))) (node (node (lf 118209782145159) (lf 6420178585559972954128) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953443865) (lf 9371954882630858309662) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 13154607172) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 936830092259754004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 13154058308) (lf 11208302727)) (node (lf 125906229436549) (lf 819738698689347608) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 107762542116932) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523460) (lf 1144001175226966046) (lf 1071953479478394918) (lf 774704907479523460)) (node (lf 130303739076749) (lf 7822131141761518780444) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 139650191573046) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826975031351) (lf 96766150508552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 83418980732527781374738436) (lf 13423370312) (lf 7674737355146901635140) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 1144001175226744862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 85221546852364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 9529917454) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 6420241635954756255760) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056381) (lf 864791188308672552) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 16846274670) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 7231862349700968775702) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 129752439128086) (lf 1138823)) (node (lf 1286173) (lf 9371756716550672252944) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 963886874261880872) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 711652308504789016) (lf 15972810840) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 95667712540696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307833233580) (lf 138004548878440) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 954857684640038947) (lf 114361021104184) (lf 1187857)) (node (lf 97318524477583) (lf 8264916049926136627228) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 1062957273326321672) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309074) (lf 1144037459110920227) (lf 8781695123058330501190) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 7084360459103108497438) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 138004548190228) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408159) (lf 9932570644) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 108862791794726) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 139647641436176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 8264952087519248678956) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 1130537658029604902) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 107212853018652) (lf 1062940782530707492) (lf 9597722763)) (node (lf 3020251147) (lf 8264961083723387158552) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017630382) (lf 7674521149379438624776) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 97316510998665) (lf 963869287243235380) (lf 114361021169744) (lf 97316510998665)) (node (lf 106114751783057) (lf 7084369465202851627036) (lf 106114751783057) (lf 106114751783057)) (node (lf 8929188018558074372242) (lf 698140414741495816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1720444884563509310) (lf 78074720927756) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 87421443301511) (lf 5829873768000938803216) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107986125593821334) (lf 7822320294045380313118) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 1130537656955863062) (lf 1810587) (lf 1810587)) (node (lf 3391789) (lf 7305658332095684329492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 16510222454) (lf 1006706695)) (node (lf 1466531) (lf 711652306692849688) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 10402594872) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 783715955963707422) (lf 1062958374717014052) (lf 86321394720907)) (node (lf 1351112876580175884) (lf 9371900836136794882072) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 128106595147973) (lf 9371954894725486215220) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679253) (lf 738665109437841416) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161207443) (lf 1144021519950659638) (lf 108857557303352) (lf 14161207443)) (node (lf 16308953267) (lf 9371900838335818137628) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 85221278679048) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293443) (lf 891789697939456012) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 86871082516496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 11677319208) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 16845946950) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 11812388886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 134153572876356) (lf 13355835527)) (node (lf 1026919682161262724) (lf 954846689523728408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 9371756733043346669614) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 98959536488483) (lf 936839987327336486) (lf 25840603750411)) (node (lf 8707655931444491223180) (lf 774704900767809564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 8265105215404137693238) (lf 15772246155) (lf 15772246155)) (node (lf 13798700558169410289718) (lf 96766150770696) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108257235091) (lf 1144024264971190339) (lf 8781541999571487998020) (lf 117108257235091)) (node (lf 134702322573477) (lf 7084324430306089467934) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 1107970729880502284) (lf 135804653068487) (lf 135804653068487)) (node (lf 3490065) (lf 9530179598) (lf 3490065) (lf 3490065))) (node (node (lf 10330573028832560988180) (lf 94567664025616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056383) (lf 963870381587218472) (lf 2056383) (lf 2056383)) (node (lf 193520556818520) (lf 16846340214) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 792724803948953622) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 107763145932836) (lf 1204363)) (node (lf 1279055281468424204) (lf 8264961079325340647440) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953559213) (lf 1144037459110920232) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130538757407031332) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 864774695835664408) (lf 130857453863016) (lf 84122371432581)) (node (lf 57727112241189) (lf 9371729699350954491928) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 9371900848231422787630) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 819750800632234030) (lf 130853695766584) (lf 44531361882121)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034097864) (lf 117661971955796) (lf 15034097864) (lf 15034097864)) (node (lf 16510779624) (lf 8560181037701221892104) (lf 16510779624) (lf 16510779624))) (node (node (lf 1237015) (lf 5829855753602429288464) (lf 129756331442256) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565912) (lf 16845553686) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3522847) (lf 9932832788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 15839051814) (lf 4630814725)) (node (lf 999886538786652302) (lf 5829873772398985314328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 7822239236948668891180) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 138001864065092) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 1071953479344177188) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7896071238244798824472) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7822320306140008218676) (lf 57729259986953) (lf 57729259986953)) (node (lf 24696963152) (lf 11812274184) (lf 24696963152) (lf 24696963152))) (node (node (lf 792713258540826760) (lf 1008913530995081268) (lf 127555160834136) (lf 792713258540826760)) (node (lf 864788446912544912) (lf 9371765730346996776988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 738675560167014408) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783967) (lf 108861046964236) (lf 17114783967) (lf 17114783967))) (node (node (lf 118207768879239) (lf 6641530507245635469328) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813353) (lf 117658348077086) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 11141341222) (lf 1826971) (lf 1826971)) (node (lf 3277107) (lf 882786895388934164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 720952) (lf 1543626759)) (node (lf 29140078338053) (lf 7084261376612771282968) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 7896161321232462676012) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 16846258232) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 864777994370547742) (lf 9076843009546522525732) (lf 95117487743109)) (node (lf 130303739125925) (lf 711654505716105244) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7896071254737473241142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662549) (lf 8781388844198808289288) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004465171) (lf 13087801408) (lf 114355115524152) (lf 29139004465171)) (node (lf 64325255864371) (lf 783713199668396062) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098995421161226388) (lf 1071941932593037320) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 1062977064804352012) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 774698303698042896) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 819754091852234792) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1269848) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 114359276273686) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 711647910458277904) (lf 127556637229126) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 6420241640352802766872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 1130531063107223622) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387275) (lf 1335336) (lf 1071947978161717286) (lf 96216999387275)) (node (lf 1433647) (lf 864776894657396764) (lf 1433647) (lf 1433647)) (node (lf 5033730061) (lf 9371846814931498893376) (lf 5033730061) (lf 5033730061)) (node (lf 16577880247) (lf 882780298319167496) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 15033720928) (lf 1062963874422718532) (lf 86321931657349)) (node (lf 134702859460757) (lf 8264916051025648255006) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 1130493675953225742) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277077) (lf 135249460641806) (lf 3277077) (lf 3277077))) (node (node (lf 84122707067016) (lf 6641611572038928285712) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 12885426216) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 90170355810340) (lf 15101305041) (lf 15101305041)) (node (lf 3490125) (lf 96767090032662) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p38575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac42c87c6a547053c0ca52a18482114c22786b481df06ec2f5824481d703ac00780eea3d3112c8f4529fa52617da94ec20b086e068c119529b885e4a0294cc4190e594a5e20785d7252b17e4949c45f104a209c3ef424184220902948c2bb06660cb210ec56f0ebe1e620cec5b70b5e090a0cbc2090bee150410e40b1832e00440ce40af81620034057527f80a2121a93cc68f09f1494e05c80e8852301ec1484f718bf23d8e39c8835a38220723d4c333241d1e1e42b8786852311d42bd86730951044e2288744810b18fc24240838c821a0a002c05900b6017402b8117010602140028f731fba412481b8055062e094c0898290894718cc1324113822606e453a408784a60a52002c11700b2016c02b805508ea00146ce8f651faa3f5c18b8677022612a491b85eb08960902002c475023e045c02d805700aa0014043904b1eea40e43be86771ec648da043c005010a020c043811700b6015c02a84a30efa1ea4820866f106a497426a90348f53015433b8f711efa1acc3448f7a8efb1df47b5831d20811df618c83171ef9128e7b6903120a60c947b84005823e016c02b8055000a412c7ba9039062e00261298677052900160428083010e045c02d805700aa0014004877d09464a347b88f788efb49c481e44a384a619dc18b8f7909b61df49434009800a11d493c80850106021c08b805b00ae01543d480091ed620d4089903509aa128c0e681bb155d002608b80550cee00247b8d2370cee11d47b1c113039a12a23d4c005010a020c043811700b6015c3d4883524a51ea618b867700aa0026004925c8efb49fc14b400984a613547bb8f710f521df47b48f631ef6013c172864704e9001623a80850106021c02d80552062094c33b927109524974827904d0aca135432890470f520024002901b0a7a3e548289055009e191c1c08276a51f152c2a885caa51b094c3358294a4d302ec18f810a801300240009268a5170d5c20252898dce1c7a943c47509b619a42535285869e0eca941c05103314a06207845e8f9349cc3e4480d90b220c23aac755101a1682930c20f24c149fe0e08a728e8b1c843a247cb907a1f2a93cc05900b6015c02a838f24fe49e47b28fd51fae0c5c91b527f871e016c02e805700aa3dcc8249037062e49f61298290a4f3047c0428083010e045c02d805700aa11d493c90391ed640c493f810f001e20d481a84d524ba183c244483580aa40ec938903d08ea045c93e90410cde12a42bd88350ca6410a93fd27900b6047c81c80571ed640ec81880850106021c08b831d208249f4929d25309aa148a93ec05524e240f43288475022e20d4254860f0c321ea481f901905ca1a6241ac05524e240f43188565106a19f293cc38f00aa094c919400786ca001c00086510c6649e293dc4d724dd49de93b867ca4f319f41339277a4e620ca3f5c64d00a612220b7c81b0fd5001629f8005000205ba93ac80b24e7216c3d14835906a1d54292880d0bde168a938c4db24df19a492e526d8a7e2b1241cc15108091ea63288631000e000433e80cd107209943adc75b0f5102fe10a80be8efb14fc3be526b862a0c3c202477d8012000431886510ef949a6318877d8cfa489423f416f8b42202c42d80cb0efa05ba933c83524cb20f44065263817a0432930c5cb07de08aa92fc4750945497623a84a4a4b719bc33b8328a49f11d492747658f3e17e43b28828a48b007c0ed4795a48a1e5292cc69f0659495e00f81d0a4ab1a2435752539ee2411c18b9034a4a31c8414c86710cea1d12927c6770949493633a8296a497094c14c5249829e07428dbc5cf236d491e2138226a48b21b440e5243831a05ec014524182ee061c01442278ba2089a91fc673247b11d4254523b901217e291cc4750cee12a291bc2530cee0a62916c20f24591dfe41e877ea46b216c3f352338cee0a5a918c78b103d48be43087b69013472c40f4807904e20223afc75f100d48b62108228a4571fac40d87a6a4531684913c7e710b6202a912c7e710b620ca911c211042a0432910c6890d2d487e43586bea43b1f0442b8862a4370aec19452198c36188435752178c1e18443575215a36a219a435c86b10da20fa421d21310ca1afc3b0c7611085484e20b872ca423470442e520f883e11a2906c3bb24170fe4198520984aa095c202520785760be28f6c42d23d948163ed878b90c21e2a3bbd1f708b51d8e3b18776a4070424121520188ee11e42e551ff8a5615ba8e6d1cd0d8547f61a791fb8576108c20251f9841208728fbd1cb0fb547d6212818108c547ce21191f186820be28f7c229044a10940cc51ed868e0e8a8f5c189040d47a610881b90481479e324848aa3cb1e8435bc8590f551ad635a86190d6d044608880170225478e43b91e188b61f863b287e0a3bf476c39c51dd837a08128edc8730f7b21143de51d9861620fc3ddc86d0f75475e0a78028a3ab084412151d38a5a15728e8c6bf239f1cb48e6c8412397218442f51c9841610c422f8235238f1f648e2c86d0f29470e43a879d904e1e728e0c86d10d546fe1f483b2a37b107423451bb88be46e6435886d0fb146de2138228a36b1d8c3c84125824a46ce3c588610ee5089e1078183044d118e107822688c3118c1ea8460a3630824206821ca35f082c2ed8431046546b61e2842d08c146ae34983ff0b95) (ReplayFast.packedGroup 6 0x944139427584a209d2243c473090d1236239848c8d271c9434944a788ea129a1acc25706b114de23c853684e30944138423f842208fa122c211048908f6108823ca783106c395448988e61222242c47309091e0e03c8782a72f19cc9cb536384aa4d8a9b5c07526d548de03e92368fd711cc3f553bf87f20fcc1d942958052187414a44918caa11b499e8490a77b06c401453bb826e029a9dcc0fd005148962639224850b195c125924d05094ede1bc840485fb01bc129831705290bde17b83eb05f9489e26c925c8b4b161491385a4a76b04c405353b380e248f29d8c67324b912a623a84a8a66f00f499b53af80e24cd6337925c901b194c92693348f5719543d5880d261147f632293728fa711248fe47918f220f9441387d2a6eb0d6c0cc47b18fae1ec23f7c2a326e91eae125846d0f561fbc1428497071e15940eb53ad8bd2044a912c03d254a489499b52c38546025c926d2c30cf91e0e12983af249906be3c181ae9007207c4308802a66f11ac3189336a757481422c53a188da4e82982c07d2471154e2a9930488ff11ac23f53a984960a129bac24b0cae4dd29b1c68d26c54e9e32a8494a69b092c9b2830326994cfe32a933ea74b0464048429980f2094c1d78298a74700bc0f68092a74315a424b539f8172172a9cec07724794e6e3179308a5bf1a2496f53998d16172a37cc6890d2915de37c80928ae315dc2b8482f8f6218343eb882ea72f11d403d857b094d4e5633484a588ea01c4252484b8542016c330884a9ee317647b85393803e04523e6c86d0f9a0f929c8d37f26c94e369c6808ea70315a49c0538f8c7648829c6c76f0fae1fe4249c46d09254e2e31086b2a70311b4150866327024e261c9934e8c0711ac0f78602a70f11ac301538588ea19a426f84a4a467094c919484b812e1b1437b884b0f61216e38583b68fcf07ec05645638086029a2afc55f0b62158a301c53f007a1684405880f10b6206c3f3885308fe180c37b536f80d24dba3c1c7830fae20429c1c70b0b05122e239848aa7034d0c24b537f81f61dc43f9537d8ba208929bdc6110d654de62e085bb0af921661fc83268f0300f429f814b08fe06bc3f288590f014dde1cb86f6a6eb0e4c142537388e601342445371862210129b7d34b2686025a178c2f10d2d025e1258096a6db1f9c29f885b101616929b5c31725194da630e861f00514d9e17f810ea6874d0c3fb45718ae2172a9b2c65b09294d8e18882dd01760b1a9b0c1c104094d7e37d862aa6bb01749a5535b89ae1a0a425c7d710a920ae42d882b0c19211e4238859109512a638584a8a5b702dc096810e812f198496d4095812a000404b53598d121aca9abc6650d654d5639e86b4a6a71e2c3cb52c58586101237cd2c50fcd1bd6110819a8c0f1be430386f4a6a300cc2c2534f8496198c142429784a60a5a9a6c7f726860a0a9a5c46d0cbe159c24b534986324a329a3c453268b17b4120484f906e19f23e3c7c7109d0b9e17382db08094d0e40d87aea6830bac074533f8ede1f5c3fc8494a67b19f499dd2b110614c0e17382212605161623586350a7a11fa2c1c5830b721612927c07d249d4ce629685808d8f1b1c324862aa66f14fc23f51e788e6479a99ac39d109d4cce984805d106e4cc6049876d90361db21dcc06d01590ede1db83f107714ca6020812b25e94a9e12492a6909f092c9944771909e1dc2997c011001a0742996c00d03a54cae12582a105064b2c04953298cae019414244a188ea1282993c07709490e36381870503a90e261c683e907114c962e693238bc61802919c07d24654c860dd85eb0b014c7e0c185d10ab94c762078419185d4c6e02080a7002e03a20ecc1d91f2e07b482f41d983d607c47cf41d583b200640ea5319a6324c6c81382a720c14c6e15582ad20394c667658ec105523aea98bc251009609c298ac3cd077e0f245565313a6263e7c82f81e11fc14c4e9898f9703d23e42989c1ef03c63f62988c14f03251a762e686008d371a74308869aa61f033494c82d3261b21943dcc8450f714c2e112814f23dd4c2632a867ca60f193413c53058a9a172a981c0b701c9090e1f683e70bce090a980c44907614bfe0a781d2a5e7183c30886b0a3bf477c18547b7a5e61eda97ec64524414bee0a78198a5f3063c1c352f7816e043a97ac0b701d14ad61f292b510b94bce430886ea5cf05ec97342998cea0a62948c44325214bc623985cd09194bbe43b87d587ca1f8c3ea52ed87464bae43887c590ae1f12974c4730c9212342e8855708c54b9e2e884628453083c11452e58bce1802971c0b701cd14be29786d2a5c302dc08652df8e7a1aba96ec255057a00a2960c05d25814b6e1ca8284a5b3110c23452d7803618aa96ac663092b11b424a52d388da01a424b4849907a2122968c34f08094b3e0288194a59b094c338862aa5971adc3b347418e821ad2964c2510c554b1e04887a38f464b1642d8768a5871adc41852c188da125495fc091257b1fbc42c8766a577006400f810ca573146c4f352b79cce0d946cc480590ae201295ac86d0f99217e217845a8ebb217c3ae881f0bed4ace2368490a56321643f752afa036413c14f903084cb092413252ad9362269c0d6899ea5531c8c95452ab8d660aec20252a98d92172a953c3650c6600ec13352a58c62131c33e47c787a2)) (q (ReplayFast.packedGroup 6 0x107c234941387e60be2977d2ef0e69504602384e30155503e3268274a81b3da42b487558eaa1fd2a05c04504e15026953863324ed1d663ac87f909314fe603780a6a7ef49cc13353e780e2137c05553dd80e24e129eac04709ca02aa9e7c06b014d4dd601f847f04ce14e49ba53b98cae0a9414153a18d6e4d9c9a7801f27f14d9e33180690d6e4d9c141524b864a19c4925536f829e4ee497f530b864a4c2a959c44b0769430e86192b29ed3019c9d047e98d8a161437b87d10fd1199e3338f68a69b15a47f652398bee1dec40f50df869e0e0a868c675010d3f4e161862a9e771b9c372848c8ccf199c8124bf78aae1232406c51b0b45199e333880d17ee123c811806f1e7611ec27480630956143c86f901d0ace3ed40ee81e927ee43447e950df8e3640ba868d34d1a493cee79d8667203e13948134f3b901a01bc81186b91e753e4e30c86949e7740ac987901a97ef4084406806f24712036406901a907701c4053480da032203486890252046199c25592d50fea499486f8f9309be20ec5fb81371e7520ee9e7883b00da3f4c9ee851b0b4607a480e4bf78cce437c7c984df17ee3f4c9ee901d03d226c27c9c4ab1f2640929b6c2ff06793e4e96a87f524ca1fc491a81dd1f2607ec7e985690b4214f49b64f939f2600f42c2936d8e3a40b286fc4e5203d2fde0368bf6a1a3199c40684df2041433e2268404901b203481250c3a4ca1fd27dad34b0ace4f9a7d4d2190e2920364069018904f0fac114480da04e203433384ab2042407496a82a325624dbc418902f104e1c5c816480da03220347b447ef80ca1fba5fbc0a70022074c0eb844b23aa28cc4d685e70b2228d2406d027101a0a8c80e4a6fa6da1f8a436c66f247920368128667095613645fb8071247e3ea443683b714de430c86790c90c622032537d3d503d229ba7d4c0711f524d346098a750b2230427d4d3f714e92fde3338071247e018426c84ab17ee433c86f90d10cae4ff491293d503f63ed25fbc4d909563ea443683b7073a15ac5fb4fa98cc2018426c84ab03f63ea41ca901f27fa409aa03c5cd0ab550163f2933da5624b5224ac655092a18c499e540388a650062f691d4a7ff18c433e53fd8c620a129fdd23510664a929fcc38f03ad4fde7c9901d03de40929fac17d02b14fce317867ca7e318d423f53ef8f96002a3a8c75101f54fb6023863f09114fae2108462a7d3111411e53e78fea49942d14fa9a1863ea48649225218d4f961a88158a7c701bc05553e186aa05623a8c7710ea13fd62dd86009fdf01bc987486d9fe63fb47f78ff51fd618c4030886ca7bf122424386490ab943662f3823e8ccf4f6486c86671a2a4f7681090250ad23f4a9edc55723cd4f66038925ea77701c492850d9a1b201c49dd53d78bda091286cd0d924a24eee9dd9022a1b3408c9eb807121b14f5e811925f21b1381e7038e090b954836224920ca7ab0e4c1ca8ff4a7a71d5c3d753d18c761a0a333c667008e0104811901f1e77140479d53cf9ed2046c79d46678cce40729e6d2d526864d3a333d023279a01b492f90251ed24eec81080631a2a159c817866701561e0c08b901925aa1fcc80d8771026e3cec05a80fb05fe0c0c815937b10494f36036925f21b2409481090271a2a301c2b382a3205e1e0c80c53cb86fe15629e4c64509114eee81284b520414ed633286830e8e485a9cdc0d700514e264379381a396484a9a6c14f25fe075c99bc44b2667179c8ea532b8b9e109411453038b9e089286cd30321a612dc86c530f86324c2e33880868eff1dfc0055303899a12d486a52c38cee129a928c669094d1e060f18780a407016c99551ef897e4cca8f6c20f2615001e1548006a357083c8f7486d8cae4b0a430c65b2699215e034938090a31064987484b84a64942422c725235520f620c82d2907701049dd482d80d64ed2413c4bb27352096332868290370e544254819825a4c0a363c4730d8d205e034938889470924251422f841608ba11ac20b0469098e124826284d3092413442678492099a10fc209043d086610482188437082410d4815877a47b211bc20b046d08ce10582328463082c118428784960a1a13fc24b04fd125e23684968507092c141428184960a02409c44f2405126623684988fc7131c99b479f8fc61e7a3c9c7e30f251de63f187788f7f209c3df47ff904e20923ebc8270ffd1d663eb87588edf1f5c3b7475790361d5a407c81b101d1fde40d87f68ffb21143fe47b3908a1eca3bac8450ee91f0642b87c08ef721843bd475390c21d4a343c86d0d0d1f3e43687ce829b21b40a647c390da1f0a1a6c83d06991f4641e88508d0f20ec343460d905a18322d6c8190b591f3e40985ac8f7f205c2d6477b902a16b21f2c7d107c91d4e3e783e4869b1efc1a6414d8ef60532005c75300151d463a8800a8eaf1d5c00547598eb2002a9bec20f26f94f1e33784a0a6cb018c9b253c58b9e4b929a7c069269d4d7625e935ca64f11d4993530784a24c1a297c7230a5d4b5603492d481df0844077527988ee49e2953c2a9254d49fe239927e833b11140ce47a988861ea2042c47301094f0e3358082a4d301d493451b7841e46da0acc21302b11b4e39186d2858f0954163429384a60a4a27cc47709f1088e1078222844b083c112422b841e08aa13cc25104f109de128827684e7) (q (ReplayFast.packedGroup 6 0x56de128804500515676ace8dfea6b719a49ad55b58cb64b02ac4c04f2b114afe02e92bf26b922464488589111d4ffe3b6883727fd4b7e33692deab67017424b55b18d124b32ad7c47308ea13baad6c6530cf956ae13582f2ab4f017415395a6ab530a84ad3c1f101254da6109821526d156963358682ab470e545ef55a18c7e1a0a70cc71d1c31567eacf8053008e34faacfcd4d008a380aab8c5db2ae156760f88e0aab3710c422e47558ace1d549a5559981aa087aacbc6450c861562acac5eb0e1607342c055938e4a1a3c2e5559184aa094c193558f8ba202f405b85cb07de08a2ac6c1912845562e0e281cb005156261c08278ab0f02240945585889617ac0e68240ab0713cc27586692479560622581b9047955fe2f581bb047d55f62f581bb048155ee22581c9047955e6ab792310bed55deab79575a46217e23bcc779105155ce2e085bb0b0155c611a82d78f2a17da168c2d707b20b42ab7c4170192087a780c4ad098a3c02ab6c68b09f155ae295858d0a8d48760c0838886e748741b955698cf21c7aab3c6430d2e559631086e884f3192c13c45ab87c60dc227dc5ab09f61512197c51f02890cae19783f30655558e0c1937caa771094a9d5561a9964a62aafc0c102815576a81872caa831c4caa0555b8306156aaacc1bf0409555e2e791f4aaab46e439b55538cea0a4aaa8c2b510a1553e0b9954d8a6a0562aa5c0430155552603a927caa8f0ad406a82d2aa8b0ad413e8306aa37546c43155438d5254faaa0c1c1076954fe21f85e10e7154f6221833708d154ee0c08222aa73191c13a5537aa461cb2a6bc15b29ad54862219520aa6b105ca5586db2a671e4ca98c8690e5d51c615a94708d9b1b3429b525981e24962a97c0c12a4954b63e687b5059d54ae03c927caa53191c139552784fa0c12a92c15b0445548e15a885d10ca1eec3dc8761060e0b3c14f86bcaa430cdc8de551f856a0b4aa8ec6db2979546e4028546aa330a24980551788661cdaa8ac3c910bd544e20a86db0e5515be403856eaa231aa48e8550f884e0384111817302fe52842d9809900524b74a718131017d542606f9508aa1b0f2422d550b8d521ce2a84c0d90051541e1a78386aa0b191424555038f7e219aa80c7770e5553fe375819f076d53f622d94fba3ee1cb2a7cc7d70a054bae9758736a9ef173c8db84630092036c0b98028a97b1054a5e872aa9eb1f143cc54f38c921222a78c671052553be2e78462a9d3109ca7454ed8a620562a75c29d21d553a62e794a0a9c7038411194e305f1539ea7082f2a9cb473439354e385e605fca70c64704ed537e20d872ca9bb06041c354db8ec21b02a6cc52d0afd535e36a8386874309f41d054d581c2088aa69c189070d534603a8028a99f1aa490f54998c265262a66c51323a1532e43387ff0be5487e90f87389f5319b47d454c9888211a2a63c5e723d1531690994c3a61a0b3aa54c44f2951530633984a0a97f05948fc54bda43a0dbaa5dc52d0ab152e61f982f4a96f063c23154b5a4221caaa59c6ef0e6d52c62dc8558a95f0d1c3e654ad86c60b52a55c41101aa05b410c54a9820a4ccaa53c1050659529690b88248f0b19ac14941f38f0a07ca403c80710e9528e33984a48faf1f5c433450590ca1ff428254a181c208a23c2c78b0f09527e179949d857e1a52a4dc051279152663108694a92f013c1385495833e1bac1da4f4b9d4a3d2c1538f52a9271904139549184e609c4307800d010d523e2e78228a91b01ec92f548b80b612f43318093257a125aa44c1fb25fd521e0f7853f007a48a423f54858c82520e0228274a9034eec26f81c101594eee26f93baa8ff514c1b387c8a8fb07aca1d87a3012948ae01f9453245616128ebc07323ad51ee3318282a8f305441ac524b80ea492a9c9c0732726076a1f2c63300621da43b392730d6e128c13393b908220ad41f25477a4960c940e68114800b024c002809487cb195c02d93b927520d1c21a830b0f7a0f929f8c077266915de01981f10aee16122a1c54327e14c2e03a930aa8eb195c33e54738cae4a9237ac0490dea066c904939aa8e31f343da82d2a717186c9c5546f809609d2a36c64b04e551ae2328404a6b718fc9ad54698f46099a9bac63926e9519e2f591d4a8cb003413b46cb8d960d6237ac0490de9518e027864b070209daa30c04d090d15e62bc923ca8bf1934029848ca8bb11048de4691817249e2163c691058d516e0198092a74b00b402b93a4a8b30c5c96d484f8eda213aa2bc63f09c24dca9edc05127b5510e31f9442a8a70d9ca29545580f649baa23c669288d514e31b8266a8a31384341544f8cd21a0aa26c34f07691f263e483d0a8971974141541d89565072a24c3b707262fc2965c65d00b60474181809125960a0aa23c4db264d511603c941aa887135c2445441805a0464a1fc05726ca50f695e808ea87700f41b28266a87301941c993a8a86f192c13b5429807e12c4a148266a86b4fdc4195433869e11241da54318b5e1602a17c1b502b150b6022806f283550ae3208274a85349cc41993088fdb16e4300475b807e18e4a1383650fda1d6c13354278a7e11faa12c06d014d508e373855ea84307ec053541f80da02aa1e9c365254e1f241e9541d8c720994915847ea83719ac3209419852e021c13b87d304e9505e3268276a82b) (ReplayFast.packedGroup 6 0x4be62f08e7b04661bac0cf8580a5af143c2fc526d88ba4814acc523b88c608a405b9242a3df06341154e93869e4be2742c7e1253539ee21f87369cd3106c3c591cb23f2535c9e04e6582ce396e20d91f89caf1774a594e5388161162727c5e1238a470411983970e6d38760c786e70ab9386621394f69c1f0384a9d4e0b88960d3c0dc8d738e0a0ed26b8c5d70bed1cd66b98d710b95087610e82328733470439c87350b520e643e64e03878611826fcc425044d05c605a803502e137562ef81a5046536e62ed85f91ee2207434f91c5252203c411a4daf8bee20d439b4dad8b1247fa6d3c1b908960ec26d0c329065a02dca684d9d8196087a6c2c70126bd360e22993d69b03190cad84d7d806618c48f786550c624c240198833106248d4958847f0b1a56ca6bbc0310c6647ba6b7c05b277135b691a927326e92fde0288bf69ad313949ca4d6585464ff26b0c06d029e07ec0eb4d5f9ed24d0ca1c4d5b9ad204646bc4d578bde1d3a6a8c3930509353603981149a93373c6ef84af1ba92186034886084cb00fc31c82649a87007496b4d3f89c24f2269bcad303d64cc43d34d3583da49b2699c63928f92b4e31c943a8fd31fa44d28167137d1fa60b6816913391f463b780948e3313543f546f7a4761cb21fac3f51b89180e0258d8487eb37a46ad860307ea38b46fc44a98c321a5a1fac60307ea12a473082a71c5a3852254c66b261e0c6400e80792b920a4a1face2d0cd656f4ae7860307ea1e0c37b807d095248ca37bc4ab15a617242df85b70b8a1c643e882a71afa567469943f58d3e1bdcade84ab2b9e180c56985c90b7e0fd42db85c50e8a34d47058d7d1c3a015c3f4857d0e32381c6b68567023202d469386a927211fa670e86591c1612ac335847500fa135c91e95d91c06159401587e91c3134d637b866b2b7a12ac30182a7006234d403e84d7247a15947348e571c9e19643f4871d1cc934d630182a72b7a12acae78ad3042616fc2e282110afa1c6469a807903a636047298d6f03ba510269acad32b7a1c6430182a70956573c3e84719841e08541758719027613ac02680ec8e33083c70746f7ab7a12ac33595cf0c060e3c91982970526003403c83192a721bdc38c871b1d2638746c18db91d0a079c0189441287e35dc08b8d9c9a67381ca208d6c8fa3369c6c08e531cae35bc0f394408e3338541538e608def16fc1c7866b05260c6414b800d2a7256f4255860315a60fd437587450cd60e3c14b807900aa003491986f70dde1c646d082a71b4d1c662df85c50afe084c1f6820f07f60e5c7298e5703ce1d5438e8acd0a720e140cd82028def16fc2e2857f0e321bdc73d856b1a4d1c662df85c50afe36bc6d685671a4d1bde2b68d268c07180c33595bd09562b4cae78d570b7e171438c8d3700f21e0c9a482971aca357c1c786590dee15942be847509ae57646a6802b0fd21c746b046f79a6619ac91e8d510ace4d246af86591aa2018c9a587f50fa21bdc38e86c51ac11c665698d490c0619ac6ab83ed0b7e0fec2e2819f1a6a0e3c1df839724660a5c6b28d510afe003438c85692a720e146634d35833e180c5698d570b7e171469a92331aa215fc2b48cea9a6b067c1fa83fb0e360ed2301cad31aae0fd42db83fb0b8a350c3018d372bc234d40f18d491a7e0ec4101829b072654e472d959f0ab614fc55955e195a65782301cad30c06578669f95b9809e54e2301cad30c0634fc72dc0532a71180e5698d351aae353472d95b91a7e54e400687191a92350c10983f507f608441d98d6503b60e5433085650c0556e656983ed07f634fc1c382e52925396e5698d57095612bca278d509ab7356c6f44dbb80ea36ea707c2eb01d5356e5698e2d1ab6383c72d4d5b9a9256e46ad4dff9bfe356c6a182a31a9138b6172869a9a7f37e469f8d43053635226cec20f042a3672711c0490281378e6e482ad1bc537fe71695e09bf337fc15382a11bf137fe711829d1bfd396e72d82ab1bfd383e1568e0eabc3396c1528e229c5b0ab41508e2cab730aa41568d3e9c1f356c1538e0ea70f07041004dbb842a084418b810a9b3b0bac0724d858c8e0bbc13a4ad39b8a5794569806d042608446dd82530f0619ac7f795b91bea0a5c9e88ded1b9e19641c784ab09be57846ef8dd503a652242b381dd270e3612569d5e51b8a2b4c6ce8dbb9b7636fa6ced5e30086084c1f6820f07ea16dc1fd85c504a601bc33595b9052e0ed438c83850ab2066a569d5e51b3a36ec6df825300de19acadc93d109be08045694dbb9b920a6c6dd55e789d202aaaf2cdc91bc60aa46ddcdbb1b8a578e0229538abc316fc2e295df89be15f2a27c63b289d2b4e2df85c5033e15fc2db855b1baa377c6c28ad31b9d54e6172953895a715a429f81e315a547968f28264abbb04e402080aaabb70a7c60355d984260854129807d00514b1e31c803f258e0992aebc31d0221573e18b95ceabab0a7404855b784260854adb55d38bc208d2ae8c00d0229573e10a821100ea0452ae6d1c708b9002603e8008ab971f6c22c477f8f721f720b8c77f02e1572634483f507f618ec96686ff0769571e381857c90af12f442b55c583ce15a4a4555c38c8a011c2718488ab831a24adfc63b0d2956f633593d0ab77070438583b4a6af1a249ab55b98426085423980470051277e4dc80d513bd)))) (q (q (ReplayFast.packedGroup 6 0xe863e187bb04fa0f0c1d0568595e659d45ac541f840e507c10056838a5a4c7ab40c43b046959fe109835123f559f620d966b23f159ee3409644908b0844229872123f60d4415d85ed2c221c5cb3c86f3108a0912379c1090de559e6135818507113e067c0954921c559de12c8382aceb03d421d95faace7113439082111b4e06e42028d83057a01d40875671800e3412b37cf6f2a9240cab36c27d206559ae90a93c0acd31ee43c7566781ea2e9ab32c1112c3e3dbab31d6612a750e861d083e3060959868ea80b72c39597e2f691e8acbb02ecb0e565b82f2062c01456598b5e08aab2bd20508bd59568e3845eaca70e249a5855eac9f10bc2188b90a593562c120438d88460fe41ba82f2800f001c694838d2591583e0eb8240a5934b243829401881e4722425c84b00ea5002964c40f0cb24726b1596508cb35844207844d0e8a1754b0f8658a0ab183c9bd438d9a52332400387430e7a41541a0838d208941561a783b507662b66338884d80f2021a1fdc2b308090e3667683c318250df613e83c321c5001eb078d2919920fec00383fb06fa1c5c1a1840f0e0a58dc22f87db0e021724228838d2c7a0fe41f594a11cd22d4239fc3f907d60ffc7e94659a3922f021c6c705071a41148268fd703d22adc56c81ad14cd0df638287010e361c5c39f85c907f60df41a1865890570fe41f583848de7041c014465988a2204c32c963d0c2e18541fc83eb05820e1c1c2804f0d0b05d4014465988a258f41fc83eb070e0e14027934b247a029c277437d87f61c5c1a187050e021144b1e83f907d6590a003c5c908a2103c39081132c2216e42df8983000e58dc22f87db23964b246c283530e3e1a041a1871f0cfe18ac161963c84932adc67b81a5174d001e255838f069e0ed41d9807904a60a2c91e8343000e0d4c12486810e3d09267e9862b07d61a14196810d20aa414c82b9049001e1964362846d04ea1bcc80d884d049218dc41540078dca1b8438e8fd306fa0dfc7ca904f209a41148299057203641240f780071f690d4e1a986d2ac1f34a466486ab07f61cf4b0796470d2d592e5838a53079e4112b07cd2919920fecb075643870a0e1cb1fc04f04e94b2648d92092b9e10944664d858daa1caa1fdd2c907f6361430786450c76172429293b29b0b4b241fd86950c321a2c6c285252c861c843e995d9ac6e4eb620796509b0b172415d84510e4208442f696110fa61c5c38d85252766592c2a9838905ca58f2422c78306610fee15d8423081e0fec30a861704da0bec372838507120d3c1a895d92ca5172638193ac87f74b24211963f0b8a0fec2db85bf0b92211408987050e2e593c1c282511b0958fe39084510576108c20787d323f64824b2783512ca61144b08871b0e021c0c6c2869309ee1494b1f802902125002b29d6372ca353ec22f564f881e254c484964d8e5a47dc701564b8a4a4eccb1f848cac930d4401454dba9b61f72964c6ab0d5a1144390873d2591591e321863b0e3d4b2629284231306591c38e86812c8217141fd86d325920e12b23d6432c825916372871eac87144c6ec5641884647ec90483530c55576602484510bda576497191d4abb3012406d95d88e234854396470d8e221c32b1fd3b3001a011c91e84f08ec71d8c3ef563d865258cc196563b85820cc2b1cd08920460a7c81c563188c658c41144fd3a4123f4c2025637886210b45d35635809650aab15c42f2c5558ce03a8296ac630124074562f8452118c02492f4ac5b4814230562b885a3202b14c11f1e79589e1a98404ac4b03d411a438bab4e0e2ab11c40524120afc315562180f2212ab0fcc9701ea2f02b0ec24123aa01cc087561b803e075ab0ccebf2c2e40c29d9c4f3276613a2b0bc06f24f958561f18306ac2709ac17b56118bda114c3a2560f86864142b06c18f0455582e8e5872cac131184b03c7db2c0b472cb01c40f0e595806356862a8e1b1c34315523b8ba248eaaffc42d0eed57f69e0815b0daa157aafdc5df046957e62188234abef03c48ea55f5ab9e2d72428c40f2532214443483df0fc2117aaf9c44b080957c60cf8200abdf0afc34955ed889e0cc29ebc42527ad57ae0d695e98bbe08caaf2c513239a1cb2af0c1890abd57664098028ab9f484c90a956eab930f3c23055a98c56567c14583b2ab4f0fe417d55a585ee0bec15d8340ab3f1bfc384862aa5670d3c959559d884a118aac7c43d299d531620d94c4aa1f383ca874d7d896235f2aa0c4e72b49357e3318d5e9a6b132469a550b841e563aa7bc40f29f9537602d95a8a9af12f4ad352bf897a4afaa3bc07928ed4e460319390a85318e4a144a6f898e29ba6b2c4c71ac9125625884949d271b9c74954d18c921212a5fc43d2a1538762e88e1c9b5b175c6d654b7889a5502a59c52d2ab5528621294dca913104ca5f4005805a0012a39c2a328e5514631f9450a84f00f4a13420d809a4d020a6c20d02990d36127834ca8fb105cacc4e7b8bc239ea72bc4391cad51ee20d821ea8b301d4a2c543b80d251ea9a8c4c926a1150e01e85428af319bc2bc540f80da52229fec4190e5d4fb621394a0a7af1744a5b4819809220629dcc4452665204e1088812a6eb10841134bf78c922fda9afc4752bb14d2e029940ea68713949f652c380fa4b0a983c053260d4be621f91c523824be2998c4452af9) (q (ReplayFast.packedGroup 6 0x58426f7c43d243d36fe158827b2aa6552493e80791b7e37bc149866b2c2e5994b0f8ea7055a3de26f7cce717f259bc7b283971efd36feb7482b1ada60ac46df834f07661c2c1d884230e361c5c6f78387281e37fa6dfc2b12da62f6c5b697152dfa307a493c15b07050dde03592f685635be43a496f92da60ac41bb892719435c5c6404927822e249c54e8b91011226661e381a31fb23b049979424924f599c21a9033078e299c4cc8adc86ef1d24b8842b1ada65be43a49711056208040ad818106ee32046528b91164a10fc2f0841b23f21e248e291c11c9e08cc73d839d20650dde21197172cce40cc6e08dbf1faa0e5c821871b203240f2158d7111942067c0da81bf1d7a599c4938c81194a2e4421f85e104661e6c3ce87b310ea39ec37583951b92372cb4782b1040e3b041ba829d20390ac604081fb05620e2480e871d053e4182158c25906ee55a4158566784fa5c5a75ec423206636fcb338ebd2e31599e81981fb2cce5c2c1c4566785ca40fa650cca12e2e599c13e8dbe994332046508ca517225c3e2ef843f1cae06b4b5456678846599cb8b827d206637047ea839720861c6c81e820120330aa4b879018ae2f2e9c67d971588762662b33c4232e2a5c5c0ba940f03b601ccb3397199d760b642028d3d05423702b8bc423070e0e0c38e82d9080a37046e582a31bc95c561a881db00da01cc75e9667a066599c7b74ebd840e0dd475dcebb054e0a8480c4ebb9d7a0a6c75d5713ae260a8c1508ecaae2740f41568ebcae232f6c5fc8b6d183e10d44cc56d384225b4c6f7c423069e5a641d996fd2d2e1c2438b86b1070a094416c959f080a266c49386a91bdd5b4eb7c96d319da325c13e87490d6a41043548d28ae175c2c80c56d3adf22fe4b698bda83e7106c0f991f8ada710d43a48c1f243f1aa4289921f23a21afc2ea83d9107e47543dd96d2ae1f0b64b86c37508094bbe21a839506024bbab85c2a90e3a40f2b6ac42300da5b54053570982b6080ab83c2a920315c1621193f92dab09acb6a5703878e40cab80c27d078e3b8a6ddcdbb1af15bfe03a80791ec95bf61a796fb8e0a0ecab7cc6071a095bde03681d6adeb106cb0556f380820bcab78c079261d5a3e21184052d1e061496e48af85760c9c90d80f10d3e22bcae956ef8022075ab76c06f21a15bae0378296add349f4aa480790479470e8e194beadaf005c0735641895619f2606c043071126663549625115f470ca9f460788ae181a32cc4512c81181eb5286590c0e083c422960310d21f84230964b115e1f4cb66872113312b1e2ee94be8cb35a9408b884506b6001c05783412dd2592c1a796970cb20f3cb6b8c0c8cb30d3c08b80af14f62b74563844d0e0a023433d865907663be43388682add3045c1a09044adcf113c8fd48af915e0f3c48451ff8b1a47fab72c70b2dc707341da560d8ba25832b70c5e125395b7eaa9923724fa01e42c156dd8112022c60656cd869e5a5c3e987232d99181eb528606adaf022c75f56d580860e0ab25d64b079e0f145fc564b956e0f0c53d54778112023456346079a52592c39084510c0e0d3c3e994010b7e1c1408983190765181eb25872108a259fc42286072c6e581cb6b460788a20bfc2f68813048247540eb81070aca17243819477063a415c8189045072a181c3308ab710aa0f3c3d88280ac97211408b96d52c9e0d04b2596db881a5942b6cc351029e0e0ab6bc46108be103452983c516795b5608b8845068234a4b2585ed08a64754b6a834f0e0a584498583b2adab10348e456d381e20c2ab68c40f0e555b3e3898744ad9b0d3c3e984490e4a56a2b65c1bb04015b26373818907115b1e3368714ab4f108cad38382ad8b1ab408956418d5a1aacb2056c3acae3672b60c0c91e795afe289852520b95af664e827d19e5212e22985ed10955aee0658124ad730fcc17d56b784f603c41825665822e5992b5ac40d1b39599e13e966699cf2f6c07a8b6c908b21142078ce708665ad2673c11706b6001c4228343022e149c67356b588be1f6c8e5929918b55ace5bf95cf15e559ce20784312ce55ac6ae78b3cad5f48cc2c156ad837e12742c156ab9cf65aa68e18232a92b39eca4a8232ad4f095cb244845908a5a96398874ead1710ccb455259aa7e4964ae954019b8e5a72422c8450e9d339e289904a92a34854a3d48458e42045c1ad800728024eb421888451c161f4c5dc85190a4e3762422c42d081e58dc4a8895319ce211428c96a38d3e4742b50c7052d3f067c1da569d9b8a1f4aa00d4010e9d5a6e03a8086ad331c9415f8404ad2f108c13686e5070958962f09624ad2b0e6418347638ec6049ab45c85d10d2393c8f0568782b647e29dec1b7277957de03580aaa80357dca00834f296e103cb2f964f08be1f6c8e596952d1630a4ae78b24ad0b0ad41675673ad0e117aafbd5f7022e59cc1a794b72c9e108c207845f0fb21f6c8e291cb1cd25a14b4acd8529415a16b428b24abef57dc08b81112c3e0d047b655f78bda114cafb81172c560d6c3988007081e5a44648851908be1f743ba8127011a2f6ab49d65723f15a46b03929aad0f1f6c3c59686ad1f108c202838304d64b72b46c26d0dca0e22b45c7d90fb647143c5968aace7108c1a79672ad175a2cb4296752ade3192b45cb7f2ade2bcab44c1b129d95a1e62d956f16a1) (ReplayFast.packedGroup 6 0x10c1c349998e92266420e972501ca113c08b8acf2e9a33b46098089078e3b04751cf6702123616036823c93335c94072844f056255f4b5e8999030247d4a9d85af194347545dcd329040d266615896b12bea5d5c48dce5723825d2a2ccd73b008a0e0a072c91b0b325c944cc82b108920d3c08b834317720394b594bb99b8a5c941588425258a5c4c82840e5ace6313c5608c030112045c8228ebf079e0394b608b46923721142ccc7492d0e10744cc9725089251741a782b11b0a083c9eb92c52e26246cb91891d1f1a0ecc385871b0e2e0e1c1c2940f25fe4d2c751807b194213bc5b68bc7177251dc2cc8f2c9d47307c6978d3101121634796491d841e37ac935491bae4a0d3c224820f258a0ac408b891d12362dfc7518c692cd63284b8e926b27f234f2b43c41d13320d3c15896710e923612b38c18128de54ea6c2c41d13325c94224834f05625accafa94951b0a1e24b43838693335d64b4789990e620d6c08b9671022e388405796dd1d815d66b4788448faf14243eb9298ad1f1d244cc564b88ba471cb70499993325a3c15881171c420d0c8224e21ac96338456083c7180526665e08ced2d1e5c9420e844308d2266460f8add03460f1c0448fd91d82418caf18e20933310dc158968f133210642f09759033e08ccb058796aeb35a3c6098acf03460f1c7ec49999886045c5458bd31d462662b47d74d2a7603040c082b10d365d6cbac8b7f2d1e2db2badcc69183e5a3e20c872d2bca418c43282a92d1d5d66100819f087e1784119879b0eea030410380810a2604a2ba6c2b12e995d5e5ac95cf18c95a1eb43974b162d5a1e20d9686919b246cae788cc8cdb18743369755ac7600a280cc211089206e46d38317203249aab89d7452e25361636a972508920d3c15895f51b0a525458b885d278111662168458aea7573c5835751ab9e294aba7c6410c7a0e22ba6cc5b2b9e2d42afad5f518d15d2e42e9298ae93069c0d18bcaae8f1a7c078832aaa330724a8c57458c861a5a137c18b04de0e22ba1c07906555d068f18738ae7f09541298328ae4710645338add292a5c8ab9ec7610d7953d6a7a839eae770e0c3258274ae73191c34b473b8dde1ceab35c34f0dca1b84ad452c58e4a4b126c2c419069e1b546c2966b10ba52545ae439ba3820e6c34f953e873710dc10591c52382574c1cd80f10f9a0acc19657378392070c0145735ae6201e4193439b8872178473d839b0465589e3919626ae6701240258388ae630cb4193972f8ce20a5ab96c00d021d5b76a3b96dd14f50b1e05d82c681cb3aa4020801701c93a8e545808917a5393e7518e4f023204747a7572b8a6a172ab94c40b08bd5c9e13d83b0ae4b325caa896bcadcb112cb7257178dce1744b8b546f8c9651bc1c1572390ba1cb2a4ac5e1087e5252b90d299261a5c42a4ad1c523825252325c3830c960e1ab8fc69b20a15c76212818b0712012c111571b88320b4c397d30d0e5d57ce1a795f2ae330e14202825905660b3a10ec5df0b1a0872b8bc18f23a55c4e1c286472c855c4606682d0ae17010c0ca5705acd20b4ab4ac43d0f765a52b7cc43308bd5bce03981d0add347dc22f56e3869e5b8a185c43d0d520c2ab6bc44523a95b562f581cd04895b4e21a843d19f55af61588c5aacd759acab756b1ad62310a775cdff07693b8e21d843d179d3b4e7718ed305523baab55cf8d21a20ed2b54c5c30b6a156ab4dc78f2d1f1ee416854ebae263b0481982a520c146ce8d98128a1775af460c50ad9d520104b6b4ed59daa42eca758ef89dab3b5415282ab215921164228d04accf1034b32c16723f1587e14f9032924f096449355b785c60e0aab4c52520954da60de95189dab3b5414f8ee0a5ef1234a2f804d05e54bbe211826b2de549a6a7890649943178421f834f07663e34375819f2d55086e065821a8c0f16ec06d80be8563181c1588ca10886341290fc41b1b39328630382b11942111c6824ca18c0e32846824ce78daa0e12650c2b10882328490f84452c2e339a1a9c5330dfa1b841a94ca18562111422097111942487c8229031072a0a8c82b871b209d487e23282b0843b14ac10e50198b7a09127eac43f0bc25aa4a9f42b18c0e0ac468248af887e22ba158c7a905613e361a783b09f13090403991d49ef3108c0c580e304453d9e0538ea90086088a79cc85d1deb470472b4ebda0623db418190529d5301040534e4f9d523ce408f8f849c8b351c71e82ad1c89339e13d82932aa649f4aa4866b00f2393c5fc8ce71ece3e041cb8f8c9c9f587c7274ea39d523a8c08d8ef49c9f3aa47c082ad1f113886b6c8def80da07426f1ce3d1c420a846a3439187224bba6dfc27d078e438a6ddc3f905e50ac630382b1084611a468242b19bde0ac46df8dbb069e108cb4b8e4f076a19d437f871b010e01bc6a196991bc634ea727c34f04a6108c08b8079251a021c0888e4f2e0a4c6413582d905ca4da46f584049c9f18741a7842303663af498c826b05c60b6401493691c9d3af621181fb070609ac17182d92b6e00a4727c4050b8e02fa6f7c2b11b7e36ec08b834f1bde0ed411e8dff8cea5a6a6f7c211069e108c0dc81c92daa4a3498c82d9080a34f46e582ad1bc936ee1a7811717b637bc6738b6d2e2a307c39084231b76101416e92691ef537be6f78c1f0bda09048ea83af2616))) (q (ReplayFast.packedGroup 6 0x5fde207959aace72734a3e89b6a7eb032c570435186a24fd2b11c647290550be1a8942eac3f10c422f50cf8fd6433ab00d67301cd43eeb0f901ca19f156c1c085588217003c006810aa19358442299397048142d621196228d0b012434250afa312467425f8f249edb19142424ea780861a140564ea19d4e3a847a081191d8d3a8608d811d1d413cde02280aa8f2b1e541194ea79eea3cdc08f8ea69e0f3db4b00904a85af176c16b82329db71c841a790ce9daf07ec1204ed39db63c1c76b829f05563b4a783cedb055a0a8c7694ed79dae0a948574edb9db63c1c14d82a71da53c1e87d829d1e0d3b6e86490b505423b6a1c5c423009a01441c55629a09658a475f4ee1afee438c87582ad1dc15fdebfb8ef905463bbabfbc2a50542446abfac29b20355926904964908095fce0388144afe347dc230514186064502b74c40f2dd25b42bf7c5f90f2a08d2bf6c43b2ae15fae2d88158afd30f3c1e289e0afcf1ffc2fd4a2d8b2e28b23b1c76308c1586e00b961aa4b347048e282bb066a112492c57e58ba24fb2bf1c019001a066a117c43b041608bab58c5df035a08da36fc6df2d615f86a3e92052e515f7ea8f87b7297d0d8606a8360ae7b5cf4439479b85f2013ca704301adc21e6c3de86a904fa585418055458d525512beec6a9082e54dabedd241040d5f6606a82d0860310fc0d18300a9eb5f5ca5f4301a9ea5b82117d1c50f861f341178301073d5f5e908872cafab5af49095565aaca1a52be9c1bd05120eda935d317292e088a1d4c3a924d55d260c1822a84935d2412454b38ba252ca69bc0331a6d5c9e2e882289a875c9c6a1862aafa35f1cb7956c1ad822fe45f583bd18055f3e071817f04454f3625593ccaf830eacbe04f3d9e7a3afc08c8f6cae5b003cb9657cd801e003408657cbad665bdabe4c045014d5f1e00f801902154dee332937aaf8b0a6c8114d439a86008c08557c389de149abe0c1550d9f1b3c1ac57bf87922db2bdec25b18055eee104820b15e55ee632186e8a3c7478c72b57b7881e0ef4a8991dba3ee217a184d1db0611534e37394d2af6b3ce490957b3835a4bb2bd8c85d24255ebe0df806b04094b262f592c8af5b01040fe576783465d9a186c44306660c32bd5d5131a4147be2e8842701c647ba6cec0cb2366367239dc4390e75589621e9624acdb0efcb3657a98bd64ce2a98c4492eb50b2e20882cb06ce0d74a9857a784b6406a1b7c52520450ade204836e81870adc06182d2af4b10242058c36905f06e41004281849620bc14057a38812117a299c6fd0a6615f2bd0c2b508221d4abb6d2210d125db2bcfd2170df15e7695486e8ac5b0f2cb169488ae935d24567579b877a5732ba6d74d23f15c9e010801b02150c161f183452e4e0c12bccc01f0032043abcbc70326715e56382874486db104c0b2836d29115e4e3899338ae27106cb8957918092064abc7d6f50fb51b46368853506b15e361de8cecac9710fcb25574188665d02bc5c4dd01515e262ad855d0dc61222bc3d7750e715e1630f86250d5d5e0e00f801101cd5e0600f80e6aeff47148e09258aefb1b6c0b494bc8e77177439d56c3881a5b0abbdc4150e595de6ba592152a255dd620d9774aeef0f2c9d59488aeeb21bc43b91e186464782bb9c44508d15dc669486a9192d5dbe02080e6aedb183c358576b834e4bb2bb4c35507694f4e23693d2adab47148e082b12a7e03c4b6a5203897a198c90156d58d3e0cc2b67c44d2d9d59a6334862aab33112cb6a4361aa3e59a4acc42cd86c20b329e9c06927a650eabb3c4370f8647141cf822f2ea709ec07883268647106cba942c786460b1a183c27b060d4bb621c86ef25da395aa98c7d52a613baeac081b91dd6369abb2c2f32ec7191cbae404b8576481c17a804b2ec3190413b575f861e4efabaec04504ed5d6e8e291c1292a0fe492c430d85765bd4437879724b10c2618683df06115d6638581c12eaf216c0048582aeab190417b57538f16472c8fc836927815d4637186df2ba558ce3359632ae9b0dac9e0574b882605b48fc572582da547292cc43f24b15c8ea94911cae3b010c0c957138e22487aaf5c4372bd55bbe0d88358ad370324b4d956ea82f014ca0b436d8f1a1f041b656dd80d6043ab60d6c1195e0f2467056c1877e0f0c65c56bd90ce46d4a4456b38022006405356b18dc618aaa99c41b2a6651eab47c4dd0afd587eb0f9060ad0f11e42398558ace7012c0248382ac03047475f55f588160b3aae9c6ab2c01546648e96ef01d151de33886aea6e3102c1695019801a0652751c387009e0e124ccc32d065201d4970491d802e003407448cd8bc210fc119484580824f8a158c43f2ba503962278ea2800f5c94072835b022e0ac4422891d0e62500c4cc80070a4e233482585191a2d233622783172df92116158972501ca113c108891d0e4217b4a01881304822114ba68425119a0c4418e84050b920d440eb49998562341248ec2b10e9d23361588e2120891c26212967085635c94072844f042210742348999069e0ac4390937128050ac61589725083a0394227846913320d3c10892c52e265464466891d1f1a0ecc0e187170e12590cb8e86af0c2a185c3799754919b1074b9280e5089e11a44cc834f20325af41588211258a5c4ca8c8117119a5d4cba880892b9e3b3446780a72cd6) (q (ReplayFast.packedGroup 6 0x46d472d815b0a761f3c2ea888107ea4804c76c3fd1b8e0e0a7acd873111d1cd623b84790e6a17f47ac488fae26223ac73c44f0481639620e98e3869e39a2c39d5fd30e6260aae3c47508f2571aafed8e931ba17e4737c5d531c9174ec6e8dcf08e663b42e995fd103e39bc4c145d38ba663746e798e3131939bec7285f88ba714e4c7698dd1b9e085c23985d331ce63942fc881f0f16472c72d93c10a8239c47379200b1db63742ea98e731d717e4c74d6f5103d639ec6e8dcf1305639623a84790bae17644be95c71311638e20d989d0e5a169ca7c4dcfb1c611cc2fe85ff1ba2373c90058e388e641b2c70c43308b9637631186150d2a6374c7048939126001c49f58e188e641cac6fc5d712f922b6c70898b0b2e146cc6f88acb1c316242c888a90a36637e0528890abfb1e2c8e595fd1cb563762808950a42b4854a6f587388e611e42e698730ab659f636a815b2cf961ce239847930e5636e39085e524016366060895192a2537ac6bc53d0a7e59f28a1d1430ada400ac6ac29b24551a36344868d065912a630784a8ab4319acad058d380ae0474268809080b3016401881e5054e024ac68c4212475633ec679093210e12dc83e5077a0ee3f742b59084a0ef15a42b38fe89f4b41dc7cc853d1f4941de2a0853f20ed633ec679089097641eac67c4cd096a41fa89cd1390552445a2a8c4e50c7e20922a5c643090a15442a593990bfa147ac66c03f08fd632e33a871eb1935f5c72b58c783e23782c62d8791cad5ce620d877729bd508626c93d89c83390472685671c854fee03694209adf0bfc6b74dc7ae72371a2c2d3fb0b09630e0958ea8b16f62dc64758c18a7a5032c5fcdc10546372aa06c1e9281962f61c785651ac162ee02e802f03d6024a604cc090db62f8ac5cd6b3033151de392872128ed5ce6b9c8deab16f1aa468c58b5897a37829e9c24b27a5628673e8e8d096e6282143c7b1050d62ce1818c7ab04b1c943918475304962c639187210cea0ebc38a4d559aaa13346ac56698e4a1c8c23a9668b15f04b497a58ad805a047c04857398e4a0b94b9c545b8996516a99dd33b313562ae74684bf1ab162a6c548d591cfa12cc73858a9b152353c25e8e6cb15312bc2648d52b14f1c1c2be58a59bae12ec6f058a3b14612c425d8e70b14739f42638e6cb1433a3cae18e88b13f018c9d34f3780de3cda93cd2790b95627628786f6b13718c42589308b133108411158978a7a18d436e589586ea51e2711c0431c45624e3548f70b123146c07a97eeb11f10c42ed9294b11b106437b46598e421962bf7c5db2fdd622e2ed86f6b1131f6c3ef98878f16472c3ff8197832e4f02c42c5e7088a09026afc29b1abd620e21191fb2d321aca3f3c06d00861f9ac40d27328a51e8e3d19452b0ff0a6ca3f55d580625752c3ec1e70ad21682b1ac2e32c694b4e33192d2b0f700fca294ebb9d764074819829d1d8109a601f8268b0f35bd44375877881e5a4aaaac4330bba5554c065875827a02aac39c5cd0ab13b9e14d8ee6b0e33bc42578ef2b0df056c2af586d8bb617e441a8e7ab0d71084b9351a3a33e468c29e917eb0d361a476e8f0905363bb2c34d869054e0a8485b5869a1960a7487e5867854e42f2c32c06f010d4b0e961870b2465169629e85a4a033006480c48038bae55ac40185f4a59311149645863834610dc16b58618b9a474aacbc00f001a028cbed5399ab2e1a543929398a6a7396c9a98232b0bf52249a98dd4b0bb0d1cbb5585b889e17b4a01824103621bcac2cc40f29f65ca2c2bc6bf0ec2208aa8dd5130db6546ac2ac0752519614e21f8236a8cb0a4c93e860f28c961461388273001a183c14b584f8fc21182aadc5d12ab535de1558d76a9af00c4a6b56b1886e5ac2422c13710895a260bb96889d271094749457980f615e2b9fc03120450f9615283e48f5701a43d54db9887e36e29d0c07327413686b9f8da0873310e41cc555d881e5572a71c42729c54dbe039936e8f0311ac3c0584d887231e2c1bc40d306d2c1652085911609612e385857c9ec717647b185f6b09310cc217842d1905611e78984c31e5545069ed83829f0f3e1c8a090e8b08b105c10f584383824e0ac20c5d90bb62dbac1fd299161d60f638a871eb0732e8c72b8bb292e360e44b9858912e160ee00b800d01d960e62c7859513150a561298294b06f4eac10f542f82ea50bac1acef121ca0a8488958338bb2176c2eb8bccb063192424657ed81ea5fb2c17c5d90bb62772c16d215253160ae2188dd4b05301e497f568181ea5a02c13c45508091e563ca85f8b04b19dc315580b98765c3c62649abb01626aac11c7830af90b16162869287170e2c2435821881a4a52c0fc3f107ce0e12c0ec181040d606e2ec84332529606600f801101d1605eb9992e2a5b3107496c40bb81761012c0ac3f9069e58f2b06c4252c190d462988350abe7132c8bd4a2d842257ca4d5ca2d1355604eb2d8462b023103410f580fa72e1c7ac06c40f2df1602e2cd8595135d602602e8494a85f14d4a1758078fd6121493f86490711601631e864107094bae0288388874b10e497583a4b007165c64f4abdb0062af42c88d08b007165c2c48abeb00310ccb7457ffa8be0e121c5c053071549b620b926caffb267c2cb89d89b5f17646d757fb832a5ceabfcc4252d4e0e1c1c282512cb5) (ReplayFast.packedGroup 6 0x8c09780e8aa03207ca62d1cb253152863ae872c92e710044b954198a5605a4a8d53819b8e0bca90ec4391ee1480643e948888ef041423b50b9883e5dca84cd7d72a7d3b2e2808f449cdf10c4b944e1d885e117a4a6c74b1299266ec2b85fa92e7371c17a497187d654f21b0c41706c123c62ec85db11e10bc6311861d05e21aba4b4c4212a79257e83d90870ad23f7a4a7c42108d10bc6178894d9142260a454c0a50a3d229e218840d08bd22864b488a708a617b409186230c3a009c00e88a1129a1accb0887052c1d22864b4888d1152048c2f786230c2a1a54292894f1142467a4a7c475003a005423980a709d525364538945820a500a497c40f253d239ec1591c72b35229e453874911ce103c20a892e91cf25c4c4e48a192e62282453c1230e92009c00e88a7004e007447e896903a5229e0e888a708ea11e42f487030b0d229e4b888e7114e25348e38944929b257c8d6894c928b4a744a78431128925ce2c88972929f4a746ea894e911b146c4464995881a623a4c8c40f311d22d610b88b4931b103cb4348bb842e22ea4c5c591034a0b5a4bad381103d15862d7856092e3176c473496f8876617a4abcdc72831254e22581b9289924fe37395e09277096c85c49298a4a422a484c2b52989241620e95069207114cabe45098e5a21943fe850891fb0d3c2268d7291d712cc76548cf881e54023bbc4150eee544a465c0a5040d232690291f8917f0d3c22083b090fb48c42fd453b887a3d8a091c12312be14ec313c2f1130514ee3a492010a76105431388930bb2085c43e86f6917b582c40f487d88ea11cc28584eb014a146c43e4893842e2342313c615002a14ec1ad827708ea189c23984792ab61ba444988bd121a264436d858920ce26541df984312ad22f629d88b7882a22b62ec989c9127426482f8367204914ee454896f0246257c10b853b05e224fc44988ce8a7739bc287853b0c461854440c695211514ee10b853b05e2187430a801d002a22b445b8525014a54f4c0e8087110122de311861510fa623445c869506724142456c2f1022e1492440c2771d7623f229dc421083a22f2091c123081e0bc429d893f2b8e5a1c49d453b8a76103c10b8881116e0f2422c845d2b3622fc21988b52cbe2342447c81f1013472ca89453b881e048c440888f2b8e11cc23c955b1122241448185d72a26202429d489187921182447c2f1127e24241e4845908ba566c4a9843311d6597c4cd488182460bc423984790fb6472c4478881127e556ca89898c9103223c3ef87ff0fb6472c09195c708f25b4436a931f0a76175c4c59513127514ee454892908ea11cc2fb85f90a1622042754123ab8e085c17884730246233c46585d70a761f6c3ef91cb0ffe5b442fb86d50b125784464453b8246085c45b840f0a760f0c22c4123ab8e009c00e84791c3a060444998730daa52841a782010246076a440c8ad12e1048eae384791c3a224cc3986d5294260740408015243a185413a8e0f03020fc4212953b08c603042d791d501e2048cc6f88908247103c41188290eea1f8429d8459078622042888122912317dc2fc85111121224e1ad82f1115225d4afe8892b0e7571c20796d110ce21a43ff87e10a7611641e1890512065cee2eb85890bed24a64b989711ae114eec39980d081e115c10b853b11a2597cb0f88b48a770d3c30e8615003a0054107842503025cec1c18dc728321f4cb7e853b12515bf622696fcb0e7571c20782f112a6253cb43c5d7313957f6052981cab8f25a422b82f10e9d488e28885f89ab7067c8d74d3ba446356c69d54678bc615f28a1d143226148562f1857ea40322a44b74989888a519a454c989240212ec45484ab0c3a1854239868320e1480623988a908ea41aa454c989095e131c23a88a920fd3d66227957c9b9f16bc231498988ea41f4255861d0c2a1a0c2399093096241ba4bed127096644c24b4c5e92b8d248e837907d09663b223cac5db086e1e52463c7170af9223e10b88c688ef113c8ea42f1842e0bc42e788c685e311dc10b8969111e636c311861d0c2a11d4239860125ca13a435785e30e36373c17890a9131225f435490a520ae555449186970666257a6e7c47508e613ac83e86230c2a11d4463897d20ee4204824940f0d2e0ba423142f188ea11cc27586230c2a231c4be85670ada3f84a079095044a0bc42314d498e3a5a1a447c88f12dd11de4b486230c2a1a546f5847692d3188c30a86951bd1223e23a8473111e373c6a489689b9f11d46eb84b1115237924b4c47708ea22a4c67447788ee11e42fe85ff0b95223e6e7847508e6223a10bc21708ea11cc454896920d641c425d906e92d3085c4548969095e12c48494969842e11d4454907f098e41f2454c4ab0c3a1854341488fa0d612d48374885a42a396a441d82d28f91cd6126824f0ea5174e21d98908a774a6c4b444ffa9f2537a10bd5fd130663744b784ff0a3a421c29d9873042e009c00a896f09fe11d4239851d09d602940ca85d331ba0074c6b88a90c024b947ce85e303c6074c7ef453bb0e6085c013801512de13fc23a84730a3a13ac05281950ba6637429d98d711523e740f7905c89ff61cc2e998dd09fe14ecc6b888e8a7717fc84344ff802a085c01180e70ba663747ac98d70e6a5de42e982090196035427f888529be220c42e88670846))))) (q (q (q (ReplayFast.packedGroup 6 0x115c02386490cfa1d3c24584bb0bde14e471483990b3d1f1e6e587b50fce556c6f08cab1b0e195c31992a703de0d9491287a524e61f2c41983d128ea0e5426687171d1639dcae190a48f6b37846e0955b1956372c6cf86330b7a170c1c980650fde35946a887ad097649cc95387170b0237449ed93d91b250e662b2948c84c705bc6e38e8904c638047068dfb05460e646c787e71b460e4c0328d651aa2381426690232b86384a1cccdc71c0237ec1518e0d0732368c0f483930f8d0e666e38e1b1c1a0ff41f783850cf2171c2de85b50b861f9c2ae8d890a8232fc25d871f272e381a131c16f0cf231c465687e71b1e0e6438f939704c638dc2a08d8a873316d42e183fd0fce15746c78dc707de0e1433c8cbf301e32d2131c16f0cae31c46558e891b8e0ff41f783850e4232d4a3a8cc3106620c493986b704ce098c01b841900020a0c142951f056a1aa41cc87b4996b628c02383b903f64f7a656ccab0cf216d42e18c090e3e4e5c73e94291ce2011c1dc81fb0aba54147474c7182de31c4038867927621c7a638cc7102dd32ae154829f1c4931c6c528dd71b9637846e08d5f1b3d05be6f2871d02de2f9e5f3955a981339641b38e9097cf4adc6e548459d060d9c72a416f9bca05bc9a183fd1bca32b40b7871b07ee1c7442283b31b8e0fbc1c287250b7a16d439085c30ab2302465f8be719a232ac21c8da50c76513c34b857d18e2333465a86ef078639aa638c74d199e14542ec94cf066631c2604c3fd07ee0ecc6e383ef070a571c6de8de30a7a399c71b8c091d3d378e1fe83f7076639647158c091d2936f61fe83f7076639447138c091ced36962e185b50ab2371c1fe83ef070a3a3c72f8e751d3a384c718853d1acf0a6c5f348459b8e0ff41f783850802171c2de83f70b6a170c33588452dd656f434182fb076a18fc3f385591b1e498473a8d7518663a3c29e8e9c986730cc06a8b2e82df37946e383ef07fa05bc6a58d410e361c741c28d6306ce351cade8d5c9a8f359c6e38d411a960fdc1fe8d450766302614d95a282df37946e38dbd02de18fc9ad86830cd6302460382a7053a3892604d8b51bad1e9e0f8920282df1c943d395bf02dd1e9e1538dca82df170c38e85b50ab2371c1fe83ef070a1c6c7208df100620fdc1fe836728a630245f387a7315205bc74781f126a2162c5368e7717d2206cadd92331c4d32b66f28cad1b4a1c742da85c31bc618fc2ac8e431c9637f46a38e3f0a7a132465f4e418b8616d42ac8e671c9a30226f1cde30c3e1a0a6f1c0150e461c9438d8da50e3a16f42e196690c5615f43358dfd1c82378c5f44e4d9cb239442648d4a9b4b371c1f783fd1b4932b66f28dc707de0ff46568da58e3a0e12656cde5195a4d0c036871d3122170c2da85591ba237c46f0853d197e12bc9378dd6995b624438d85c30b7a16041fe83f7076a38f46d28e43195a3932b25c3c52c95635e021806d029e075c9928198b1231c746fe52b786ce37c26fecdc71c7a37f41b38e4a995b0e5c2b58cac9b1f371c6c78e011c360da46c44d8fa56e0d9c1b58d8eb0e719acb754d9b9b8e387c1b28d9ab0cf04c4afb585780ba12f47da55d580b65752be1c6532449582e14586aeabb7371c6e095db1b793a266e386330c5e386a6aacd5509a2134c74455af8ace34529efc5b50b864f7aaadcdc71b79529e69386a919294e6e021806d03f602a29c8d657043d4cb61e588e6a38f4a6c8e39624a41f146c94a51c387f20fac1c14f77816a4e42711c25b05a1305e00a80dd273529e600a8e230052035c0c94a7794ee29e460c8591182d29e62cb858d183529de53b8a7b0b1229e269bc0150c8e56c24c1c011265925368cf8f5d0a02460a497cc630b2e2a3247ac4092a1923c615d862291730414ac048a18866176449748938a3617ea446c2bb066a0cb2313c40907961172311c44f294d18762f58476802b189c45085ef002a1d3a30ac40d31c10bc61538d3682470ce4bb940158246223419c874d13060bc447a894d11e2005445c86150c3a224a30ac123111a0ce4311861501c21a54a0a48bb8d2a0bda45ac339129d224e45a88931176470c15848f5888a048c44688d18672483a446c8d10e9a22344c148d18e9a188c30a869512510a5619982f2804f022409340238882513200ec5d9297d005609187a9004e007400a8023052922e6221833324351a6682190a906063dfa30ec0f105e23af445d447981c20bca23ac1a30f29085e2ec92228247085c091874d130611d445088d088eb1d344c1812311721a6428595e088e74474c338efa82471d3434c81230a4a1d344c188a10c46185434b86990a16009c00e8015004604f419b827511ea0a54c3441238e9a1a6428f847508e610840918699004e007400a80232ab662640cc92d92c1611a223ac42129921d344c188a10d32142c178861d0c2a007400a847504ea0a5c19592af11e911d645086230c2a1a5c28582f10c3a007400a84e728560a5c195986911e911ce34c84750ba248b409c847308f2615c2ac871d2b5d352621f8dd488eb17446a4801d0246005405386990e9a11d423997c2921b425c83e8f7710c240ea47ac90d11ea617e2ec958eb0af1a643a6851eac1f1084a6446998c46185434c908b0e9a143c4c1560b888a0452af0c5d93119571e6e38e0d1c0a14f470d555b802a) (q (ReplayFast.packedGroup 6 0x247e216842f123d4b261a39724839b094c12b844b039a1c2c1dd52c388925b528fbd51323ee189a960c6db300115b683b907d213615b47f052b78382216a954c7532b9549862f49796850b18cca3a8285106600049fb47c986ca4a9c0f787c8a487411412982512fea40c2920c44905760cb41078427080a0d541ab8d3701b6038c014523b819a032c58c52278a3626b2901c5db313936261968d89064d36061a7969d0e46371c4b98d8107094796ae68232a3af24fc3f596c89d3f005c0068e9ea28310bcbf050f388625954b4050c3889e4cca85ac44f020a08f27e9c14f08c53a9e2278e6a9d3f179c6d08101047d3a763bc81269d2b03f400a4e878842173ca478e8708c53a468ea8f891b213a3e29a81c50b013a2e00f80191bc53a262c88d709d0f621472593b881931034064965730893a0e2ec8e818eba544a69bc2bb1a6d39e615d888d066a34de19392071a6e0bca464c40d1192185273bd1c5235d39d62198e6d88125dda735c5e726660054120421d834a0872176c031053a016c8f293a885bf0b7c17684049ccf179435a4e55872e0e4c8794e51a0120e547fb4e4d814602740144039807211fa725c0b700920052721d1d51c830f9c1144e3f8c320d3c30d860f1af938e603b925e9c6f1a24337862a9c574aa494786e89c5342447bf811d1da1389e207961e9c4b217443391c5236a08d40b8ce5b02e251ea70fc3fd07de371c1c186e89c37178c29698a69c331a2c05c84f8802b00548eb4e07802a6342702c01530b5380600a92c89bfb0054acb4dfb802a604a6f1c0152ff1375e00a90b49b7b0054b534db7802a5f6a6dac0152c911a1600a86849b6300547534dab802a596a36fc0150dbd369600a97369b4300549de4d9b802a59aa6ccc0152ba5365e00a97508de700543794659802a19626cac0151fa51cfe00a873e9b270054b66470d802a1c326c8c0152475362e00a8da09b130054ad84d81802a36026bfc0151c3135f600a95a89adb0054acf4d63802a562a6acc0152481355600a92428deb005437a4d53802a54226a7c0152a1d352e00a936e9a8f005496e4d45802a4b32315c0150c5500a600a80289a83195c02d8633054e00c46a093a91a8a024c1e0943528e93516319884e9a83195c31982a7249934e617598ae999b497430c84f8997f49c4006944287cb016c1f295d4995701c49134be3823a4b023d0c04f28351b1e3638ec5095e3b0a363c4c9097a41aa2a5c5d929411246295951a84c7011c243416f802a12443d08cab0a96098c129816f0cf21c9439185bd0b862f8c38f86750f064b0c315857f196a19143638e5e97c7094c2de85c30c921c5cc12857d17c632d66e38e55055238225f1c6c72b5e39aa363c2a9195a3452316d0d1076a49f2248c263249e12422d0cdb706ce36a2248c0150f4232ac2a5826304a605bc33c8dc70e4a171c39185bd0b6a170c5f18e070caa32b4248835b0b4219d431586c70c5a363c984805110624ac47b495b3092e368c6a0805500c60a641d7814f03f635fc37992488b43170c2e38dc70b7a16d47038cad1c021c8c38f864927b61ba46c4853903de430c2d0449184c61e845f185c30b8e371c2de85b51c0e32b40b78cab0a9619e41f783fd09221bac2be8cc122821c7a248c01504c61e845f185c30b8e371c2de85b51c0e32b40b7854b04a61c943918e1f0cea18ac3168490995b371c2b285670ad2387cc588da297c732ac2a58dc707de0ff465693db07062f8c00a816f0c66098c2a587230e4a094c6558cad0c9218ac9ed86750f4232d465f8567092132fe72a83651b2532d66cd8e6a995b00540b782631956094c33c87250e4632b432298cb0c5532b60b7863304c61e842a586791cbe3a0474e865526120d9c419883124e64ac438f82671ed200046da84970aca62c23d0ccab0a9605bc6e383ef07fa383472c863305521e8473e9309106649cc9538d9527b60e146048be29957152c131816f195639c49278dc71c1a396415486330e4639f4a14930906b630244199235319a14e437486431d1d32ae2a5816f0f42556c3198cab1ca239b41548655261220cc418883724e64ac43b692a71ed2535c6c88dab0fce353a655cdcb0c660aa49158cab196a35f47418cad007e18cc391923524e66334133853906b61ba43218e80996b18cc3918d531ac650a4984835b106648d4c6685390dd2190c6ae4cab9956375a656c8332b5a1c5c7434cab85521d6c91586330caa50a4984835b106620c491a92b1319a3da429c8cab0f8e367a655c7231b321ba43218d968f8f053c0fd80431ad91e8692782628a97098c0b7854b02de098c3d0924f0cf239f4c5098aa8f43134c25d84cd249e354c73c95c31d01152e92798a284c705bc20182630f8e35546558cad0f4232d46ac8d63098e353c2a58d5c996b100c26984cb1d2239c42a58e8e995b39642698d4a995735142698e2a8f43371c1fe83ef0daa0e14c5f83f70f4235046ac83670976351c6a99397076234e41c98bde8f43371c1fe83ef0daa0e14c5f84d3097e383473e80311812514c6f187a1272e1adc3f78db098e3176442e886723821ffc39c86b90bf11f1eaed816e8f6b1f841e9c3bd08b10e66a51857e84c705bc39082632ab618cc65587b50fce378438b87c71c7238946c58653254e07bc91287a524e60f4c71392651066) (ReplayFast.packedGroup 6 0x42841f28ed1053a016c9d4811f09ae421440c856525a61fe43d8876f287662b417f92db1e91206682b820d21420f94768829d0062047c26b9085213657147f493a9105a3e9c0a7805b1bea37dc4f28767315a024c7a481dd12ae206497f81d7089648224f2d057041a42841f28ed1023e135c84293a9267920b682b820d21420f94768829d0062426cae28fe900b6056c9d181ed0ece522c2b282072741047e10690a120ae0f94768829d275218fc4f2811f26e63d221f2c06b02624f52106d05707ca3d2405b812d041a42921f2c0f11be620b476884d1023e1ae41f2482da0ae011c720882d2136421425b9069053e195c6af940927dd39060239057026201ac72053ef9f4e07ec7f44f63808e3d8a9d4c4cf21354906264909a8f8f12f484d475b8eb6426a3d6c66300d21f1c3d687f1275262f49694f6380e2390626c80aa9b1341a4154902f1b03578c8524d739fde307635c90a8960b1954c4d922510623e9c95893fb1ed23fa2536c07300ee41da4abc1ed03ce3e9c7258fe891f714b4aca48f7847e08f42d78e408aef13242bb428b802200340eb41e188325fc439641cd88920cd4ac882bb064e0a24a3b9241111a360473c869f1b8a101420f81e129525664145958111f6255c0e68a7114da23dc53d495795fe2c1c2198b051ec507360e68be117d62fa421985911ec5073673a94891806073460048fb97da2c2460f8c1d14fa0734a4448f788661764bc3428b928a078622483352b220aec19382891cf251dc6e28405083e2ffc5b48449066a564415d8327051239e40f096a1048a1d1c6094245886256cc8d741e188920cd4ac882bb064e0a2473c94772482078458494950fb260320f0c3350892564415d8327111a36041448e790d3e0914218838f1faa54fca4a88752eea1e243ec879d11ee23eca3d8e5b0c2a0ac405a814b006a07841e8805f27dd09162188449066a0aec1938289048a37144468d8105162fb47368a7d027e486490b809f1b12255c17b424588920cd4ac882bb064e0a2473c94771aa6084c202841f080e037c06c80c1248222346c08d732b8e52a46d282450baa2544c4e8b06ab8f254456f4d73ab8e10c4224895115f61cb442e88692a621f845848627148206cc6b955c792a22bfaa3bc449066a0aec1939477111944e689c90229cf311241f4835506ae354c73c4d8188463602adfc40d253d56ee0528204ab5b17a4ad655b3881e5952a71c43d2fb935460328d50874310d41d0532d9c1e538a70fc7231c3d0b7e6e382de9c1310249964c0998123832422c8451c111e866e387a0ab630844b7355af87826172ad6c1c12f2551166e39444a837371ca0d53fb80864fea747c5eb1d1d3a2e0088e8aab53110494254bb8b9a52eaad1c4b7313d09a631c8268ab3f1784c29473f87e61cfaa16cdc72859565e320975c92e70fbc4b9558b84a660929d7c4dd275d384e6e38e129c13371c7044e179b8e385a6d1cdc71b4538466e38e109c1b371c706439186060e42180c43506010c161ee83048cdb19d43364d7d889235f26a8c2a31aa15466b0d95189b3711246cd438b9eda0e2a6fdc4251bf555161f89814aa1f10d4aa254b188325a12699c2a71a6543262f690c88e7f100439f534586ae1b4a980c7d90c4d3a569a28e95280524feb64934b127d40761aa81b326013e5e28887949c4b095412b8721088e1012460c451080911e62138478850b1d3c9b78285299e52c44604285a6de173c231835b04a240ac129904104ae41941c2829b0e3a1c5c84f909721520e5414284ab098e4f6c83a4da78a3a4b926adc3472f652656218979b2bd50ade1de8347056d2506b5d96b4927b146cc4949378a362652499c6a91fa924ae2c482d691f3189430b869491b7094c1288eba91375cf4a9f41f382ca0f340f94879878611723c9c40f1186094496e41cd8f16207c7444025804a14e4a6788c304a6095c49e88f90f26207440f91c523821e2c8e591b12da2056c36a81cd126e175c43c889b3056236c225892b2df62502495c25304ae545c37583b290f3175c43c824703ba369c46d8431046a46bc02f81a902e11e4e20687110f2507360e6852d23a61c2c46d85af1ab616023c9c8f90a7246c4a6f887904a6091c42e91c50f2607746d392b711b624dc21885db046a46bc02f81a91c491e4e42e91c510d2226c7448937039a236c3c981e1235d23e649588f9081a2406a7d8458804b230c49980250026066c4804da784a6095c6d34901aef224041e48f970792094480e83c906d65fc4b6853bd8daa4ef2a84d7f1242554162189858912b584418e8d828f2710343f087932b36396c44a816511b5533e3a3898511864dbc12898010daa0e240ad8e5b0f161f6cc0654b184ae09441c2967d0705528621182faa86b1a742e694b0a3ef47dc1ee977ca7ef0d1cbbe53b984224ee29d5c40d2756599a9efc2b12e8e54fa9dec15b30c14ee6390845324114ad628a897e9cab1064c4e4e51a56a39547288ffe9cab0e7472a90e2a56b448c72a9008a1e3176cb4050c1856a4ad23c8c79129553f4628e869c9dfb4304878829d1df93ece7e48fd106ce3eca9d8c4ab2bed4e5e34a82fa9247219443487b90fc24dc41ef845a8d8f1b1c491410d821a3a829b7c8ff0e9a256c49983c92c114b763c591cb06465d3480e48f9878623e2966d5f11199))) (q (ReplayFast.packedGroup 6 0xb483c8df5285a40bc31c866b2dd601bc0178fa729024214256909b284e1f94958905726ca3fbc854402f8cd6094c0168df51bee00bc2b2806300763b4403796eb00864eec84d928d089241dc0a781fb27f6503c1d380291a96475416085b90b5e16ec20280bf044229e49e592a28077018c848802d20f200ec8178501214a180c7a4403b80763fa4031909120d200b483c84c50066016404a403b805e15943358079007648f4842403b805a018c040848f09d600ea031c02f0cd600b483c807f1da200ec26d909b210a41dc02e884d20d2018c2bb809480b3016415387a281674f44852407f805e159427393bb21361f9c83b403bab7a4292017c0931efe00ec0178ed120d219ac03f8009109a0a4c8428fe903ca02cc1538083205d02ce01690790966302cbac8a7280ff41a4031807f0cd600b483c80330966415c18c808321521a0c81793650c7a1fc4c4090aa807700bc76890691bea12ac01d908500fa002484d87a100c640bc01690792456025638e90aa80c737d46fb82a7205e415c027942b2ec20c541ba91fa807700bc768805d095641a401690792136124c3f887f9246a1dbc9a894d72156518c817402f84a601bc021928d05fe00bc3f3814f27f612ac26f8029022e03fc84280b31efe018c9bf8492805f01bc94682ff0cd65bac224909b008641a41298fe928660ed40f48355005202cc01784ab09ce137c848908500ce00ec0498f7e8077124c3f987f50ee2499440680fa805f010c129806f0cd65bac1aa8029251a37d4a16902f213600b483c93e301fe39e403f848f095e160c6058cc104b63152016cdf5005e01440168ed10076421404a90a10c7e139484d93db2156047c821866b285a550403780872dd640bc8489069015a1f9ca19984306ce12d483b8cc0823f00bc04a90a1213600b476884e50076421413d80690cc61f9c7f4907720ae0f942a88699093241a43fc8393050d02560168ed10eb2138c8489057012a35cc82140958eb202543fb88370f8e40bc31984ab053e51d204ac02d1da21d642719091213612ac01d90850caa00bc7b495a31fd23dfc9fd813120ad00ee0168ed11ad2136438c402d812a428408f8fe9005a4214018c07b24f500b60178095214200c481790691bea014408f8fe9288a410c150814f213607c41288df7097a00ec7bf80731c9600547a480bd005a0014a4587670aca1adc9a7838f03b608ec2a9945e807700c48178095214237d40178051023e3fa4a2290430cc6426c25e906905422184854866520ae58d4a288f49212200b401d411f805e0254850909b006240bc83481f1010237d40cf820509aa421442b90430f4201d408f905689ab00bc04a90a100a2510a018c02f012a428484d8051288642145fb90ab20d218dc01894d706ce0a9ca344095812a410c26a9085213626c48178d7717c707c483449b18eb2426c04a904309aa421432a84ab1362517c03c90690a7250347f44095854a1d64255802f20d2350482b902f04a232ac5f18f4905c64c1cac490ab0c5e35447f48e4b012a04eca2f93d701d5025625580811c5202540f8909a9957195c3ac84ab005e1db441b93f317ee42aa5f1c02d095629b6a6e909a89ab01f426a49b19362415a4f2c2ad20d126c626a9085213641a401781f11aee40bcadc90a489ab1d6426a9091183a4c3c82b47598cf21c6601793db0e3d196e854813d0cb500be01790688cb71ae484842398cae194482190a900fa4c3a017c65b210a00bc850909b04723b4426990571f4e0ab438c902f1a8250243e490430ca20e3c8548319246d1c6601790a10cb6421482b90a505ca1c6484886b925fa42a232dcfa7213608e4768802f2142134c02e9069055a4cfcc5d4239a1360834817865b210a00bc850865504723e9c83482a92811196e84d820d205e3e9c01790a1047241a415494090c9e32aa125d24f208508e60239057005e428425584bb099a4214848807130e908366c090568177043c11c80ba82374b54821407fa49e4212017c02f20ad00ee25c8be2805f00ec7bf863f1f4e426c0178ed11ad2011c2728825210a42a423680630cb601fca2b9541027a3d2482180ab006a02d4125806d1fd241dc0a5875880ff3dfc6b490850c7e139441290a9212212d403f8f4902363ddcad0869880ff47f4852402fa13600ec7d3802f03da01fc7bf863f041a515c270882526b63d248549085097a5102106cf7f0102424471484cf041a015c047876725624b54a1f9043269242a203fcfa7213607b4017803b1efe015c040807f1fd201ec03c9085208612f44d88e29287a4b524d8c63f28ae13844128f49288242a203fcfa7213607b4017803b0102067c0ff80812136047c81789b1208601fc14e866909ae29cca2884cf212126c67bf8057010219ac03e9451210a41dc71484bd2719047e006808121363dfcb1a8f490232510c03f858320ee19ac4d89451028100ee7d3803b00d601dc03a8ed1210a410c017909b14da12f408f92bd25a500ee01d902f0f8f014c82b95392149047ea6e906880773e9c01d904301274dac82b403b8076421426b944f214900ee82b83e51da200ec08f9091026a255c3e3829d00b6024c3b390a526ce003c69f495783da426a08fd05707ca3b4414e811f0972045cada90a9063a20b69ab90a490334b54842420da4f6421208fd057041a) (q (ReplayFast.packedGroup 6 0x103426a83e512fd13562ec83e50866004c94a92b512d623fc05288da816b26142198013016a128e207845f122a1266a6287da816b23e405a43e5a6de555ca674375a19a3c2c14e90fe863f094c12a81052bd90c2e15a830a84a310244ca40b584aa094407080b485e310b4c2c4287a1163b2c839426584a6095cb7d424b829600d4016423b8832530c94c42398bb20462110c40f0a364742106c43d127904a622f87930fb5047e2ed90f28233146cc4640bba996544a010c3470ea5006e2c4929e8027004c44497131185004e010895b00420d0405d8427041e0084009874f0e42114490440138026006c9b787472aae029c46d890b01f710cc9d640bb868600862338465023e48242de81191c4a03ec010961d11ae23b405d88d2823f046407d84650422234c46b80bb0e9223b208cc6250c2e0ccc34b8de90c2e1894199869708ca046208dce131c620a6c72f40fb88ca189430b80fb06661a5c6f481199bd6482207dc22d08ca2224312861f0c2e18a46a180fb01ea35e46bd920881f7189430b825304aa09443a689250a36176c2fc988d1046243c3ba88f31d76020409480c1272d02ee312861f04a6094439886b10d5202ec9048e611c660a6c70a40bb9c2e398c14d8e34816b109c17d40b3a38a470446694ff1cf502560f481e51d91024636f807e811f4d2c027855e80ff17446aa91d280af48ccc11403d84d636f201dc6432ac900e61d683a7080900be8258e2d211500b602f80b50ea1001601790a1005a41e400284c72135001601c8ed1000a421402e803d0075001682b802f214208e40169079007a00bc8508631249a426c01e80391da2015c7bf807700fe023c7a48be30009023e82b80391da200bc850945925b635bc821407f805a41e401e802f27fe428202bd09b005e428401e802d20f218c442780391da200f401790a1005a41e402b8be328b5018e6e782408073415c85295e3205e00e48548fef208600bc8508657005a41e401f803d00c642ac2c2909a80c71a243218694807300bc850802d20f200f401c86b9212204f426e909b160a421201ec02f2142018c7688d8920ad00e601c8ed1007a018e01789e5214100f601e807f210a00b483c80391da200cc01790a1106e1db404780632121023e0478f4920ae04ec291408f805a41e401c8ed1006620dc3b6807f210a14049d290911efe4c9c33b904300b6024408b852280ff00b483c80391da200bcc0490a080c7634c7bf93f1183900f60169079005e428431893090cfa421401790a10cae092a01dc02f214200b424a90788073301c01790a1007240bc1549068807300e482190571e6e00bc8508fef0cb500e601c820d205d00e601790a1053e00e4419803a807300e4842807120ae00b483c803f005e428414f927309460b2401e88310d6e42942548063212214047a48041026e02aa031c27b275e4c9c7bf806100c500f601790a1007700b483c863128e900e60169079005e428414f933b005e428403493a6805f01fc7d38039205e00f401d8ed1005e410c016907920d20a6c84d808f09be42146af87ad1fd1023e01c902f005e410c834829b00fe3e9c01e803b1da21f9ca248fe880ff00bc8218039205e00f4016907920d20a6c3ad4039a13600ec76893dd210a5214128803d005e410c0169079011e3e9ca31807f215615942c186350a7a4b4c036814f27f61fc46a992350071023e38e803d005a41e483490ab0c6a521c2b2808e807300e47a4408f80763b44017904327ba421401e802d20f201fc7d3871d215650142a1407fa0d200bc821803b1da24f748428663290a565c211803d005a41e46fb9463215614f4a068fe91ac2503c9df8a2c807b00ec768802d20f212ac84d84af272a421201dd069005e410c0169079006600ec01e87af0eda29b201dc03b205e00b483c84ab096642143348082807b00ec817802d20f200f4842808f1fd201ec938909100fe415a047c02f20860a8402d8393287209fc32e82ff105a42a201ec02f208600b483c8033007a1fe43b78a6c80b301cc05d97d0807b00bc08d403b805e410c150805b005a41e4019803b05e23e9c01e87690ece49cc958826528a60b2402c9091011e511c40c408fa15618f416486b7005e018c91090a480c7410c8548699289501660169079005e410c82b80330a023d248528049271e34e485492cb1efd00f60179043005a41e401d803314d900ee016924120f100be0169079005e3e9c01d8ed1007a40bc82b936b1efe015c834924105e100f682b803d00763b449b596351efe04647a4403d80c6016401d8ed1005a41e40178fa7007a19ac82b936b1efe015c04787690ed649cc9329069012a40bc04184ab09b6426c842853f30fa50fc7f496f1215102561538ad2811f00b483c9241011d024e03e941a80c7415c0178fa7005a41e401d8ed12122131403190691a6640bc03fd6350a023d22031c0931c51016601d8ed1005e255c7d3403b805a41e4335803b1e920164280909080b3139c059403b805a41e46fa942d205e18e4037928d0cd65bac224838f005e3e9c020806300764dac985831f0256362c9f393e3014e421425581b321363fa4033805880c7139caee403b9efe01bc848803b00c64e1484240639fd2017c01690791bea50b481786390cd65bac1c7802f1f4e123c256909b00b341dc3c0403b8082) (ReplayFast.packedGroup 6 0x25e41ed81bb2afa55fc12a83e70856113c6a7846d00ee043c05b82290b624c84375873710de472c281446d8bb211c4236846f0b061bac39b886f1ba61dea1edc5d907b61fec0c0942f2a7603041008207033e06fc020802901b61f5c21f85ac8faf11ac43f88d50a221f5a371c6e310b91fee2ec87fb10ba140ea89893487b716542ec86050a06143c1ed47fb88e211bc371c7cf04162392281c46b08da1b8c1058dd31b9a140c26c88e08dc71764238846f0f9e2174a8988f9125918160c0942f2a761d640df809903fd140e235847104162374a8986db10c620142a4815b040d0f6e238846f08420f6c8e087cf041654f4a5f88d887b711ac23787fb0a05095612a957f02fe05cc60e418d94f222942cd859712f217442ec847108de0634105843f0c0a16b43e7877b033e207443785f90e6e25743758421245a160c4b692e7093a1d64445418d8ba217640c683e1087210cc1ed88df245a030449043dbab0a02e44a3418d831a3504472418d8a5a17442ec847108de1b8c3ec87db23821f3c8e5873707b61cac37586d50aba0634472852d0bd65ea46b4950b09a91b8e9eb8d63017224c43138958817317ac9eb852d0ba2083c47991d308c6156c11286e307ce0fbc2418e2b048202e426a48f38bd614b40bd818d1ad2542c26a8029093a23ca6b4c5eb0a5a1744107823f23aa390c26a83f7273d358e46e862711bd29e66a98a7912b5356621394d484ab06ecabe957f04aa0fc41f3810108c65fac3ac4a798bb211c42378a789117146c4454d5588a61c4cb714d53930e247c3fe8981121f143c4874d4f8376352e0c082009a87476c94c4d418bd6261269fc535038a05e49f24d39884e088a699c1b3037a1d62660d689183a32ae31e823c91ef23dc60ec10118393156ac08b05183b03f40144c17889e185c11e4c0b8c7a4d1a5f1cb050896174411e91d5038616ec3ac882713612c16080957a94f3377491c4a7387f202fa536c12d299126c61fa937c930b1084222876684a7111412993ea92b71ff44c04915867251723fec7fd1229211ea0193f121911b768e5878b1cb64ef49e0460b8ad639ea304c16f0b951816207846f08e2082c3df88670e5610cc3bd87970fbe182c3028dd50c4e182442386dc8edb109c8db80db08c6038c3b649578a464f124a5d3210afe1c1c993490f88d611bc4ab47fd921e11ac237840f0e5a21943fe85030a1a25b2487c90f12b61474972874712962454238846f0b9e261c2ee88c5041255724a5c95b0a3a179c34e84770e8e24544c285cf12f65614c2489e5114a23144a589b112f1279605281bb040926c61e293aa930b369c4adc95b1115255e207895692b7256c48a497f8b9e109c8db879308c5256e207895a92d70d3cb72495b88d611bc2898957a9f21cb2487c90f11c925261a794b68a0f21943fe85068f3f1f8473745ad841611c423785ad0f3e08ca49ec5cf0c0124962b59554921f1d34487895c924311ac238846f0f9e1fec283491f8e922572487c20b0e8e243c48f46098862182c304886f0f2e1f6c73d823326ee566a48fc8f9130d24563a6895c921f17844c3490b8726441247fc0a5040523e6238846f049616b2479c5eb29b123b620e92d085db0e7417647798bf61de4ac348e388660ad420592a891b734bc5ae977919ad21ae23784710ef51b06360886b2a7d235e20795ff2da1234e03b92509187607c7c648278eb2209c05f48a382e61d62444c0492f02065243ec5e70cb6090243dc5d90bb62f22430ce650b2e21f242bc32902620cc2427c137105b0b0405f481990323c1414e90c690330a6c1508ed8901b42cc15390f88fe700a40c9819901b65c9a3f2c04f2ec11f1e21382288f5f0efc3d6c3472a391e8e1f8920a8123146cabb40138026024203fc01300fd1e860098e948f27004c725478180263a7a3b8c0131c991dbe0098e368edb004c753476b802639aa3b4c0131c7d1d9e0098e908eb7004c74347598026305a00ac01300291d4e0098e068ea3004c702471980263802386c0131bf91bce0098dfa8dbf004c6db468580261a1234cc0131b6119b60098daa8cc7004c36f465b8026369231ec0131b4118ae009866c8c53004c6cd46258026366230fc0131b2d185e00986f28c07004c6c9457780261c322a9c0131b2115460098d7c8a87004c6b644d58026358a251c0131ab10fd60098d5487cb004c6a9431f8026353a142c0131afd09960098d4a84af004c31540298052004e47f801324850956111822507ce094e2d78240848f1c0cb084129887a477a08dc5cf26450096c0f8ed70711004e00980250672119c23288ff02360fd4904411b8c2e189434b8253023500964ad802511c602d621893ac804b02d42298025094610b41328948804b4ee4203845304221c84009861f0c2e18a412b8335084e375c0128265123e04a205ac98512b610cc05a97850026094c12a82470d52228c4908335063e2454471840b2e52592c3ec92c31291091e123895b130a5e141f2936f084a0a121f2c43312fe176439c887704971f84c064247930a256c05a9785299e091c219897f1186228c2ec840d2e824a7c0f79692848f004c354897f11862484206831f048d02d605a895a848f17642198013022e091c22f87d90fb621ec46188e3238a47043c59693235e0ac4a5f824b043d02d605a89851186)))) (q (q (ReplayFast.packedGroup 6 0x48c410b4063889e0aec213897900c6305c30b863d0c0e4752031c1b102e6018a4c3c413043d24d6023820684431aa415a969510b90636110874d126a08840c687471a0628ccb898b4f12c2179c22791d5020e090431e94c7081e555c3b6817f260603046638ceb18b21cb41de8922861b0f9cb30418d861a1ad4a53818c861b1d1c110c22108ae0c32110cd250442340c519840f0a36623c5df4981982e16e40b993e0844326046818a33081e146c1104981926a340c9d6842d2cbe33aa4bdd7b719d525e621397ce92ef4c3441e49758d5204a24aac91f06b11d5e210833d2ee50fee9089512861b0fec6818935146625540038cd30e9234c41868c652b9e2d649ba84211a561b6c60d926b04b640b4ab39028861b110c20f83332ee6253c5e5830d16b118363ab860c92ab28cc48c8443083e0cccbb9894f0e9260cc4aa8959adea207c911495595e223a45ad49318bb62efa2d4c931177d0b8616c82e108090fee49a8a330b520fea48fc61b0c42238635996108b5328cc3a485250a261ad42d448ab82fe038cc4c45a9a94e42321fdcd0f19122384aa89713123e2ebc6268b450e42114c10885ed084e491c8f491d50482342466f80f1115610d449c8cb70d3e1054a8983472c22627443497c10b520fec3ea493592b2255449a496d83ae54640a7930292cf10cc2168cf892cb1c8c9454959926a25640f0874712c34eb44adc43308622f324acc1e112b21db449a874714665c4c4ad495d88665b0a3b6c5cf0ed9256e07d8b5a92b324d40f08747294e1ad422b818d8682414a016c18d005905c60c6817085030634140400b831a002a306c18d0c191d5e0c6875692ab28cc4288c58928f1d1c69348c5884e23124a1c6a91273144c8e886bf07b20f548ec4125824a51ea49acd030e9a0782498c0f5192919ce274867327652396a30927f26051ece21288c483c307846924221b036349a0f0ca330a361eca063d85903c2088494c83df079e0f2c43288670f721d843ff93712bea1b0c44980c70c66099c328859b24ed1ece47287b301f6349c20791d1275a1a7c21696110e0a33aa472c8e51a0524b640f88290646613a490d67f0fa6075a48fcd11041a3222477c28b1b6923966928749159a28cc47787b311ca146c210891f01ca0ccc2928f07124204242a949219d8e421c0448a76923f28cc48cc51b12271494487c69b2115239628d88e4920b1444ab048ef8e922b3451988ef0a36241466a8415294e5332482c5d930be31cc47cc415313923be28d88e527ae23bc479d85f192923be6968597294e266a472cb4f31d217e42ec8d268f6734945198bbf0bb61ecc218840f241d1ece3d98d0291c3174c644411f881e047a3d9cd250f6623843d488e491d3146c6dc48e58bb628cc08c8c5891c328cc3d9874930662f3447488e08f6728cc3a488e4855f1ecc15748e5b06623e447788f3042e20748e291c12c4a23344728e7b033e1bacc4e8023082a31ca47ccb8f041a2f3216fd20705e634dc1ab82de91e7174c54d48ef8ba6328a474c333042e207c8e5872d082a4b645ce48e5ac4a5b8463f48e182322df246fc34f1dd52376aa4927d00f24fa246cc023305256a246ac44f218609040d88616918b173ca478463009222ce225887d016e4cca455cf792a7602dc31e48a583aa3f5a44fd7e710cd227621991bb297d22660aa888a8d7b473c63886bc912f10bc94a488b80f2075a43fc41b303521ae20e8271869e39a43df408f84e251b40474847903a4b5a400c97525ad1ff619992d88f7f1e5c4378e7b119a1bac0cf80228dfb103c8e844718ce61bf20c6c18d1aa511be1c7884b1ca10636238846f12b606342ec82090f7e219ca6f4123883e048a3fdc6e712091bf691e829100ee360a371c7070dfa095a2a4cc1d23a9141e20681ad0bbe4792281c1bb24c111ae32d823c831b1ff44c0818d11890f8611383e72af9063653c818d08d60f8428385030b2e1d244c7450787c2141c487889e8a0f165c2a443e187c21d244c345038e9222ca1f0c47108de140c28388b3113e17b422986e30ece22ac21385d7113261641f0955c8a0f4f5c2cd85910a0e17b42298767084e1b8c4b2893912320f2c0f046e38bda02e4381852d0b5b211c2be450792ee02e44c94503a7ae11c4237850311de22cc4b389430416176c21887cf2601140e9eb850308e211bc2d6820b0bb61f3c43587d90f2e141c44f88ab235e57ac2b5889d0e0a00122d6c8970b2223a2283c59112ca24e41e597f68a0749840cf895d11ca10c42ed85ac88d7140c0c687fb0daa1b8c235846f248e4dd4ab180c10a0e5b449fe89128ff71b8c9ba82272d06101c487968712c91b8e4c787490a93243c4b0450394f2063429c890f0a061524371891f12ce250c9988415240623ba371c53903023e94a2f83888a9329e40c68539121e140c2a486e28faf013497446e3923e259c99888ef04024e1c2ed819f12aa10dc2d645498daa11ac238846f02b606045fb85491b9a200440287cf10c6176ca8988dd1206250a281c5030e92264c2c4898e831b29e40c685d912f61b8c3eb8227080e62723ebc97b0b1225e23bdc2272ac60fa41f380dd01ae3302371c5911149140e4b2858912c111b620783db88661764907418d831a1764238846f07b6089cb4183e7080e1b54abe86e30e550f6e0c685d914f2) (q (ReplayFast.packedGroup 6 0x37742969595143637de21683bd29ed377601783db14222714bbc8a3087b70f6c0178d39ae262d021edc51b005e34e41ed971315da176c2048431241d0f6eb898d39005e10246ee83db16a5377620487032d4658426cbd65f167134e60178b2d081a24dc5cd8d971a721dcc40f85fb0bf21764665870328065844078929b024e31bc22f846103e20c942168aa5256e32a26cbc7db1a731e2cb5a48818a5a149c3a785e90e0649842be807b24ba183c30c88809a6b03d46424c718b0215f40df9334955f343465d974b1691284e0b688c8929706ec2f5894a940f0f245ee49d5808e4f222d6c7030b5926ae4e1974b141d23ae51d985f140d230646089ab096223aa4d5d07f09963b12460d06b20e212fc76147f184265caa3f4c7030e9d1dbe028819a8e870d04825422bae262c8a086c7e9138e26bc0b28a12805f109c6ab810d005e17448f781830456036c6bc92608c73176c4eb41cb89d618fc2464113857e0be2054c72105762302017c10d1aae00bcc2181c1256e02a41448008805f04346b1810d1aae1c0c48185e90e42109c107802f2d5a02a40da826112f2351c6bc8d410222114408986ab06f20c7434a9206805f04346ab8903005e072a1abc6e90e3d072e0bd850f13aa176c2fc881f2396580c6fd410d9aae04340e542458c1e12320e5c1cb005e355c2f4870318e21fc20e5c02f1aae072c12285ef0a4a1fc41ab818b1c0a492424e806d09d613c4290c68109190d5e0a785e9084e083c9418a77033238c492482610086126cb67876f06ae1482122c0770b62072c2138223005e355c381819f0bd2083c2be807b04c2055451287f1093618e412297fc8c7314843a2842b05ae275a290c7210e865a6495543798c1e14820e5cd570e0658440e58da5038a114c2f48721084e083c2f78639135638942928e2b0cde4a0c26b8379310526ae01787f1935605ea31ccda51a711486309861106b24aaa1cec073249105ee2f785290a1e421a017cd57084e00bc2e891ef24c204340c18d7901b608aa086d2610e0617a4296857d00f61744b8b91ef084e01dc0bd87f280ef109c231402f9aae1c0c21385ef005e01dc0df810c85db03d464940779aae1c0c0178583015201dc038800d073a493c6fa85ef0592148400287c71e0e144424382e31fbe40e4763906d2046198431c82ec873b355c38184270bde5ab4054810d836a098411181b504c2240c2f4817f03f635e46a38d410222044c292831d2c5102a638185e91bea160429a8df6805f355c38185e9084e17bc6ee802f0a221484843810d073a088c2318f9d01c651842d8906d0afa34d403d80a91d8d0e762f4939b24fe41b41ce807b266a5b3c924439d9d8e421c00282c90afa41ec2d88d9726ba1f1c1ad87f10f2649cc78382691c2904368438703000a17a46fa85810b063f7c3e385351b2e493ca30826111fa40e48368071073a3b1c0f384c9155d00be6ab87030bd2109c6388e17021a088c23180e30b6215f403d8261005e1f5c716402f838e17a4255851b210e41b4719871d005e015c82e908f2046635481c4e33ad6613ca714d08720da3e74be19088821b17a43818c71029e043494180511c0a12349248681093a01b4278410d8bd21c0c638814f0e42109c1078e3100f60744130844d1c0a38a40cc84df001e0432718d3fb09d5385e2f7852498e316046388d969bbb355c38185e92c2238c470b8da503964cd46ee4e179c2e160a718cd57084e4d1c6d28e31044536ae9c58dab0d6538c66ab87030bd217bc9a38e250a4a072c6d28427041e38ac5fb80511c5b510c38f4e2b8e063a3cb0884530e4238a434084df0ede18841a986950fca5692714c4f30086351c0cc840506f30de438f4e259b4a37766ee857c8edf13cc3408db10ede189415f91f09c2f58449f88d829c2b0b8c8114e078d1e02f427c4e05889a1c4c213820f1ef23b6ca2682bd039e071c0144dd5a6163752700d843249e4ada4eac9d50b2a27626fec9b50b2e28ea638c5831bea127463887c69bf7289ca898a0e9bef09843e34df39be652ca6fac5b1286137cea7996829bbb16c43e34dd5869e0eea6e9ce9d0bf5373e38b83869b9b371cb864db7886610f4c264da581b636926d8c67f0d02095a658c3c5079632c26c5cd8b199536ae1ac96989b4b038c26a4da18b6602fa6cdc1c128650f4e20483d29af306fc6bc426181b609826ccc1bf0afe01c40ff4d97884e16c429a87c708c6038c0cc4d9399b61f4c6424d9180e25e2a6c5ccef1982348a6c4c40f303536061f98f891a8d35fe2f5844f23aa09040e286169afb0ef446bc6db11ad35ee13e839e9af306d40144d7781b60bca6b9c1b502e608026b1cf791ac535be6a384049adb00a43b895589ac70604a17953b01b600a40df8200807700ec17d4d5385e60bdc31d949c821f4cc42f58445048207144c484451f12109c0879661001e1fccc4c4d4fa662083454b4d4181b602fc2d987c699830f049fb4c7181b61bca5cec9792afe06ec2c18e8f264201dc2d88029016e1f1a53cc0432bed0c263548309003920d641a801c94ef006400681989327010cc5c498f95b6165c6964921881a4e42166d22f081210bc15a82cd2f410986071802884bf097c130860c819310cc064416982d207da169c0cd05a51ed603c89208ecb176c3b290f08c0f10243da4217a43e) (ReplayFast.packedGroup 6 0x7bc764408d811a043e2f78e28811b023401787491312043cbac96df0456295c2f785250a36417481c829b0546408c84482e505c61394143422b821e5d64b6f802f131211943a4841f040a081c0df8a5729d63aec16c82e30fca34ec6e6410f811a17bc3718a95021e4fe400485ad008e38b2087c02f0e92262404686e3152a295c08785ef10b601b49fd97c9014e0a540238e2d0e3a139c2af851b210e3e941154a958dc600bc4c4808d0e9217bc52b8a95001216b429284f08dc700bc4c4808d0e9217bcb6f8ac92d661ad46f78e1d05ca0b64be480710b061c6c3718e2d8a4a13a2371c5830c9a1b8c349945f0b76536270ec02f0e92262452b808d0bde0a542c1871b0a361494b1c429589be137428d963884570a541154ac9adbe00bc4c487490bde295c54acebb05c614947504a578a36295a368c60f1f25149e2e286d0811b00bc3d4802f0a4e38cc04641978f2e47143c591cb103a065a535d05d1d8e0a8481c43099dee07a4759408d8a4e03c40178749015e17bc294850f02f63b1c82e81f10a2e02341508a9506122b2228bc51714d5295e716876517ad149e52b97592dbe00bc3a485ef1c3a1c6c71f80050a4e146c7ba905d207242341ca98b29c3b17bc293802f0e92043c52b93312eb25b7c35a851b211a3dd482e903921120c0c1518af9308263aa52bc5ef015e38c401787490bde295c71f8527005e26240578ea105c6146c7ba905d210e3b1c811908d03e20a9c70e8a6a9c7f4bcc4124a57805e262405785ef0a4e3a8417193190a36295c71bd05d210e07c47634e3587f20af4b004e33a662044241cc213107138c62938f0685ef527c17b4e15952e03d45304d63ab6e088a6a7c8191dd1120624084ee85b7127c0368582821f17bc292851b021e00bc3fe87490d6a0b6c20f8d63299211a422281111a9e3852716cb6f30be2d7a242c71b09dd0b6e2f785250a3600bc08787fd0e921ad48468ddb1ef2358c232820f090a036c16d871911da0444b6f8f7520720c0c70aca971c2a2e2a242d087005e1ff420f8229313216c42d78e2d022225acb6f84849c5b3504750866d00da3606038857e890b00bcc4c8179083e08a42d7905d1ef21ff410782411b024fec6e68ebb1d8e07c42424a5794d61d9452b410baf8e042c0cc4e2b85f2191c179410f805e17bc08783331c53146cab44e258512073c42d46d18b861b44202410f821e00bc3a485ef0a36149435a81111eea423470e8b830bb623e46374e1d81ea380a70bc02904c202fa70ac5db0bf220748e28a7c97072e4c45b8b829a9f146c6a7913d1c071aa45e14d4f81ea3e126a0c2bd1a8129f694e8c7a9103371c20f82d928d516b6004866b109a4e0a28bd85f14f90a5643d85f9103a4714878985f1791043e017841f0bd6111499882411f1236940e298990fe6013c08782bb0529043e087802e890b00bc99887491a9e29f21edc4d3098e3c42134c41b1c050166287985e805f016428b802f138609a424283db0bde1d3c28785ad13a6212620d988a8a2f09a424283db0bde1d3c2d6888084d301645128d57090a0f6c1a985c90e061894b3d83db090a17241a986250dca09b402c85ef0a2e149c811870306b60b241c58005211e41b436282690f4a2124c4b90868a2f145c67e4e0390de621c43a4d35822218e47ba474399ba11f466c46399a6a2eaa242c059144a146c2f785250e8501666ab8059090a18e452dc50f0bf22226b02881e890b0f6c1a984850b9218941368703000a0aec211802f0bde240ca018d7f0b5a0c7419292ef05ea0bcc322863b0a4a22242878ed31c512256216842f140112162f785250a1e1d0a1c5c4850c920e2a077c52d0afa01ec99c40598bde016407788950e9e22062f783db06a61b9c29685e924c21c0c2e4857d0a361494312807b1102376413684810c065b24924855e912b00bc02c97130a362644b488ae280b30f6c07785ef00b21d3c2d6c44f0bd614b439094032cfe185c2d684832b1901661ed80ef0bde1d3c4b585eb042214b421187210a064984381940308a658442be866f00b259849ac83f923e503be07785ef112a296c3a74ddd886610b45d44a5b8b921a7c20694cc81df03bc44a8937081a0f6c6ee8e1d08be2e34219842d0a362e4c5c2894910c2296a6eec8950fb61e2c8d887df0ffe24dc0778b8b0a362ef421785fb0a825ba2449c42d152111b6219842f193103be7018895081a0f6c70a846d1bba224c40f88230f161dd4b33851b01de606c5684ddd92d611b42068ddd0a36117cc0d842d19dd37762cb87db0fba1e2c8e587752362377428d80ee88db11b46914e1587b6108c10882bb280617240548109020e0c7401e98d905e53816216842f18f537766ee8aca9c070f6c4b58e0330925b0c44a4e03912a17bc01794030a361494b9692e301963d026eec5412da103be227942f037603bc30b80f1030a080c0408126912b225441487e1103a47141ed802f1c0638145908aed1bba46bc1a7870b08925a7a702ce851051380e1ed88290fc200bc4b58ddd9672380c5804895912a146c01785f90bb62bb244ac51b07b600bc2fc85fb0bb22d342cb8b5312d61c0ca01961124962ce452681bb1ca222541a043db87b6289401783db138a28446ee8e050c72275c2188e6d135a355c21884092b5a498450d819f077a4792702c3db1422))) (q (ReplayFast.packedGroup 6 0x27f42cd8361311a219c2ea982f0ffe26141bc4bd9a5f6088a53ed88d13ed2916ab089f28b374a644fe4597819a4fd20e2d299170102e60178597084202e453e8b8b088a17ac4c480fd048234fc3b384d5038a0374c4c9283129e0ce409a869b050d165e05c8a7d0b3600bc5c584450bd626247c4958501fa090426a80a11db20ce409a92db0d3629148438ed7050e165c2418bd89e17106c4564ed9805e29f405c8b8b088a11a4635c41f2e3d02e653e859b005e40f419c869b1db231ac22285eb13123e2405c82411a7e04d496d81c531324a0c1434ed986721d2476c89890d6a04d4785908ca07b00bc81e8c6b208711144a74c6b805e1d2453e8c6aa07b00bc53e87491db2111435a8469083e1a6c78590a29db33b642fc8f718bb22f0a76cc81f2396617c7f44e9da9be2bb253ec02f0bb617e440e881f238a472c76c87491ee20ce481788cd033e3a7453e502fa53230aa7b8c02f0e923b642ed85f9103a471453e8441129e11042ed85f9103e2074817834f292a5bd45934a7d94fa2a5a76cc5db0bf220748e2802f087608cc0cf87491db24a7474e985f19dd3a7638597568b3700bc2f787491d3a3dc428f86b5211a62dc2cd8a96a05f176c2fc881f239640b6a6f88f916353a7601787491ee23a74568859b1a313dc62f78f709f1b3e345345015aef62e827d3c41b1f4d3fa6a6f8af49f4f10545724f93a9be290a7b8c51f210d3a7621e8f71316e166c74e4f8d95ea48045d04f85967e51f46224299853215f27bfcb8128fa2bd27bbc5d930be2dc44008ae29e93032c0668b109e6f48ec4e480d513f90d864e4836113f93c2e3548f0596a60d8462e4ee79906618c5c94ed99d3a2a5a76bd54914d53b462888a248e0f206451b42db8e0e0b6a70bcd471c2d031e28d80c68a0f10dc2834dcd879647da1bdc37b1b9923b622088ec90fb112c43e4ecb8b1a50626eec4311bb93b1e046818c9d6701acc614093a6be024a3b4c4490ed13a9e20d92dc9247102c4914e9f88624792743c1fb31ad37f620d9888900716444014301878e0c023e4c2a90f9136ae154947e8b0b131c2c24d8b897a61f26bec0f102513336217843308622e4a4c8c511146d00be287802e88b30f1422c496b82ca4d4a463d47d189100be4b588c7005e2a5c2ed85f910521f84ae48bd6805f231c0178b8a92d73214463d85f118e00bc4b5899118d6176c2fc88290fc2572460a4c6bb0be2f0a463c96b118d264674e896b92d626440178b8b2d2225aa15fc2bd057e13e24b5c02f12d62a4c5c385db0bf220748e2929d18f2176cc4e88f907aa31b4119819f11f925ae017887f0bf220748e2896b175610ec119819f11f223f4659496b805e21fc2fc881d238a2aec66d929d175521fe2ed8baa8f4327bcaf08a0a8a0b623494c85a70a091e46c468a8286f337f42fd407f856a1e42017c02f1d0e21fc03f8a971846214494c8a0510d234fc3f095851c0a25aa03fd6911d0d00be743887f005e5f9469f958506f2612403f87a112d61f7c3ff85f90bf61764c01496b8c4e46b463547a195322a3c6be8a9080ff561469f807f1b1617642fc88290fc2189c8d68ca886f300bc9f685b5084e038411195851a7e0844229934728061e8412381c5009e01441bc8dab05ee186409a8695050d21fe666887f08da326459085d9304121fe43f896b1b122d4a4b5c42f1cda3a9c2fc85d9199625ac74f8cee9d4f10349494a4594fe220c5224e9f878a5ce2666cccd048d2936217972890ff293443f8ad09d3b617c5684459881a1162743cabb1d3e3a1c68385d9311a312401797e51a7e39aa743ce9f15763a740468e8714493a7e55d8b4108361cb4c4e886110ce169c68091b509fe396ca44847b02b6508c65948c7b0be341a03fc5eb00fe231a6a1c4d50481231e69f9585118e2ac655883bd1549231e4638ab1154a2b2c54286db068e109c07095252979333634f86fc90bf102c42f412f8bd614b474f950b020204bc4d848c7881e350a03fc20f0a5a174405c816f0b963a7c07e8101199a231c03f4e9f8ba217ac6b480dd1c853a7669f95850bd6114ca0193471f1203f40e287591362340466d8cc1196539ae6808cb30b2e02ea69fc5eb1a7e39ac06e80d7183a135411f4e6b8bd634fc74a88f709aa30747354791882e08241a387909d2b10940c582229d2328143548a369d0f321473cd551189139ae8ea83f31b42390a731c3530dca095a162c4f705893986830905d0d724192726d6f51381023601787a90119392e022804323864bba720c41b313938febac96de9c6752fc51046b1808e1232046c02f0e920234358453b8d5214ea6b7c6cf1add1ac62878a0530be28da344c6890cca1ac2718c1e5202938b631d975482274d640894e298bd25b3a70ed0392f8a41726a7c2bd017d1ace02380430ab5044e08986b29a7701b403894d885330a642bf4ac985f22a56715869494af493ca5183b690332f0c07a8c98901b446489f82a321d11b8e1038bf709dd08ae274822b09e10a7681186e31e060a7487b46e3854e3b9a2d6cd4f1032203228bd0fb052b0a541519706852b409c14d903c8457011cc18410fa8aa15f2046c08d005e0ccc087408d811a00bc115806b02225cb499880a6845700bc046874902224cc4ac296df0bde149428d905d14d63b1c28b81f1210d07660ec8eaf1d82) (q (ReplayFast.packedGroup 6 0x17cc40f91cb1dce43244c2888c88eb2f3423a8cf885bf10841b091db3066143c16f85910be6207c8e5888da05e071216fc50f3066623463340d3805e176444680d30a1e340c2c885f3103a47048d741a1975e11d466f40d3911a17643da802f01a6143c68185910be6207440f91c123960074642810505be4282069d0ff0a1e176408b8baf12c610fcc3692d730be5fbc375881d103e32248e2922f24b22334626819f03423004a1980d3196d2e0e22288b4911b1ed421085d9005e22345c1850f25ae617c40e91c11882395ca9e8c7a9883143cc2f84212a7a32525c1c5d906c223cc287985f311a308a479c337020a46ea446c5d911e6143c96b985f103a47148e08b8321ee395c5c287a911192e0e287985f0bb200bc5c187a9188262345be4c418a1e176494e988d18812e0e63f929d171d23ce210802f23b61764287985f06c223cc87b988d16e123ce28788f286c310841b047b58f6a2e0c66a8b5297071ed45c18f7f0bae164484885f6a0af47048e74f7f888a16447bf9057066e25c64b891d2a0af175c2fb881d238200747f4ce5718f53dfe2eb859119aa3dfc19b945d1f1b23e45964f7f8bae17dc7bbc81d2382344600e8b2099ab175c2c88915b1d217da3dac02f1a4e2e0c108802f0bb224545a2850f100217e4c2f8c4d103e322419a878b089e041423b90b5057652242de83270f6a32da48acb83005e176448a850f25ae617c40f878b192a30d462c947d169d30d619b84450576474a48ac5d90a1e617c5a792d7103e1e2c4009489122a0cdca2e87a9186924566398915184d2e0e0179833170633542c885f71a22207cb7a8b489a231644c1985f7103e472c6888fe90b2217dc86490570f523b9a688d8330b2217dc40f878b13163dfc287833928ba3e324c5c5910bee207c8e5898b07aa1cb266ad8331a222d6c5e692d71002207440f8c67238a1e2c19c929d291233e4a2e8cd4970700bc89e91d9005e60cc287985f0b2217cc40e91c1103e472c87b8b8329be43ea5c1c5f3103e472c5c1833728ba3e9c3964b83970624547bb51db866e53228ecc02f306639045a751bb8896475411e85af2375474e08297352169473e72b8b38a3772c145f181c30eb246ac09f8043044946be72b8cdaa27b340c87fd0f7175540be864902ea1f743dc72b8ae6a1ef10fc4c550cd8bae349a864c43b131538963ec972884df1c2c224820f084a1da41a78353286638949628257038e18a4325826f00520e14160837aa16703c40e64f8581120f1c0fc492f8bb604620b4c3c102d1244ea6f8b2a805f143c01789128f2326eca4489f0805f1e442f58477005d1fce3c58f8487bf102cbf083df125d1e463c887f314c142ae12d90bc8f231e447c9c50f12251e463f98f930e92143c85585db0bf2207c8e596030f2142ae01787f31f26143c2ed85f9103e472c3a485c90d563c2cb0190b286df096c1b74f938fe63e4c855850f0bb617e441487e1011a2a147378abaa1573e4c2ed87f32156296c56150ab8fe6432441487e1087e3e4c8558a852e522aea855d0c9103a470473d86eb005e0cd492c90aa9f27143c3f98f93122702342f789129f272b4428790c9103a00bc40f91cb08860cdcbbf82bb0bb6253cc468f92a193176c96b50b3adea292a3f9c50f0fe5243e21997288fe717bc3f98525011a243a855d1c1238a23349ef819f2d5d426e22492d0a11f62346225077936e03544e64f0b884e038419a92070d2a3a7621382bb01c238aa446d88d16e91fce446802f1e163a7484d85c90d3e143c37e44798892083c21382bb01c20cd4301847905be088c6e3804f020620e43f94f0b903e472cb018e9d911a423a735c0ff020600a2446c5db25ae223441487e11cd657242ed881d238a4a745f94e6b911a3c2c2ed9077103922362ed92d71cd610c42ed8e9d005e207441491c50fc246bc11a8627033e03c416f870b28665ca4ae48bd085bf112410784270576038419a82df1119034e71180d3005939ae2ed8e9d1e1600bc96b90ab103e472c2ed820f0a1e42843018e6aa157176cb8b90a991f232ca850d29918914246c748b40a10b4a645864e9d9e1600bc8428e9d2122426c2e4869f15da103428791d0a1373dc496b509190fe4b5a74ed085103e472c74e508f9e162eaa842cf0b0bb64b5c40f91cb2c06537c5a05079adea2ba283bd1c5253a336a834c42d2e513c2e0178443066e253c7855057903a207c8e2878b253a3e12785c02f0e920cdc785905715ea1764287989d311a3e9c3fe8ae0a0af1d242ed9057108e471494e90692a62395458c50699caa2c3282bc5db0e92110c15d87fd20ae23e459a50578bb65dfc4234f0b8e92220c81e90571e162e0282bd03d0e921ff472085d9202a5af45d0503d8836480a76cc50f2ac12ea60a18145008203b24c2c42106720384bf2989929922ea44c29415071a5a5c34a8619052636fc5b74ed7818262624c2cbc9174233045d4492fa8fa0354b82478f883251f406a87890f1e54cc3e687b92959227e0cf93528f37108407084790f3662623d0c2b5295d1d9628d889f25310de620f83618672532205ccecf03e24192017c50f06f200bc0668504805f0d8405c808d005e1d243d0437986c202e40468c2286c302e4017985f06c21d94aa88749011a1a6c5c097130bd62c644c2892f21290d86c2f808d0e92) (ReplayFast.packedGroup 6 0x2aec20785fbad16580a2face95183915de94c930d1c4515bec0c891d03a5154e38296112dfa19c41a78211089a1c84c4143f58d52548a1ebce57034e15ba1eac2c100510e0e5a9947d18b90b7e4638b408343069c0d28ba282d32c145f180fd0aa626c41fa83e901ba1d6432d94ec81a71e243c680d30f9d03ae3ce88750e75009e017802701d605a44c685ed031a11dc0d0416981d600bc0b485d70b220b6644485f6851f143cc47426d88a6084439082bb2cfe0cd408287d31b06222c19341a1ad2232520b4c93114b503ae0178169022e23ac0c680eb034107e62f684532cba500a075c02702d203ac47581f9022e3b1c2c885110bae17d4410878719b6200c5ff41f9822e3b1c2c885110bae17d441187610e0a584434f86be81d707e40b488eb022e0b7c2c885110bae03ac2fa41f982d2045c47582df004e1c8428881170bde149469a8dd905fe2eac2c885110bae17d440e91c52bd6364c85441f7abd630ea0b4c91302d223ac0d0c5d70b2203ac2fb4169805e09b40b488eb03ee06840c68a190bae16440d385f7103a207c41188210f86472c3b087870a1e1cb41ea83d713c60f1c0fc839f054a1b0a0d0c423004e00bc07081a1268e500c14582650445068601780e12c1a2af410780270342175c2fb881d103e1f0c8e5828f0576114419a8e9d1e16196430c963c851f15dc0d39863170e1cb41eb8b65086a22320fbc26d02d223ac2118027005e0a3c1c185d70b2217dc40f882123961e1c2fd81a7268e586c14588190ece0f1c0fb815b106a0b648e148358bda114c10887211f1236d240cc3830bae16442fb881f239617ec3b383c722311d9ea6f8afe8bf7537c59b438390c22d12147c02f0342143c2c885fb103e1644147986320f10a3eb7a8b368343143c0d0416984da009c01788eb051e109c68185d70b2217dc41087870706286450781a730c605a44e98a2708a617b43b343838bae16442fb881f23960e0c66d98632ef62e5a2bbcc7921922e8a1c1c0e1084e4d1cbf2828b17b10a3e68185d70b2217dc40f91cb106909b60138721005e206413687d3051e06342c88dde851f1c8419a969c84db2064013802f11d62464681859104da280c86489d30bda1134287899b0d3e5e52136c027089a1c84211834f041e101415e826d11fa5bf41c1884d051e19b2136c0e1089a1c84211834f041e101415e969904da15dca269285109a0a3c338866d2cb21d1248cc8eb103200bc68180270b22175c2fb881f23960d3c211891912c6339c3934919a9be24624b1c721084628b415e844d069e0844b4c826d04d615dc32d96111baa360a48ccb1f21922ba2430c50f29be106c4308867313a34248da85a71cb613fc0ad847b28452066013802f1032175c47590a89227009c017881891d71d240134835aef6244a40cc7491a051de6160909a8eeb102c2048c388ebb113c8e9459b9a8e28b227dc42305764e04ad8447588ae355a0cec3f907d60e1a013c5ef004e05ee22b874e81d7207c8e590a081a7201427d40279aae034c2f780eb004e2464013802f031a16442eb875d0b35009e0178779031a11d4288819d004e30542eb85910bee20843c3880319dd009e3fe802f031a175c2c885f710461dd40bd88351032009a0cec5d7033a23e45f6419d8a22175c2c885f710461dd404488eb2b0e374c06080f1033a48b2475c5d70b2217dc40f91cb1316405223ac02f0ef206342eb85910bee207c8e5881d0f86220450b84750ffa282c0bd872d14420f541eb81a713da22361e38d7a9103175c47c483597ba43245b74803834e3e123bcc02f1006144441a8f3711022d6c2c88779161122060c68e89103e1e2ca3d48359006144476385d70b2217d440f878b243e2d4a401c02f13923354519447593ba43243fe8a0a81d7034c23a80ea8adf1bbc2b7447588ea00bc401818c82f71084a648445041e4f5c1a789631ef25a64b4b88810a8612341c292b32b521c749fd800909de05ea401c5910a2217bc29290868f6b008cad4807903a511d628785d914fa00bc0c685d90b2217dc40e91c11cae286c017818d0842083ca6487a908ea4f5c1a78d6311d622040ad8ce7100511d62ec847511f227fa23ac5d90b2220d42fb40eb81a603ac16f85910bb217dc40f91cb08ea1444b7a8791a53226ea23ac0d305be17642c885f7103a470472b80eb08ea1e44c468b108f2317642c885f7103e1e2c90f44758bee207c3c58a452ac21e44c7289ba83eb01e494640eb8a1e0b7c2ec85910be620748e08e57103e03ac23a8e4d042e1ff40fa447588ea085cc2f8b1c88eb617c50040eb883e03ac19994c883eb17647c640eb85be11d42ec85910be603ac10b87b510421e1c20f844504220d3cb4b96990a861a54959819f0392070c446896302b607d4044820d15f1258e1a79697083e0e1c3fd83831c3e0b64516488d92e628b471a96131a8d1ed62ec85910be6207c8e5820d205911d62ec85910be6207c23a87fd2dea23e44df44758bb216442f9881f2dea617c4de42df805e0632075c5d9005e06342c890f70bee207c3c582df01d659cc2cb8f4285bf00bc0c690f70a1e617c3d48ae32e26273a069c7b501a6341c01782df1706349c2eb85910a1e558462e42df805e60cc16f850f08ea16442f9881f239622343d481c50b22618c847488db0660b7c28784750b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fc63789ff08de308454f8893268e06c422985ed1f12240c5968cc711ee1d6428785d71862558cab085891989224e4ff8c21153e240c2178893198d23de6ac93ed12f205cc2d988f6984327fc0138aa4953f27fc07d8cca93ff5a442378a9f161a05644f78b2113fe237cc248c93192a16242eb95be961b009c54b4a9f8d0a00ba4f7c4530bda27ba548c5d916a527bea0193471f1203f4343863d137b027c1034953b0b23162470d85918ad22562eb8acc9127143c2eb982090872d3c2c48b4c900f00bc5664159a3ea54ec06e80d702b11a1634281850d0a06ec04f81fe8df71bbc72b88071b59188605e85cb0a6e186c31086fb11c11bde58c8e57161911be2378553931a3b1a237c55308de31bc2179859186111be2378543151e1bdc44a88432db626f2421ca8f25361f6cb7a89c48def103c76385d70a361bda23ac42d081a483a237c47512a6382c23789ef112a6162237c4751c16115c19f889312a6146c237818d0bae4a5c08c842d184111be4a481bb0e06091c237869f1842210c58e495388ae0cfc23a840f085e61644a9818d0bae483c4fb4953929206ec381846f1879150e211821108960d3c4a996972d32150a547c1812a76567407180db0b5e18f411f96dd03f929fe51d8e571439224e0c0953b1772500a2a9c027135a009c28d8fbd151e03ec54f8a9114fe3b1c2a98893252d2a4607d8a9f30b2046421685d7152235540c64fbd9f7a3b1c217851b252d3ef65428f91893229324d4c70513513c269888049008604fa13ccfbd06ca0da485e8279229129f6208843b0595004e2f485c90e061ab4077801292e3111445c8970904b10849354373aa261b6c0b6837287bb104c15a921304b6530a1b6c3dd06d91cbe9bd882487eb1134382835f83665da21aed78f25350b3e4a2874e85970ad4167835d059651c2167d52d06be0a9639782ce84e7304c1398a7d0672316a139cf0905921a6c3a7833704e60a9463a8cd708320fd494c42a5866e0b2434d825b21960f3432c82a50e3a438411d86db25320ad464e886526ea1ee4bec8b24854b3e441558e3f205909ce13992f32ee2524ca05949123523ccc15291109f1b0f6c7c6508f802200340ed5079826a500a817c13128053c5678a8f919f220aa414d910e9f23437415190b69e2b45ac865829f21f93c263a48a7c9ddb3e4478482a3055a3bb2784d10f05423cc2155cf1505560a9c1548f3085573c24155916a9e2b432c86e82ad1db90f6e78a83db11113c5626084cd099e3c52816c131027a199a80ad0951d9a07b47d14f91a2d63c2415290fc9d5f3e7c7c881e71d5d3c9e79390af09763c6a7c6d8471e493d0e028848894fb29f47c68f4319913fbe7f790a29f1b33241e58d049f0b01ec0e94f7f801e57427bcc0a1013600a27a1cd0508c21f6c79bd1cb2ef53be60a792ce9dcf00340c9488b9eda222a15fc2bf0b953a760de81b307c9393603c82048d0b55fca178c1c82b318f42d885af048208fc1f88101183a1a140ac4ddf8b3207f2306c35502ee53b207cc0f901ee1832094c2b5025203c4ac78ddf2fbd38d628581409c3f560c03d84ea9bbf142caaf4dd9882e551a6eacc9704fa304a6e9cca519f609f460f4d9390560cc2235c44b08d535f600c800d2ff535ee148871e9ac7177c692477f88161dfa46fc44b11bd252e4a5957e9a87096c5fc4d358d0e07f2673c33505764cb266ad1e92b0217546be4a7dad4a29f23aec33505761d7247bc0e1183a23dc0db8e16991305fc1124c7f881e53d2620c09904092f8e12d90be97b310cc8f1414b8416052a5e6cd330409052e20684330c2a1f6c39a85e1081a10cc30a98371d3e23243ec80d1029647140168234963f1f941034a7d94fa341257cd563030634cc1004a7d94fa1962571c3c90eed29f653e8d288ebb22e43ae4a7d94fa251405a8bc095b34c142774a7d816a103c53e91c8957b2db41e18ba695271134bca4a7dacbe2f02522c3c329f9290604c80288e130d3c38449ffa3ae02948f549a9889a4a14a268ad90e891a1e0ba8185005113d60cf9708857313d435182b90d0d093e62780d5168d0936126824f0f99268e90894be869b106c20c8a4284d709ac014400b869a002a27ec72d09fa540a4c5c5dd29e91dfe3bf951e90bf1aa484c477f8efe217a4c2c5eb1a85258e2e6855c90f35e3cbfb43a187421f64217887892330fac160963092271094ace817911d71d6411448e3877a0d1c47140ebabd61aa407548c78d6a3df2446c3bd0a0d222ea2f82fa911345f48ce84c91e4d218692e93272fe520d60658a4090433be489484c9227d20663548ad087eb10f41fa4659959e1d3432c4803900603340658a429007267406a89a2824b032c07881248f9f18ec34a861927a1008620a80208cb31964567478d829605c232cc7470cb11cee10784270151196632c873b15ba2b0c207872d10d21f8494d8a9f275a10c453494a90eda26d44288a8c8f0f09848db473b81f62aea32ccad10cb21cec07d8ac11496537c441885d150647043c38a5f295256145498ac7157d1e1e8e092592a862a4a3b3c7d91c4d196632c8ac3157210b49d646598cb21cee07d873a8cb319643b380fb14951d9e55d94df10d21f8430a929b1c4252a454b473b93525c4c52546598cb2297c07d8a688cb3196455c8aad0cb710fc9d6465995a2) (q (ReplayFast.packedGroup 6 0x47045638a6891631d24458899f08820d3c4da8789103a5cec56b87fb1d26056c72d85d31339267e45885d7134e471440e92270bf122c64cf820d14d1063eb06818f05c60e220b8c81d103e4714a4a878b046657ec4588a55035606a40b84ad7935e5c5456b49b5a38a5254b3a89b49c2b38544d64ab39566298a782c43b0bae17dc16b881d035a47045638ab8934f57ac87889a698574a645bd4b5ba5322dd2556c8ad004e5a4455d4a838b122b2a52fca5f2bd62ab2524ce55150503ae52a80eb14912ace559970f15ad2b6e0138acc924f22b40918c2b011a2efc4938adb1d8e0ce48de84471e0a176c96b8059103e5bd45ad4adb804e01643a48ada924f22b40918c2b011a2efc2ed89270d360634287805925ae207c8e58e5518ce537c223908b162a46f409d953a924f176c0138e55151122a620b82b50876082c909885d10ca219c3e687b9236a0d14a58892723f10e0e2ec94f485ab4a6420c82d4811b22b48658c2b21ba0e0c0468339005e023421d85db0bde143c96b881d20964714119819f115208121c1c02f125218142ed805925ae207c3c58382a1bb1d246154791a396537c3c850cb985622b409190cb0e92016457a841b1ee26272865c02f1e0a181449450c98ba6271c51d90a18d52106c84c49298d3617bc2878928a07b473494c4a41813e2902816c79304091d964eb876516f13e5e4ee8af52b9e2e024bbc2b512ee4a6216ac85d10ca1f343dc83452cee0b5214cd23705313c167078ec6832f106c0cb4e79856a549a615cc2b115a048c73c843b1e0a4eb42ed8e4116893c1621d85db275a063455f850f1c1e54ec6fc8c4d0182342415a84192ac2142429e971a9cf35a445d74a65804e299227ac0a509e930ae4569691115a048c6158baa9907601438f4c2b805e30ac30285db1c822d02615c5db011a174c72a89f489eb217443391c5236a08cc27a8e5a9647106442f4a9f8bb62a7a586c87f02312afe0138abe9417146c4eb4a018a362762456cc6f0f1b2c340918e791e0a22b450585d9171610fc3c68e0f06722c84b7a8797103e233415885f9033e03c42858201040a050c44f809901b21a623c6cb8b141622b420e8ec70f1a09c4b87971314011e36763970f083a30ac641878d16460d3ca694c83a6ea18e463e4c2bae1e10fc2c48c2a941722b45c985db141639045934a0b9c1e18e47638a0b190530ae16b8daf033e1bac0118c7a915b22b481e8c2a913f232c052815b113e0812615c5db164206047cb8e5518553e5e28785db0bf220748e292cc915b2dc45c9841911593c163a48e789d13146c2374a0bae1e06b47cb8a0a9cf3048c5c58c8519ab103c9014bb99bfa117a527d5b32bd524562ed891492ab0d3c21281812a7634cc6ef486d82c200b23c6cb272e1e2c7231cd1f50b6a0604107841d08820d3cb0782e121bd18b602f878d23f1150e1e78bd688df06b43ca41e18c5a22fa0acc6391405048e237812303c2150c637815911be1a1464284450e9246f419c8b21192a308c63d97b51931150e237812303c231bc6429331031a1d2473c854310da5c4c50598c5140121b65dc8b2083c32c34091d02d03c2332c782886d024607844aa8c310d52007415a887319aa1ef4654950f17c925560f0802f004e143c44a958f155521b60f08a111d1221b40f0846f149e32cc20f965f268e06c422985ed1f12500c390821103f25cb42028d6f12a9293e0f08a4e86ef0ddc1024e8983c22844816886d1e0a4cc40f0818d0bae1d5c28d8e892aee083461c502d8e923c160f0846f196521b60f0846f13de21b2744c11916152a3eabc8c3093df1d24659486d83c221b47638aa51d1220748e089ef149f146cc2f8cca93df007450b437786ee4fa24d2d2af28163b82436c1e108de32cc19e9043004e26945558217148d07860f08a4f13de2a3a238c47110da58425fac687040d2a3e0f0874917ea11bc0f08a4f144a108c5478227120606342eb851b31d62d02547c903031a2a3c5a08d012dea207cb9d4bf583c21d2452781e108de240c5fa818c949f07842378749149d36b628a988c97eb175c54fca25023231220f0c1e1153e355c5fa8445237a0ce40ac8f04982321943dc8dd897eb10f42ec8d35033e11148de88df06724cc40ac893f205a1cdc608887110e61d7c3de8dad21422fd269ac445237a4fa407e8101026234d2850cc0f2a1e315a816c159088a46f419c88df205a1bbc59c8c3d29c62fca5facb3b187e538c5fa502d888a46f419c933102b23046608902d29c63162848c5891a012a7e23781e1153e424402c8a37266206342eb8958a1371624abc509188de341c1068a24953f2a7c5dc8b53177208344e24e79888a0cf48de4bb9a3ea0604a9d8a8f0b5e2ee4b6b4a9f96820604ace85af084a2a3cb3183f12ce122d673c8a2483c311bc54f81e1116a2d4c52788b5088a10742348339205b10f45888b011f7b1aa420c9536916b293c0138ad1004e111445a801d10de382e8e58d55a5322a120f0ca9f03c1293e0138aba83c3009c02c81e09033162452741e18bde29544da93d70a3620640f085d713fe17ca40cc51b10461d8440c86be83c300bc0f04a9f953e11bc0138d549ab3395c5564d5595a22aec222841d08d229d419c94e315093086ac28d02953f009c568922730bd27fe2c8858915ad224e20b854a88df) (ReplayFast.packedGroup 6 0x13d4a828d0089eb039c2c4859509ea2264a828d0289eb176c90995050f3e33f421b84f4909f08e43b2952105fe0ac651885db032e221c51b8951110a0ac446680cf10d91d963a495051a0216242ca8cfd106a340a11cc765162208e448a82390eca2c4449b884f0e923122427c35b01ce07742ed841b0a3617e440e881f238a1e2c8e58e5b2782150448b8c63119a18b41584765925e08e60848b79022e1d9408495cf109e08e47cb48998e16366a427caef0b1216540c68aeb106b0d4c38188350b911d960848764906b59ec312402d919a00b41584779a4660a5c33584f0832348cc0c882968e770d3c9b482150d0d1c06039974287ab176c7b84215842a1de2084c109128a20d20ced0b5036e06c423b85bb11720414227809f0c7a213c1ea41098e76113c07388352cbe267ca01810702121a1c1c4819d1132521438f87010e7a5bac1a18328913320d444c940291e30d0cb98489981ce041c0848bf4906b1cec6ab482b86fe4eda409c71f02e2123239dd521125109c62cc820681cf09c41ad80eb106a0cd4a0088f104e20d6c0758835066a009c0738813005e143c44a85f9103e20ac785873b0c321aacaa2482ba39600bc44c9603105524c60d6850f0f2923c6138835b0ffa03aa44cd6f514a120d6138835b01d617bc3fe88350c0650042df874f2dfa0c64549483586b603ac13887fd1d8e175c01380e7244e17e440e881f238a472cb018a5e9057297c52596f50f2d204e138835b01d61ff46ab4801a5322a2218bc9ff131d09c60738271004e0c5c2eb8a5b149109c63a4827127ae039c18b85d710020d6c0758443004e2674b878813069e525442348138bae39545404801804e395452c427181ce009c3a4802f30662004138850f0dc1200651f880114b11efeb7e874e8f3f4a64434879f19b5152e08c8a1a873710c4ad9982a869b03ec587427181ce1d24c19841d069a0e6c5448a432e1e09c4540439b86b603ac22180e72532046442e91cb0a9647148e087bf119a39ec956856b066e0e6c55a48039cde30f2393cb572e1e2cea2b0cddd2e5113ee94c8a80862f009c0178a65151209b62ed8e54847b175c49841cba4665bac0c8c6750b05063e6e3838481cf17bc1ad80eb089e072c37387270422180c017802704da0cd491380e702120c5c2928aad031e58347458260831f06445358f41106a2682073c35b01d6072c393826d0dce063c393835b01d6072c13683351d8e175c0139227005e0844301844f0bde500c11e91d50bf2149414597cb2c3616f440e80e723f64704750889914d6269a136c02f0bde13ec13687fd0e9d13ee10886030dce200c27d4191a5c60644145804d048216e42b048038212041c40191ef1bc5200e21182bb302e56ac40144fb8422180c27d480388460aec227821109f6041c08486171b6a0d446e396d88e4f1c9c1ad80eb128a0d6c07587270bde29a2276c5d92199072e0e5835b01d6200c19a84ec9007009c913802f112a072c108835b01d61c9c21186030ffa3b1c2fc881d105247043f088030e42204a401c9ed081e362452a845e8dc3009c3704727804e489c017889511dd1b86c468a8c83970d6c07581cb09da113c10882bb0846589c08288f11a6e037c301802f04da0c9c33886af0e4a5a64b3f8899182d13b6013802f09d913ee15d8ac48397009c913802f0bde072c294818d13c244da0e5c027244e00bc1ad80eb0bde072c08381090a4a1b849e78dbd0e4e378c97184fb10063d3a393d8312b051b86013802f06b603ac0e588950212489c3708a630daa17e440f91cb0e4d1b862f7835b01d6072c2928109005e1b8441595829163496c9ce482ba8be4baa370c027005e0d6c07581cb112a17bc2928109244e1b942fc881f23961b84415852508464bdcac1482b804e3552370c2bb0d3644ea0e5c35b01d6113c0e586e11b0a029a370c027005e392c276c8951369072e0139227005e0d6c075844f0bde22c429286e110560c9c98281cb09d9266e24684ea89db17bc2928027244e13b4a2f913914e920ae15d82c1158620ac074945f1c9e13b44d093051dc11b8637286e13062266c193930509d5266e15d82c1058609d40748db11c9e44e44d048b1804e489c017835b01d6113c2f7852511622ae4b99832d1c9e1a7c51989af0b12266a458c027005e17bc1ad80eb112a149491382111162180c4da48b1801a113cb9882bb116244ea6acc4b9231d30363708d9495af4b143144ac5889e5cd411e4ac387f20fac5594ab987f20fac7514ab3b00a590a556ca63014d267e37286e10e2e267a534d5210e9d298ebe48c0c94ab10b455c4a2d9502395c54649ed9ab22b0a4f0c5890b1e2b121eac3d52e61105e20b91f88e7f4c1439f832a936b009c28788ef8bf2382c40f48138bda113c10891d510264d1c0838311145a23ba4d3c9e11cae27b24cfc6252c211cfe1939219242e19bc39f48b18d1a5d1240cc3350576108cad5471590560c9a238c07b08e109a6336822282e3184c307871481d7048c4568927155a009c3a485d7116203ac220834f134e09a429c899f087605c42eb92d684d309a420e89b50f7e14ecc718818936b29544ff891484d3175c5348a3f14c609a456349a781d63a4c1b08059133b175c4ff8ed9151903ae2eb899d133e3904075499f80b229a24ced3d715665cec2c4881d1e0a))) (q (ReplayFast.packedGroup 6 0xd6c02f878d02120ad407396c904b208ea0b5cf911759047e07b835b00be1e34084800b124e175c09185f710521f845268baa81ef0424005835b00be249c091878d01ce1d2449f80f70b122f2461586a9087a106435e410980160d6c02f89270bae048c084874914b62dda084c00b06b6017c0918b8100160d6c02f892702461e34073893f16f6162429d400b86b6039c0058181084a017c3c6843b0416042415a953b01820b52084c16b00160d6c073805f124e065c2c78589021237e4c0e80a518a504261ad805f124e162400585650f1a047c7498108823f087c08f89f8832f065c1ad805f0f1a10ec49382d7033e06b447e8c3c832f002c1ad805f124e039c0e281971bf22554158419786b6017c49381c50b1205ac00585650f1a07dc7498197023e27f4b8789f283ef08e410f91c713f107160b5835b01ce002c0c0842500be1e3421d97ed05ae067c0e2953b1bbe035c06e826e838b27f445089f482d70d6c073800b0302017c3c687493132030438489770a9503de2eb8ed880170d6c02f878d0876039c493862d00161c442c480f7127e61645a140f786b6017c49385890f1a039c2eb841b087607740e2921280171d24316835b00be1e3449380e703ba1c9c2b0838f001603dcb488b4081ef0d6c02f89270b121e3407381dd083607dc073893f1a01002e2eb85f7103e20a48e587e1149a60fc2eb85f7103e472c3c5881d08760b5c0d4957101ee0ad420d947b02d6033c9e086d7001515861ad805f124e1e3431687270e6a162407381dd0be2106c49f856103ef293490281f68e6b10ec2eb82d70bee06b441487e1149a338c4498b368e4f18b41ad805f124e1c9c39a858f0b1210741ad80e7069e534c02f878d087643243b28b571f7a2c0a3b2c35b01ce10741a794d300be1e3421d89270bae21ac44f8d1c8e6b11041a7841d06b61e3421d80e7124e175cbf682d70bee067c40e881f004622fca4a873531c6272239acc4121a11c9e1ad805f124e1c442c4862d01ce1e3449f841d11521c9a388c35b00be249c2eb85f7103e5314316c35b00be1e3421d80e7124e175c2b2862d0e2223f40cf82d7046647143ec874925021cd2388c62d0e22355a39ac93f043d1c461a7835b01ce017c4938565083a534c3888d712e7608e44358b128e23110420e834f103a207ca4a98e3163118b62a5835b00be1e3421d892701ce1d24316893f0b12159410f8a4f187d18b621d85d705ae17dc0d688291d0a30ea2a5c35b00be249c3c680e7127e10ec2b282b10e22152a2f8c35b00be249c073893f0e4d158639a8cdc8563159415882388a9714ec622416b883605aa282c119136d071642e8867238a46d40e244f58a2a2d2a0fbc4310bb638940b58e76838b08cc0b5d1c5041608d4126862c8213176c28785f9031a207441491c50fc257ac401818d2bd6176c2a581f680bf039c49f810902d6039c02f864b038a181428285612a0217c427a823d0bed17c66ee98588ac32dec5be85890bae0b62282c05f01ce07143029521021205ac5bb8bad175e5404b9d41c58a0a04240b580e700be192c0c085f1038a06342eb85612e7628042fc4561903e20a48e587e12e5210b45ad41c58212039c02f818102d6192c28285f10d5a143c2b087db0fbe472c3ff85f90bb207122f8c9cd16ea146c21680fb252e2e043568b7c8a0b04240b580e700be192c0c084250eca47d43a498990b6216bc060827528de081c100932900ae1e8c34f87690f3e540496b85f10a091e7e34d90948ed327345ba8b810a3648723b2cb77161a274a39ac4372e1e06b44958d0c8e235c3c0d6823905ad05ae66a816a8c970604212820f069e112456b950682d7039c02f8181084a05aca9d80d701ba59c4137cdbd0132081a0b5c0e700be176c0c0816b0e921ab40c6826f0c961c442c48119144d192e4fa8e89187509be228872103021094107834f0ed2541c3258c0c82d7039c02f81090bb609bc0c6816b04ea5404b9d85f90a36289a0b5c05f031a0424073827518a2087c21f8daf2e1e0b5c375816b187509d60c09899123a606438481db1a9509be54f80e700be09bc0c084250bde47d4c4c84431a9616c42d7946f040e067c02b83f926520104198869f1faa485c287852504ea1e5470e8bfa8e23176c2fb834d903a4714af58cda85631624b878c3e8473318c2c48c66843f312c2c48c4c832f602c628416b833e50ca0b0cdb10e3d017e02f816102122de20b0c2b100be08e40b089bb163254841a641618562017c0b0873501f6318a0b0c41b0562176c02f823905fe1d94a908c511222312c3888885032e087c0b581608ecb08e402f89f682c3058401641f783ee3132158c05f1622017c1588c570e6b10c420d85db17710ac602f8239122a0ac4a908c4b0b1216546268835188d0ac63a489f480bf042415887650472275ca908bab1db2039c2eb8bbf11320bc45d2400b8bb617dc40f881d04160b5cab887350f9a017c00546ad86a61c0c2e486ad0d561894731974f0e3d1d9615885db1db10ac608482b115da0ac411c810909ea1d9461589d9179221a4a9087e1121e2eb23b2c10904720ac427a858913ae54843b29833175e37f44ad97288ecb039ca90810911323dc46fe8561175513d65de85890b2a2efc41a8bb485631d9415882390bde29a44e242b18472213c3b282ff0562) (q (ReplayFast.packedGroup 6 0x25140c685d7001632cc98e92990a750c2e28785890bae02ec2a541f787f6006c1aa830b03ee1d5c680843311c10fee1858d2286ab0d54288830b1eb2002c6628415117a13b42fc435583ee0c2c00d8f59031a27e494c885d23820b1c53f430b83ee0c2c1aa8475031a006cabf957d07ce58bc2d89585266236dc09185d926421bac1fd873688eb1624741812286ab0c2c0fb8f59031a16242ec83551d0211d2163d1e903720b1c2d7817f2f5a089223ac01b0bb2002c2f785110be6207c41191cb0ec211d4210926b0a4a1a6c81186c322c60aa45f2447580164c7423a9299185d11d62ec8433253d0d5629585890a96544ca8d885d02b6470472b882f14350c2e0fb835506164cc47ac8a2b18a25544646430b83ee0c2c0c6435583ee002c3ba8355031a55f47ac842b0246117c40487da86ab07dc185c5890bae264405d830a858f47a40dc898083ef006c12a82c718ae347c00d82c703ee348c94c86fb10b90b1e00d80c904aa13b41638c590246162474042c780360324091825509da0d5416384911a4d0d5600d858904aa13b476c42f18812327c37b8c7c858f032412a8c94843f0adc63d41f7819247a4582844b0b5e3bac1f4835511d5032623b90b5020a16bc2dd81b703621d644138c890051006e06481f70e220324005801b043e500a00dc01b031a175c0fb80c90036597c16382f1012211d461f42f182322c4a163c9f905e228720fbc1f70192500c005821fa662114c381824708524c84163965f0a4d07de064801b03ee087c0c685d72e76207c3c5974b0e92158210fc0c90e922d040fbc1f70192006c0c685d70b125cec40f878b043e5d2c20695790a77002cb2f8c2d085a483a10fc01b031a5cec41487e1043e0f4c6cb80c8843f006c0c6973b10521f84064800b16165ca4216965f165107de064801b001628ccb9d881f0f1607dc3a489aa83ef006c519973b10521f8440f91cb0f16032400581f72e9627c4834965f141907dea8989be819317c4998821f03ee14ec69180c91a0117c610f81f70a7613b40488c568193032462b453b83ee006c518421f969a07de00d81f70a76087c2ec85f12e961e2c40f973b0bf206349988ed08be3087c2f8800b266232ca2f8c00b1422331c2ec800b0b122a3a2b0c00b031a283c84d8c2e843f087c9988d06843f002c10f878b103e5cec0c6453b83ee006c29d85d90ac25d2c0b6878b1192207c1e492b90bf11586005854b019230c229dc00b043e0c2c3c587db11223052185c00b1995087eba58a172ade30e20fbc30b043e048c00d8a9116824cc40fb430b843e13ec091840900362a44185929f08be16243ec8b4f16422c4495b87bb2b320ad4b5b44fb885e10cc593430b938a2a442049849241d087e00d800b165a3d6427681f78a763a0203fcb491cae2cda00dc01b00fe07dc22b871083ef07dc03f801b1a022514091965f043e450462b421f984a087c63e41f7969a01fe00d894502465de400d940301e22514091965f06162c8200dc07f0036034e22584fa803707dc03f801b01a64cc468f801b03ee348cc628ce881a7158468081231a46034c1de8ce881a755f41f881bb2afe23240ad954d01a607fa2b0c1231a0208242278d2d19e2317c4718c9a889f348c67482399cae46e41e941f780362d3203fc01b0016113c7ac819d08ee42d408288b909da16f40cf81b7036201fc0fb8337198a051409f850b018217e4918898683ef13b40058cc5047233c462f8d0912ce07da11cc2111a02002c11c85610bf2142c2f881408ac3207440f91c10f16395cc0880d5187d08e66318cf5043f10b40fbc3bd24d901fe5978b5716762d541a392ed077e2c0a00dc01b02465de403f40d3813e307203fc01b00fe4cc45a7850f0d7901fe00d807f169e561410f407f8036002cb9d881d103e20a48e0878b0fc201fcac080f1047101fe2b281f7239e2abc5268b2680373d640ce810509da158400d80d3066e1bd40a2974b0a1655d200dc5611eb213b445c807f00361b5cba5878b0fb60f4c675401bae76006c40f8433085a1fca00dc40d00351586005862d1eb222e4005856116591c463a48d008e130ad421a878e8df7470472b8ce88def0ef45ec46f5a6621b5e0058cc681a7034c0b682d481a7162499884ed0016048c0ce90b5020a22e419b819f028a142c06986fb1951034e0059561187101fe0698d070dea308400586d7189236dc66d807f19091bd67ac8d028daf048c7ac8cb681a7002c659816d0a5616242eb82090dae312406994aa8daf17cc40f8c490f1652aa35eca9116a616247bb85f28c5b1114108819d08ee42d408283370b7a06dc0d8813f0be31bd41034561969e1624548850f0be6207441491c10fc207dc8e78b3f16920ef42168e528a97002c508453b8b12063227dc1b9040a3bac04f835518a912461fd94be86172c44a89885d0f762ce421a8e7916010b562c4849085630f2458042758bae340a137c5d7169d08e65a98d1110e61ef4590830b1621087e5a08123081261245a98d1110ee1f8422d83c9077a2bf20b5c02f004e207c8e5816b100107de37b8b14838b423cc1d924501d9065e0c2818f8146081a0b5c81d103e47048e592991459047e40e881f2382472c72b84fa8213063cb8c40f78832474202fc56504e9002e005835b00be249c091878d021203dc08f858902d6) (ReplayFast.packedGroup 6 0x1e2c3c8921f02bd07d657097131399057e47c8b0a82530a6409485db02be0294048800b03ea211c8e288cd033e08120fac8f91871057e34d85ef0a1e147c845412980362de4048c26d0036024429d8439003a4dd41fd4091853210e400e93750036002c11883a3014a1c34465820502ee12140af8411012217640948ebb03ea4c62242c3371cd605142858f7131190e8e1d184852f4e0cdc04885d91b5a2baca718b88890b61046d68b6687472e845cc85d91b590dbe3b891dd005104a60948b5e81232bd45c983dd16dd0076048801d18ad0466bbc8b188123046400e80910bb6002c4fb851b0d79046600e809102320dbc2ed848508721084a9e841529ea308a1b7c01d08721d2462e4119803a024408c9779162104662ed800b1c822c2a048c511003b007400d809108721d2443d8118803b024400e8a3086c74f742c1409186c6176c048801d023210e42a58421001649ac28789e70bde0dba1b1c01d0122006c21c83a306c6146c210800b0bde49ac29286f520450d8e36d951310c61f041b189cb02b63b5c2bb4091812224bc005801d14225de44e2409181220a663a484388123002c00d8439003a145404897790532141228ac9b72ef227421b1c4191396096c2d582a481232b9404885d90e922e8214cc5d90bb63e5a118d4972816081a0dad02d040d00d6052902d1195007600d8439006a1d2400e887b084254f42ca84110dee1454691401d8f3e162401a8439036a232c0bf8173014a1a6c210953d0e92002c118801d06c61bec6b6936101ae48b42d885af05322094591986917ad1bee3cf8035087206d42c48749084254f4118801d06c61044a53909886c7082c2088439119605fc0b980a50d361084a9e874900164a6442e83631ada4d8406b922d0b6216bc14c882530d22fec5ee84370f410d8e21c87491a4d007621c80350e921084a9e801b253221748e08bc3003a2e2a118c0a5040a067c00d800b115a08c44998cca846322b45d08419070506d600d8439006a1d24005879f084254f40da887b0d36165420882310dee0d8c28acb2319250d8e10585150822327c94c82b5087621a43ea903d059608ec1b184c722da53448a946f790f62f24a7a8b8c8b2b002c66888ad0a1e563a0dac595036a08c611884178bb623e2118cbbb00b22e220dac8ad00b2330a01ac1b50dee1c4421c81170e922d3401a88cb02b660b420b4035882208c468e9299110a2c8c01a89508463176c6d641b58f3e1bdc11887110872002c3a487090df6232cadd815b033e06d40cd80492ef202943939299164621748e2959f01e204fc19b8b208e4f2cfc3d78b088df71654bbc8b4a8def006c5de87112a6a006c11887110f3e2bbc2ca870915d6232c573815b0f5a0efc56f42318df61c44208879f0036002c42197790bb608c437b8dad1a351bde2c78d12846302942ed86f7119608140ad819f0366066c02491f90f121e2c8e2881f046217e40788e348df710e43a4801b0e221e7c94c885d238210e40058727178a2f242c78ac70df62e3405288cb066e525c5b5869b08e51c9ea9a8af10b122bba388c01b00162e6c59685db253236b443391b5082e056c4658cbc8e134d8495b9843014a493a094c6a902511bee5759779176d1bde46580a52fc608140a781da8deb096c5b444398dea10e462446f58872006c287887f311910e666a84388d7b17e435e881e8daf060ca59937d009a035c6f98d7911fd17de2eb8a230b1e17da35ed1cb1862544c62b462d911e5cea306cba117922b8c5b7460b9c062e2a2f8c43f087632322b0c1b30c1912665d0801d115910e600d8b790932002c00d8439173514eeae789d682bf2b944418b72806b00d40af885d238a082c016c43f049a00b2101c1bd0405144600d8b78892347148e0860b119912160058c3088eb0f2449d443991222da21fdc01b15d90e8e00d800b17350d56be9844906be00a2185c1b92ddd006e00d8928833b0a44242401b833a4d1ca0180fd0c7a027c00d84530bda3e2436f419d86aa067400d81f701a633e42ec830b07f50d561aa830b0bae067406983a307f7048c20a94f518f50e8e4418c4486ab067400d877b01a62cfc842905710b9067600d81f7033a0c2c091877b169e0d542ec8415074653d461343a38872176494c885d2382529c39c43558412319c3848ca2861717bc185874e833b067409184153192067400d877b16a6317406a8977193106760ce835481a722e406941f793ca07da0cec3fb068e395c43887c510de1e2c3778439003611dc85a8105019206742dd819f036e20541d183bf0616081c36f815b058202fc0608aff082608621fdce5710ee1f8421c800b02460c2c618972919650d5662e80c916a60c2c1ef8d0686170cdc4b841f78a5a252a00dc35503ee240c00d830b2cbe06342eb87490a1e33a46808415085a623490789f886ab0c2c0058cc48037006c0fb93470362500c60e817f13790c2e18581f72cbe240c3a48355031a0fec2c485d708ea22d42078e05253d11d62c485d7120a308a1fdc1f706aa1d24b2f830b0246289450297b714350d560fb87490616048cb2f890306aa32544bd8d0286ab006c0fb93470362500c60e809f08a617b47c487590e920c2c09185d70b1202ec285833b028d0c2e0fb8903128a06342c485d70a1e17cc40f91cb061602ec0fb87491206)))) (q (q (ReplayFast.packedGroup 6 0x246b8784270742036c0c18a190ac20984101877100de17dc059881c80b300747c9983300b203ac96b881d23820854048820d1785085600e88f909310166075801d13ba01644e740eb842a02442e9809100b203aa094c01d1aad03ae07381290bb60074c4e841b081e27249ba80ea825304a404880e70bb609aca5f86a910de21d47ea87ff033e5cecb7a8d4b138d09ae00e8a3b003a04a4048843b0b120b5c0d68a2101ce002c2ed82d9122a03ac31c89c8842b176c10a85d304d508562ed821504d723e445642158bb601640b6c01d11f2285a075c01d1456016450140bb884e0984903401d8176039c075800b0e9200742a940eb81d602ec00580e702da267c20b416d8e4203ac05d800b08a259fc07380c70e92007476385d7042a05b45d542159da217e20b6c01d069a3b1a063c423042a1cec1a790df26d209aa05dc02f02da11c421c801b017628440638c3088733b1c4c6816d88e227ba075c02f004e11c409180eb087222b40b6801b1d8e175c217840f14164a5221cccd501d711c43a48439011a03ac65944398e9211c40918bab08e222b42e9843888e300bc7c98881031910e63a48a24885b18b4513430b81e257e20fcd347036217b47c4940304221c840fc972d080a35bc48f830a882f59e43a843d59c462ffa1d0c5d12e910e3603681d2862f4c5ca4b8224847b109c10782e305c209dc1118613312905ae6bc954f0051047e5878b2b04b62bfa07bcc3b17de096c65340c983664f8205dc00b154900be0178749017500be046823d011a039c01380bb005e176c07b833708860324555893125ae2a84bad881c81ef0234073802701922aac02c88ac8193105c01740bb811a009c55d8cd5005f02340138a6101760234073802f004e225418b833701ee10e406485f9071a207cb7a8a46817702340138a61011a039c0138aa502d60c5c23b85af27da17544a2808d004e10e440386e10bf2047c0b480ba862f0234013816d005e225447c416b811a039c017802702d62a8c5238aa7081a5a1a0b5c08d02d6220429d416b811a00bc013816b112a10e449685f882d700bc4408a508177009c21c802f15962b342c480ba81930234017816b08ee42d406485af186a0a2c9f5800b25f505ae046802702da1d240468027087200bc44a842129922e0c0b585f3062e10541d094f515350e8620a80270b1253d454c438d811a00bc01390b9159a009c21c802f112a2a0c05dc0bb2ac22a1a07bc969011a009c07b9521154903de23b85af0b7242d4082808d005e17bc1ad8f0904ea03dc145961b01da2ea409f851f09c6156a07bc08d004e09d421c94c907d6188c34f80f7004e2a1213ac379186908f60178ada82db03ac0918a5c811b006c00e83390e92107cbb983d51c82023200ec50f011a212400e40a99a0e11bca9f401d847a2eac054823d00360074287816d1aae240c13a842c87071aa4683416d82da355a11ec01b01520cd4238801b066a08f4052838328064d1c481907901fa040416a958300a2232a1c1c0d30036023419a984930ee056c1c184ed0a1e608211ec01b003a023419a85ef0a3e143c11e838d1206597c1d0438d80360cd404680d30a226124abf98770262056c1c1423d80360cd40fb851102db500c81780fd02021b7a054c01b02da1d745d5808d081a006c0b6875d09ea2ef4bbc989d173637144a883d5047a108c35680c1071a02a227ac40d0a1e580cc4e88670b4e0f5411e91b509fe17248d8847b0c3e61ba0b6cd5702da2eac238d691171505b600d801d28064d1c481965f109603c407e810108e206c431e83e5013e051c0b682750a161b7c216c595017634020b6c09f028e00ac0b643a1874210bc27a85f90bae5de468f43a18b56207c27a878b085a5d2c63e416d811a142c00d801d082607742f7851f0956163c44b842f30ee413481890491d7e175c0b6805b0eaa522c1d08cea8b1f163c2d5c5f90bae32522cad0911a05163e046881f0f1646c40ad88ca8a231ad484698b7294e163c84344359b6e323421a8ce289eb104c40f91e1105111be3548c84870706ec0ff42d58c7a3532147c73d18e109be2049514811b09bc00d808d0672383c4a783f30a210236046835b003609bc20f83392ee61d2414782d50bb61054a7a8b5285ab2bd47d38382851f0a3c590408d803609bc1bc8b2d1672006c137841f051e007419c874908d20fc4576808d06f2534c35a88ad05aa0294102952b2726210c7c342d589ea176c45682d508de04a216ad58f16690a3e00d87a904df006c13788f71c1e0a3c16a85db21510b565cb887f11f10a3e66a826f00360384213822302b6339c47b831f051e5a4400d924705a90a3eb4888ac84df2d042ca826f08120a3a137c595081216ac576890304de62722caccd50b2916ae07d8b528b2b006c00e8aec85ab2e34a8986db05aa218c5c787c126c20adc5c24577877a53f22a5d60310d21f841e98b388a7700bc55f437388260dca28ad46111150f5e2ee83d688f3339c23c451186721e6a282c4351cf10b866e382e0819303244794485a44e196221cc50f0cb10fee21885f08747383c4aa429981be2062046c565011909b645c88de83eb176c6b1415f915a31d2075c35b01d504a61ad892681230d6c3c6402783ba009a00ec75d0245006e00d8091087200749ba8129001607d42ed92d7103e) (q (ReplayFast.packedGroup 6 0xa2442c93688187002c66480c303524dd41638749042e087c168825b2e410b460058bf91236307a10fc00b082a310c6308c690db6087a163c01d0f5206a2061c01d035210849ba87a924d6085c3a482c705a2030c12d81ab8d3640a2061c00b082a4dd45b68c19183e241c2ef9513087e21744329099238a47043dc86a50d421cdc37680c3035603ccacf42d180161ea462d42178016108451c89eb13f6096c20886db2a260a94431886507c61f043dc83712a5e0b420d4c21700b20b4c00e82d700c60b64005978d03510b66005841518860ef448042d780165762169c21700b2002c6fb8a1e859b5ac4ba9839e842f007416380590e9e0fd438297d3042e04a4b01826f801621a43f08e6f18b5085e005842704c20e845e084150862117c00582170fb506a606689232531007600e81a92aae31bc0d4874d03520b342ee826f278a142cac7426f84de0b340d49557003a0b4c8e38b9a85a7555c65942cd83521d1caab801d199509be0d49557003a284210fcf390e5506a6005801d005e001c07541638016001a017c00b19910076017801d298e1d6c0b181a90e8e09bc0c182f1190d06a60b1801d005e1d6ca6386db0e8e544c42e886323821f04137815b043e31e472b8c8c82c7007401794c70aca058c0d482cd04de060c22742cd83521594017801d02c6531ca8997b710ba47045638cee8353007401781a90aca058c3ad8c490d6a0cfc34d95511d22451a15bd0d9048209e61f3962e84df173c2f39303061a118a0d4c02f03520076005801d192d09ae0058d2084bf002c62d401d805e007422b874f2cbe4d1ca01819f01e2053410183d30fb21f0c40a86eb2c221a7c49c414d801610bc20a8577143d0076005802f041a1d3c9ba801d029a024472b886f042f472cbd5414d801633ec0a68cf2803b06e400e420d80161d246824203801633b20d4d3c5050a46dc06d8523003206dc3b8820482c74d1c0d8845328061c842e785e7041e5984b0e95630c4104a60058bc0805f04a4017845706b6058c0c181a92606491c060833f04062dc410396030d36010413c89228407060c98180c10e8e491c94d8dc31f2a1f643ed91c1059a2b1c5c041a98016060c22b84152c9e2e44923956316fe0cfc06082b52e361dfc1b48d8d0595058e0948b8b005e04a40b18747199a10541ad898b0c19058e005964f178e1b6cbdf88ce825304a40178457082a058c3a39247067e4134218845f0fb2471424887072bf5058e0058c97025200bc0b1924708ae0cfc0c193030182105410187470862082c8268f9508be1f643ed8491059a27f20b1c5df082a43cc0754129882a00bc09482030862117c3ed91cb2a26324a094ca050252058c518951310ba470401784310bbe06a43bb820b297e29f44fe41a9aa26218c3e0885d23821b6c29585cf0bbe1054213828512f2118c00b801902b6546c15b858b03520dbc71941a9913a28ba094c00b005e28e45049513025221a20b1c00b0e8e28d2091c00b024500ee00580f5192d00be01d874d190a00ec3a6802f007610543a3898b176500be01d874d005e00ec3a397151a0d00be01d802f13a6273c9ba874b13b205344ee402f807600bc3a68a02805f177c01d874d00761054a7a802e8077002c01d8bb117224dd43a48bc7179e0536a8985dd134500ee005820d082a0d6c10b8c8b26ea1d2464e8ca52a2621748e08e571cf63204375960f00760cf2061c415018614ac169971107c6097c0d48163029900ee005844106be4dd421088ab17b6579433d867919220dbc38f82bd01b650dc01d42178016085c9ba8d04842f002c10680f50bbe105402c874904d6544c42e91c52d62085ca7a8cfa84d7002ca7a8d2e842f002c2208749087603d42ef84150a561b6ca89885d10c647148e087bb0f8208dc0cf83050402056ca8d94bd06e215ac73d8c1f042b0aa4af2420d801610545148a0913b64dd42ef8749147228f436d94b5297d080e2ef90f282db002c64b41298fc209bc4f541239a86310a075c00b1469039ea3c98268123002c694408d9a0e1d1c02cc00b1a0900be3a38a2a804f0efc6ad401da3d216bc1bb922c80370f9c120400b8036002c02c87fd0251006e017801d0036085c075401b803611c40488026803b006c2388091003a285c59a8aab2b9e30e4763859101cd006e04685d71c8211c4094801b083e016419981232ee602444df88e915c9048e04685d708e2024400e8a1712b22cd2075c4711421009e0138a46805b471401640e79d8e63a46b84091804e03ac2ec81230122045c24285f9103e472cb0180e7024603ac2ec8091022e121447740e78246024408b848501d6039c02c816d15460ccc6dc904314b905b645b80eb81d6048e048816d0406146c091808d0bae016400d8063003a17e440e91c10f5260e2091c0590036018c0918baa82db02440b6801b00b200742f7851b1b721d3a101c98d011905b605a801b00b200740b681231a0d05b6046801b00b21ea400e8e8919c5048e199960e812300bc4d6808d02460164107801b00c61ea404880fb141e274c301970f1431048e02c801b0f5202440468063041e007450b89dd0c0628840d689910f29024604880fb0245024609180590036018c046842d0122274a091c35b011a175c0b6408d80360234763405980b211c40914059805e0162075c01d15a1) (ReplayFast.packedGroup 6 0xb4ea7e83c918290b1e66582c717862234218960310ba5ce48e283c92bf642cc5fd42c7999633341ae8a072e7109be1378285958e3fa2137d60510dd052e206889d022e052c1e48bf324b21e24ba58c0e83530cd42248561115e06a4144800f04dd09e613c80d3050a152c598428581a652a4142854b16690a162ee82850812580ca7a885d1dea2c72142cc7f163509e65768b2d0862580c43487e111ea2c02137c09f0dbd06a619a82bb1cd606a41f282f1005108f643391b510ca1ee420580d52fb208641b2892284734d8426e9842845719ec5ff422780be030c659977b10ca1ee462480cd07a9053600382270319030e003818d0186173c02f814d044f55fc13c957c829b017c05a885116f1030e02f8007031a030c481814d044e08acb414227844e04a2061c007031a08e47ac83e12b0a030a11cc05f000e063411e82392d0508f60058227179e2e7c9608bc68473002c682840f04571b54094826f0e51089e13781b780165eac664418f9f1a0f6c0c78889098a46020c7c4d12be505860058c4f2f7a32e20a6c00b2f49018e0058d1680bf009c3a68007031a009c3d497591ae622ac213820f029a119411e805f02de018c91685b10b5e05840df8d81040905866a38d6f080a0bec2be86cb289e1c7a031cd73041e036c17386cf00c5017e003818d004e1ea46b988ab2662017c6b6414d8016009c3d48007031a38fc6b987491156109c4a783f3029a14a405d80db04c235e4bd786b500c6081438d8071319e3af4648414d9ae622ac6b6814d01b65384a0a414d9156109c6b9894f1ada0fcc6bb40bba9ce505202fc1111a81009e003818d12f2017c003818d0fd2009c3a740639af200a46b68583040a127c2524027800e0634013814d00c60aec4bc84270bd211442e4852718e21604b568d79017635020a6c979084e1c2c0e083551bea036c11440c38016325c6648d212f6e33b2013c007031a009c38189790e9e017e2e79323050a005c00c8d6d0a45009e003818d173a0444003818d12f2109c6a08d790b0655cc6fa8463004e5ab40388007031a3804291834126463c1c02f40bb8576109c003818d0b924aec97086ab2bae2a5405d405f80162854504814d1451009e0bf81731c2d007628b8bfc800f00740138181000e110c8fa87fd313216bc650801d004e001c3fe805e800f002c0139557000e002c0139557003a28a43258a1f081e59344f5402781861d3401381610186007405a8b9b042e255c0bf818e82c332cc013c0c30e9a030c11587470aca009c0b08957044e23940db82d10d365dec42e91c11cae1d0c66c8cdd0b16460a113c1832ac6247411341b7818605844ab802704561d1c16881b6844f4c0c100981903b506de67f8d0d1456314428c841508fa033428441618186173c00e8027123208ac3a38161044e0d0c0db843304720274163869f05a60cac13c832885a70a5cc39861b0c1e19d41ab4239803a081c102817f02e608e42198565058e076c34f8700836f030c3a3822b003a089c0db80a305a2085e2f388d4836f159400e80c304561d1c103820502fe05cc16981b7042d0b4e0ed82398c2e430a113cd07047246ba0b0c2272ac61c341f3891d25ea23c2013c0c304561d1c00e876d02c2009c168cddd27590b1e2ee873905a21024a664027818646dc0609247003a1db411587471a0e009c20a977b10ba470472b87430a261422128c8c11da62ff211ccf3710dd05860618979248e0a1411587470aca0274102807b058e0b4c340899b0aca030c3a3822b248e25e4142809d040a01ec16382d30cf20074213807900e6173c8db801905761db410785fd02c210ac16b8251047202d45d242518c1a094467742d7803a1db468384152bca009a169c81309dd0b1e38e86e282c30cc47d492190d22485c1ac979d258a0582013ca1913c6009c4e9422b803a030c16385dd0456558c0c18201033e089c20385cf248e246422494c70686266434f82d308661ce443b87e11faa54345b442d39faa2eaa168c86f10ee472c3f0951311ea27a2115c0c3298e1d1c2e7801d0456148c168869b12320c5c1a182d32f9a4bd4afb962906090b4e22481a9064e0cb490c9217294a1ba438f83af040208140bf80aa85a30b1c2ee80c3003a112415d8285051206f4be982050dd601ac198869f0e6621bc43b91cb0fc20b4420496f885a337ec20a94cc84570b1c2ee80c3003a1124a6387470b9e159410782d112320b5c981948f02fe05cc1f4840707de0dbc9b4831706860bc493188b104560c34b1481fb076a1bac169843305b2545a169cbab1cf60b4c437430d8bfa172c36685370d921c7c33c95e485a7472ca899299189508ae9b494c724c60d0c1b7869b08920b4c18686010b7208ac19e83250d021c7c375834dafae545a192c4490aa2123416284eb064a07ec1d8433d8dfe4d12115c71d04550c362fe85cb0d9a0ed4a07830588e6279a178c449017e0c9c196868f2c150b5e06185cf003a0b4448c82c70bba1124a6387470aca083cc0c891d25c20c5c1a18999064e1cfc34f92190d22485c6a285370dd21c942e585fd05ae10cc39c82d990ee1f84bd142d78d360b5c0bf848d09d219e444d8baa85af081c7d9866706d60d948b642d38686278c85589f485a30a148db897901b600641b742c78186531c3a38217978602d468341a98892))) (q (ReplayFast.packedGroup 6 0x3b342928f7b2116047407543db88d6063400381c3039219641ed989904c24ca434d901487b7108422284690f2608a42da81c90ea603c4235818d000e1d6c107874907b61ea42b1866d0b364bec027860d26c600e475d459b845216d40e481c31d2a166a306c46b031a001c0e485630a37196427ed0631d9a07c484a43db8e921d943c981c90ea611ac0c6875b0d363d146f3908b0a260f6c28d860d0bba106429584fc8ecb11ac3ad85248cdb1d94216446b88421da4235866d045216bcb6b813529911da63b4877127d11da63b480d701ba2e0c3ad863d0ee25b5ca0185af27d6053c6b081d700f21df409d90428efb051419b86b50e721a6c88887758e6e080a3b8c769025a410a3b4c4450842088c11485af2dae090407e801502fe0a2a336c4450eb61084582846b044608a42d791e92dae090407e82650cda010c139814688d7108406e80d714da11aa3b2c4711286129a3aec4450842083c3ae96d70482055400a84050b6a4faa3aec445084216bc2de883927d51d6622282611f1217b428981170a4a1ea435a8739211916462c881632ef2169a3abc20307c60f04017475589fe069424c467d8a1e46b428c40df884610146da803d01be19f23a8c05109191d2e16c8594835314340d4474387ea09f4310473fa9be174a1b9c3bf06e51bb613b88ba8cfb0fa46dd44e58132021a26cc5d92bd61882245c4e5008e122a17ed09720ca04c402182fd213e4dac82093fb30ce4f9c7f384ab2106357c815953921450bf609880432762419433e908305fa410437684dd09b2423483a86311aa23f9c3c9873d8a023d1a376c13114f10bf633b82fc8cfb4194098806b008603c433e82a327f6029cc3390410efa3f9c0ee84ab1bfe019c84b86ed000919f632a81310e7a423439f902b0c66425c25d867c8e7f4194098806b00864fecc33946328223f9c84b84ab214e630483a473d82621cf481595b921451cf625b86550c6619f633e863300d6010c32a88312562425c7b48fe703f6053c9fc87ab20811cee26392290fc5002e005964e8e73002cbb847378016375239ac00b1ba509ce00582728e57002c55e465980161962127c00b049d1ca600588da8e4f002cc2b45a580161692124c00b04911c4600596c08e1f002cbdd47018016388237fc00b1dc51bee00596d28def002cb1b46f5801658aa376c00b1f691b860058a6e8db7002c67b46cf8016299a366c00b15151b260058c288d7b002c5c846a580162a72325c00b132d167e005859e8b47002c2d1459d8016167231cc00b1a5518b60058b3c8c47002c657462180163382309c00b19f518360058a388c07002c5e345fb80162b522fcc00b19e517de0058d0a8be7002c69745f1801631922f7c00b1a49176e0058bca8bb3002c68745d7801634c22e9c00b15e516ae0058ba68b4f002c5cf459580162ec22c8c00b13b5163e0058ac08b13002c61b457780162aa22b0c00b199d156e0058cd28aa7002c65c454b8016335a29dc00b156d14a60058adc8a4f002c529451b801627ea28cc00b188514460058b7e8a1f002c62745098016318227fc00b14f513d60058c1a89db002c5f544a780162f6a24fc00b17a512660058b6c8923002c5fc44858016300a23bc00b168d11d60058b5c88e7002c59944718016307a227c00b183110e60058b06885b002c4f54417801626ca208c00b16490fd60058c8a87c7002c56743e180162f3a1edc00b14790f560058ca486ef002c634437186e20ddc1d0829f201a15a48ac43d3995a15a41548da8876336cc74685691cfd0ebe005960918050e8687a85691ff10dde8b3829f21f10dc6863934d21890dbe5f08bed2aaa2fa21b4c0b702565dba1acc5cf23ea089a1aac70f2d890cf6391872504ad0cb6bf483c71431033606580cd15ed0c961f39412861b01c4253430b87e60af465542f18016417c7608fd9040a079c32c42e78b9e5672158c059039b002c16a814b039a0ac45998cd3173e32bcb608506856307340a582d50562002c2078b5915e6265459e42cd835a47143e182cc8563002c16a814b039a5b0400596372e710736005814b1992002c16a814b039a2bcc58384312c0e23d20e6c00b029609cc16a82e705620bc41e4832318362db40e687970bbe0c2a178c87902510ac600582f1160e0ac41e4972285e3002c12f95052f7e5422173c2d502960b66005964f27590b5600582d9029633240059347128a500c07e82d5013e03c42f684531f12597c139800b2c561b7cb60877721763e0216cc14b0e9d0b5e0058c6518522b1c63442c780162f2c5e78ac717210ac60058b0708ea2c5a13cc00b16a108f60058c1282971d1c0a541a98cf653920a5c119029606a413c921310ca1ee411e8ba12952376463b4279aa0a04620d4c119029606a4909823d198d06a6a82921310ba470472b823d1736034c654414b96a610cc2058b2d056253f208cc2790232349c62c81a902960b646638bbf192a347c069897a829710342f0889d058e331c0a583bd1426347a0d4c40d0b9a06a416b82d9a9522efa16bd4a705ae142c37e42d7a5ca18045c785d529e906a620685e1113a0b1c0d485fb19d50b1e21994a718e65dd4a9f411984f2103407d8ccb058e04645c080d3295261242bb8c448233332c08c8c63011e389c75387da858f09e407d8ccb058e1034a5480d33092) (q (ReplayFast.packedGroup 6 0x11540ed821302aa0b840d48cfd0e3a150e28691a31a0106a600e871f0daa1ad428681a9234230143548bd488d737d499144598606080417482dd014a05bc0988137013e0cd419c846b0b6616dc6a78a410c7a1162235c2e905ba02940b78287026204dc09e833506724b9430085bb0b7e353c520845983660554c1343038e8e0a1e09b813d014a0c0c3e79343050d0c0e0528063027a1434844867b04790b2e15e80d9017e13dc5644271aaae196212ac52d0a6a06620ddceef223212f426484d3222a444c9ad911a836b0f9471640858a3e050a03fc07f010a1d240d8d3470362500c07e8a41040e05a6a0180fd1816240c0c280d382fe0ac2042c07f010a11140b4841d237a34d419c81b101a604dc09887e71482475413885bb14e5034e69a81b1088a46f4069952111ba081c0c28c1d036a147c0a041b5867204ec3be416980fe021406982732ee6101c1f5841f04e6111411891d30e721ad446e81690df6447c85f8e4921de0a6c27682cb093d05a636484a717c6057a042c74f00ff05a403f812f0e8e52a435a8781037602140da925f08b2090c235813b027a523c0a5980711824a3412a85430606166c35494a70b16348a2cdd177097a3c62181d103230a0c0c7c745438a86166c2598f2f1dd20c0c756459b9e3a455c15091048a8713242578f231dca0c0c755446b836a116499983f321b206c40dd93c525ca052c2d9980708d604dc236c0bf148111ae0a0818f2c6a11a638e981e88b31e0407e813502624f145fa814a836b55fc4a581350b624b92042c07f0376021404f84872952531cb0b8169025e1d1c35a825508b206d49ec94a32afe3a3c60e41b5836a44c47c384ad026644da22cd12d21ca1aa413e8cee836b1304257912f21ce44cc09983031f05021603f81bb0f0205a40da926f010a07de0fb98711ded07de4be84c9097a44920ddc77b03ee475c0a541b582d201fc3a381b50f02531ca54882104aa49f43f58ed480ff1d1c03f874d025e52a42f3845903764a841c1833b0d36451a22cc07f0f021d3409794a902d20e0c35a81b524be1a6c8d4919b234e12f42578f332686461a03fc74702d206d43a6812f070653a4a638459107e21048e091cb00fe5deca6f8685165511660b481b50e9a04bc1c1850d0d7501fe28686bb1082472ca6f807f168910be8e5977b29be2cb220bc74700c505a6031874702d2196420b8459085e0f141e78bf0885f018c20b812f085e53da22cc4171a32018c225933301e256140978d150bba25d41ec889c882f018c3a68cfc82d305a403143d78d6a62dc829426f8f02179c2e788a302fe307472141b582d219ec0da8255825e305435481eb8a1a1bf20dac74d17fd05a63a68cfd025e301c21794c719ca103c522412f8e9a52a41378c93036a196412a83d70e8e04bca5485e7082e325464785930d3a580c42e886923821f84142844b02d24ccc59081331d9218540f58884882f52a464c43d78bce3f42097d4a9190a06d413786592952561463d94a907ae105c64994a9025e2c8220bd4a908b21f6c36e8c9287af4c94649426f836a196420b82550e8e09bc1eb94a92b0a612463d83c527562c8220bc26f07ae5614a548d3f18f6330463743d7a9523252137c74704aa14ac0da94a9152e3264236858d1d960f5c6378c7b0f662c842a193aa84ab52a464241b58e8e52a464c94c7295231eca5481b50e9a32141378c9504aa1a145908c6f077a4b22137d4a90e9a3214a63826e836b52a40da85cd03ee1dec3a68da723ae052c64241b5a952324a095c12b03690856b758e4d052d07f68149063055242720d5c16d0666105c11e825f03fa0ccc20c869b035608548314467816e09e2216c71b2bbd0ea6109901d07520d7a20bc16d066e03aa0fec417066611a4a948467292e502c80a842d2a5237a4a0594972926371c24f86cd1dda07f4c28830f007110b6935940b292654a412c842d1dda5a6c21c442daa5237a4935940b292e371cc28830f0072573c0fe8526882f11a419b842d0666502ca4b94932a52371c7769851061e37a42339015007207f420b4469866e0f6e0b180ea84a71ce484c41d79dda50acc3441c9a39a537a08ecebb251a4c62072c5131b3902de05b875b01ca34fc139904281cb075c3a4875b023a108422280b70bd6039408b93310cb23e24ac286131ece11c404487a911ba5c041ea411d8eb60c42072c0b713121d6c07281c9023a094c38c41c98eb60724188c69b022e1494289908a84a7041c0b641c9822e02dc22285eb04821d6c6d281c90a4a58a20e4c0e50eb60ccc0b6411d80860104c4c40e5816e26240788942816f1d6c235818d000e0f8c129844501ca11ac0c68007023a02dcb0d961d0baa067c3ad81c90405094e235818d000e047405b961b01ca11143ad961d0bda02420e4c6ef2b5e395c438875f23fe09ac9eb802e81cb1ea408e846b031a001c3ad8421208603940e4825307c6080c048823d2b5e1bbc1e38089005e3c34bb581710e2e0d14b21425388d6075e3ad80ea83930474235818d000e500c9a38073020e0c44145875d03ad047608e80b7a7d2111412085af245a02dc129804908d61084b1781c90c2e0aec3ae41c98eb61114120842127d216bcb17922d2f321d64075411d88d60634003842103923d9c0e483db2dae16bc91681c304c21a6c23583db0eb6) (ReplayFast.packedGroup 6 0x9d412f4105888a06ac8de80b706f21b245888589020a42d445c8f090d9a059424f869b079a3f2208ec749016e0bfc080958506f20b5cc3c8b1081ab02dc06a82788203119c06a86b50e72097c101800911ba1cdc87740d5820203541014101820205b408e940301e25ec43dd8505047904760b682b508361ce404896952f61040630e89450bde5ed404840d5a426219c8da841b020206ac0b6945d117200bc1f1816501aa0862080d5850bde484c42e91c1158e1d2404840fd814a14740a340b9a0163c0c0f3915e8153017425b8f2a80bb007402d84cd096a3c7a02dc4d1099e3562029c4770bee059c442403d84561c041f1805902da080c0948461081e1cdc0d187d90f765854117401d9e4e42bc26984bd2315002619c80090e9e0074108800904e60cd4a01845301fa040401e823d28060404817811c803b002400e83350672196402c8053079e08f2029c00b29ed00263a38339066a002410982d300a60f3c19a83392c12084a029c00900a61d1c09786a91829014e19c83350e8e02a45ff40098e8e0cd435a805305a641d40a88009211a04f405c4009a0ca37b419a82c9022e064c76784c500b64104004952b00f20e9c1d6928d21060b8498c805d258e40aa02dc2c900b60a84963902b05ca428a0c9c1370e79054619a86b505ba0b4a029d4e9003a064c0fe80530d3a2fdca2f92cf0162054421183848517425c76781e71fcd014e14583351cce178c2f281fd0326014c16994e905d202e430594a7034a3ac47f081f11fb10ba6028801d03aa3be413293110aae0504211834f05c60e1205cc0b9212d0b767f3909703d24192145c19303fa2fdc9a181370a8604c46a785e300a6503c19a8e670bca16bc028828529d2007419c871f0dd65bb4145842305ba06547bc90cf0912230c0b842dd97ee05441a897fe85174d0ca0b86670a2e0b741b783671cc10a162d887ec83fb0a149a181fd066a064c3a386b50516505c142813100a60b4ca7483390e3e5bb428b931317fe0a4466698cf121a39841e581ef30ee2bea0fec7470516505c142804700a60cd419c86d50c921c74244809b05ba145c04386d103f90b765ff8ccd2dd10a2e14281932d1a0a2c37386b08517011c97886010b721574358428583b20b4a0c9c51d0fd604ec09e82d329d20074142807f00a249fca4d854d0912173430885fd02de05d417d83ed0846172c0c9801f09f10a1628e813b027a0b4ca74801d05ba121c2e693c90fd617f40b781d90a9a4c440ba94a080a7007410885e700a604ec09a851d266608fc12187eb07e60a1422585152792173414582d58a5a4e62029c0530bce0b4c34e82e90c8a0b5406c80fd050a4cca174c6b1091a0b7602881d885ab0b4c16a82dd10f90b5616982d505bb014402381d885ab192431f864500a61d1c38f817109aa261486c812d0509014e326805325e24b92169c01d0cb10afe558931515450a161f396b883c719143a841dfa2a6458c2808f528393103c473409585e20254758816983e23f8201ec03d05c101fe757807f03be07b47f0407f9d92078c758401d866a05a400e874700fe02a666693ac80ff05a43a3801d29d20cd419c8b4129be21748e080a9175500760b4807f0a3a150ca74801d066a0ce4a6387810e8e07244f282d51a062d04a6f885d23820a1468341c99196065c102814f0d0e30741f28d4e82d301fc19c81c9119605a43a741c9866a05b4094833904e6383c00e843b057e01620c4c1eb0d8d01fe00e8335031209cc70781c900fe002c15fc20702b60a1ec3b82788393062419c8058831301fc19c818917560cd403f8287031214340e486fc83d7515410241c98e8e182a0c4c287031207ac0c494e903921d1c3548b53046f103411b41c9866a0a1ca748bd7164219ec0e4418986722ffc143867b003a062414394e9067234045a0847d2ef232cc1c586c720e2513c839428780fe0ce45da80b519f908dea7d8e26839314340e4422b8dee0fd421d8594842711bc1c18c8c8353307486c4189803a06a40c48273040a060c19a83390e8e084c285851d00fe08dc67e8d0708de08ac636841523a108ae1158fa72a2108ae11586c0846f0cd40d4815b0312060c139819f00fe1d1c6668237050e24cc2f0935316410a1e666840f05a6332a11bc60b0df9084e0d4818904e6173419a8747003a08140cf818306724c949728601039a17541098e9d028203c41438bab07f608da143c42f0f2d084e19a83392a564e4c0a082e305d661a45ff41a9803a081a0bac3ff057d046660286ef17dd00761438131026e04f4052809f0132150c6a78a41003a128c2e685312f11007609b8131027a0a1c2a18d4f14820c0c052816f063e026419a8339035205d40a790d90232578c16e82e910721b443e78455010e5d6452b81cd319e007208cc0a5026e0a1c098813d0a86353c52081a9029e054c0ba8303063e0b24109830b0231084e09b8131027a0a1c2a18d4f148206a40a78339013e0294243815304260c2e2f183990b01084e67e8d03129a162c68041a9826e04c409e82870a86353c52082130606027c19a833908b2080418581b302aa115417095a702620a1c09e8099014a0ce419a831f026e0c0c22c8201013e150c6a78d79148206cc18581cd0351150e2d98ff4835333f424381a90e2e150a185c30b25ca368431e41a9ac2e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c3a380df0bd20d542e486ab1cc60d4c31287030e92114403187312dfa018408781150e02446c33d8189890a1264a82849e822b018c1a081ba821f50bc0c2871f1cd6190438a406185fe018c2b28313063a018438f863f06820622030c7011ede3724002903320ce0dec33080610d8a1bc442a87b10506145c9c79062820b3dfc08a819481731b9464140538e8e0f6c19d87470a3e056c3a4870301aa02e4944927f00a601740318701020902e63a380d50676196428f80630a1a056c2f487490e06043c93f805300ba05e411093dd28aa111405c422181aa160c6f787010441043e99c852d021d06ee38081ba80a719643a5805308620a1a19dc5e90e060cec1f3837f0e8a1cbc38f43418fce0d8a19dc9490e8e1d24381833b0e3e0e04b6f825707050cee03185e90e921c0c38e872f0e8a0fc4c0f98050fd6095c34186690b0607ec0fb4257867600241a0405b8e9a19fc340851d0e361c7405282051196053c07e80090d360cec0fc84f109e60a143a384ab022e07743578257268a1b4c0ed87790f46159402d812d30d214044a685a30a621f4440845018e3603f4004869b214a029410288cb0d021c74279874d067613c433f814f0a02016e28e871d0e361a04028848d1cd61e8c0a0852f3076016c1628db08a03232c28e80a5040a13aca1a807b247a159428080491d4a3d4c7b0881b1e99140605282051196053c6b68e6b03360b04c0f833089e7147414280a502364c7c0bf848d1c3d0aae28e80a5040a232c00e84f317ee35ea13acb0921322b7a019c2732bfa002405284ab03ba1a6c17882ab0d0209d4019813b3076065c246958285570aac776945f15b109d600482732bfa0bc434d80a50a2a3cb413a82a70a02436a28ac00904e657f4178868100121a6c13980a50956077438d871d214a14041c49869030a4c1424685310e4e14548ad45319dba3cd401b85a51e2d145615082a70e4e42dc98290d68a0300240cb942a80673d2c7528f5d1ea6517c1568f551ebe00cc38e85a51ec113c6320963e89ab450c2b485672011134680091430ad644d2241c14f03a21c2c97f447d8d3603347a2408b8116018a237d14522761ae48a344678cee01f42f1923c88b301b4b7b933703a5115692f948d040a40621f2c20703b219620a9c15302ae07fa1e4d019079107fe0ff83c8877717142e085710ae60eea05ece1909f202f409f414380120f94735814287ff0ffc8274309861207c40f29002888b11140f88e30889b182c0d294a6822b007c00c8114831f063c2798062888f143403144459e4a07a475b41c982c603ac3a788fd0aca03543df807925fe111400481c9066a0f3c17844459f2a41140f7904c8393072419a422184423c0477f84b9229505461d381510b1d10e629d83bd0aed10be0b89644803b13c400e8062882f2304031440988fa018a063d67f018d0ffe82586b920a50fb6bc1979080c7018c3a683ec85d74134175909487db0fb467e432386465ce21f6c41701f634621efc3410eda0d0a1ebc59720ed0f2603f8658876b0f1c65343ad97da0f2c60243a7874e0f3c1e68552874f12141e584ec87170244b70820286eb068c1014027a9d2555c013436fa38a0bf63ec88a684fb178c142805683f352a406a41e1814e02bc03884e8837306e42d597150c2506e60dc85a707c20efcb3686a924d106e613e80f52e2a59bc1df854a806b1d2401a80eb03721ea4088803b0e72231a0dcd0b906660784b2f91e9037256043a08739040a0bf410041e1a1720ccc0d5823d03c200d446e81f90e721ad4820827d040507e6222841f03f1078601a83da81770d3c22081e0806b002401a91bd088e1ff439c86b50012414a01ac0350176107ca9e83790012519411e8b1f1dc100d6468844707e6002420f82f305ea1b44a9e87390d6a02ec1bc81dd047a0a4c1ba838b1dc212ac01a871d0b5a051477e9457005e0d9cc1a8edf0066169205dc8d1088e0fcc20f953d06f2002404c809f014a49f405d813906de0bd41c5c7cf07074abc11e436faec644ec28683d6854b107486f425d84ba1b641524351847a00bc12d825e81fb147407e42998e8e037e14c872108a259fc73582bb00120c9c21182cb01be01e46c187fd0673016405a812881bf371406f433588ee220c28742e9881e1064287412ba68e01cca0141238246154c206847282471024209847681db048c311403b807604a2054c43704161f341599766806314b42f4870324c21c7c2be80310abd0176212820f069e113476d87131c524efc1da867105d2213202dd3252b06120c076401d803a017402d80a91e3903f607e80a502560512190c57721561b32185c33718d654f2181d11d217a0aa48a242f1893e220c21c42e986424efa16bc49f09fe10e4bea84ec85a7058c01742cf8d36458a13ac69b22d108be32886550cae4422110d14d22aa12cc7814219878a0f2c31141fd8aa617dc660862083635de42938cc10c59064e110872c823b14fc39d4105820a45348a784cd22a10416082915f0986459a082c4c70982458206ac10501aa1d3a082c0d5020a06c432c410583ba04140c9811d0dea103c06a870129f9064e08e81052cbe1964207872d10d21f8494d95c9094d05462bb83c909fd047606a8058820b03541674101ac0621a43f091ad0cfa0f7c31640d581aa1d2408e81050202) (q (ReplayFast.packedGroup 6 0xe140ad81790daa55ac12682b980260242126c7b50e0a175a11dc23b049a0ae406a85948573093415c80d50e550d2e28c83c3093d0ae606a86f729ed09762238496849b08ec02c9505066d08ee00481ab01aa09341a240f988320ad421d820b06922c8c94c823b107a11c4325861304ba2174a9180370f760ae43e686a701f10d263dc886525310d16141873f0ba63044288424d8012097c02e823d03560ad420c872d10ca1ee441e94b1006e082c21d885d0f9a1eec126825d2a461a8c353820301f314141a4834b01f10cde004825e8603219c8da885d23820c04a9186a908ea599429443018932550c23841b788ee59942c741018a1e14642f885110a0e2c4202ec273001201740098101083a06ac25b86e7127e06dc1a7870b15664a220dbc1ab066e5b7c0db84710a52184c39a97028393106c20c8b10836f0354094823d07c60c0410141018872017602e81c901aa09cc00482e9020224fc2fb85f9089e0f0c0db410180ba072406a8701097209cc00493d7020101763a481ab04e610740e480d500121bfc25b93d70dce24fc387845f04b20e141a284b306ee017423a44b3849224cc24c851129c6174a0e4c0d504e600240e481ab0e9212dc9eb84b2896f03542848603164617ca259c41d069e1b9c49f87fb070a236412c870508bf117c58885d308ea52c43db954288bf24241bb90a10a21072613980d5001212cc22f85f70bb2165449f81c90b1d117e25b893f04f2117c21884990a221b3c1e79508896f1424a82860288bf103c22f87db0f161b9c72d815b2ca512ce139800927ae0e8c25985f7089e17ec17483cf096d12ee11e80590786080a25cc5fb096f17dc30188e70c7112d62f788e7025112ce2258b05122616bc12091d5038604b42fa43359d761e1498c41018cb2040419a44b18d6e20c4b2044af8b06137423544ad87e65d941924493892641fc84982c120e10a1e143835506c6421a143d06f050e41b2255c0312111125e1be86c28927124c197836320d5124e83e82cf20dd122e849856b1fc5121e05a89c288ff011c24385cd2f110e662f18285073211aa23cce6b10591186109905288a71a6c7a84445a686157a21cc0130e9d10d687490e705824392208c4ab0b450fe6255847e875f12ac2ce43838956125a1bfc4ab0925018e264806286fb19ec031437b8996018a1b1c4c700c50d66262806286ab130c0314353899e018a1a0c59300c50cfe25f8062867712f4031432f8976018a191c4b900c50c6625b8062862712d403142e18966018a167c4b100c50b062578062857f12b4031429d89a6018a143c4cd00c50a0e05b812882eb10040ba426f82764d020dac009036909a62128268848f05cc13741cd88ae0732113c0092659088608b83588433045c1134211b09210d2106c3ef31d907f631f848a825f04bc06a41f7867a375a0ddc3cf032b0f2c1e28bde82472ac415f8a70822b173c9818043235503be31f8f4281bf0064773403d93064c42009c747002500c6260806280271d24009803101d600f4289852502a24172061d62d05a500c6018820d002603ac06f803d0e92030cad681230dee5942018c03d01be140c10688fb032a17a4381852d0afa091c3378e8f08a6084400980eb26721d2439080ef0062187c331871d0d96144c29282cf2c421a3c8b091171f8645948af82e12c724a3c3299225229903be296857d0cde03bc08a86630aaa564a08ad33501d61c7c3f284df24e2144cb97829d075d037e106801301d6037c229803d2afa56140ca96be81bf083401e8749022a054406f8460822b083400980eb007a1d240618123022a10c406f845e822b174c2c88602821f1a6c19f9050802700f43a48013022a154c23b810f0b1e05ae0b28884821f1c24087411581aa04a4218803d002600bc3a4812308be10c43ed832304f102a601786f708ba0454054853b1cda18b2054c347015104563678e6d0ba502a63ec80a907c5043e3a4803d00b200bcb0188690c0e080a029c5530c4217dc96484768027014c2e4869f01aa00f41398749021e004c08a8ce705d205ac06e809f028e142c8e841b785d21bdca7e416b807a09cc0298451021e1d2406a85c9002604542f487030e4206dc0b580ff1c0e39ac6bc8df50fe105ae19383f9058205ac04c96ad065d06de2f483550429045608a8195036e00bc37b81bb0eee17e20ddccc104d506de0ca85770bf6235c29d4195843210e208ac1fd0b1d004e2e486ab0bd21c0c36b933901de495c009410f807a09cc02984792e3d037e3ed91cb036d014e08a820c807b1d1c1ed870300a617a43a283e7007a0fc41c386d5021e037c3a380d500165ba208ac0d505b1014e3a3810f00a617a43a489a904ae53c4380877521c5043e01e86ac81bf1d1c10640538e921d1c029805880bb106c860921280a71d1c3a4803d0d5a252430280530c5a1044b6f825706fa08f2029c35d02d900f63a3874902b6014c41a83db01aa00f44a4818104560a1c02c403d8e8e1d2402c874700a61d241ed88350bd2017434f89a9007901763a3805d00a620d42f487030e8a0fc41f3816d25361f6c734827880bb1d1c029874907b6035441a805d04564eb402c403d81aa00f2029c74700a6018606a83da80a71d1c1ed85e900a60d542e486ab1cc60d4c312870300c2493c18c871f00c618fc1a081f680c3) (ReplayFast.packedGroup 6 0x48404f82570892002c2a1871b2fa65d7c1af80bf02824d841f2805b1cd60144ac140bf826211b202dc0090d36112438d835f02824d841f288d31cd6061c02d409f8132002c09080090a3a04f409a871b04ae11243a394a5040a5d7c19895bd085205bc6f480388133002c090800915f2026404f80bf291e4c0c06883e902fe095c34d93691cd64d840a0851d250e016a05fc0991799027e04c800b15f2027c28e818f003a2f3408d814126064e740bf8244813f002c2e7820f024223940c78417027604d4927948f04ae0fa41f383eb07de0cc499a93c7002e178c1dd92788133002c0988137027a027c04c948f01a2150c01483eb017d00ce01586590066026409e81370262002c00482850a8603145208687019103161a780bf105a0fcc1f5859903f65aaa019c6590056002c138820507ca47ac0e081bd018a03bc98281850012007434d803300b503be1f2800900161474a46869b00b503160058205038247ac09080c50a3a601ca4680ef082d031609080c5003a03be12b84490e364a12062c205037a0f940c281c123d600240779583018a1232077c00901dd046608c8127065e0cfc79641279e420a748c8411f8bc648cc02b921482333cc48d2833b232903be92f8e39024d0316307923d273a049a02dd27f00b63c8479682c11e2d016e02d9183067645d202dc06305c24642015c00b0cb20fd4090800904ae0314009869b01de00ac28e80a52b76232c1558543037e09f4278805b05861a4c34f831d0282030475d811f1bba103c0a4402b8016178c090825700564c94142831b02321c6c0f5857c8293248413a411f87ea04840048b65180a072484c411987ca49fc0c7402b8016178c0908257027a08141f281bf0056085418a923303220c3c02b861b0c1e386c335871f0b86171441586e8805704f410281bf026a04ec0908257023249c438d9379105a35e4015813d00121a6c090825705fe3b34831903f212a1e9c8404119827a002434d8ecd213a0a7484a40ef8016178c0908257023635cc28e813d027604d410283e5291e06fc0bf83e707d600a423c85c109ee015c1478330818b196400583f50012031409d8137040a0f940e285cf04e20c5c0c188a300f601e400e871b0e3a03bc34084f281df04dc09d946100121a6c08b9869214a111c794919f231a107495f40c58cb2002c090825701de04c409e80a501320a142a1882d148210ec9ec80d1018a61cc1da40d182e64c0a062c009001604f43a380f7014a0264142812104ae04c42a1882d08764f6406280d102960e2438e83b481a3002407b813d0262048406840f7a8165214217948281a31a6c33380d107121c7438b8f150231034608f94df10ca1d8412e8bfe818b02949ec812104ae04c4005813d0a8620b4520814901320a1421d80090d360bfc34c817704620734333811f01ee111c0ef83c31eb6463488683bf018a03449e940ef8cb20484005825707ea002410283e5211e053c0ed8e6b00f601e40a0851d0e8e0d5c22f817101de4ed4a1582510296607c6c941718e3e05c4244849288bf0f9438e8bf709250d5e1388183291e0f9c1f58331294a485c90c96c706ad10f690b833084a3002434d812104a21c6cc348119a14a0464600443b84c6128c23f441da0465cfc01f8f108637002c2a18131026e029404f882d1af20e62147c31b051e31c431586ae881708141f2818f029e1dba1fac1f90242095a1ecc12116810f0e7ad917f081230ca143c12128b906de2ff8287036d0f063858df4876b0ed41e09071057e41fa1e0c355063241aa1bac05906ea035413c823702510dd613c971301d505960b282d2860f0bfc0d592d884d710f435481172b1e474435f85dd07b2105441f818d0b4e1eec38583072509093e06a8375025106c60d885270bf65de42bb41b184d606c4311847305a63994075878901aa47142d3824f2dc2156c0098728836306c413543b5a0f641b4167908887471d341f1435195a21d1c1f143459dee0b84893433986760b04778433786a2406a180c16304310666c4c986b03310bc62f1984a83231e0c0c842d982460b645f783c117c10b6698a83b4854b0e4c5f942739d8a0b04761426d88d246f212cc03504bd093e2d395eb0c45001e003818c849b124c028893484771ec440841af835e10420f0c71b003906de83884ab2125049ec1d814082431d34005410b9d82417c0f38fd8821307840c740c7ac2e393493e40bb816e048409380c10a166264c35899302163a8202ec449018d00ce2909582801709cc11d800b074602ec02e85390012042444c960305e200cc432837d0ec2111c3614109817608ec139800b04da0b62005c05d01760cdc00486590d36580c06a8de910ca219c3dc91b52cce04240059858821309cc11d80bb066e102c1a78449021209e205dc00904be002406a82730476106439688650f7202ec1d181b72a3e093c1a28b230e92376423a41b781aa06ac19c40bb8012017420c872d10ce46d443287b90d3637a4139823b069e02ec0d583f5036e1124084c425258a18a408440bb8012017420c872d10ca1ee406a827304760d3c29c82ff2962547c12c824d049e10741a282a505e235f421d952301760c0434f8e2925fd093606a824d05061652126c273084a017420c872d10ca1ee4a5882590cb2218c40280d504760d3c5918059054a))) (q (ReplayFast.packedGroup 6 0x6e2044c11707b60bfc04480f52e2a02ec2a58f370ee5022608b80b701021d340a0800707c60224045816702d206ac0ec8149029e260c0b18199050607541c780f502c905a605b8141022e001c0b4960f03a905a67eb81678e9a045c0a0800707c602240c680b70ea9059697f87932dfe01ec7b593cd1ee50536c4c986b25f505060a080890e9a08f20a0c14d0e9a020408b814107c505363a680b7029a00d4188414d8102045c32c808b0a4a05340b292bb02225bcc199962925c212740f0858282cb045c29280811e0e045c29283330a2600ec7ba414d822e149409b86590102045cb149819123a074482681e71fad052ec638dca8293020408581e502d105069b0800681af03ac06b80eb02c608641f18013031a01641cd85a7081e0f2c00984b4827b191435841398a6a4852018c353062600c4787413780124db40d5404d809a051a097d29d0405049e1e7849e820f04e4111405faaae017a06ac0d50e92002c1ba40d58e9e035407580dd816e035eb89827880c317741a6405bad2e07da013c4ff0aee096c366401b89aa1342005c0b70016016c01385e70b9e0534123930308c6037406b863d0035016e00580b706020354075400b820e0184083865905ce1d1c0bc818b024e002402d8d3f183a06a40058459028a14741a081f90d6a01e40048f87025d049e09b81270cb204c6822813d1d7d046604797a6820f19640838117023204c409b9045027b07c48264137816e0f7a098c117024e02dc75f8131118a0d0a098cec1025706ec16c41198cb202dc1d38107022e5afa083c1070cb2046406a80e1262e03740fc8009016e04dc45980810256411208cc107016e0464071810e823303ac09385cf020e19644598119123a04c497a896d048635a497d8462823303ac05b81190eda0cb419a82e3208904de070931701ba07e405b85cf116604dc760812b866a065416c4107820e46dc09d80b7021f0d0cb8f41078276196405b83a701d61d3ca01812b002603c40c6813d1d9605042e889b10f8e041c087413d874e13b409e85528283113c2fb813d8112144c3b1413b81aa0024a74971e826f3acc09c824321b23a1c23141358d360c12098c5cf0bce0ada096d1151dde0cfc88d4127824e01b49fd8ea92605049e2f390d9048201ac1f38f6682430ddc238825b0a950466a7489e68207059413c40ef86760cbc1608ebf209e4d0c82340d187ce52e2064c0c91d9241bc170907c819309cc031833b20d503161ca8004817f444c88a82c12231027e04f917b1e220cec8b7409f813e018c1709188813f3c6c1608f2480730d1489840338bfe1822005c74d1a06251c219800b27ae331ca7b83cb077a196457c8cea801700cc28e85cf27da0024472869b001644aa019c5cf27da1d1c9e2895b12a500ae5d781a319bd002e2048d1e801300e41fa80330012258401981211a06002604f800b0b9e0484004802b03921cb443391b505bd00ae00585cd0b9e00ac1fa840f016a2ef43968867236a5994576409f8016178c300813d0a3a002434d90951d9a0a74031833b213a41cc65f908080b7173c489403380b6002434d909500121a6c0158033034a15941fa8fe5281e418c0f78fa280b700ac05f800b013e147402d803307ea0484004869b034a15940628eb903e2403a062c1dd1306031403d8f8525fe055c064818f1e760e244b1945e8193135cac140c583ba07541a7898309d6007431f942b091a095c373844907124bfc03c871b076502fe005809f0a3a002402d802b006606942b281dd07ea02fc0648983018a13ac00e863f28561234373838904ca0502062c56507ea00cc01581a5018a0326004869b202d02fe01583f5017e3f84062c1dd00f64bfc0ec40bf8016147401581dd07ea0024275801d0c7e0134a15871d091a0e249eb817d1fc260ec0e9409f80560d04004879e81331c6c2b6405b805600cc0d2805b0132002434d40998016159401583f51fca13f409b940f2605016e004802b0066072402d982b11ce1e5c1e783cb23962bec9098bd080b700e40048121005600cc0d285df00b600ac0d285df0242002421f8d490f2e472c1ec896b242630ba02dc05b180a31445a483cd04b60db44b5405b824200e465d403380b600ac1fa8033013210cca7b83cf07962d8204cc3f500722f0a02dc05b07ea0484004800b01322ddc57485cf12260b9c0c5932b08321a6c09b87471766177448d94f517462e1c14481d716c9026602d8099069e027c1fa8aec813f00ac1fa800b27ae0b9c212932b177a056c09d81370b1a14acb018863100a151c2a286d508f60e14b1a818e81330fd4005874705a1016e02d888500560fd4004815b02ce2ef4373965280b700e401583f502422eac5cd8e75178500e63a3800a80670fd40908baa805704840058659005600cc01c805b0a3a04f409a825726c2026405f924f013d02fe20b93c90231027ea6093c7291a483204cc00d24be105c02883e480b7002c2a180390132048400482570852112402d809f026203fc08186df0815027e2248141105a0294520816f0751016e0058009025a04dcc1d840b003a08141f284a30d3a15e4233963a8073026400583f50242002433c9493013e095c224805b025a04dc3a3871b26c25d7c10283e506be10a434d81cd0092066c34e8de90b7a00e41988ebb0d3e2d9444d8c0480b7) (q (ReplayFast.packedGroup 6 0x2dcb58405380a6018a03ac01b004203ac00480ed09ea61444d24053af6a014a031c12108e2152c1b985f280a7087c2c4404b804e012c01c808300b1012e013874f08a209e406a802101d600240e687110aa6188424285d900a60d1c02581190201012e06a8595086e0084075800905760b3442e94de804f09e406a802101d6009c01a82b1047a04a4031804b046e1d0a031c01b24660a4cb0b927d2aa6183c006806309de4a242464063804203ac004801b097604b2013c027026d012e00d802101d6002477090eb014a0df2013c0270036008407580090e92031c95780f71dc1009e13c80d503121d24013402384f2006c01080eb0012004c3a783e3006a008cb6f8027255e3b84052962306fa4512013c49f094e1244238841b0325008e01080eb00261d3c01a801b00125484118823d134a0c0c25482148037009c00d866b004203ac0048063009611041858087109a253c01180df0cd62134c32807f0745008e38d80228097018c00d802101d600243c296330886012c4b48085237a01d2042c02101d6002431d868d0d2d01d600d866b052e0034025942b00f261cc013802101d6002406f82d700fe0c82025c01b2c661e14031802101d6002420f87fd2522570402540638036009c03181510e3600843a78013260a1cc41a8871d04f619e406a80eb0012448c88c9121222a1b1432f85670de217642ed84f50ab6214c207843108b607d46e6880f0fba3a7c6c582ae80c7006c33580630f0a213447e874e80c7009c00d80390e3a1d3c00983e300c661cc0a04063869e0dd42128ab28073008407582990e9d009e056801b004203ac06b802700ea018c18580ff0072029446582050d0e034c00a4039815a035c01080eb0036009c031930501fe19ac00480850d0606cc31f8a410071018e0139855003500e601c806306724492013c01b004e0084075866b09ca19ac4268204804f008407580272b76021600d80ad0512112401080eb0cd6002434193c30e3650cc1af81b5066d009e0568027004203ac1858009014a04fc5e68374804f006c05680d7260a06cc144802101d60c2c33580090d064f0c31f81b5203602fcba780271a66021205fc1fb019102b600d866b042902a606a85110a3206b42f8408381aa020c1a595050e55020e06a86f704f249b40804027804203ac0e681608037040c0549597017e00840758009237a0fc401384230e3a0e1c38d945d006a4f7406a8083013649242c1801a810702fc01080eb0012040c05495970e365174013803527ba0114056808307720b6c00d40bf820602a4acb80bf0f7e035401080eb00121d3c380801302c902fe081802701aa0084075831f0252016411b82788153009c0af8375004203ac0138379017e009c054803502be040c01080eb00121ea4468871d01a205c4344812e817f1d24054c02702be040c040802101d600243a780a9014a004c9ee823d0562406cb6480be81531d3c13c80d5004203ac004870108365bd43ed816708a20a64054805882cf035401080eb001208ac22e96190e8612120afc02101d6002421380e11aa504be32c873905b903b601080eb001213d42f897a70ab5006e01080eb0012394400d86da804f040ca42802101d600240af816702d21c6c80d871d0e924464890802704da04bc0768e5103f63ee41b58541088a1582097c441237e5322013c02101d6002471e8e3b0206521480d8279010205cc18593bf076e23b40cf82d7004e07cc097417382060084075800902e23ffc728824f0a7505c606a806d24920e2422281b082d31a6c0819485004203ac004901b02ce09e40af80d521da1c7438d874905364524852849f093211c431b86c50cc20e5420d909916461a84140416782be040ca42802101d60024210869b2992059c4a7871d0e36607c852901b21da0e5407641678d36008407580092239059612481d51ffd057e081815f0e9e004c9dd9485004203ac004901b01aa06240b287010e22029449f80bf83fa02fa0b2c02101d6058e004904482bf0e3c0819485004203ac004901b0d361d3c9a190ed2dfa44ac38e803f223a45241d3987e826f09e43a78013026e1b241ae850e828303540ea8249004203ac00483091ffd04de06a921310ba471409b84d90b2904de06a86f730b104be06a85a70a9624cc0af4117919a0242081c1030479018e01c833900c63bca081c02101d6002406ed031208a0a8475f40d780421c2407540c38012413205fc0bf053610d2026c009008e013201dceb305e5003e007800d008226c2010c02107c600ec13c95cf04b2030a05bc0f1082608241a392ed0dde395c1d2886f04f60e448e5832724261b2201dc0c3022e022405b8749129e110c088803b0d6a1ce47c540c3822e1d3c06a80d68043008402c80dd018609e206ec11700421d3c00580d681770f2c06a85a68043008401ec0d5025100860b180bb05a6040c13c8117004206340ee822d034a00f44b781aa807b3f5c01e8f94817700840ee80b7011202ec12488a4804310e406e8129004210e405d82790206221205dc0892c1d008615c81630416077421f85e12e2a080c097816d0eae00bc0d183470f2e1e648e28fd50f8a1f6434f839f0c4e09ec02c81ab08860ca4159802081131d34044408b83f65a3a044c465035604dc01a87490a26045c1ed82ff016e022424c83e104d6) (ReplayFast.packedGroup 6 0xb400c80591b0e0fb4058939905f63d246b540599bc207b469e4019802a171c20185c30b7a00cc28e872309ba138c00c96a900a60164bdc8de12ab6361c6f88fa506d6331202cc0150b7a100c2e385c3006614746e38401215a0bea029c69b1bd5006600a86590b7a16d46e3840108060fdc2e183ed01625c740219399003e053c09c82fb0ed6063400c83d71ae900b632c802d03b2100c2de85b50b8602c49cc8dea805b00542de85b50b8e100c2e180330a3a1374271802d1b0e02c4b8e8559029e04e401ec717006b15b40c6402d82b65aa40864019834a367a006c0150b9e109c23180150eda0034a74805f00324bfc2138f67002a53a402f802c803709840114019802a53a402f8659003601bc03c8094801b005421385cf08c6005400d94e900be0064006807d00f2095490a4019802a1e1c00d80190a6a053c01a82970e1600542f18580806b00542f186750cee161a016c0950cb1006e00a84270b9e118c00a803d0bc6006c00b94e900be1db42e7820f005a4cbc97d82552732014c831402d802a00d4016801b002e53a402f8053021500f600a876d003653a402f81d5002e00b432c803d002a53a402f86590eda006c0ea8017031a00b40d381a503422e541e5810a807b05240298eb4806b0054a74805f0cb100b600a801b29d2017c213802d006a3d9c038803c80a704ac091403d802a53a402f80170036063432c80390ada1bac01e804ba0be3f642b4905a807b0b64aaa8cb080731d1c00a4035802a006c01694e900be173c2f1802f008609542bf8d91264500be00a842729dd00b600a94e900be109c3b685cf1fa637ba013c56b1ff5006e00a84270b9e006c231402189de105a00dc01500360054a74805f00424bec3a382bb08921db49fd80272ec200b42a6935b05e24bfc03983310cca495428d402d802a1c6c38e94e927f614e40a7805f0eda0b24a5d818d1f0a032401780050ace3aec835802d204100be2d6906f204a00b601f941c804f0054a7493fb0892017c21382bb0eda173c107802707661c7c1fe85570a9e04242fe822912fe172c3488330804f11244b283ab09064b14202855100f612040b7402180420bac0114021802a53a402f865900420252011d1b70029008600a94e9076e1c6c3a3844900be0aec01093cf087a09da010c015002e53a442d818d00be109c3b68f67002a0edc375874708920e3c15d82ff00aa01ac03883310d3e009c0108fed1fe63fac1518022804f06940f4837116ca24945b740218682008401183a1201a195c13f86330961008e1d685dd0e663f5443b824b16c900861b882a905363ff200dc0e3236d005e3a68015804e0084075830b02da009c00d8023002a0084075803d005a09e41b097e5002e105442f8613198217ca00bc017005d00b601e801b002e00b4850854a805b05ac00a40278e9e006e3a48013002e005406a801b0b2a02ec20784b480371d2402c801b082a004c00a80d5079612d200dc0130e92005c00a85530ab6103c1d388e6802f00540ee80d5004203ac004801b004e005c380802d002609247ff4017804e005c47e80792df9009e00d874e802f00840758023004e038400b8268805b006c00a81dd01aa1d3c00981d4804f0dd400dc02101d6009c3a4800928ba006a013c02101d600243a4802728ba00540ee80d5005a04fc1ce83e4805b005c0368269005a09e2013c02101d6008c0708279001251740cf8749004e54ac01a96f50f2e045a01ac01501aa008407580090d7a12646df85aa805b005406a96f50f2e0e2c094401b804e1ad439c8015004203ac004824f200d005e00b80230846008407582bd004e002406c82f90da2021c71586f9005a006c11e8ee102660ffa016c023004203ac00482ca804f0c1c01c8023804e0084075830b00460162013c02300b2097c06a80350d7a1d241ea802d004e09e2016c41904160054010921312a2221442e80cf02ba00b201ac74904be00d45918090806b035401080eb00120f8435490512eda414a013c16d007a0084075800904be1d2421094c9004e2c8c3094027804203ac004869b04be1d2421094c9002a077406a834903464014997802727ae03e425b4027856a00540ee814d018220f2011c17b08ae005406a8013004614442f882e9024e239a011c0d52a0a04a200ac3e30036008407580090096005434d846f0046009c3a7911d006a1c4454985af062e0c0c11e4035804203ac21293d7030254ecafe810728c200d200ac023004203ac004842701c20c7c4bc8223027e081400a82bd044d012e011802101d600240258ce71c1e109c070811312f2415430c86ec8097006c01080eb00121a6c11e914506fa029477d82ad223900d600d802101d600248a28efb06f644aa013c023004203ac32c84212a7a1d2401a869b0d6a1ce485140238046009c1ba8279004203ac18587090e9200d4143804b0a960f541bb83dd08e1012e01a802101d61d2418580d500960b1c9c485108097008407580092992101c3a4830b04a5009e01180d5004203ac367835106ea110418586a516462344366402380460f8c13c802101d6009c0258749006a110ca90953d07d601d4029801b004203ac00484910a32188c4d298512f4d014e01080eb0012014c04780630242406a031c0d5004203ac0048e570bba21bc43a91cb0f3a484c28880a90b12)))) (q (q (ReplayFast.packedGroup 6 0x20dca398fb72dd6193c02982a91f9a3eeca9c8fac80b3452c8ab9159023a3f02001c03700a202ac27384dd03ba0804037946300ca0164001905a80b3014402c80aa80cb01948b9863523310196318862f22f1000e2b2903700fa45cc8c79013233201941c9853d082206bc4058003246a0fe203ec6570546014c80884b10fdd01be02880ab09ba160c273856503ba01bc03e918f22b2404c0458059220d022e14d8065072603e4a1c827f0cba0bfc9aa919680fb13742c1803703ba016411c807d2296455c87a803f053e195c2c2871722b901f6319858301061594154808b0e2e4a8400b80d700fa014c208865710164404885927330f5035e5b180b517dd022e1548633045e014c8b8807d007e36ac38b919280fb242c808406f89ba139c2b281dd21a643548628ff101fa42c402cc2390395015e041805100fa02142968d3b0d66035c04580aa806f020c0288037010a34eca084037a8be01447b19021006e01447b1905a806f07f40288f6320fe00dc0fe808300a23d8c023856503ba18cc154806f283e4e1c10084e3082202f44078057106e0164080406f855201447b181fb01be02f427194111c0201bc7ee82a5206d00de0fe80511ec6011c0ee918f020e3f2c0fd80df202202f4271941128c2479c0378f57232600dc882410780a23d8c023815b283e138c01291908203441c7db90b1254e49d4208405380a6104207ec7ef01f308ec20840e5881a039206ec71b0b05031e8b0836322bd017e02f832f06c645ba049c5131449013e041807d05a90096054808501f2078c05e804f031e07ec1e08093004a03b428b4025818e021407c80a903c6013c0c781fb01821c5c0498025078200e400b80fe806f00dc1c98daa804b07ec0418051008635fc11f80252f32066a049c0f9010a078c027818f0c8e03f2027c69b01f202f4041871b018215f40fd810105ca013c1778093028e58a406e89e682031c6c06081c101f207ec05e9321002e00e405e80ed1d7603fe1688bfe81f303e438e80ff01f21b540804103872a0f42080c039002e5b2c9c380bd01da145c5ff8ddd2dd103fe07c8643040e03f6af186f907fd03e607c82070402021409e808300a202f46cc838901fa011438f857b2bcd03f604180fc81f3081c04180bd01f203f638d93dd0af903e604280a9040e04f407582070402021409e84e90af61c7cb23956481df00241a1405f80be45ec8b883192301017e02f9189059e467202fc2bf06aa463a00ac05f002900ce019801481db047c00a40eb836e0052070c4af0029037e90a801481b311fc00a40d7a80e005206ac4670029034e08a801481a30e6400a40cf92c60052063c11b0029030e07e8014818311ac00a40bf927a005205ec285002902ee17380148173088400a40b7a1860052056d557002902a69918014814b523c00a4091a98e0052047d4e90029022686c8014810f4c0c00a4085a64a0052041c5e3002901f62e6801480eb179400a40738bce0052035c51d0029018e300801480b717f400a40558b9e0052028c0c300a2002482480a5001203ba028c0a5001212943689050807b1a2c05e402da8ce005200cc0150e9a005402880190b7a100c2e385c30b6a00cc28e805500be00f42318dc70e4a100439182571b6200b417a8e452732264a028c01500aa00642de84030b8e170c019851d0e4a1c8c00687a9005a36c40284055802a00f42de84030b8e170c019869b1c26397c15482a71d2e139c6ae4053a4ce590201ec01507ee1c8c39285bd0b6a171c20185c30066147400c8db108c608a40248dc7080200f4028802d00a6017c17a865927324bec4c98094805b00542de85b50806171c2e18033003208a428e8dc70e4a0ff4aab83850dca196434a802d12e64c6a028c5b508c608a46e3872308060fdc1fe834304ae036c00686f3070a016c02a828d17ee1c5c6f08dd11b9600146e08de5072a359201ec94f0112279a00cc015003216f420185c70b8616d4019851d00a2018c26e84e32d5200f42ac4063802a1c3439187251b6216f42da874d0b86100c9cc83f707fa0814103817700d61c5c371866300c601ec039406b840a1c8c3928db11b8e5b2438f87831da62f9c5f240638dc619dc3314051802a00642de84030b8e170c019851d1b8e1c9439183f707fa1d346d88063040a081c0a7805100f60a4438f806b032e02e419e86952b1601ce24d83b303b6085c12b8e4680d71c8c3928db11b8e10040cd97b90dd2012417d860f247a4d8491983431da611f409a4051840e08140a780210dc601441c2819a80c700542de84030b8e170c01987230e4a36c400c851d1b8e1374271806300e61c7c035818d308615fc08f93fb1b1e145c5f2406b80ea01f47068e7d1ce23964604806b285101f603e8be51b1e21140fd85690b42368a03eccb5317e1e0c1e940759d1a384472e8e7307623a641b387830a7a359c71740738b7a170c38b857d031a01cc7468e7f0ace3a6a039c5bd0b8615f40c681dd0ada4fec6f08d870dc23742035ccb5317e0aa46568e0c80c716f46e383fd0b8608341c2803d83f600f200cc0150b7a100c2e385c3006614746e383fd0032018c26e820d070a010c03592a3007b15fc01e406b9b8e0ff4373838480c700b432c40598cae5902016c14b1a79006600a85c70806170c2de85b50cb200cc28e8dc70802) (q (ReplayFast.packedGroup 6 0x4c4c00fc02103b10076004801d0106063402d800900a6257a00ec05b003e1964019871d00620072019c009010601cc2dc80cf281e014c71b401f80e6007c04189830cb24a8c0ec8031810601cc010402d8012020c039856e803f007c015c00900a6196402d8e36803f002404180730b5e260ca07838d003e0112010c0092d660e32009c2d100550026004806b00263f5c826865903d24112009c009209a41140048031002601ac0238ebf281e3e540f78658802700cc04180bf010a00c40358009002600840a28041020a07fa010c021006602f401684df006d00b6009803b0da24d64019800907fd004e01d802d00265e7a016c0210076013402086d1013600cc34d80a10286071cb75815500d6020c05f808525460aec05e800910ae00d41f394e11b9e00b426f83fe809b00cc01d80a91bea4b7c004871b07fd011e023806b02921962023c081008300cc0048145028e1e4c1f2403b80124142018c03102b604ec01c803b03f200248298885004900c601c803b006201ac32c801703f208440048041008e41347ca81ef2e71011e01c801700121182020c13b007200ec0fc8009004a414a01dc03900bd00c60108033160a00c4ac280a100990046008804101a500c603980308057068401540358576486c19583e70075000e0018204802b01b482f40038006028c028801527ce1c6c0708034802b011c028801700b2015c02a8007015a005438583170686072c9574057807208040ad805100ae020400b806700d22d04b03980d016a2bd2034c513019646cc10d4067910a121c4db40598402056c02880570102005c02c800700ce22144dc406780ce5c4c57f4067816a039456f40598072015c00b870b01fd011e02b80510006038410080170e3e518c0c6856d09ba4c1402983b72c72035c0028fdf072e4172001c047091e000c9ec404780a2148c02c871b008e124a02cc05101a200d202bc051011201cc12083e700ae015400a962e80af015c10080432bee022202bc017268e0804044836900e6639c120809104ae585c02c856500fa015a02cc1dd031a0384001871b00b20dfc3fa87f924ca1ec42089003101a43a440b911880b301a40338ff680af585c00b825700ae10bc02c83e7064a0bdca4c86d128c660f202cc0f700dd015eb0b801704ae015c22989a500b101f60c693bb013101be957805908a501ae00480c30041012e0b1810b00d60774989804300de01f42b2804b1b2201b203ecfd9010e139c26e906120b6019c32a807c810f02f40c680830afe01c42b1406f9fb24c4c0b1810b00d607742c6806f0086139c27184dd20c2416482d853d00ce195483383830fee20dc95293f928c6145a03ec3830fea49941d7406d9fb2012c2b593dd284201b2037c05320b901b6339800480d7077401080af02150196019852280330fbc00c4027812e009c88140618fae029202fc1f90d690136026958280b303344ef4053802e024c289804f807203ec51b40478042011c13184890c1e0214186818d004202f406c84472736257a022c07701d2021a018c44b0062090201ec03d00721c1c07a801702b20114041852d25f21d9a022c04501ea00e4383843f2e1e31ec0278e15000e2c84453840d0fb201848e280b30dd657a4982819f0ad9013e6a48e09238a31bc3ec93d7114e2c82022c5a9146500f61768bbc806701ac010c00900424142012c02516a500c622581c30a91008601086d1094a00844ea805280431b441f2949b0042063c018871b0942515406040218a46526402280091b8a016c032803d0066017c036804f0a6e01641f2854d0041013e0048dc500ca01640278f6d00431f3c0104065808a0164032406d80b6007c0ab956d0065017e022805900be0196ae1805280bf011402c805b00123714a4c803d0066054c02f853703fe01942a6863b004101960ff8f430191017e02c80091b8a013c2c18f6d0e36008202cc0091b8a1a6c04786d1094a128492e804f00f608141e4404580121b44430804480af0f9c2564045808a014e3e78492808b01349e440378e3600b2018c09f0062027c01b8f13057e3c7201bc09f06460d648b840258d522c82001c0510aca077401b8053000602f402b867900b2009470080ab06aa552c1b180ed008a017c06382011f9e408c2bd806e804b0094831867909d2126c04180630aca07740329087023a3e740fd8fdf01fa40e41e096ea80cb00942b281dd212a1044407883728e61ae48288fef207d01660298003004a00dc83940578106014c00180bd00ae10b4012909c80af014c00180370106018c02b93dd01d5015e05e80830afa1c6c2494053806e01b4038809d01ba124a001c03703ba000c051804300a6015c7e08fbf1f8a4f741b18fc680af159402b9059023a417a02bd06127ba416a029c003008608040518e01008a00dc2b281dd00a648cc2bd93dd00ae0164032806f0a2e2b4c3d29265212614fc2cf406f86ca047415492a70f4a1f2c81d81030009019602c907120de1f24062903480b33e847cf83631f31015e02b8fab1f620d8c7d74057a03e409c08e902480a7011481080431f36014401b8057014601040218e0100a661cc8358087206e41f479f829b0a7e2c0c06589e880a7028c126400380a202ac26e84e7000641fc01b906b03ba159401b81fb00b2070402880ab20fa18c408e8411101e) (ReplayFast.packedGroup 5 0x4c2007c20f00250036000801500aa000c005800f004600bc071814f003601e406d865900c601940128005002e073c299800d09de067433c8db126f204c4171826f1d7657bc06b8bff0d3e536c8d6400d800200bc0a7801b039e008c06d80e3084e015403180650072083c00b806109c21c7c2ba85cb02ea13e4308848d27ae0034073400f80f6003c017814f0035003e000801500121a6c03d829100aa018c03284db000619640058039041e0094002801703b21c7c0a792ff093615cc2e592630022003c02480ef1e79003e00a8009000600a492982c50cc6003a00cc01700420234010801f002a00740128039003202dc078894080430054b8980fb0041009600480528043005c5a0401f80722d4a00ec01d002e007c576865b1681007eb898014803b005401c971316a500660008015275a10ac27d812523a900560048017144a002402740138fa60032008c68f0d5d003e02a91ec800f003c00840058032376a001c0170171000600b80090006020c000800700e62bb4004800300e6275c00180731756257403a80731786000e00180130009000e004800500ea00540008e9100063f52002c00900ea01cc00a87070106000400386b5022200140128f7c800b002400a800500e601d41fd85d50e0e0dbc11a4005801201d403987070d6a0444002401580ea005400e84311a0d007603a80151a0e002400a8075146e5b0c00480830002001c03a8b53002b00240418001000e06342de843f00262894b8780150fb2243c00e8b11138201744df88f5137100760048013144a0bf400ac001087e175400a4013802610fc00085d5301a1f6400ad1c50466000e0cf8002802700240418001000e34e2002c2131ef9000600480050002007404185af0b7200ac9ec942109ba1acc0844005803a1964041866927ba48f403d80948003007432c808300e60004002898300864c4a000c0210002004c00e86590106076422a9019247a48fc019401380e6020c00e80bb02f23e1432c818b012a0016004883a80030024010801d01aa1964041807300ea000405d81791f0a02549ec93dd2842137433983b700a6004c7ef40018012008400e865901060634039800113064a8c00f4001812a00241ad80d5010601cc9ec93dd2842137433993b3000a193c2459313002a0e04b8582952576199c3199641106620c493986b704ce000401f8026804319640108659005a0764004801d00e20044053402d805a00740418a77247a186c30786e8805b00740418031005a29dc91e923f24be00ce33f871e805b007432c80830b5e01dc112802d00fe4f649ee942109ba19cc38f40318cb2008604180730162))) (q (ReplayFast.packedGroup 3 0x340a4800500aa018c032801700223ac427384e3000e3f6c7f18fd91fba3d940078012800f00540048003000e4f3a009c01501e6336c1e384948023005400280030cb2005c0d180b519b5003e00a8f651fba3f647ed8fe301e60f3c24a40058012005400680030cb2002c01c8025000a005c008800f02221ad40099383031a15b437582dd0c1611341fd8f65043a00f2009c001002a015401c8025000a018c0058065000619640068011001e1ad400b84dd0516182c10983fb2759004600b8010801b002400a8003001a001ca12400d802e0034008c009021d003600a80030cb2002c0128005002e00340ea800f04ae) (q (ReplayFast.packedGroup 1 0x400c80550006018c0328659001a001426e8094800b005400c8005001a000c32c800b002e001c5d58ba5078a012c82f40078002005400c80030cb2) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38575 : (runProg 6 (evenMask 217) (s38575,get4 s38575 0) p38575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h38 h39 h56 h62 h80 h84 h92 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s38575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R Z7334 u24 24),(R u1 Z3 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4814,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1497 93),(R Z5367 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6360 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z141,(R Z3988 u84 84),(R (R (R Z7456 u16 16) u54 54) u80 80),Z141⟩,⟨Z958,Z4954,Z958,Z958⟩,⟨Z1752,Z5527,Z1752,Z1752⟩,⟨(R u124 Z2668 124),(R Z6584 u54 54),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z331,(R Z4286 u84 84),Z7588,Z331⟩,⟨Z1160,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1160,Z1160⟩,⟨(R u38 Z1937 38),(R (R Z5725 u39 39) u103 103),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u124 Z3030 124),(R Z6830 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z497,(R (R Z4631 u39 39) u103 103),(R Z7748 u108 108),Z497⟩,⟨Z1353,Z5221,Z1353,Z1353⟩,⟨(R Z2238 u108 108),(R Z6126 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3422,(R (R Z7107 u24 24) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R (R Z7402 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z714,Z4848,Z714,Z714⟩,⟨(R u93 Z1529 93),Z5419,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R Z6404 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z4084,(R (R Z7477 u16 16) u80 80),Z180⟩,⟨Z997,Z4979,Z997,Z997⟩,⟨(R Z1812 u103 103),Z5572,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2789 56),(R (R Z6716 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4390 u39 39) u103 103),(R (R Z7640 u24 24) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1187,(R (R Z5107 u39 39) u103 103),Z1187,Z1187⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5818 u39 39) u103 103),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6851 u54 54),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z513,(R Z4735 u84 84),(R Z7808 u54 54),Z513⟩,⟨Z1382,Z5246,Z1382,Z1382⟩,⟨(R Z2266 u60 60),Z6238,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3488,(R (R Z7196 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R (R Z7419 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),(R Z4905 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),(R Z6460 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z4146,(R Z7509 u24 24),Z247⟩,⟨(R u93 Z1082 93),Z5007,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z5611,Z1829,Z1829⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4466,(R (R Z7669 u24 24) u108 108),(R Z401 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5140 u39 39) u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2152,Z5976,Z2152,Z2152⟩,⟨(R u128 Z3245 128),(R (R Z6938 u16 16) u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z548,Z4756,Z548,Z548⟩,⟨Z1416,(R (R Z5287 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3566,(R Z7239 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u1 Z100 1)⟩,⟨Z901,(R (R Z4929 u39 39) u103 103),Z901,Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5489,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6518 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z287,Z4215,(R Z7558 u54 54),Z287⟩,⟨Z1132,Z5058,Z1132,Z1132⟩,⟨Z1856,Z5658,Z1856,Z1856⟩,⟨(R u124 Z2976 124),(R Z6806 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z466,Z4527,(R Z7706 u92 92),Z466⟩,⟨Z1315,(R Z5195 u84 84),Z1315,Z1315⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨Z3335,(R Z7028 u54 54),Z3335,Z3335⟩⟩,⟨⟨Z568,(R Z4787 u84 84),Z568,Z568⟩,⟨(R u29 Z1475 29),(R Z5341 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3619,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R Z7341 u24 24),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4821,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5375 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z6368,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z158,(R (R Z4018 u39 39) u103 103),(R (R Z7462 u16 16) u80 80),Z158⟩,⟨Z979,Z4960,Z979,Z979⟩,⟨(R Z1761 u102 102),Z5536,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2708 113),(R Z6604 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R Z4296 u84 84),Z7601,Z343⟩,⟨(R Z1171 u24 24),(R Z5087 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5732,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u124 Z3034 124),(R (R Z6834 u54 54) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z501,(R (R Z4648 u39 39) u103 103),(R Z7769 u108 108),Z501⟩,⟨(R Z1357 u92 92),Z5225,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2243,Z6180,Z2243,Z2243⟩,⟨Z3451,(R Z7112 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R (R Z7406 u16 16) u54 54) u80 80),(R u65 Z34 65)⟩,⟨(R Z721 u80 80),Z4854,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),Z5426,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z189,Z4096,(R (R Z7484 u16 16) u80 80),Z189⟩,⟨Z1004,Z4986,Z1004,Z1004⟩,⟨(R Z1817 u103 103),(R (R Z5590 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2796 56),(R Z6736 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4420,(R Z7646 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1196,Z5115,Z1196,Z1196⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5831 u39 39) u103 103),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z6858 u54 54),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z525,Z4740,(R Z7833 u54 54),Z525⟩,⟨Z1401,Z5257,Z1401,Z1401⟩,⟨(R u45 Z2305 45),(R Z6252 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3496,(R Z7204 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4909,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z6477 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z4164,(R Z7516 u92 92),Z261⟩,⟨Z1095,Z5020,Z1095,Z1095⟩,⟨Z1833,(R (R Z5627 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2927 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,(R (R Z4482 u39 39) u103 103),(R (R Z7679 u24 24) u54 54),Z406⟩,⟨(R u29 Z1266 29),Z5147,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2161 u46 46),(R Z5986 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z6944 u16 16) u80 80),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z555,Z4767,Z555,Z555⟩,⟨Z1424,Z5297,Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3582,(R (R Z7243 u54 54) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u1 Z104 1)⟩,⟨Z908,Z4936,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u92 92),Z5502,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2604 113),(R Z6526 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4231,(R (R Z7571 u24 24) u108 108),(R Z296 u102 102)⟩,⟨Z1136,Z5062,Z1136,Z1136⟩,⟨(R Z1865 u108 108),(R (R Z5680 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2997 u126 126),(R Z6811 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,Z4552,(R (R (R Z7713 u54 54) u92 92) u108 108),Z475⟩,⟨Z1323,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1323,Z1323⟩,⟨Z2198,(R (R Z6042 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3352,(R (R Z7068 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z575,(R Z4792 u84 84),Z575,Z575⟩,⟨(R u93 Z1485 93),(R Z5346 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3637,(R (R Z7305 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7363 u108 108),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4830 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z4028,(R (R Z7466 u16 16) u80 80),Z164⟩,⟨(R Z983 u84 84),Z4967,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1786 u39 39),Z5546,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2720 113),(R Z6644 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4325,(R Z7623 u54 54),(R Z350 u103 103)⟩,⟨Z1177,(R (R Z5094 u39 39) u103 103),Z1177,Z1177⟩,⟨(R u38 Z2045 38),Z5742,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3043,Z6840,Z3043,Z3043⟩⟩,⟨⟨Z505,Z4672,(R (R Z7777 u54 54) u108 108),Z505⟩,⟨Z1362,Z5230,Z1362,Z1362⟩,⟨Z2249,Z6196,Z2249,Z2249⟩,⟨Z3456,(R (R Z7173 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R (R Z4876 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R Z6432 u54 54),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4117,Z7492,(R Z193 u84 84)⟩,⟨(R Z1015 u24 24),(R (R Z4994 u39 39) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1821,Z5597,Z1821,Z1821⟩,⟨(R Z2835 u120 120),(R (R Z6764 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z385,Z4431,(R (R Z7653 u24 24) u108 108),Z385⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z5856,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,(R Z6869 u54 54),Z3211,Z3211⟩⟩,⟨⟨Z539,Z4745,Z539,Z539⟩,⟨(R Z1407 u92 92),Z5263,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6268 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,Z7209,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R (R (R (R Z7429 u16 16) u24 24) u54 54) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4915,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5463,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),(R Z6496 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4188,Z7529,(R u38 Z265 38)⟩,⟨(R (R Z1118 u24 24) u54 54),(R (R Z5035 u39 39) u103 103),(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨Z1837,Z5637,Z1837,Z1837⟩,⟨(R u113 Z2939 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4494,(R Z7691 u92 92),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,Z5994,Z2179,Z2179⟩,⟨Z3321,(R (R Z6977 u24 24) u54 54),Z3321,Z3321⟩⟩,⟨⟨Z559,Z4771,Z559,Z559⟩,⟨(R Z1437 u60 60),(R Z5314 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2362 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3594,(R Z7284 u54 54),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R (R Z7447 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z930 u84 84),(R Z4941 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6544 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4252,(R Z7575 u24 24),Z300⟩,⟨Z1141,Z5067,Z1141,Z1141⟩,⟨(R Z1869 u108 108),Z5687,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6819 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z483,Z4564,(R Z7734 u108 108),Z483⟩,⟨Z1332,Z5208,Z1332,Z1332⟩,⟨Z2229,(R Z6074 u108 108),Z2229,Z2229⟩,⟨Z3385,(R (R Z7072 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨(R u93 Z1489 93),(R Z5353 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2440,(R (R Z6340 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3644,Z7311,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R (R Z7398 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),Z4838,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5398 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2511 113),Z6390,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z4063,(R (R (R Z7471 u16 16) u80 80) u108 108),Z172⟩,⟨Z988,Z4972,Z988,Z988⟩,⟨(R Z1791 u39 39),(R (R Z5565 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6664,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z354,Z4347,(R (R (R Z7636 u24 24) u92 92) u108 108),Z354⟩,⟨Z1181,Z5101,Z1181,Z1181⟩,⟨(R u56 Z2049 56),(R (R Z5767 u39 39) u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3080 124),Z6844,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z509,Z4706,Z7784,Z509⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨Z2257,Z6224,Z2257,Z2257⟩,⟨Z3463,(R (R Z7192 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R (R Z7415 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z767,Z4884,Z767,Z767⟩,⟨(R u29 Z1566 29),Z5442,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4132,(R (R Z7501 u24 24) u92 92),(R u65 Z227 65)⟩,⟨(R u29 Z1057 29),Z5001,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R u56 Z2846 56),(R Z6774 u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z392,Z4447,(R Z7661 u24 24),Z392⟩,⟨Z1241,(R (R Z5130 u39 39) u103 103),Z1241,Z1241⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6889 u24 24),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z544,(R Z4752 u84 84),Z544,Z544⟩,⟨(R Z1411 u92 92),Z5272,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2318 109),Z6286,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3531,(R (R Z7227 u24 24) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z90 1)⟩,⟨Z883,Z4922,Z883,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5482 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z4199,(R Z7546 u108 108),Z276⟩,⟨Z1122,Z5042,Z1122,Z1122⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R u62 Z2963 62),(R Z6799 u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z455,Z4515,(R Z7699 u92 92),Z455⟩,⟨Z1304,Z5178,Z1304,Z1304⟩,⟨(R Z2183 u108 108),(R Z6004 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3327,(R Z7009 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z563,Z4777,Z563,Z563⟩,⟨(R u29 Z1470 29),(R Z5333 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3614,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R (R Z7451 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z934,(R Z4946 u84 84),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z6572,Z2628,Z2628⟩⟩,⟨⟨Z317,(R Z4262 u84 84),(R (R Z7581 u92 92) u108 108),Z317⟩,⟨Z1145,(R Z5074 u84 84),Z1145,Z1145⟩,⟨(R (R Z1920 u102 102) u103 103),Z5697,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z3024 u60 60),(R Z6823 u24 24),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z491,(R (R Z4623 u39 39) u103 103),Z7738,Z491⟩,⟨Z1343,(R (R Z5214 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2233,(R (R Z6110 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3399,(R (R Z7076 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z590 u16 16),Z4806,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5358 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6350,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3651,(R Z7321 u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z7336 u24 24) u108 108),(R u1 Z5 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z4815,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1498 93),(R Z5368 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z146,Z3992,(R (R Z7457 u16 16) u80 80),Z146⟩,⟨Z959,Z4955,Z959,Z959⟩,⟨Z1753,Z5531,Z1753,Z1753⟩,⟨(R (R Z2677 u84 84) u120 120),Z6592,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z332,(R Z4288 u84 84),(R Z7590 u108 108),Z332⟩,⟨Z1167,(R Z5081 u84 84),Z1167,Z1167⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z5726 u39 39) u103 103),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u124 Z3031 124),(R Z6831 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z498,(R (R Z4632 u39 39) u103 103),(R (R Z7749 u54 54) u108 108),Z498⟩,⟨(R Z1354 u92 92),Z5222,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2239 u108 108),Z6162,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3430,(R Z7109 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R (R Z7403 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z718 u80 80),Z4849,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R Z6406 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,(R (R Z4090 u39 39) u103 103),(R (R (R Z7479 u16 16) u54 54) u80 80),Z182⟩,⟨Z998,Z4980,Z998,Z998⟩,⟨(R Z1813 u103 103),Z5576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2791 56),(R Z6719 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4392 u39 39) u103 103),(R (R Z7641 u24 24) u92 92),(R Z375 u16 16)⟩,⟨Z1190,Z5108,Z1190,Z1190⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z5822 u39 39) u103 103),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6852,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z518,Z4736,(R Z7809 u54 54),Z518⟩,⟨Z1383,Z5247,Z1383,Z1383⟩,⟨(R Z2267 u60 60),Z6240,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3489,(R (R (R Z7197 u16 16) u54 54) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R (R Z7421 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z4906,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z250,(R (R Z4158 u39 39) u103 103),(R Z7512 u92 92),Z250⟩,⟨(R u93 Z1083 93),Z5011,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5616,Z1830,Z1830⟩,⟨(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),Z4467,(R (R Z7671 u24 24) u108 108),(R Z403 u80 80)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5141,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R u128 Z3246 128),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z550,Z4757,Z550,Z550⟩,⟨Z1418,(R (R Z5291 u39 39) u103 103),Z1418,Z1418⟩,⟨(R u109 Z2323 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,(R Z7240 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),(R u1 Z101 1)⟩,⟨Z905,Z4930,Z905,Z905⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5493,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6520 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,(R (R Z4222 u39 39) u103 103),(R (R Z7567 u24 24) u92 92),Z290⟩,⟨Z1133,Z5059,Z1133,Z1133⟩,⟨Z1857,Z5662,Z1857,Z1857⟩,⟨(R u124 Z2986 124),(R Z6807 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z469,Z4529,(R (R Z7707 u54 54) u92 92),Z469⟩,⟨Z1316,(R Z5196 u84 84),Z1316,Z1316⟩,⟨(R Z2188 u108 108),Z6020,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3337,(R (R Z7038 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z569,(R Z4788 u84 84),Z569,Z569⟩,⟨(R u29 Z1477 29),(R Z5342 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3620,(R (R Z7301 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R Z7345 u92 92),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4825,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5376 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),(R Z6374 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z159,(R (R Z4019 u39 39) u103 103),(R (R (R Z7463 u16 16) u54 54) u80 80),Z159⟩,⟨Z980,Z4961,Z980,Z980⟩,⟨Z1762,Z5537,Z1762,Z1762⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,(R Z4310 u84 84),Z7602,Z347⟩,⟨(R Z1172 u24 24),Z5089,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,Z5733,Z2030,Z2030⟩,⟨(R u124 Z3035 124),(R Z6835 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z502,Z4652,Z7770,Z502⟩,⟨Z1358,(R (R Z5227 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2244,Z6184,Z2244,Z2244⟩,⟨Z3452,(R Z7114 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R (R Z7407 u16 16) u80 80),Z35⟩,⟨Z722,Z4858,Z722,Z722⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z6424 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4099,(R (R Z7486 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1005,Z4990,Z1005,Z1005⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨Z2828,Z6739,Z2828,Z2828⟩⟩,⟨⟨Z380,Z4422,(R (R Z7647 u24 24) u54 54),Z380⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z5838,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6863 u108 108),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z530,Z4741,Z530,Z530⟩,⟨Z1402,(R (R Z5260 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2306 45),Z6256,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,Z7205,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4910,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5457,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R Z6484 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4168,(R (R Z7517 u54 54) u92 92),(R u38 Z262 38)⟩,⟨Z1101,(R (R Z5029 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1834,(R (R Z5631 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2928 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4483 u39 39) u103 103),(R Z7688 u92 92),(R u1 Z408 1)⟩,⟨(R u29 Z1267 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2170,(R Z5988 u92 92),Z2170,Z2170⟩,⟨(R u128 Z3300 128),(R Z6954 u54 54),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z556,(R Z4768 u84 84),Z556,Z556⟩,⟨Z1425,Z5298,Z1425,Z1425⟩,⟨(R u109 Z2328 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3585,(R Z7258 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R (R Z7444 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z926,(R Z4938 u84 84),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6528 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4236,(R Z7572 u24 24),(R Z297 u102 102)⟩,⟨Z1137,Z5063,Z1137,Z1137⟩,⟨(R Z1866 u108 108),(R (R Z5681 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩,⟨⟨Z477,(R (R Z4558 u39 39) u103 103),(R (R Z7718 u54 54) u92 92),Z477⟩,⟨Z1327,(R Z5201 u84 84),Z1327,Z1327⟩,⟨Z2199,(R (R Z6044 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3355,(R (R Z7069 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z579,(R Z4794 u84 84),Z579,Z579⟩,⟨(R u93 Z1486 93),(R Z5347 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3639,Z7307,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7364,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4831,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R Z6384 u54 54),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z165,Z4032,(R (R (R Z7468 u16 16) u80 80) u108 108),Z165⟩,⟨(R Z984 u84 84),Z4968,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5559 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2731,(R Z6646 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z351 u103 103),Z4327,(R (R Z7633 u24 24) u92 92),(R Z351 u103 103)⟩,⟨Z1178,Z5095,Z1178,Z1178⟩,⟨(R u56 (R u38 Z2046 38) 56),(R (R Z5761 u39 39) u103 103),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨Z3044,(R Z6841 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z506,Z4691,(R Z7779 u108 108),Z506⟩,⟨Z1368,Z5234,Z1368,Z1368⟩,⟨Z2251,Z6200,Z2251,Z2251⟩,⟨Z3458,(R (R Z7188 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R (R Z4877 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5436,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z6434,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z4119,(R Z7494 u108 108),Z194⟩,⟨Z1042,Z4995,Z1042,Z1042⟩,⟨Z1822,(R (R Z5600 u39 39) u103 103),Z1822,Z1822⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6767 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z386,(R (R Z4438 u39 39) u103 103),(R Z7656 u24 24),Z386⟩,⟨Z1229,Z5122,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z5958,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6874 u54 54),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z541,Z4746,Z541,Z541⟩,⟨(R Z1408 u92 92),Z5267,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),Z6272,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3512,(R Z7210 u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4916,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5466,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),(R Z6498 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4190 u84 84),(R Z7532 u108 108),(R u38 Z266 38)⟩,⟨(R (R Z1119 u24 24) u54 54),Z5036,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨Z2942,Z6793,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),Z4496,(R (R Z7692 u54 54) u92 92),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨Z3323,(R (R Z6987 u54 54) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z560,Z4773,Z560,Z560⟩,⟨(R Z1439 u60 60),(R Z5322 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6313 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3595,(R (R Z7293 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R (R (R Z7448 u16 16) u54 54) u80 80),(R u65 Z125 65)⟩,⟨(R Z931 u84 84),(R Z4942 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),Z6548,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z305,(R Z4258 u84 84),(R Z7576 u24 24),Z305⟩,⟨Z1142,Z5068,Z1142,Z1142⟩,⟨(R Z1870 u108 108),Z5688,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z3021 u60 60),(R Z6820 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z486,Z4568,Z7735,Z486⟩,⟨Z1333,Z5209,Z1333,Z1333⟩,⟨Z2230,(R Z6076 u108 108),Z2230,Z2230⟩,⟨Z3393,(R (R Z7073 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z586 u16 16),Z4801,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6341 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3645,Z7314,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4841 u39 39) u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5403 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2512 113),Z6392,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z4070,(R (R (R Z7472 u16 16) u80 80) u108 108),Z174⟩,⟨Z991,Z4973,Z991,Z991⟩,⟨Z1799,Z5566,Z1799,Z1799⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6668,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z357,Z4350,(R (R Z7637 u24 24) u92 92),Z357⟩,⟨Z1183,Z5102,Z1183,Z1183⟩,⟨(R u56 Z2050 56),Z5768,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6848,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z510,Z4708,(R Z7787 u54 54),Z510⟩,⟨Z1376,(R (R Z5239 u39 39) u103 103),Z1376,Z1376⟩,⟨Z2260,Z6228,Z2260,Z2260⟩,⟨Z3464,(R (R Z7193 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z43 1)⟩,⟨Z768,Z4888,Z768,Z768⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4136,(R Z7506 u24 24),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5004 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5607,Z1826,Z1826⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R Z6779 u16 16) u80 80),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z395,Z4448,(R (R Z7662 u24 24) u54 54),Z395⟩,⟨(R (R Z1249 u84 84) u120 120),Z5131,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2145,(R (R Z5970 u16 16) u80 80),Z2145,Z2145⟩,⟨(R Z3237 u61 61),(R (R Z6932 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z545,Z4753,Z545,Z545⟩,⟨Z1412,Z5276,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3536,(R Z7229 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u1 Z91 1)⟩,⟨Z894,Z4923,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5483 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2587 49),(R Z6510 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,Z4202,(R (R Z7547 u54 54) u108 108),Z281⟩,⟨Z1124,Z5046,Z1124,Z1124⟩,⟨Z1850,(R (R Z5655 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u62 Z2965 62),Z6800,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z459,(R (R Z4522 u39 39) u103 103),(R (R Z7700 u54 54) u92 92),Z459⟩,⟨Z1307,Z5182,Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6006,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3328,(R Z7011 u54 54),Z3328,Z3328⟩⟩,⟨⟨Z564,Z4779,Z564,Z564⟩,⟨(R u29 Z1471 29),(R Z5335 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3615,(R (R Z7297 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3943 u39 39) u103 103),(R (R Z7453 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z936,(R Z4947 u84 84),Z936,Z936⟩,⟨Z1712,(R (R Z5524 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u56 Z2647 56),(R Z6574 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4263 u84 84),(R Z7582 u92 92),(R Z323 u39 39)⟩,⟨Z1146,(R Z5075 u84 84),Z1146,Z1146⟩,⟨(R u38 Z1925 38),Z5701,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z3026 124),(R (R Z6824 u24 24) u54 54),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z492,(R (R Z4627 u39 39) u103 103),(R Z7741 u108 108),Z492⟩,⟨Z1350,Z5215,Z1350,Z1350⟩,⟨Z2235,(R (R Z6112 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3401,(R (R (R Z7077 u16 16) u54 54) u80 80),Z3401,Z3401⟩⟩,⟨⟨Z593,Z4808,Z593,Z593⟩,⟨(R u93 Z1494 93),(R Z5362 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6352,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3671,Z7322,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R (R Z7338 u24 24) u54 54),(R u1 Z9 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4818 u39 39) u103 103),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1499 93),(R Z5372 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6364,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z147,Z4000,(R (R Z7459 u16 16) u80 80),Z147⟩,⟨Z960,(R (R Z4958 u39 39) u103 103),Z960,Z960⟩,⟨(R Z1759 u102 102),(R (R Z5534 u39 39) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2681,Z6594,Z2681,Z2681⟩⟩,⟨⟨Z334,(R Z4292 u84 84),(R Z7598 u108 108),Z334⟩,⟨(R Z1169 u24 24),(R Z5082 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z5727 u39 39) u103 103),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u124 Z3032 124),(R (R Z6832 u92 92) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z499,(R (R Z4646 u39 39) u103 103),(R Z7750 u108 108),Z499⟩,⟨(R Z1355 u92 92),Z5223,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3433,(R Z7110 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),(R (R Z4851 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z5424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6408 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,(R (R Z4091 u39 39) u103 103),(R (R (R Z7481 u16 16) u54 54) u80 80),Z185⟩,⟨Z999,(R (R Z4983 u39 39) u103 103),Z999,Z999⟩,⟨(R Z1814 u103 103),Z5580,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2792 56),(R Z6726 u54 54),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4402,(R Z7643 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z5823 u39 39) u103 103),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6856 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z519,Z4738,(R (R Z7818 u54 54) u108 108),Z519⟩,⟨Z1386,(R (R Z5250 u39 39) u103 103),Z1386,Z1386⟩,⟨(R Z2268 u60 60),(R Z6248 u24 24),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3493,(R (R Z7199 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),(R u65 Z64 65)⟩,⟨Z776,Z4907,Z776,Z776⟩,⟨(R u93 Z1582 93),Z5453,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R Z6472 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4159 u39 39) u103 103),(R Z7513 u92 92),(R u38 Z256 38)⟩,⟨(R u93 Z1088 93),Z5014,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,(R (R Z5625 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2895 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4472,(R (R Z7673 u24 24) u54 54),(R Z404 u80 80)⟩,⟨Z1254,Z5142,Z1254,Z1254⟩,⟨(R Z2158 u46 46),Z5980,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3263,(R (R (R Z6941 u16 16) u54 54) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z551,(R (R Z4760 u39 39) u103 103),Z551,Z551⟩,⟨Z1419,Z5292,Z1419,Z1419⟩,⟨(R u109 Z2324 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3575,(R (R Z7241 u92 92) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u1 Z102 1)⟩,⟨Z906,Z4931,Z906,Z906⟩,⟨(R u128 Z1641 128),Z5494,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2602 113),(R Z6522 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z294,(R (R Z4223 u39 39) u103 103),(R Z7568 u24 24),Z294⟩,⟨Z1134,Z5060,Z1134,Z1134⟩,⟨Z1860,(R (R Z5664 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u124 Z2987 124),Z6809,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z471,Z4531,(R Z7710 u92 92),Z471⟩,⟨Z1321,(R Z5197 u84 84),Z1321,Z1321⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z3339,(R (R Z7053 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z573,(R Z4789 u84 84),Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5344 u39 39) u84 84) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2411 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3632,(R (R (R Z7302 u16 16) u54 54) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7347 u92 92),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4826,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5377 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R Z6376 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z160,(R (R Z4020 u39 39) u103 103),(R (R Z7464 u16 16) u80 80),Z160⟩,⟨Z981,Z4965,Z981,Z981⟩,⟨(R Z1763 u102 102),Z5541,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2714 113),(R Z6632 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4312 u84 84),(R Z7607 u54 54),(R Z348 u103 103)⟩,⟨(R Z1173 u24 24),Z5090,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 (R u38 Z2042 38) 56),Z5737,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨Z3038,(R Z6837 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z503,Z4656,(R Z7771 u54 54),Z503⟩,⟨(R Z1359 u92 92),Z5228,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2246,(R Z6185 u24 24),Z2246,Z2246⟩,⟨Z3454,(R Z7116 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R (R Z7408 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z724,Z4861,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5431,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z6426,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z4100,(R Z7489 u24 24),(R Z191 u84 84)⟩,⟨Z1009,Z4991,Z1009,Z1009⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨Z2831,(R Z6741 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z382,Z4427,(R Z7648 u24 24),Z382⟩,⟨Z1198,(R (R Z5119 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z5842,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6864 u54 54) u108 108),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4743 u39 39) u103 103),Z531,Z531⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6258,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3500,Z7206,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4913 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5458,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R Z6488 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4170,(R Z7518 u92 92),(R u38 Z263 38)⟩,⟨(R Z1116 u24 24),(R (R Z5030 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,Z5632,Z1835,Z1835⟩,⟨(R u113 Z2933 113),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z429,(R (R Z4484 u39 39) u103 103),(R Z7689 u92 92),Z429⟩,⟨Z1278,(R (R Z5165 u39 39) u103 103),Z1278,Z1278⟩,⟨Z2171,Z5990,Z2171,Z2171⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z6966 u54 54),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z557,Z4769,Z557,Z557⟩,⟨Z1427,Z5302,Z1427,Z1427⟩,⟨(R u109 Z2356 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3589,(R Z7260 u54 54),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R (R Z7445 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z927,(R Z4939 u84 84),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),Z6536,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4250,(R (R Z7573 u24 24) u54 54),(R Z298 u102 102)⟩,⟨Z1139,(R (R Z5065 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1867,(R (R Z5682 u39 39) u103 103),Z1867,Z1867⟩,⟨Z3011,(R Z6813 u54 54),Z3011,Z3011⟩⟩,⟨⟨Z478,(R (R Z4559 u39 39) u103 103),(R (R Z7724 u54 54) u92 92),Z478⟩,⟨Z1328,(R Z5203 u84 84),Z1328,Z1328⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨Z3357,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z580,(R Z4798 u84 84),Z580,Z580⟩,⟨(R u93 Z1487 93),(R Z5351 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3641,(R Z7309 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7370 u108 108),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4833,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,Z4054,(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),Z166⟩,⟨(R Z985 u84 84),Z4969,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z5560 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6648 u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4338 u39 39) u103 103),(R (R Z7634 u24 24) u92 92),(R Z352 u103 103)⟩,⟨Z1179,Z5096,Z1179,Z1179⟩,⟨(R u56 Z2047 56),(R (R Z5762 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3051,Z6842,Z3051,Z3051⟩⟩,⟨⟨Z507,Z4692,(R Z7782 u54 54),Z507⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨Z2253,(R Z6208 u108 108),Z2253,Z2253⟩,⟨Z3460,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R (R Z7413 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R (R Z4878 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5437,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z6436,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4124,Z7495,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z4996,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,Z5601,Z1823,Z1823⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6768 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z389,(R (R Z4439 u39 39) u103 103),(R Z7658 u24 24),Z389⟩,⟨Z1230,Z5126,Z1230,Z1230⟩,⟨(R u109 Z2122 109),Z5962,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6875 u54 54),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z542,Z4750,Z542,Z542⟩,⟨(R Z1409 u92 92),(R (R Z5269 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6276 u54 54),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3527,Z7213,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3857,(R (R (R Z7431 u16 16) u24 24) u80 80),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4920,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5467,Z1604,Z1604⟩,⟨(R u49 Z2578 49),(R Z6500 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u38 Z267 38),Z4195,Z7533,(R u38 Z267 38)⟩,⟨(R Z1120 u54 54),Z5037,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨Z2946,(R Z6794 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4511,(R Z7697 u92 92),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5172,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2181,Z6000,Z2181,Z2181⟩,⟨Z3324,(R Z6996 u54 54),Z3324,Z3324⟩⟩,⟨⟨Z561,Z4774,Z561,Z561⟩,⟨(R u29 Z1468 29),(R Z5329 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R (R Z6314 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3596,(R (R Z7294 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R (R Z7449 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4944 u39 39) u84 84) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6552 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z308,(R Z4260 u84 84),(R Z7579 u92 92),Z308⟩,⟨Z1143,Z5072,Z1143,Z1143⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5692,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R Z3022 u60 60),(R Z6821 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z488,Z4572,(R Z7736 u54 54),Z488⟩,⟨Z1341,Z5210,Z1341,Z1341⟩,⟨Z2231,(R Z6084 u54 54),Z2231,Z2231⟩,⟨Z3395,(R (R Z7074 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z587 u16 16),Z4802,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5356 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6342 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3647,Z7318,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4842,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1527 93),(R Z5407 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z4075,(R (R (R Z7474 u16 16) u54 54) u80 80),Z176⟩,⟨Z992,Z4974,Z992,Z992⟩,⟨Z1800,Z5567,Z1800,Z1800⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6680 u54 54),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z360,Z4352,(R (R (R Z7638 u24 24) u54 54) u92 92),Z360⟩,⟨Z1184,Z5103,Z1184,Z1184⟩,⟨Z2074,Z5773,Z2074,Z2074⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6849 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z511,Z4733,(R Z7797 u108 108),Z511⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R Z2263 u60 60),(R (R Z6234 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3465,(R (R Z7194 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R (R Z7417 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4897,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4140,(R (R Z7507 u24 24) u54 54),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5005,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z5609 u39 39) u103 103),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R Z6780 u16 16) u80 80),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z398,Z4450,(R Z7663 u24 24),Z398⟩,⟨(R (R Z1250 u84 84) u120 120),Z5133,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2150,(R (R Z5972 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u128 Z3242 128),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z546,Z4754,Z546,Z546⟩,⟨Z1414,(R (R Z5285 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3540,(R (R Z7233 u24 24) u54 54),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u1 Z92 1)⟩,⟨Z896,Z4924,Z896,Z896⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5487 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z6512 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,Z4203,(R Z7552 u54 54),Z284⟩,⟨Z1125,Z5050,Z1125,Z1125⟩,⟨Z1851,Z5656,Z1851,Z1851⟩,⟨(R Z2970 u60 60),(R Z6801 u54 54),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z460,(R (R Z4523 u39 39) u103 103),(R Z7702 u92 92),Z460⟩,⟨Z1309,Z5186,Z1309,Z1309⟩,⟨(R Z2185 u108 108),(R Z6012 u54 54),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3331,(R (R Z7017 u54 54) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z565,Z4783,Z565,Z565⟩,⟨(R u29 Z1473 29),(R Z5339 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3617,(R (R Z7298 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z130 65)⟩,⟨Z941,(R Z4951 u84 84),Z941,Z941⟩,⟨(R u38 Z1723 38),Z5525,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2652 u60 60),(R Z6576 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z328,(R Z4264 u84 84),(R (R Z7583 u54 54) u92 92),Z328⟩,⟨Z1147,(R Z5076 u84 84),Z1147,Z1147⟩,⟨(R u38 Z1928 38),(R (R Z5709 u39 39) u103 103),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u124 Z3028 124),(R Z6826 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z495,(R (R Z4628 u39 39) u103 103),Z7742,Z495⟩,⟨Z1351,Z5216,Z1351,Z1351⟩,⟨(R Z2236 u108 108),Z6114,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3413,(R (R Z7078 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4812,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1495 93),(R Z5363 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u128 Z2469 128),(R Z6356 u24 24),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3675,Z7326,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R Z7339 u24 24),(R u1 Z10 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4819,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1500,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2496 49),Z6366,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z148,(R (R Z4017 u39 39) u103 103),(R (R (R Z7461 u16 16) u80 80) u108 108),Z148⟩,⟨Z962,Z4959,Z962,Z962⟩,⟨(R Z1760 u102 102),Z5535,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2705 u54 54) u61 61),Z6596,(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨Z340,(R Z4293 u84 84),Z7599,Z340⟩,⟨(R Z1170 u24 24),(R Z5083 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R Z5731 u39 39) u103 103),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z3033 124),(R Z6833 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z500,(R (R Z4647 u39 39) u103 103),(R Z7759 u54 54),Z500⟩,⟨(R Z1356 u92 92),Z5224,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2241,(R (R Z6176 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3434,(R (R Z7111 u24 24) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7405 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z720 u80 80),Z4852,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z5425,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4092 u39 39) u103 103),(R (R Z7483 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1003,Z4985,Z1003,Z1003⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨(R u56 Z2794 56),(R (R Z6733 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4404,(R (R Z7645 u24 24) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1195,Z5114,Z1195,Z1195⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5827 u39 39) u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z6857,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z522,Z4739,(R (R Z7823 u54 54) u108 108),Z522⟩,⟨Z1400,Z5253,Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R Z6250 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3495,(R (R Z7200 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u65 Z65 65)⟩,⟨Z830,Z4908,Z830,Z830⟩,⟨(R u93 Z1583 93),Z5454,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R (R Z6476 u24 24) u54 54),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z259,(R (R Z4160 u39 39) u103 103),(R (R Z7515 u92 92) u108 108),Z259⟩,⟨Z1091,Z5016,Z1091,Z1091⟩,⟨Z1832,(R (R Z5626 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2921 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4475,(R (R Z7678 u24 24) u54 54),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u46 46),(R Z5984 u24 24),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z6942 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z554,Z4761,Z554,Z554⟩,⟨Z1421,Z5293,Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3581,(R Z7242 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u1 Z103 1)⟩,⟨Z907,Z4932,Z907,Z907⟩,⟨(R u128 Z1647 128),Z5498,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2603 113),(R Z6524 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4224 u39 39) u103 103),(R Z7569 u24 24),(R Z295 u102 102)⟩,⟨Z1135,Z5061,Z1135,Z1135⟩,⟨Z1863,Z5667,Z1863,Z1863⟩,⟨(R u124 Z2988 124),Z6810,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z472,Z4551,(R (R Z7712 u92 92) u108 108),Z472⟩,⟨Z1322,(R Z5198 u84 84),Z1322,Z1322⟩,⟨Z2197,Z6024,Z2197,Z2197⟩,⟨Z3351,(R Z7056 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z574,(R (R (R Z4791 u39 39) u84 84) u103 103),Z574,Z574⟩,⟨(R u93 Z1484 93),(R Z5345 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6329 u16 16) u54 54) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3633,(R (R Z7303 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R (R Z7348 u54 54) u92 92),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4827,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,Z4024,(R (R Z7465 u16 16) u80 80),Z163⟩,⟨Z982,Z4966,Z982,Z982⟩,⟨Z1765,(R (R Z5543 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2719 113),(R (R Z6636 u54 54) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4314,(R Z7618 u54 54),(R Z349 u103 103)⟩,⟨Z1175,Z5091,Z1175,Z1175⟩,⟨(R u56 (R u38 Z2044 38) 56),Z5738,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨Z3042,Z6839,Z3042,Z3042⟩⟩,⟨⟨Z504,Z4671,(R Z7776 u108 108),Z504⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨Z2247,(R Z6192 u92 92),Z2247,Z2247⟩,⟨Z3455,(R Z7130 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R (R Z7409 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z745 u16 16),Z4867,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4104,(R Z7490 u92 92),(R Z192 u84 84)⟩,⟨(R Z1014 u24 24),Z4992,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1820,Z5593,Z1820,Z1820⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z383,Z4428,(R Z7652 u24 24),Z383⟩,⟨Z1199,Z5120,Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z5846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z6865 u108 108),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z536,Z4744,Z536,Z536⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R Z6266 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3505,(R Z7208 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4914,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5459,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R Z6494 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z264,Z4172,(R Z7520 u92 92),Z264⟩,⟨(R (R Z1117 u24 24) u54 54),(R (R Z5031 u39 39) u103 103),(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨Z1836,Z5633,Z1836,Z1836⟩,⟨(R u113 Z2934 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R (R Z7690 u92 92) u108 108),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2172,Z5992,Z2172,Z2172⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R Z6974 u24 24),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z558,Z4770,Z558,Z558⟩,⟨Z1430,Z5306,Z1430,Z1430⟩,⟨(R u109 Z2359 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3591,(R Z7265 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨Z929,(R Z4940 u84 84),Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5513 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6542 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4251,(R Z7574 u24 24),(R Z299 u102 102)⟩,⟨Z1140,Z5066,Z1140,Z1140⟩,⟨(R Z1868 u108 108),(R (R Z5686 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3018,(R (R Z6818 u24 24) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z481,(R (R Z4560 u39 39) u103 103),Z7733,Z481⟩,⟨Z1330,(R Z5207 u84 84),Z1330,Z1330⟩,⟨Z2212,(R Z6058 u92 92),Z2212,Z2212⟩,⟨Z3359,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z581,Z4799,Z581,Z581⟩,⟨(R u93 Z1488 93),(R Z5352 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R Z6336 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3642,Z7310,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R (R Z7378 u54 54) u108 108),(R u65 Z24 65)⟩,⟨Z671,Z4837,Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5397 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,Z4055,(R (R (R Z7470 u16 16) u80 80) u108 108),Z167⟩,⟨(R Z986 u84 84),(R (R Z4971 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R (R Z5561 u39 39) u103 103),Z1789,Z1789⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6656 u54 54),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z353,Z4341,(R (R Z7635 u24 24) u92 92),Z353⟩,⟨Z1180,Z5097,Z1180,Z1180⟩,⟨Z2048,(R (R Z5763 u39 39) u103 103),Z2048,Z2048⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6843 u54 54),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z508,Z4705,Z7783,Z508⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨Z2255,(R Z6216 u54 54),Z2255,Z2255⟩,⟨Z3462,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7414 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z750,(R (R Z4882 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1565 29),Z5438,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z6440,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4128 u84 84),(R Z7496 u54 54),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4997,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R (R Z2838 u103 103) u120 120),Z6771,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z391,Z4446,(R (R Z7660 u24 24) u108 108),Z391⟩,⟨Z1235,Z5127,Z1235,Z1235⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z543,Z4751,Z543,Z543⟩,⟨(R Z1410 u92 92),Z5270,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),Z6284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3528,Z7218,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4921 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z5481 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z4198,(R Z7534 u54 54),Z275⟩,⟨(R (R Z1121 u24 24) u54 54),Z5041,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨Z1847,Z5646,Z1847,Z1847⟩,⟨(R u62 Z2952 62),(R Z6795 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4512,(R (R Z7698 u92 92) u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5177,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R Z6002 u108 108),Z2182,Z2182⟩,⟨Z3325,(R Z7002 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z562,(R (R Z4776 u39 39) u103 103),Z562,Z562⟩,⟨(R u29 Z1469 29),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3613,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R Z7450 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z933 u84 84),(R Z4945 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,(R Z4261 u84 84),(R Z7580 u92 92),Z314⟩,⟨Z1144,(R Z5073 u84 84),Z1144,Z1144⟩,⟨(R u109 Z1917 109),Z5693,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z3023 u60 60),(R (R Z6822 u24 24) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z489,Z4587,Z7737,Z489⟩,⟨Z1342,Z5211,Z1342,Z1342⟩,⟨Z2232,Z6094,Z2232,Z2232⟩,⟨Z3397,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4805 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5357 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6344 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3649,(R Z7320 u24 24),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R (R Z7401 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4844,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1528 93),(R Z5411 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6396,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z4079,(R (R Z7475 u16 16) u80 80),Z178⟩,⟨Z993,Z4978,Z993,Z993⟩,⟨Z1811,Z5571,Z1811,Z1811⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨Z366,Z4374,(R (R Z7639 u24 24) u92 92),Z366⟩,⟨Z1186,Z5104,Z1186,Z1186⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z5817 u39 39) u103 103),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6850,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z512,Z4734,(R (R Z7798 u54 54) u108 108),Z512⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨(R Z2265 u60 60),(R (R Z6236 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3467,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R (R (R Z7418 u16 16) u54 54) u80 80),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z4904,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),Z5447,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),(R Z6456 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z4144,(R Z7508 u24 24),Z244⟩,⟨(R u93 Z1077 93),Z5006,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5610,Z1828,Z1828⟩,⟨(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4452,(R (R Z7667 u24 24) u108 108),(R Z400 u80 80)⟩,⟨(R Z1251 u120 120),Z5137,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨(R u128 Z3243 128),(R (R Z6937 u16 16) u80 80),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z547,Z4755,Z547,Z547⟩,⟨Z1415,(R (R Z5286 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2321 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3559,(R Z7238 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u1 Z99 1)⟩,⟨Z900,Z4926,Z900,Z900⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5488,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z6516 u54 54) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4211,Z7555,Z285⟩,⟨Z1128,(R Z5057 u84 84),Z1128,Z1128⟩,⟨Z1854,Z5657,Z1854,Z1854⟩,⟨(R u124 Z2975 124),Z6802,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z465,(R (R Z4524 u39 39) u103 103),(R (R Z7705 u92 92) u108 108),Z465⟩,⟨Z1311,(R Z5194 u84 84),Z1311,Z1311⟩,⟨(R Z2186 u108 108),Z6014,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3333,(R Z7022 u54 54),Z3333,Z3333⟩⟩,⟨⟨Z567,(R Z4784 u84 84),Z567,Z567⟩,⟨(R u29 Z1474 29),(R Z5340 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3618,(R (R Z7299 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3983,(R (R Z7455 u16 16) u80 80),Z139⟩,⟨Z957,Z4952,Z957,Z957⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u124 Z2662 124),Z6580,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z329,(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7584 u92 92),Z329⟩,⟨Z1148,(R Z5077 u84 84),Z1148,Z1148⟩,⟨(R u38 Z1931 38),Z5716,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u124 Z3029 124),(R Z6829 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z496,(R (R Z4630 u39 39) u103 103),(R Z7743 u54 54),Z496⟩,⟨Z1352,Z5217,Z1352,Z1352⟩,⟨(R Z2237 u108 108),Z6116,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3417,(R (R Z7080 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4813,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 Z2475 128),(R Z6358 u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3677,(R (R Z7332 u24 24) u92 92),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38575 ok38575)
