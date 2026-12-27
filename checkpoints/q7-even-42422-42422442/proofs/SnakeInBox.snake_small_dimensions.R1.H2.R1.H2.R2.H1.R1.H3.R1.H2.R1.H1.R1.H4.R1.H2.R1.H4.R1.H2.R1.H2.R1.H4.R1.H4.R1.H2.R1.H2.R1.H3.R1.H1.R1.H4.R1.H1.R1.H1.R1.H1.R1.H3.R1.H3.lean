import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050655733727352) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 8855446057362144362542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 991319) (lf 882806691161735176) (lf 991319) (lf 991319)) (lf 14020088513050675347548)) (node (node (lf 11342520453) (lf 136351522422836) (lf 11342520453) (lf 11342520453)) (node (lf 7010591510958326464662) (lf 1080987063388209236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 12349194254) (lf 1892547) (lf 1892547)) (lf 3178801)) (node (node (lf 118209782145159) (lf 9150341752166807830558) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 738675560972320788) (lf 8523341855) (lf 8523341855)) (node (lf 9224444023324234301610) (lf 8707745990788493377558) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 7896107275837910876200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 138004548485228) (lf 13490495625) (lf 13490495625)) (node (lf 68727329415221) (lf 108857020432432) (lf 68727329415221) (lf 68727329415221)) (lf 819747502097350696))) (node (node (node (lf 7158066364012550996100) (lf 139648580960286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587)) (lf 1148555360443678910)) (node (node (lf 13758734477) (lf 123158187999296) (lf 13758734477) (lf 13758734477)) (node (lf 864792845495992488) (lf 747682759421771784) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1876133) (lf 7305649324896429572116) (lf 1876133) (lf 1876133)) (lf 3408193)) (node (node (lf 10551816850382935736334) (lf 9297942726354516951070) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926223028272) (lf 101165137092630) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507057823917) (lf 11006246948) (lf 132507057823917) (lf 132507057823917)) (lf 11275624488)) (node (node (lf 11342749833) (lf 8855446054063609479208) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472097464516) (lf 1071965573368102982) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135043461982863540) (lf 1071965575314260038) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918828892922937388))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025331) (lf 8855355995265201438784) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101305037) (lf 882806691430170636) (lf 15101305037) (lf 15101305037)) (lf 3293449)) (node (node (lf 9597722761) (lf 136353133035596) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 698136016963354636) (lf 1564851) (lf 1564851)) (node (lf 1892519) (lf 7305793440084505690132) (lf 1892519) (lf 1892519)) (lf 3375437)) (node (node (lf 1368227) (lf 9150503881753393463326) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 11007123492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735087) (lf 134151425392676) (lf 8523735087) (lf 8523735087)) (lf 1335380)) (node (node (lf 59926672416781) (lf 900814489111822380) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583965257) (lf 1130538762373087342) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 129755526299716) (lf 140204444672183) (lf 140204444672183)) (lf 864790095440904244))) (node (node (node (lf 4765048839) (lf 112161863598126) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 9150548940839411433544) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 828752500919402510) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 12080816274) (lf 138553498501216) (lf 12080816274) (lf 12080816274)) (node (lf 12953559221) (lf 1130537656284774412) (lf 12953559221) (lf 12953559221)) (node (lf 16711983273) (lf 747680004737122326) (lf 16711983273) (lf 16711983273)) (lf 3195245)) (node (node (lf 8412490009117514285188) (lf 7527046293573482151976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 16845832240) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856946225) (lf 891803991053746214) (lf 62129856946225) (lf 62129856946225)) (lf 16912449603)) (node (node (lf 26941189349391) (lf 819750795330633774) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 675614716265152520) (lf 1761367) (lf 1761367)) (lf 9372058511608756486326) (lf 1080969474624847936)))) (node (node (node (node (lf 1106053) (lf 95668115193886) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 7379517383576880857140) (lf 35737416622125) (lf 35737416622125)) (node (lf 794697) (lf 1071957875511640072) (lf 794697) (lf 794697)) (lf 114852565098911132447113276)) (node (node (lf 900812293645844612) (lf 109963377180726) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361651826838) (lf 1144046255204073556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 891790796914212878) (lf 1925283) (lf 1925283)) (lf 3375413)) (node (node (lf 963870385950048390) (lf 774706002963824670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 101165472841748) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930605) (lf 1062931982679932950) (lf 68727060930605) (lf 68727060930605)) (lf 3506557)) (node (node (lf 26940786663461) (lf 7896125290236420390952) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 2056376) (lf 13758980235) (lf 13758980235)) (node (lf 68727329300533) (lf 655408) (lf 68727329300533) (lf 68727329300533)) (lf 1008898686447255592))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 918834385179476022) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 78074720927756) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 25840603750411) (lf 139650862661696) (lf 25840603750411) (lf 25840603750411)) (node (lf 1116998273120764072) (lf 138001058430984) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16443547845) (lf 7231871355800711905300) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 86441664369572064459407374) (lf 7084369466302363254814) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 1071941933532561430) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127590605) (lf 1071957877390688292) (lf 139104127590605) (lf 139104127590605)) (lf 11678277678)) (node (node (lf 3154485291) (lf 7527055302971760164908) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 13288824902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 15839199340) (lf 2023543) (lf 2023543)) (lf 1116987276527599660))) (node (node (node (lf 13221666949) (lf 112161729380396) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 1135012667535818816) (lf 101716973625493) (lf 101716973625493)) (node (lf 794719) (lf 882782498147827724) (lf 794719) (lf 794719)) (lf 3162383)) (node (node (lf 9530605704) (lf 15033172052) (lf 9530605704) (lf 9530605704)) (node (lf 1466539) (lf 738675560435449868) (lf 1466539) (lf 1466539)) (node (lf 16577781959) (lf 891794095449096212) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 29140078370853) (lf 1144001175227105310) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 138001058676774) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507192058031) (lf 1098969576328527910) (lf 132507192058031) (lf 132507192058031)) (lf 14362001475)) (node (node (lf 130303739125925) (lf 918828887621337132) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 16846340214) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310421719) (lf 13288210502) (lf 140204310421719) (lf 140204310421719)) (lf 1116991674574110772))) (node (node (node (lf 13355786375) (lf 131953073193006) (lf 13355786375) (lf 13355786375)) (node (lf 11437512780695877238806) (lf 1117004865827668044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101313244) (lf 8781388847497343172622) (lf 15101313244) (lf 15101313244)) (lf 3227943)) (node (node (lf 2080563219) (lf 139654083887216) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 747682759824424974) (lf 16980091061) (lf 16980091061)) (node (lf 16174882985) (lf 9076545764274534137878) (lf 16174882985) (lf 16174882985)) (lf 3408241)) (node (node (lf 30239321546759) (lf 7527055300772736909352) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453701) (lf 10402529328) (lf 44535120453701) (lf 44535120453701)) (node (lf 13577312605488510795824) (lf 130853024677926) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 17047249022)) (node (node (lf 25841409253391) (lf 9371765740242601426990) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426780905495) (lf 9002749773083725561864) (lf 65426780905495) (lf 65426780905495)) (lf 136905775554745) (lf 1117002669690388552)))) (node (node (node (node (lf 1597573) (lf 109961766567966) (lf 1597573) (lf 1597573)) (node (lf 62126769446959) (lf 8265006135112823734324) (lf 62126769446959) (lf 62126769446959)) (node (lf 761931) (lf 8707745983091911983112) (lf 761931) (lf 761931)) (lf 1139548160517701820)) (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (node (lf 136901614297269) (lf 9150593984532266614870) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315693637) (lf 6124994653782087483412) (lf 7315693637) (lf 7315693637)) (lf 3408183)) (node (node (lf 188425) (lf 9150359766565317345310) (lf 188425) (lf 188425)) (node (lf 12819226783) (lf 1130512368053829652) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091627) (lf 134150485868566) (lf 139104396091627) (lf 139104396091627)) (lf 3408255)) (node (node (lf 101716168335525) (lf 9298077839840896450600) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 138001863278660) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641320629) (lf 16375513136) (lf 136905641320629) (lf 136905641320629)) (lf 1134999476013858856))) (node (node (node (lf 4630618117) (lf 11274977320) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 9150548930943806783542) (lf 1482805) (lf 1482805)) (node (lf 9224371956932425629850) (lf 82472767504396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443)) (node (node (lf 10671480971) (lf 131954818023496) (lf 10671480971) (lf 10671480971)) (node (lf 516139) (lf 1130512367248523272) (lf 516139) (lf 516139)) (node (lf 7449927751) (lf 882786895388868628) (lf 7449927751) (lf 7449927751)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 9297978755151535980574) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 90170355744804) (lf 680003) (lf 680003)) (node (lf 9298240007368016167116) (lf 8707755005684329529380) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 12214362166)) (node (node (lf 11611234443) (lf 9150404810258172526636) (lf 11611234443) (lf 11611234443)) (node (lf 7449747471) (lf 138004682096720) (lf 7449747471) (lf 7449747471)) (node (lf 66528440148023) (lf 891820483728162884) (lf 66528440148023) (lf 66528440148023)) (lf 819750800632234030))) (node (node (node (lf 1543577607) (lf 131952938975276) (lf 1543577607) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 8855446067257749012544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054815) (lf 9395896332) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 12013723795) (lf 17046683732) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 138001058463756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16175128777) (lf 129752305074196) (lf 16175128777) (lf 16175128777)) (lf 3318163)) (node (node (lf 95119098552453) (lf 9298122870339612098590) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026930679425286276) (lf 91269867634726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144046262788374758) (lf 891813892429758502) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 15033172035)) (node (node (lf 846771849111306380) (lf 963864884029325356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323383) (lf 15838576720) (lf 140204310323383) (lf 140204310323383)) (lf 1116992774085738550))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 9150666036628746534988) (lf 105015777091751) (lf 105015777091751)) (node (lf 106994141370981130044981282) (lf 747675608838094862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 30238650327059) (lf 6641584558137745408030) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592303) (lf 891797947900542990) (lf 4362592303) (lf 4362592303)) (node (lf 1080990369708572840) (lf 1107967979624464406) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3309941)) (node (node (lf 88859811120685952352403462) (lf 810740297540993064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1269808) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194349) (lf 12348686384) (lf 16175194349) (lf 16175194349)) (lf 810737553727979550)) (node (node (lf 91277957943849737030778894) (lf 918829987132964910) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951382) (lf 747672310303211528) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056315) (lf 117653516222531)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (node (lf 62126769446953) (lf 7896125296833490157620) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827037) (lf 8707754990291166740488) (lf 1827037) (lf 1827037)) (lf 14093884496544365527102)) (node (node (lf 11610988683) (lf 109964048269376) (lf 11610988683) (lf 11610988683)) (node (lf 106115288703145) (lf 2056219) (lf 106115288703145) (lf 106115288703145)) (node (lf 6778560549) (lf 82473304375316) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 1302683) (lf 7527055295275178770462) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 738675561106538518) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 139104127639725) (lf 91270471270436) (lf 139104127639725) (lf 139104127639725)) (lf 3539327)) (node (node (lf 12416524455) (lf 1116985074618368040) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 16845930564) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641205941) (lf 1062957276547874884) (lf 136905641205941) (lf 136905641205941)) (lf 810742501865848876))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (node (lf 11363464594523139899412) (lf 7527172407557188288576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8389402717) (lf 747674507178983436) (lf 8389402717) (lf 8389402717)) (lf 3547567)) (node (node (lf 11745353871) (lf 13690896460) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 1071941932593037320) (lf 1548467) (lf 1548467)) (node (lf 6912794663) (lf 101165002522644) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 15033958558) (lf 9371846796239801221150) (lf 15033958558) (lf 15033958558)) (node (lf 1728707) (lf 1130512369127571492) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 108862657576996) (lf 1957999) (lf 1957999)) (lf 13422362691)) (node (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 1130534364192292972) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538391) (lf 1062957271447371844) (lf 136905775538391) (lf 136905775538391)) (lf 1080959579020197934))) (node (node (node (lf 2617368583) (lf 98967723868206) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 9150503904843137646664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 828744804337893390) (lf 15101321431) (lf 15101321431)) (lf 3522847)) (node (node (lf 3556941829) (lf 138552827412566) (lf 3556941829) (lf 3556941829)) (node (lf 8389140541) (lf 1062934733606715404) (lf 8389140541) (lf 8389140541)) (node (lf 16712081637) (lf 828752501456273430) (lf 16712081637) (lf 16712081637)) (lf 3514795)) (node (node (lf 125906229502117) (lf 9372062969021915398174) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1098969578946330662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144046262788341934) (lf 1107986674543935526) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 16644333688)) (node (node (lf 8707709974640019669132) (lf 8855446056262632734764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7852433477) (lf 666607517010395144) (lf 7852433477) (lf 7852433477)) (node (lf 9372063017957968363702) (lf 135255903092846) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 918839888039215168))) (node (node (node (lf 1122313) (lf 12080283700) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 1080981565829988436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876163) (lf 9529851918) (lf 1876163) (lf 1876163)) (lf 3408175)) (node (node (lf 118209782145171) (lf 7527028273677414498334) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 1062934733740933134) (lf 4228309023) (lf 4228309023)) (node (lf 7449976939) (lf 101165136740374) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 100617059360903) (lf 7896026211044618059816) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899512329) (lf 138001998348358) (lf 4899512329) (lf 4899512329)) (node (lf 16443662547) (lf 1507376) (lf 16443662547) (lf 16443662547)) (lf 1144003926154002462)) (node (node (lf 131403384938639) (lf 9150503890549486485550) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885333) (lf 882780298319101960) (lf 8120885333) (lf 8120885333)) (lf 2089211) (lf 138549404860500))))) (node (node (node (node (node (lf 90119) (lf 1144052856904466556) (lf 90119) (lf 90119)) (node (lf 1071961176664227982) (lf 9371954891426951331886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794709) (lf 891813890416492552) (lf 794709) (lf 794709)) (lf 14020088513050675347516)) (node (node (lf 13490004101) (lf 138550545711156) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925158) (lf 1135030259721961556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 7305793436785970806798) (lf 1892515) (lf 1892515)) (lf 3211569)) (node (node (lf 819742003734659206) (lf 9297915704756752678942) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 747682760227078164) (lf 12953575607) (lf 12953575607)) (node (lf 1941613) (lf 107762206408726) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 8855337967672552390696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514207752328) (lf 130854233006190) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727597867093) (lf 13288128560) (lf 68727597867093) (lf 68727597867093)) (lf 918826688060915747))) (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 9371954894725486215220) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 130851011411976) (lf 1827027) (lf 1827027)) (lf 1148555360443547838)) (node (node (lf 112711552835717) (lf 131954281152576) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120780468) (lf 85221278351368) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443613413) (lf 9002749779680795328532) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 10551960965571011592206) (lf 6715425577628246376478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011888) (lf 882790749182656534) (lf 175926223011888) (lf 175926223011888)) (node (lf 139104396091597) (lf 882806693040783396) (lf 139104396091597) (lf 139104396091597)) (lf 13087604776)) (node (node (lf 12416524425) (lf 9150666016837537234984) (lf 12416524425) (lf 12416524425)) (node (lf 990904631520952460) (lf 1130534361642156102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117027414004498612) (lf 13289062470) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 918841537910636588))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573477) (lf 963875879145603136) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980386013) (lf 101164465651724) (lf 16980386013) (lf 16980386013)) (lf 3326217)) (node (node (lf 1171597) (lf 138552156323916) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 698139315498287116) (lf 1564843) (lf 1564843)) (node (lf 16577847527) (lf 882786896194338836) (lf 16577847527) (lf 16577847527)) (lf 3490125)) (node (node (lf 1400995) (lf 9298077834343338311710) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 16845668388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203907735787) (lf 101166210220070) (lf 140203907735787) (lf 140203907735787)) (lf 688195)) (node (node (lf 59926403915789) (lf 8265042159511796252716) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096337) (lf 16846274670) (lf 7584096337) (lf 7584096337)) (node (lf 136905775440087) (lf 130855037943876) (lf 136905775440087) (lf 136905775440087)) (lf 98966985932852))) (node (node (node (lf 9597689991) (lf 11677630510) (lf 9597689991) (lf 9597689991)) (node (lf 11437260579116744491030) (lf 9298239987019668127816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114587295) (lf 7231862345302922264590) (lf 17114587295) (lf 17114587295)) (lf 3326245)) (node (node (lf 98966046916740) (lf 139653010145376) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559213) (lf 10403020812) (lf 12953559213) (lf 12953559213)) (node (lf 15369576617) (lf 828753600967917590) (lf 15369576617) (lf 15369576617)) (lf 3244397)) (node (node (lf 8412526037914533249156) (lf 774711500521963560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 107762541953072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856716849) (lf 1071947978161913894) (lf 62129856716849) (lf 62129856716849)) (lf 16913031292)) (node (node (lf 26941189316623) (lf 7896026214343152943150) (lf 26941189316623) (lf 26941189316623)) (node (lf 7986667591) (lf 82472499068936) (lf 7986667591) (lf 7986667591)) (lf 2039929) (lf 1116998271643877440)))) (node (node (node (node (lf 1138821) (lf 98966650126366) (lf 1138821) (lf 1138821)) (node (lf 62125695688749) (lf 8264961099116549947444) (lf 62125695688749) (lf 62125695688749)) (node (lf 991329) (lf 12349145096) (lf 991329) (lf 991329)) (lf 1139548161054703836)) (node (node (lf 1006739467) (lf 112162400469046) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 1144050653250650196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1071934784022380558) (lf 1990851) (lf 1990851)) (lf 3391797)) (node (node (lf 963870386419851398) (lf 7895981169550786134046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 101165002874900) (lf 12819292335) (lf 12819292335)) (node (lf 62129722466349) (lf 1107967979624726550) (lf 62129722466349) (lf 62129722466349)) (lf 3539325)) (node (node (lf 22542605918217) (lf 8265060171711282511912) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246155) (lf 891820488761327684) (lf 15772246155) (lf 15772246155)) (node (lf 68727329169461) (lf 1071986461069115440) (lf 68727329169461) (lf 68727329169461)) (lf 1080971124227833896))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 7896125297933001785398) (lf 16308953267) (lf 16308953267)) (node (lf 1728667) (lf 5534689831825006821388) (lf 1728667) (lf 1728667)) (lf 3187075)) (node (node (lf 2080497675) (lf 13422461000) (lf 2080497675) (lf 2080497675)) (node (lf 516157) (lf 882790748243132424) (lf 516157) (lf 516157)) (node (lf 16443547813) (lf 747678907372978196) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 10671546511) (lf 7527091324072197799966) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 10066550806) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 1107986674409717796) (lf 139104127590573) (lf 139104127590573)) (lf 12080930868)) (node (node (lf 3020251147) (lf 8264925065921484406828) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097415308) (lf 16845946950) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69827109511283) (lf 15973417070) (lf 69827109511283) (lf 69827109511283)) (lf 1135001675037114412))) (node (node (node (lf 13221798021) (lf 11543412780) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025317) (lf 1144019866924777536) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620447) (lf 891789697402585100) (lf 8523620447) (lf 8523620447)) (lf 3244303)) (node (node (lf 1204243) (lf 16107044948) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 747682759690207244) (lf 1466523) (lf 1466523)) (node (lf 16577781927) (lf 108861583835156) (lf 16577781927) (lf 16577781927)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 8265105202209998159902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649893058) (lf 882796796832153638) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140203907735727) (lf 1107976775717486630) (lf 140203907735727) (lf 140203907735727)) (lf 14362894422)) (node (node (lf 103915460010125) (lf 7896125292435443646508) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 630578717843881992) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310421687) (lf 129755660517446) (lf 140204310421687) (lf 140204310421687)) (lf 1135006073083625524))) (node (node (node (lf 10134610055) (lf 136351119769646) (lf 10134610055) (lf 10134610055)) (node (lf 11437512784544503480342) (lf 1135019264605585484) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843877) (lf 9002749776382260445198) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 3691241495) (lf 138555109113976) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 85221681004558) (lf 16980091053) (lf 16980091053)) (node (lf 16711753897) (lf 91269531746326) (lf 16711753897) (lf 16711753897)) (lf 3457393)) (node (node (lf 88858040197222780681601030) (lf 7895990182247599030312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 129752774836272) (lf 4899528773) (lf 4899528773)) (node (lf 13577312605488510795824) (lf 134151559610406) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 756694358199435294)) (node (node (lf 61026049777679) (lf 7896071250339426730030) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 90169080578056) (lf 135804116066455) (lf 135804116066455)) (lf 16712130745) (lf 1144024267454660680)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 35737416605737) (lf 9150449850652492824628) (lf 35737416605737) (lf 35737416605737)) (node (lf 1007711) (lf 9002893888271801679880) (lf 1007711) (lf 1007711)) (lf 9335178535360133824700)) (node (node (lf 1206988890263601156) (lf 136351656640566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106115288719529) (lf 9371954913417183887446) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693605) (lf 828744804740546580) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 172041) (lf 9297933719155262193694) (lf 172041) (lf 172041)) (node (lf 17114325167) (lf 1062934734143586324) (lf 17114325167) (lf 17114325167)) (node (lf 132507057873101) (lf 828753601907441700) (lf 132507057873101) (lf 132507057873101)) (lf 3441023)) (node (node (lf 92919941079177) (lf 9371864816135868874792) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 1062957274601717828) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576181) (lf 16509747248) (lf 139104664576181) (lf 139104664576181)) (lf 1135014319756378152))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412517) (lf 9371909859828724056118) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 738667307924226060) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 11745222795) (lf 136352864600136) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 85221278613512) (lf 417835) (lf 417835)) (node (lf 7449927719) (lf 9932505108) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 1581215) (lf 7527136360068471586846) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 101166076878884) (lf 1614019) (lf 1614019)) (node (lf 9298240007368016167084) (lf 8781541981979301953572) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 12886237248)) (node (node (lf 15772000427) (lf 7379562415175108132908) (lf 15772000427) (lf 15772000427)) (node (lf 7449665551) (lf 135250333057104) (lf 7449665551) (lf 7449665551)) (node (lf 69826975031351) (lf 8707755023276515573828) (lf 69826975031351) (lf 69826975031351)) (lf 864786796906020910))) (node (node (node (lf 2617319431) (lf 136350985551916) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 9298239982621621616704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1040479) (lf 828743704826249230) (lf 1040479) (lf 1040479)) (lf 3440927)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 882790748511567884) (lf 1548349) (lf 1548349)) (node (lf 16175128745) (lf 130851816718356) (lf 16175128745) (lf 16175128745)) (lf 3375457)) (node (node (lf 125905692598437) (lf 9371909846634584522782) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 1062940781927301158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9372026984762366017710) (lf 101166210482214) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 15033983072)) (node (node (lf 1062952877763674276) (lf 1008900880974118956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 828743704423596040) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 15972810832) (lf 140204310192311) (lf 140204310192311)) (lf 1135014320695902262))) (node (node (node (lf 13355901063) (lf 105565196386356) (lf 13355901063) (lf 13355901063)) (node (lf 105015777091735) (lf 9298239989218691383372) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 47832447049751) (lf 6715371534432717832222) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 1130512367651176462) (lf 4362592287) (lf 4362592287)) (node (lf 1117019166727536808) (lf 10066722838) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3252619)) (node (node (lf 100617059377319) (lf 7896017203845363302440) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528713) (lf 2056240) (lf 4899528713) (lf 4899528713)) (node (lf 16175186156) (lf 129754720993328) (lf 16175186156) (lf 16175186156)) (lf 900809546275553310)) (node (node (lf 96218744414351) (lf 7896125293534955274286) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108003719927611542) (lf 9002758780282980319240) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1024123) (lf 131948912214083)))) (node (node (node (node (lf 1335435) (lf 131951999451166) (lf 1335435) (lf 1335435)) (node (lf 11216124826914795126824) (lf 1008905279020630068) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1810643) (lf 108860778528776) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718)) (node (node (lf 13758472331) (lf 112163071557696) (lf 13758472331) (lf 13758472331)) (node (lf 136902151184565) (lf 698134917183275016) (lf 136902151184565) (lf 136902151184565)) (node (lf 1941733) (lf 738671705970737172) (lf 1941733) (lf 1941733)) (lf 3522875)) (node (node (lf 1269907) (lf 783713202218582046) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 747682760361295894) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 130307900154029) (lf 101166076002340) (lf 130307900154029) (lf 130307900154029)) (lf 10940039198)) (node (node (lf 11342766217) (lf 1134999473396285480) (lf 11342766217) (lf 11342766217)) (node (lf 130306960629957) (lf 108862053679174) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664461493) (lf 1098986073566904388) (lf 139104664461493) (lf 139104664461493)) (lf 819749701120606252))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (node (lf 11363716799950764785700) (lf 900825484228100160) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6241820749) (lf 101164465389580) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 96217938911371) (lf 117661435084876) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 1130534357481406472) (lf 1548459) (lf 1548459)) (node (lf 1958119) (lf 1062950677062189076) (lf 1958119) (lf 1958119)) (lf 3227975)) (node (node (lf 303139) (lf 7896125284738862252062) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1062939682415673380) (lf 1613893) (lf 1613893)) (node (lf 8523751535) (lf 11006509092) (lf 8523751535) (lf 8523751535)) (lf 13423370312)) (node (node (lf 26941055131685) (lf 8265006130714777223212) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223437) (lf 1130537662727225452) (lf 6510223437) (lf 6510223437)) (node (lf 136905775538359) (lf 1071964470836330564) (lf 136905775538359) (lf 136905775538359)) (lf 1116988376039227438))) (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 963880277192114248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114603743) (lf 82472901722126) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 5704687637) (lf 139652339056726) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 1071941932861472780) (lf 4094074925) (lf 4094074925)) (node (lf 16175112393) (lf 7305649325995941199894) (lf 16175112393) (lf 16175112393)) (lf 3539297)) (node (node (lf 125905692565637) (lf 9372080983420424912926) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 11141341222) (lf 118210990497927) (lf 118210990497927)) (node (lf 1144045712696983726) (lf 12349390886) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 16643981379)) (node (node (lf 1062952877763625100) (lf 9298276000423524368428) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5704818709) (lf 81372987424776) (lf 5704818709) (lf 5704818709)) (lf 9372063017957968232630) (lf 105564055699520))) (node (node (node (lf 9740205152082650513412) (lf 117659824472116) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968418983) (lf 1117010363385823316) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 891813890819145742) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 100615985488007) (lf 7895963155152276619294) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 1071941932995690510) (lf 8523341879) (lf 8523341879)) (node (lf 16040960235) (lf 1062950677196406806) (lf 16040960235) (lf 16040960235)) (lf 3187075)) (node (node (lf 127005875364007) (lf 8265006128515753967656) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416009) (lf 12349300816) (lf 5436416009) (lf 5436416009)) (node (lf 16577880243) (lf 891820483057057840) (lf 16577880243) (lf 16577880243)) (lf 774711505823563816)) (node (node (lf 855780147877691534) (lf 9371864819434403758126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 712789) (lf 74772159791112) (lf 712789) (lf 712789)) (lf 2056435) (lf 1135024766928781398))))) (node (node (node (node (node (lf 548871) (lf 92369580261406) (lf 548871) (lf 548871)) (node (lf 8781505959233624260750) (lf 9372062977818008420398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 696393) (lf 101164197216264) (lf 696393) (lf 696393)) (lf 14020088513050675216444)) (node (node (lf 110512261111941) (lf 139650057355316) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925142) (lf 1144037459110920276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 882783597659455502) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 963857191810515078) (lf 6641602572536254922782) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 85222083657748) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930667) (lf 891795194960723990) (lf 68727060930667) (lf 68727060930667)) (lf 3441021)) (node (node (lf 8486322024707295297670) (lf 9298059825442386935848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 630859) (lf 138004682702958) (lf 630859) (lf 630859)) (node (lf 68727597867061) (lf 129749620490288) (lf 68727597867061) (lf 68727597867061)) (lf 918841537642201128))) (node (node (node (lf 872488965) (lf 95668786282536) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 9372080995515052818484) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 135249057988616) (lf 1827019) (lf 1827019)) (lf 1148555359906676926)) (node (node (lf 918828891447050372) (lf 136352327729216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1116994424628740264) (lf 137997836484616) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15906676933) (lf 90169885884436) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 10551960982613777399830) (lf 7896017198347805163550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575609) (lf 891797948437413910) (lf 12953575609) (lf 12953575609)) (node (lf 139104396091565) (lf 891813892295540772) (lf 139104396091565) (lf 139104396091565)) (lf 11544059948)) (node (node (lf 828755251310133384) (lf 9298275998224501112872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062962225558880396) (lf 1098987171132375110) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135041812513980596) (lf 129754720993360) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 963864889196724268))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 1008911876090396736) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353229) (lf 1062950676525318156) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 1171593) (lf 139651667968076) (lf 1171593) (lf 1171593)) (node (lf 1564827) (lf 1130484879725854732) (lf 1564827) (lf 1564827)) (node (lf 16040911047) (lf 8707745989688981749780) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 1466531) (lf 9371864810638310735902) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 91269867372582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507192090799) (lf 882796790993518630) (lf 132507192090799) (lf 132507192090799)) (lf 1597524)) (node (node (lf 90673421238059478307651620) (lf 8855337969871575646252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 16375832692) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775440055) (lf 134153572876356) (lf 136905775440055) (lf 136905775440055)) (lf 1008905283517022260))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 963882476215369804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 7305649321597894688782) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 12080816260) (lf 136355548954736) (lf 12080816260) (lf 12080816260)) (node (lf 16980123837) (lf 698140415144149006) (lf 16980123837) (lf 16980123837)) (node (lf 16712081609) (lf 7231871356900223533078) (lf 16712081609) (lf 16712081609)) (lf 3285391)) (node (node (lf 1368103) (lf 8264916056523206393896) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 108862053597232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722499121) (lf 1107976775717748774) (lf 62129722499121) (lf 62129722499121)) (lf 17046986878)) (node (node (lf 61026184060967) (lf 8264961095818015064110) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839052823) (lf 828752500516749320) (lf 5839052823) (lf 5839052823)) (lf 8121147509) (lf 1135014321366990912)))) (node (node (node (node (lf 1204357) (lf 100066161770526) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 9150404814656219037748) (lf 35737416622121) (lf 35737416622121)) (node (lf 991305) (lf 7305793433487435923464) (lf 991305) (lf 991305)) (lf 1139548161054703804)) (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (node (lf 106115288719541) (lf 1144052852273938516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990819) (lf 9530114062) (lf 1990819) (lf 1990819)) (lf 3424565)) (node (node (lf 1543675913) (lf 8264916051025648255006) (lf 1543675913) (lf 1543675913)) (node (lf 12819292319) (lf 882790749048438804) (lf 12819292319) (lf 12819292319)) (node (lf 68726792233005) (lf 10066984982) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 26940786663433) (lf 8855355982071061905448) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 112434528969722038816768052) (lf 15838576688) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1116985077504344104))) (node (node (node (lf 1409392645) (lf 109962437656616) (lf 1409392645) (lf 1409392645)) (node (lf 16308920467) (lf 8855355989767643299894) (lf 16308920467) (lf 16308920467)) (node (lf 2056395) (lf 7231790286609372577804) (lf 2056395) (lf 2056395)) (lf 3195139)) (node (node (lf 3154370575) (lf 117661166649416) (lf 3154370575) (lf 3154370575)) (node (lf 499763) (lf 1130511267736879112) (lf 499763) (lf 499763)) (node (lf 15369543845) (lf 91269397528596) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 12819095703) (lf 8264961087021922041886) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 10067337238) (lf 581699) (lf 581699)) (node (lf 130307497500845) (lf 12349374500) (lf 130307497500845) (lf 130307497500845)) (lf 13087703092)) (node (node (lf 7181017131) (lf 9371729710346070769708) (lf 7181017131) (lf 7181017131)) (node (lf 7449747527) (lf 129752774836304) (lf 7449747527) (lf 7449747527)) (node (lf 69827109511255) (lf 16376070260) (lf 69827109511255) (lf 69827109511255)) (lf 1144008874291871788))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 8265105220901695832128) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338079) (lf 108861046964236) (lf 6510338079) (lf 6510338079)) (lf 3424537)) (node (node (lf 10134659219) (lf 16643981396) (lf 10134659219) (lf 10134659219)) (node (lf 1400987) (lf 85221546786828) (lf 1400987) (lf 1400987)) (node (lf 15503777959) (lf 1062930883168305172) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 8855401012569777553438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 891803996086911014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140203773485231) (lf 11140464678) (lf 140203773485231) (lf 140203773485231)) (lf 15033172003)) (node (node (lf 130304812884133) (lf 8265060173910305767468) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078755400) (lf 76974940848136) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805995245751) (lf 130855172161606) (lf 135805995245751) (lf 135805995245751)) (lf 900819991971561526))) (node (node (node (lf 11208351879) (lf 138550143057966) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 1144026463994544204) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 9076536752677232869390) (lf 876647) (lf 876647)) (lf 3309863)) (node (node (lf 5838725143) (lf 139654620758136) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 101165472792590) (lf 1564735) (lf 1564735)) (node (lf 1117024664420122824) (lf 101165136478230) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 8264925063722461151272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 130852286480432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792661942320) (lf 107764488110128) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 774708756708950046)) (node (node (lf 91277957943850287122169894) (lf 8265006131814288850990) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951430) (lf 828753600028393480) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712114361) (lf 1080976073842098252)))) (node (node (node (node (lf 1335431) (lf 10603888670) (lf 1335431) (lf 1335431)) (node (lf 62125695672361) (lf 9298023803242437673012) (lf 62125695672361) (lf 62125695672361)) (node (lf 778267) (lf 9076680864566774104072) (lf 778267) (lf 778267)) (lf 14093884496544902529086)) (node (node (lf 9887797121270128132100) (lf 138550679928886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136902151184567) (lf 9372026971011221946454) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564549) (lf 7231799298206673846292) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 153933104447496) (lf 6715398556030482104350) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325151) (lf 1071941933398343700) (lf 17114325151) (lf 17114325151)) (node (lf 132507057873069) (lf 7305658340891777351716) (lf 132507057873069) (lf 132507057873069)) (lf 3473791)) (node (node (lf 11342766245) (lf 963862685006069800) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 1071964473856475204) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028069) (lf 891820490707484740) (lf 139104933028069) (lf 139104933028069)) (lf 1144006675268616232))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (node (lf 33538661720085) (lf 9150593966940080570422) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321749) (lf 7305649320498383061004) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 10671480967) (lf 138551887888456) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558540946620442) (lf 137997836746760) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7986798663) (lf 882806691967041556) (lf 7986798663) (lf 7986798663)) (lf 3342661)) (node (node (lf 1843359) (lf 7896071241543333707806) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 882795697320525860) (lf 1630403) (lf 1630403)) (node (lf 8855504637150434525356) (lf 9002902910864219226148) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13087801408)) (node (node (lf 11745452171) (lf 7527136367765052981292) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879407054918) (lf 1269840) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 113038991888536552793096246) (lf 8781541999571487998020) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 900815593925050414))) (node (node (node (lf 4764803079) (lf 138550008840236) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 9298276011418640646208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778271) (lf 81373390077966) (lf 778271) (lf 778271)) (lf 3473695)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 891797947766325260) (lf 4362575925) (lf 4362575925)) (node (lf 16711999689) (lf 134150351650836) (lf 16711999689) (lf 16711999689)) (lf 3408225)) (node (node (lf 99517145063557) (lf 9298239963929923944478) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 1071947981182058534) (lf 1630279) (lf 1630279)) (node (lf 1080995317913796782) (lf 1062950678270148646) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16107462768)) (node (node (lf 1062944631225090188) (lf 1080958476085788716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 134156257230956) (lf 135805189939383) (lf 135805189939383)) (lf 1144014371850010678))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 9372026965513663807564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 101164599607310) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 100615985488019) (lf 7084306415907579953182) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 85221681266702) (lf 8523358271) (lf 8523358271)) (node (lf 1117024664419893416) (lf 882806692101259286) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3277175)) (node (node (lf 96218610196615) (lf 9150395800859894513704) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416069) (lf 107764488822852) (lf 5436416069) (lf 5436416069)) (node (lf 7986913395) (lf 130854232637488) (lf 7986913395) (lf 7986913395)) (lf 1116982328389730334)) (node (node (lf 131403384971431) (lf 8265060175009817395246) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 91268592222216) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1040507) (lf 136350381572180)))) (node (node (node (node (lf 1335443) (lf 136350046027806) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333678124) (lf 8265105214304626065460) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810635) (lf 1098953083654373384) (lf 1810635) (lf 1810635)) (lf 140204310388927)) (node (node (lf 11610988677) (lf 12885590080) (lf 11610988677) (lf 11610988677)) (node (lf 136901614280873) (lf 698139315229851656) (lf 136901614280873) (lf 136901614280873)) (node (lf 2007269) (lf 828752501322055700) (lf 2007269) (lf 2007269)) (lf 3350935)) (node (node (lf 1269899) (lf 8855220868584682405918) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 85222217875478) (lf 175926223028284) (lf 175926223028284)) (node (lf 139104396091621) (lf 891802890870849572) (lf 139104396091621) (lf 139104396091621)) (lf 10603749406)) (node (node (lf 101716168319113) (lf 8265105207707556298792) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 138001997496390) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135043461982863588) (lf 13154844740) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 864785697394393132))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (node (lf 11363716799950764785684) (lf 8855337980866691924032) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8389369941) (lf 76971183046668) (lf 8389369941) (lf 8389369941)) (lf 3211529)) (node (node (lf 96217938911367) (lf 123158993305676) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 10402988040) (lf 1548443) (lf 1548443)) (node (lf 2023655) (lf 1098979474081218580) (lf 2023655) (lf 2023655)) (lf 3260743)) (node (node (lf 319523) (lf 8265060166213724373022) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 1071946881670430756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 69826572574767) (lf 129753378816036) (lf 69826572574767) (lf 69826572574767)) (lf 13691543628)) (node (node (lf 26941055082509) (lf 8855301941074556616748) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 15838961772) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672231) (lf 1098986069003206724) (lf 140204444672231) (lf 140204444672231)) (lf 1144009973803499566))) (node (node (node (lf 2617434119) (lf 105564793733166) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 1080973869248577608) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 6125057700878335901710) (lf 15101321375) (lf 15101321375)) (lf 3195173)) (node (node (lf 98966046916740) (lf 131956428636256) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107765) (lf 1130534357749841932) (lf 8389107765) (lf 8389107765)) (node (lf 16175112361) (lf 9076536757075279380502) (lf 16175112361) (lf 16175112361)) (lf 3162467)) (node (node (lf 6641602578041397330052) (lf 6420241649148895789096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 16845684774) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1974385) (lf 7305793449980110340134) (lf 1974385) (lf 1974385)) (lf 16644595832)) (node (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 828744803935240200) (lf 7852433429) (lf 7852433429)) (lf 9150697582724241866934) (lf 105558753960000))) (node (node (node (lf 11342520455) (lf 123157382692916) (lf 11342520455) (lf 11342520455)) (node (lf 135802505322663) (lf 1135024762163740756) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925351) (lf 101164599869454) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 118208171532423) (lf 8264898036627138740254) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 1130534357884059662) (lf 4228243487) (lf 4228243487)) (node (lf 15906726059) (lf 12349259798) (lf 15906726059) (lf 15906726059)) (lf 3219847)) (node (node (lf 6715398561535624495238) (lf 7527172394363048755240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 16845832272) (lf 13490512069) (lf 13490512069)) (node (lf 9224480056519836713138) (lf 107757508788272) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783718705078321192)) (node (node (lf 1071961176664260774) (lf 1080959575597416494) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794711) (lf 1098953083654111240) (lf 794711) (lf 794711)) (lf 2056427) (lf 1117015863829921888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568603549726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 9372080992216517935150) (lf 26941189365801) (lf 26941189365801)) (node (lf 991317) (lf 1062950676256882696) (lf 991317) (lf 991317)) (lf 14020088513050138345532)) (node (node (lf 13490266249) (lf 105565330604086) (lf 13490266249) (lf 13490266249)) (node (lf 9076626847213796245654) (lf 1135039055815114836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315)) (lf 3309873)) (node (node (lf 963870386419851410) (lf 7527046288075924013086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 101165002088468) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930637) (lf 108861718052886) (lf 68727060930637) (lf 68727060930637)) (lf 3473789)) (node (node (lf 1384489) (lf 918826688598081576) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 1507483) (lf 15772262603) (lf 15772262603)) (node (lf 66528305913909) (lf 130849266335792) (lf 66528305913909) (lf 66528305913909)) (lf 107213658685480))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (node (lf 16308936883) (lf 7896071254737473241142) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 6051171644292049518604) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780456) (lf 101165472743432) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15906676901) (lf 828753600833699860) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 10551960982613777399822) (lf 8264952079822667284510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559225) (lf 85222218137622) (lf 12953559225) (lf 12953559225)) (node (lf 132507057627309) (lf 1062950678135930916) (lf 132507057627309) (lf 132507057627309)) (lf 13087637548)) (node (node (lf 1400875) (lf 7379481350381815316524) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1107994370387132486) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135043461982748852) (lf 1507408) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1080958479508570156))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447573) (lf 1116998268757901376) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826911) (lf 12349177868) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 1155209) (lf 14362001492) (lf 1155209) (lf 1155209)) (node (lf 2056383) (lf 698140415009931276) (lf 2056383) (lf 2056383)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 1351717) (lf 1116979577060229150) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 101166211096614) (lf 125907840344261) (lf 125907840344261)) (node (lf 140203907735783) (lf 91264834207782) (lf 140203907735783) (lf 140203907735783)) (lf 14362632278)) (node (node (lf 95119232770189) (lf 9298059827641410191404) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 16846323828) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775308983) (lf 1062958370958999622) (lf 136905775308983) (lf 136905775308983)) (lf 1080962877555081268))) (node (node (node (lf 11208302727) (lf 123156980039726) (lf 11208302727) (lf 11208302727)) (node (lf 11437512784544503578646) (lf 1080976068271833164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457348688) (lf 8707601871202370748430) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211559)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 16712081577) (lf 747680006884605974) (lf 16712081577) (lf 16712081577)) (lf 3375473)) (node (node (lf 30239724216359) (lf 7379481348182792060968) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 138001997414448) (lf 1646665) (lf 1646665)) (node (lf 1657386792662171728) (lf 11140726822) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 17046683715)) (node (node (lf 61026184060943) (lf 9150404811357684154414) (lf 61026184060943) (lf 61026184060943)) (node (lf 7986667543) (lf 7231862342004387381256) (lf 7986667543) (lf 7986667543)) (lf 16712130805) (lf 918844288233209928)))) (node (node (node (node (lf 1335429) (lf 105563719991326) (lf 1335429) (lf 1335429)) (node (lf 62125695688745) (lf 864790090139303988) (lf 62125695688745) (lf 62125695688745)) (node (lf 778333) (lf 882780299124572168) (lf 778333) (lf 778333)) (lf 1139548161054572732)) (node (node (lf 7453250302387237781643) (lf 123157516910646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107974313) (lf 8855446079352376918102) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 188437) (lf 8855211861385427648542) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 891797948303196180) (lf 17114325175) (lf 17114325175)) (node (lf 110016382146554406048989228) (lf 130851950936086) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707)) (node (node (lf 26940786647049) (lf 9150503887250951602216) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 107762542051396) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028083) (lf 15972810800) (lf 139104933028083) (lf 139104933028083)) (lf 1116999921246863400))) (node (node (node (lf 2483134469) (lf 112161460944936) (lf 2483134469) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 8265105215404137693238) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663131) (lf 828744804203675660) (lf 1663131) (lf 1663131)) (lf 3219847)) (node (node (lf 9961448981879698046982) (lf 123158724870216) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516147) (lf 891797947497889800) (lf 516147) (lf 516147)) (node (lf 1892455) (lf 101165002260500) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 12819095695) (lf 9150404802561591132190) (lf 12819095695) (lf 12819095695)) (node (lf 614467) (lf 747687708499165220) (lf 614467) (lf 614467)) (node (lf 139104127393965) (lf 7305793448880598712356) (lf 139104127393965) (lf 139104127393965)) (lf 12215148598)) (node (node (lf 11745468587) (lf 7896017206044386557996) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 130852286480464) (lf 5436399631) (lf 5436399631)) (node (lf 69827109511223) (lf 16510287990) (lf 69827109511223) (lf 69827109511223)) (lf 810743601377476654))) (node (node (node (lf 1006706695) (lf 123156845821996) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 9371909865326282195008) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523604055) (lf 1062926485121794060) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 14161191059) (lf 16912449620) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 101165472776204) (lf 2056363) (lf 2056363)) (node (lf 16712081639) (lf 9932767252) (lf 16712081639) (lf 16712081639)) (lf 3539291)) (node (node (lf 99517413531813) (lf 9150548917749667250206) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 1130512369261789222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773452463) (lf 882806693175001126) (lf 140203773452463) (lf 140203773452463)) (lf 15033720928)) (node (node (lf 130303739076749) (lf 9371864818334892130348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 7231763262812585050120) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 135253218738246) (lf 140204310323415) (lf 140204310323415)) (lf 963870386754863158))) (node (node (node (lf 13355835527) (lf 139649654702126) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 8855446073854818779212) (lf 101717107957911) (lf 101717107957911)) (node (lf 843843) (lf 90169483231246) (lf 843843) (lf 843843)) (lf 3326247)) (node (node (lf 5838921751) (lf 139654889193596) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 882790748645785614) (lf 4362592311) (lf 4362592311)) (node (lf 1117024664420122792) (lf 82468741185558) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3195253)) (node (node (lf 88859811120682653817520134) (lf 7379508369780556333096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 138004682096688) (lf 5436416071) (lf 5436416071)) (node (lf 1657386792527724592) (lf 108863999754288) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 783715955963707422)) (node (node (lf 91277957943850287122169870) (lf 7527172397661583638574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917328870719638) (lf 7231871349203642138632) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905708437688) (lf 1135019269370642508)))) (node (node (node (node (lf 1597575) (lf 117658348077086) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 9298059832039456702516) (lf 62126769446957) (lf 62126769446957)) (node (lf 104576584825608356753915930) (lf 107761266884616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902398014)) (node (node (lf 1207006484530044932) (lf 139650191573046) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 136901614297257) (lf 9372063005305799114848) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852564517) (lf 675621313334919188) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 253979) (lf 7084333437505344225310) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 16845537300) (lf 1581121) (lf 1581121)) (node (lf 139104127639757) (lf 9002758795676143108132) (lf 139104127639757) (lf 139104127639757)) (lf 3506559)) (node (node (lf 101716168335497) (lf 1008898681950863400) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 13154607172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104933028021) (lf 107764488208452) (lf 139104933028021) (lf 139104933028021)) (lf 783720904101576748))) (node (node (node (lf 4630814725) (lf 131952670539816) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 9371954895824997842998) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 90169349013516) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 11745222791) (lf 139651399532616) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 1062934733338279944) (lf 1564861) (lf 1564861)) (node (lf 7986798631) (lf 891813891221798932) (lf 7986798631) (lf 7986798631)) (lf 3162439)) (node (node (lf 1843393) (lf 8855301933377975222302) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 891802896575283236) (lf 1663171) (lf 1663171)) (node (lf 9298226494919463764140) (lf 9076689887159191650340) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13423108168)) (node (node (lf 15772016811) (lf 864785692092792876) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407054862) (lf 2056272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140204444672243) (lf 108864805060676) (lf 140204444672243) (lf 140204444672243)) (lf 918841538044854318))) (node (node (node (lf 1543626759) (lf 139649520484396) (lf 1543626759) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 918844280784126024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523603999) (lf 6051207674188580175886) (lf 8523603999) (lf 8523603999)) (lf 3490079)) (node (node (lf 3556941843) (lf 136353804124246) (lf 3556941843) (lf 3556941843)) (node (lf 4362575917) (lf 85221547048972) (lf 4362575917) (lf 4362575917)) (node (lf 16711999657) (lf 738672805482364950) (lf 16711999657) (lf 16711999657)) (lf 3490145)) (node (node (lf 99517413499013) (lf 9372026940224896368670) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1130534359494672422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144046262788374702) (lf 1071957877524906022) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 16107724912)) (node (node (lf 1062952877763674252) (lf 1135001672419541036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089988771729391762) (lf 7305577260705321746440) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372063017957968363734) (lf 135255768875116) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 900825489529700416))) (node (node (node (lf 7305658333200028598407) (lf 112162266251316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669479) (lf 9372062994310682837068) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 78070694674446) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 118208171532435) (lf 7379454321087469649950) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 137998239399950) (lf 4228309039) (lf 4228309039)) (node (lf 1117024664285675688) (lf 891813891356016662) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3342711)) (node (node (lf 127005875314855) (lf 9297969753449839362088) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 108864000450630) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577896691) (lf 135252279214128) (lf 16577896691) (lf 16577896691)) (lf 1135014319085289502)) (node (node (lf 131404458746023) (lf 8855355985369596788782) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798001593970114710) (lf 101164196954120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072827) (lf 136347495596099)))) (node (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 9150548929844295155764) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 9127460872) (lf 2056413) (lf 2056413)) (lf 1148555360443678942)) (node (node (lf 13758472325) (lf 117660629778496) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184553) (lf 738675560167014408) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876165) (lf 7231862348601457147924) (lf 1876165) (lf 1876165)) (lf 3375425)) (node (node (lf 1302559) (lf 9150368773764572102686) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 101165472858134) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132507057823949) (lf 1098968476816900132) (lf 132507057823949) (lf 132507057823949)) (lf 13087522846)) (node (node (lf 12416524453) (lf 9371909852132142661672) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 1062958374113345606) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618513076) (lf 108863999836230) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 900814494413422636))) (node (node (node (lf 13221568645) (lf 95669054717996) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740197) (lf 7896125303430559924288) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369933) (lf 9395634188) (lf 8389369933) (lf 8389369933)) (lf 3227913)) (node (node (lf 783713206178758790) (lf 131955086458956) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 16845438984) (lf 2056381) (lf 2056381)) (node (lf 1892551) (lf 12349243412) (lf 1892551) (lf 1892551)) (lf 3342663)) (node (node (lf 1351843) (lf 8855355976573503766558) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 1107975678689460260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584210991) (lf 130852890460196) (lf 7584210991) (lf 7584210991)) (lf 13691805772)) (node (node (lf 59926672416805) (lf 7527172396562072010796) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223433) (lf 1099009161364930670) (lf 6510223433) (lf 6510223433)) (node (lf 140204444672215) (lf 13153992772) (lf 140204444672215) (lf 140204444672215)) (lf 819754099167117364))) (node (node (node (lf 4764917767) (lf 109962840309806) (lf 4764917767) (lf 4764917767)) (node (lf 65424633258023) (lf 1117002666804412488) (lf 65424633258023) (lf 65424633258023)) (node (lf 17114587351) (lf 738668407435853838) (lf 17114587351) (lf 17114587351)) (lf 3227941)) (node (node (lf 10000416900) (lf 136354475212896) (lf 10000416900) (lf 10000416900)) (node (lf 8389107757) (lf 1098963530625744908) (lf 8389107757) (lf 8389107757)) (node (lf 16711983305) (lf 90170020102166) (lf 16711983305) (lf 16711983305)) (lf 3342691)) (node (node (lf 8412526040113757855906) (lf 7379472340983537303592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 12349300784) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856946257) (lf 882796791798988838) (lf 62129856946257) (lf 62129856946257)) (lf 16912769148)) (node (node (lf 26941189349415) (lf 8264952088618760306734) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 7231799291609604079624) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957162926262) (lf 1008911880586788928))) (node (node (node (lf 13490004103) (lf 131953475846196) (lf 13490004103) (lf 13490004103)) (node (lf 135801968320663) (lf 1144031961552699476) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 1071957875914293262) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 118209782210711) (lf 8855193846986918133790) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 16845488142) (lf 8523341871) (lf 8523341871)) (node (lf 16040943787) (lf 882787995705966614) (lf 16040943787) (lf 16040943787)) (lf 3375485)) (node (node (lf 8486322024707362447522) (lf 900812290088566824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512009) (lf 129754721378412) (lf 13490512009) (lf 13490512009)) (node (lf 2007157) (lf 13153894448) (lf 2007157) (lf 2007157)) (lf 810740302842593320)) (node (node (lf 1071952929991475342) (lf 1116988373153251374) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 712777) (lf 9127198728) (lf 712777) (lf 712777)) (lf 2072701) (lf 1135043456478969976))))))
set_option maxRecDepth 524288 in
private def p23956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60e0cb806702823a6426381f503ee060a337c69d0cdd3c4e1c483a68307060c788c26d05a138f622f8e5e84ff050413f8e3c9dbf050413b84cb02fd15e60a08ede87af0cb478840d38af210c406983d686870cac1a1416f827a05ba0c2c071028209fc0c2400582820012788c3e506ad3afe09e8ebe800b09d40024f0f80de0d9276fc4cb1dbd3c360248e7a8c831b44320807a9e1701d47184f098c82086c36886869e0f0cd403983eb06c53c161b386629cc7112c73146e18dfa1b82781c19b0111192637d86489ddf070424883951ddd3c06332821a9dff00ec0444efd8256041234bc70f0d2e0ad2765c13d031a3b2a77dc5770bad3be624d84fb0ae214d21b0c33506c13bde19a84bf06c30dfc1b046f7828200122dac5b50dee19ba77ac2e303a13b6e76d8eb686a30ccc1a84ef388ea155274ac4bd09dd199674a86649dc30e047704ef184f20422774c333008a3ba2777c4f90a1d3bb6240848300413bae19a849b008a0df4774c39f069d3b9e2db848e84fb015425a427b84f609f41684ee58ae23b7237bc69d0ded3b8e0a081829dc3127c2794edf84ee060a76ec4fb0aa93b6e09982a69db315c425d85549daf15c47214ed58ae21552769c1b705a13b4601583f49d9f04f425b826102dd3b3609e84b902dd39662608e589d97078c0b64ec983ba02fa763c0411cf512d619684b507c60d5a762c5750b693b0e004801301bd3b0621283a09d7f07940b643f5865612541ec834287e70fcc21183f49c7f01d471f4df7866637da75ec4b507d20d5a75dc6d10c810a260328088850f0a1c16082889d7312742f684f28c971bcc3254eb7801a00240814eb58012041272bc5770bd217721aec33506b9096e037836084af096c15c8256800b01d4002410b883e10641878622820f042c00981068ddb170472b45a7827e010c0ae45a18b4e11dc2d046758dda19d2524c5850b0e2922759c1a903dd3ac618582809d5f0334082414b827600bc0e1814a8bbf13ec29b45db8bb611fc2ef418589960612756c3051c693aae199844106a51a6e38c82b50d561a6a349c6f90d253aa613c83ee8ddf1ae437e86ee9d4f050c0d880209d4b00542474ea3865a01841ab4ea184460b4274fc2bd059a074274ec141098e123a74dc6a90c753a461b88e909d33065c263806703013a5e03d865d8cba1bf431e46858de61a1274ac6fb0d013a467488e9500f51ade03d86b71d2b1bec31d4e93835e07ea748c32d027a199435b816f0b620d5a747c4bb09dd3a3615a869f0e1e1a5a745c2f106353a2616c860286830cac1a04e878df61ada742c421085e0e8a741c13b0295180e2f986029d0307ec2aa4e7f8be60b7430145798bf615e273ec555035e0b422bcc579086139ee06680de9cf3118c18a86249cef17e422f85d30c4539d608b82f901d60492739c11705fa02b40934e5385e2394a738c2df0a1a181a737c467063e39b636b86d90d4d18462fc830908b6188c26182e50886184427d80e49cd7116c73446e9887e141c3744e698bf20c243124e67888a1842317c53b1ba503962fb860f0c2215dc251848e81c3038400680e4833b04fc01e84ab049606740b1462d800e18bc3164e658bf216dc31184230af9398e23386191cc337a4369464d8df2193272fc3130c4d397624f834a9cb712840ca84f09cb3050413a81990305395e18786209cab08ac1684e5385b20c7a313c5f90c4d3946199813f00960082727c37d0cc50e6e252839b06a52bee57e8afb08613936256804b069d1ace36886b29c971bf432e4663897e392231ac6350cc5023e08e808e86bf0cd41af4e49866a0d82723c4c5099a07f271bc1411c6d38fe19a8e3e9c6f13040c1464f9c6e193a722c539040137d631b86548c0317cc30046c79bea1b1a721c4fb0aa139062fc8185098e132c3134e3f899a0d8271ec4cb030538ee0a081849c7303340814e378e1e1b4a71ac1af04010d9619a83649c6738842334e31866a13341b24e2f828213340c24e2d835e14940eb46478de6191a362c70f0d891b8e37986e29c57110c4614e298aee1672713c441074538961748e238bee1842357c6fd0d5d001626681828003001400084910a1e0d0437186f30d6118de31b86c68ce71c0c3394e218e021b5270fc6b30da2198270ec2e31c1918862fc86209c37161416e86049c331b9c2b54e178d1a1be438244f7835e07f227ac4f508e613da70ac47f090a1542709c47308ea1542386c4c30bb11b9e386870f0dcd1bae31b86ea9c2337a437f4e0f828605141684e0d835e075a6f1c5f50a76378a705cdf9063938266fc831a9c0f053c17381d08d171c0c3454e05866e0ce42184e03847e37ea700c335098a01cc1b04dff844637ea6fec2d9116937ee0d782e705a137e638086a09bef12a41a846dd8cb61aa637d86648ab30c8c15545578aae11f42ac46398c721aa233fc6390cfd18ae31586dd08e137d637687148cf71bb433d46778e1e19da6f9c0cd00411ba62b586070dd21c0638187009bdb17d46f64df18d3e37be387864e9bdb115408b853b060218640938deb8e2e195e36c86569bd31c3c3864de785720a0a6f2c2e703a5378e17a84530c32378618f83238e1a1c3c34f43218786112423342ab86460aac190456d842214fc2b64ddf870e0e82538c3c3077629c26eec2ef0641376e28082cd0861) (q (ReplayFast.packedGroup 6 0x239a7b3c5b30c2d3d9617d85af0c2d3d8e05c82008e13384c25d84f08d9313040bf467f8cfe1b2234ec69d0e113d86255815e9ebf12142984f5d81ce16a41424f5b82e607ea7acc4a102bd3d5e039835e9eab12647654f5389423d4601e81609e9f0dfc66d4df380d637ca7a6c4b902d93d2e74b8eca83b701b40ed4efd80d63bf27a4c0ef1d990eae16d822107553d1e22d86229e8b01bc7744f43872220ba4c0c3df13011906320866c8deb01b437a4de7804e0de46f34f2f895a3cba7a0c66d06ce1902795c0471e550f5e1eb813a9e7f06540b1424f808e12ac12781629e7b12a41a94f3b895a012c1a94f398d0a086a79bc48508ea168a79ac0251e67013c03d4f3183220012797c04b06a13cb612480dc9d7f12cc75f4f2b833e1284794c24902c53c9e03986629e4b0e34791c499068119a624c86689e430e1c2804f1f84460a1278ec6b50c8601ea78dc49f06a13c6603786629e0712fc1be8eb89df701ec77bce9b02d93bbe26681809d9700bc0de8e829d8b12ac0b14ebd88320fc2748c4731c9139c601e80889c870b9c7064e4181420e9271dc067011137de25081609bcf0f6c1a14d3787ca0dbc1ab4d35895a058a698c2c303ad34562568160994701a477b4c9d80d2198a1d5c1a905ee0ad43488266874b0e9420e83aa867f00d419f41db83f2131c71d40cd819a076c75746f583f21bd21ebc23101c1017e02f83d698db163c2474c6b823e04e2632c3030651318e265818098c306dc2474c5f88fa14c20cbc19718dd1bf626186fc832f065c62ec3af1a75065e0cb837f1a71315e2328138984f384c7474a618976126c2b884ee867f0f6c19f46f9893a12f42f384ee8d970c3c16845e19c2a178235ec4430c1519ae26283648c9711041d041978c9619ac35e80670dd21be462b8c65032e022401f803b0d95065e0cb8c608df31af403386e91c8234ea365c4c103361b2c37c8eb907ca043c52d83d919451be60878c9c8d97043c64f46bd8cd6192c69d8cdb18be315c62e8c650df212ec68a80c7184e318c6308eb918d612e402e83e506ae1aec35e86990d9631b427a8a610aba102c1e64c6d8bc617ac63682611d89318e1c683910de6318a4c0c495068523de4c080ed11ed34760f1816c9a2b068c6304c5f9a76336c72046f3807e0d32335cd3b0de619ac66d836f18c91bce379803f186b019c781466b9a761bcc01f864b18be336c61a81a31a3a0ebc24f8e6b00ae34540f18e431a6e379c13081710cd61b2c69884bb1bee13cc69a85e31d8939ae25e85eb09e5390e25784b709e617ac69b4c5f9a76336c62f4d1d86de347270dc4bd0bce3bea6f3c3e507ce34da6edc6990d611bce66d86f29a67085c6f14d3187620ebc6994cdb80d20d7a650c4630261317e1b78d24986b0dbc66d4b398712023a4d9cb37167210c2318c6310cd9192e69d80651bb60034011803f0072386c082810904ba379c3258133075e309c6318c5f072230d478c8c5d09721be425d882d18c23ae4635849506821ab43548171041a083c4d94c359cb23182334c3910681192e6f38ddb001a0194082811f0212386c1af803b007200fc0118d3b18ca30d46978ca101160e4468e864b09820f6c19f86b10c8e02541d881c11a6634c424d857109e1192e68e8c65186a022c12e8d151a4a01640f18279015e34dc32584b70cd1386e032835f1bb600fc70d4e41875e34e270dc6f31a7519a633481709bcf02046edc0651a760d7c04481a318cf31841d78d24947b1a7c18e49b3984e317c51e857103aa319c0e089b298d3379c194470f894a0d3a381c30b05051bf670a85d68df712ec72146f9875e0eb463446f5898e0602379c37506de34ba374c4cd06c51b9625b8e9081a7381406946df80c6392236cc5f30dd11b5e0a08e408da317f46ed46cf8ac23bba366c0531d9518461968ebc8c1317cc738433d8c2239aa090c1170241049e08b8126829b17cc304413b82760532195c32b06790cfe195833e868b0cac1a24129822e04a2092c1170249048e08b812282e304f40b8416b827a05aa1abc32d06ad05b609e816c8c2b17d430a461b8bea186a30bc5f50c2d1aae2f98e1a8c0b17cc30246078be6181a30cc5f50c31196635586588d871b6436b469d8db21b0a319c69d0c65190e34e86428c631b44318468d8df21a3215ac703056918a638786288d1f1c3c34746cb8dca1bd234cc6f30d95191637e8644800f1bec00344718dbe11c220bc6cf082d18a63668416856b1a6415a40078c52001a318c631000d18ce31980069d9b0184766427d86e609f212dc33504b5052e249814a9ccf17dc7334e7388aa39ca1cdc333073539761998e5c9cb7130472d4e2b888238aa06ac11b01a915f62fd857c8c3f17e430f46238bf2188a312c5f90c4906060a0818082ff05040bf4163827e058a0afc13f02bd058609f816082fb05040be434d86660d321a9c33306a514062fe85008c1f17dc307460d8bee1832305c5f70c150d8e19a8362845f0514117415d827e0572098c1190261184e2fb8612869f0ccc1a7434b86660d2a13fc07104fd3c1e2648f069cb301c472c4e77861e39da73cc5f91cf138be03a8e2e9c9b0ccc7264f1980b6018462e4f1785920b0c14141db816200820eac1d50576076a78ac0691c913ba62628e489d3313ec2984dff894a3ba20fac30b1bfd) (ReplayFast.packedGroup 6 0x2c0408d8119021a2ccc58c8275020502a63f382bd059a075c3328fe7015215844d486e3153e3fbc4ae84b3165d257633289a90dc63fbc15e82cd03ae1f9c0548fe712ba3fce0cc8b3292bb047408c895d03ce02fc57346e3935219943718fef830e3fec5bf46e39fde0af416681d70fce199405484f91fce1584249814b0cbe1b8c28783930d0a3ff408e8119017e2bd27f7c9a9057a0b340eb87e70cca02a47f3802315922a6c249818f1d06196c3548fef1fe62b2c0298ebe9fe706645674fef857a0b340eb811d02323fbc4ae49a9857a0b340eb87e70cca02a47f389a915923fcc0c381891ffd3fce249803f0ac213e401190031d0526a6210842f0fce00fc1d482bd059a075c33280a90ac213e47f389a91fe6124c0a590038cbe1b8c7f8850e9ffb079c10d4ff3807e2cd44e7c395010225824d4c03f030e3fcc59a8395135207944e78b2e9fe7061c01f818910920e547fe40a99fce10bc2108adb167a02a48018ab9007e0ea45ca839512c206247f950038152063c4115001872a2582054cadb004610bc21081870296197c32383a7175e0e4c2178427084210ac08e81191352241c04a80a91fef02fc57d4665857a0b340eb842f0236108408e8e51075219945ca8ff715b53fe60e088489fe73fec5aa4665884210bc08e811b1ca20ea43f3803d057a0b340eb86651ff23fca7ffcffb15953fe608e811903823fe41ca89a9139e02fc7f549cf9352109c16281810996189c2a089ce9ff307045558ff91ffb2d2c7fdc4c103013fe60f2818d12b919962b0803d023a046c72881871fe607047fb8aab1ff22d2c259c1e50966014c10d866502d93fe608e811b1ca206445ba4ff783823fd61ca88489fe7047408c80bf15820ec456b4fef83ce02fc5604fe79fde3f9c56c4fef837a070459d4feb9fd6079c0f18b549fd710bc213842108562ba40f28afa8fdb047408c80be8fcf0af416681d7085e10843f68b6b159a1f9c1d38b3103861e841c98b688fcf2b345b582bd059a075c217811b0842047409f8e5115f200841d48b63030e0cd41ca849100622d947f787e70682021c35a8aa30c863faa7f7c36d03422a8a57cc11b023a3fca3f6caf9057a0b340eb842f0236108408e8fef037e0704564813f1ca200841d48ad3066a11e456a81611fe22b5c2b283690fda13a43f34efb823a046405f81dd1df53fce0b0813f08f200827f7c2bd059a075c57c8fef084210bc1d48ff10f411e8e179831c8f43046c08e87a10f4600827f8cff107260e3c5694ff195ae0e545c74fef857a0b340eb811b023a0ccc7f6c72500413fa61c08b7f96fe06240c78aa096ff2cbc0c68a9e95f30af416681d716fe10bc08d8421023a2b645a98af9004204fc23d8b3b037a06243bd8fe917263fb41d3834e9fdb0af416681d7085e10847f683a70f413fb627487a7077a2eb27f4c2bd059a075c09f8b3b15b206f4217842106760ea47f687a095f30af416681d716fe2d4c56c811d02320ccc19a8b93173e00c425c80611fd22cec0de849903123a0c57c865a9fd32d4c19a8b9f00c212e41998b93006211e408e811902c2061c0d08ab706da01ec31d8af98d5234740b68ec915f12dfe217811b084204740a08021066611e41d48fe915b23fbc59d816103222dfa7f7c333172606f43d18fed87222eb27f5c05500f53fa6210842f06660ea47f48421085e0ccc1d481bf0f463fac569838f15ad3fae1998fea9fd311e41998fe903821e8c7f5c39507262e3a7f4cac902c206445674fe7837e2b227f2c24b02bd3f8e289851f091d3f8621c8e0b0c0d1a8e1778263063a1a4c3514fdf81ee03f40104fdd86660cdc1d04fdb8a3a14442474fd98b26166c247447f88fe11cc2d14fd7870612fc1b24429885210941f84fd586263f4e2df820388be188a0ffc203058607fa7e8c54b0ce938660b987079e2e07f2382c3bd1c311a3622d86758626189211dc58505be142430187050e0e1a3433a823a9f9f132c0bf4fcd85ca388a7e5c41b07e13f0622b83010b663f020f7c1a9015a07ba7e4c53d1f8f0c0422b86188cff117c73443b7815a07bc33f83b69f8b10fc303469b8bea16bc110869b0c2d3f0e0dd82389f8303cc094c61b1bd604a2722c0a71c893efe34b8671038919f633e81ee9f7b01c40be4fbb894e057a7dcc5c10c451a4615a869104c519f632b867c847708540a481c5056608ea7dbc53d0c293ed6110823a8c1310fc3044397870a0e5a7d9c5970c1d386617a853b08a638627d8c5210a2a123a7c2c44f1f093ebe17a86169f0f114c7c34fad85ba162c3024f9185d63e427d3c09d1f4d3eae22a83011f0d3ea629e86189f4f02640104fa5829e06927d1c425074d3e860d780be9f3f12941a84e099c1218127cec4571ec93e6e2838f9986363e5e6fc86069f2b10a41d346e785d6110c30745678dce159a132c16504c9385e16e8e170c093e4e34986529f23110c7be4f8f898e05fa7c6c54b062607f47c5c06d040115b61de856c9f1305e405b81fa9f0f14ec30c4f858b5a185a7c1c14f04a53e061c283b69eff01b40104f5f88ee3d7a7bec5251c453dee29380a103ad3de60398e389c33386430c4f779bea0eda2f0c4c30bc13dd618086171ee737ac0934f718a82186270bce1704791b1e30c86c7076d3dbe16481d29edb0b0c0e94f6b887a160c3024f698a1a))) (q (ReplayFast.packedGroup 6 0x2a7659e8b831e562c5235bc2cd057a0b140868861113622fc2b8832903fa3964594466986ee19a435b433b828206644ae40058676109c2158e4f13de0664002857907e23f5c1af4a9b86f20dec5c749ef857a0b1419489a78842109c1d4c469023204e219fc19509dd0cee7828aa7067e2acc54d800109360cd4217811b084204744d384fb0ae20cec09f8e5100420e8c55580470a6a0e4454e815107510cee00089a70ae213ec24d842f059a0af421081d115b20cea4d3caa7067e2a845598a9b16e20b3408d82bd058a04740fe8ab903ca158c4f78e5106fa074454f81bd134d27be5598a9b085e10841d18aab072225a44f784e913ed2a9e19f8aa115662a6c25f8001066a2dc421782cd02360b14210811d030e2dfc553813f1ca23cac1d18aab153a0e441ed895d03fa2ae40f289f092bb126c165842b09f6298424785ed0bd615f219fcb71067e06345bf8b471e562c4a19fcb71097e000424d8335085e0b3408d82bd0842047419f8acb00a62cec4ae83a3158e2b4c03d863d0c761abc3548ebf15b613ec2b885350a62074409f83f50042123c56f81510b1e29824aecb3b067e2b2c0298b7102360474728837d12ba2abc56d807b1d363afa59dc33f06f62b5a19fcf05067d2cd60868b2896472ebc1bb8b94867f2dc425f800109360cd421782cd02360af4210811d1c9e0e8c19f84fb0ae214d429881d1027e0084247815114c22c162c7860e867f009419a811b023a2c1409f8021008e2c8c029807b0c7a18ec35786a91d7e2ebc5ca8b1507220cfa591cb05023a046c19a813f0042011c589c11316052c160128b0516a22d2c5978f550cd3387c3344b05804a014c03d863d0c76392c3548ebf167a3d545ca4ae396a22d2c5978391037a26fa56cc37d12b92b361d98ae88fdb07f43f64ac7804a00ac5694ab7857a0b2c260819509de3d6457c8ee30b2e011c1488254955f00a40128ac8939f3ee42a846b7831e3d5213ec0550d6e09f24d4c4bb0aa125862db855092bb3d140644537890a14da3f3c05506ad1b8e08d804701bd1b7e27d8e9c8da3055c0e846cf8236037a332c38106a113e608d811d1dd912ce23e853687530f6c4c3433b874614d2000c7e700020cec5b1803f154601241d4433b80022b345b587e70676070c598803d008e2a8c1d4c11316090cee210842f06760ea40008acd16d60e5415e82cd03ae2122000c7e7057a0b340eb842f0842000456c84f907522e4c2598ab7007a3f9c3328083173e2eb41c88369137d199600087e709662adc33280831dd1199600087e709662adc01e8b3b09f22e4c56c86cf00461992367c2cd058a061c0c48b53098206041bf86df040112ce00087e709f22e4c56c80230d9e2cec02384b28d9f063c7aa86611d761b3c5cf805506da01ea367c18f0ccb3d5433086b31e0a19a45d644f9807e2adc02484b382262c4a04ac08b0129000615e82cd03ae1f9c00084b3085e108427c83a7156607041c9884889f312cc2178421007e0ea401f84f8896710bc2108a9b007e00f401d83a91fce3fc45618ad307b62722000c00115c5052e02a811d023202fc0fc8acb0153063425c8efa800300043f380a9031e124c765865f0c8e0704011814b012a000c7a5836700f203247a2825b86e60dec5cd414b831e124c01183931fe2052c1b3837d1e9601545cd414b871a3972054c1c1057a0b340eb842f0236108408e80a9168239440cf83a910920e545ba40a981522d040e087e7057a0b340eb842f0236108408e8e51008e12841d4814b1fca096c0c68b4b16062d641ca83df1391096e7f88960829707045a38b75031a4002054c0a9032a3fca054c0010dea01e406440018fce003c00882bd059a075c2178427058a108421586d1015207f400081870296063c12d82cb08562b2456784a1098215e4259425b884210bc3f382cd058a02a40fe80010296063c12d83a9057a075c27ccff11ff112ce2478fe50af9096e02584b2829700040c382cd058a02a40fe82010842109c217842b0da21f9c00780110596052c12d84f9154e130424f8579091e15f47818aaf075a2aca27cc25b1536070415e82cd03ae10bc21083a91fea2aaa12dc2cd058a02a40c8c0c50401052e0628ab880030b3405481dd0fce0af40eb8001004606442b0814b153600fc01e8ad31fce2b24248821b1d06392c341414b8ac2070410d86830dc2392c367814b04b6012c01f8a9e84b72aac01e8b34832310bc2108adb1572070401f83a9139e2e52000c2cd058a02a40fe81dd0fce008c0008fe70cca124c741865f0d0a086c2b08565175d000616682c5015207f410087e7057a075c217811b0842047472883a9008e047408d8e5103ba008c08c80010322158412d84f90382086c34186e10d9e2c340868b2316ea09d475b44f995a60db44ae425b8ac2047408d8e5100f618f431f86af0d0a086c0e08ad309223fc41a0419195b62e540e0839512c206445c14001823a046c728825b00a2015408e811b1ca204643718001020613e413a8b7689f301440008f31135100062b084f9158e000459149a98ac213e45678b75000307041ca80008dc7014402a8ba116523cc45c1425b80aa0d9c4ae86e304b62e824aec36704b62b52371c5610382086c34186e10d9e2e2c12dc4cd04b519967f38ac9167a158410d86830dc21b3c59a84b38092) (q (ReplayFast.packedGroup 6 0x13e41d98b288f6f17ac74a40038006002401c8000833b046c08e848709120082001c19d030e0ea4031806700d21edc073842708560fbc36780030312065a3dbc4f90f6d0ea60638000833b061c2538163033a058210ec4c30aa906760e7800104920674253813f030e01fc215800100d2019c031804d002e06e416584f91cd615f41d4855d134e145418b848f095e000c5598feb043a1a043548e8702e209845d98d37174d2ace00087b780c601a45b487b715d50ea6213842109ea0a6c1d44aab8076037a1ebc63d1c960f5a553c29102052a86003863a8c931b74741446f823604740a08075004105ae24c803701e33a5c74140af831601ea003c13d0c921aa40b6816b015e11bc0788006953f115c0934a9d9bb60d024e7cb69175e26ce75f8b509303109c16286248c2326040c6861093032da41d68b6492d32dc40c68b5a92bb2db40c68b548fdb37c418e47e78d721ede1d887a1875e2e82371c0751ddd1ae62178427084210ac57a8afb075a2bc235bc4571f3a37ac73a464780da0322308cb4d075a2d4227cc015002e12ec4ae419183ca3c0475f414b893613c204ac5bf07d9001608d8027155e3cb45614003821e2c0a000c003000a066c0008005012a131c77184c709f6109c1628571139e2982054cf390cbd02560018005059a0b140cd84c103220602002c095059a2dc400082c503f600147f584fb1db1001616282cd03f61ca45da8b71058a0b340fd80a90c8e000c217811b0842047430883a309f200141b38021085e109c210842b0296198c35b461182360474199803f004113e65da8b7109f20b1416681fb01520af432381d1000610bc08d8427084210ac08e83a3000a008430886b906fe1ade35b8b4c8d7310bc21384210856198c57186b7831226ca308c0830102259a27cc2c5059a07ec0548647176a000c5b88ad515962b04564818903c60cd408d811d029613e40108e49010e1df20a5c42f084200fc1d180830102259c1dc896881532ed404a80a9059a02542178611057a191c0e88bb500062dc400084210d6e1ae41d1814b07221e8437181bd010626fa3d0c7b70f411ae616282cd03f61adc08d811d007e13e401084890d723b547f547b7837a1b8e1d78ae68d731ed40438fe90ef91ade1b4814b007e0d9c7cf4687859a0b143f64611812a0af4166864703a20004217842106660e8c5da8b71058a07ec05486111df23faa323cbb500062dc4000842f059a046c1628421023a04fc728803d074613e40108005012a07ec05486111dca3faa308c7b70722052e1d78aee81530ebc5604095818a000a002c33500062dc456a8b8b0722031419a8b4d059a0b140fd8af103c61eda001cbb5157a191c04a8b71000a00041dc8003012e0e4456a814b0c21025e5c58055075a0ebc5ca8aef09f615c425d855503f202a45a54003812a2af432383bd07722dc41c68005000210bc166811b057a109c210842b023a39440e88ef90c221adc4d98ba1031e06f404b86830d0e191475d807b0006024a35bc42f084e1084215811d023201541d683af167a2bec0c781bd017e01ec0ee8f088c23184456a4647823604745578e51158d025655e800504b6025204bc11d0232158c7fe821b1d922bc204acb710002001408d811d012a2b5404b818d031e2b2c5648e510c8e15c4308c3ad15b5025e5b8811b023a025c5648e51158e0eb456d814b875e052c560409780aa000424d82cd057a051c01481d100f618f43578f2315a60eb456d84fb0ae23be42998aa715960ebc25c8efb158102565b88005000210bc16682bd0842009404a81470cd2074404b83a317163be41d68b94812f184404a82bd059a051c0e8884906660af4166814703a2046c08e8fed057a0b340a381d10692211a04acb71000a000421782cd057a109c210842b012a07444d9802509360eb459e84fb0ae23be42998e85154e2aaa04acb71000a10bc08d8421023a39441d18095012e1ac60cf8b76812f20bc0c68a9f169902563088025012a1ae43228096812b10bc210811d023639441d1861116e2001400080250d6e02543588427058a0eb41d786e309f612ec53085eb0c4615c42a846e3885e0b3421382c5084210ac08e811903fa3fda358c11d0236394472c83ad0c8e15c459a8a9c8c8f0e0c72d4095804a20bc0c68b470dc61ac432380948dc7047408d8e5116ea04641a0846b0fce1b8c1f08b09020a043458f4095812a2bb437a83ad17051ade02a8187032a067c5a383af09723bec5764611804a2dc40008005093610bc08d8421023a06e40de86b70c7a18ec3578e870c2239441d18ef91302061c0cf8b7700aa2a824c0c11d0236394457c804715660eb45bb8b8b161e3f944c08ba495672e5454e8b8313023f945df4611885e109c210842b13662ccc02a8aab033239642bc8b190c222cfa555c05516fe2cbc1d784b91df62b9a553c3330976046c15e8421023a050474e802106922c142764aa1875a1abc0dc8025085e046c21384210856047472883a31df22e541a0846b075e2bec77d8b55032a20ba35bc0050d6e01540298051169a2c9472c8b768d6f2dc40de8025000a01ec0c686b7169a2cdc54fcb771cb23cac592810d161d1ade5b882150426081c0c681bd023604741d683af0d6e39445978b3d1fde07e457346b796e206f40dc8001085e10841d18ef90d6e) (ReplayFast.packedGroup 6 0x16f4773426b862a118c73c86230a8e3b9a134c3151941096e1778318833b09ac157826882d701241a9411d8702327203ec0ed01de24ba027c4fb098a1542002c005157a013c0318ab2809f04741d4806700fa0194034842708560fbc16282cd03f605fc0b58b9b009e2c9c1f2896a82d70d9c5de836f15e22a6c1d88ba0823b05fc1d482cd084e0b14215811900d201fc033806500fa07ec1f7896711ee2c7458d81e315c9025e24c80370af1013e27c8b68809b031c0d24023806e12647414005800a096c03c80230c8e0002011c0c3177a0cd4011846f059a0b140fd8641000a0d9c5de8dff16462ed41bb83b115dd001604b8b71004605fc5de8005009e2e6c0ce84b1166e00a41658ba10ac601340b58b8a809b05040bf8bbd02360474199839f00420294026806d037201ec578863f03ce3ce2165c04f012e2ef4002819d09622cdc26081410046126c0bf84fb0ae205ac5c58333073e10ba0b5cac702d5067604b804f000a2ef40ce86b10d9d06760278097169a014c5b88005177a05fc59b802900f618ec3548ebf174213ec2b884bb01860b341628e8082d700a403d863d0d5e04740b5833b1e45013e00280c3066a008c237819d00a6013c574419d858a0cd4011846f059a07ec5b8811d023611ac010813f033a00145de8eeb097e05fc76a82ca88d700145de8eeb066a008c2378b7102fe0b34162811d009a01bc0fd86411fd60b2c36781cf033e02941c68b75005601ec31e863b0d5e1aa41a0846b02da2d6a320c4bf1dc90b2e33682cb171e273c01586408cdb047459e8b95005205ac03d81b90c7a02943578f24859704742b182cb037202941c686b91d7e19b475d807b076200ac57746b9965e2d2c0148f1d1e450b2e0c88b2f02d62d2a002c0790002191c0bf802316e2025c00080050596013400a8017177a126c03c8ad5004a01ec31d86a9019201b45a68ebf174213ec2b884bb085d00160268017173611bc039806f000a2dea165c00100f21ae43238001009a025c5b8817f177a2b5454d802500f618ec35482ca8d733a1404b837d17510b2e0268ba11d7e2d3403687e6812f025c012802705962abc5618f2b159d0b2e5de8023012e00a401582cb1a76030c1d789a6885f1544217853085972ef40118097005604740e780a5073e27bc1d780c315dd025e04b82cb06aa030c35c87e707662eba258c1950d9d025e1658bbd093613ec2b880970a620284299409789762ef42b884fb05960154011849b02fe0b34162811d09621e8403d863d0d5e155406181fb1d3a025c0528ab7071a25747918c5d15cd25761998b96812f2ef416581b9039e0ccc5b88b4100aa05fc1aa8bbd02d6025c5c747a1802e3a92258c4bb0ae213ec245848d0f4110be27d82bd084225a2165c001177a008c21782cb00da12ec27d857100aa05fc03d863b0d5215540ee8f4d16b50b2e25d84fb0ae20b341628e810002005424d84bb002e13ec2478571059610ac2588a6112ba15f42c8858f1e7e3a7c299495d802a126c25d801709f6123c2b88960896312ec2b884fb12ba0002217c17f16e212c42178427084210ac4d98afb075e2eba4d9c3ad07662bd2258c05500f618ec354800100da12c41d689b28963015403d863b1d0e000403684b106ae01ac3548b551e922ca2258c4b109722d5254dc015002e126c27d85710976123c2768551084e0b142db86228af30d0470f8e8286770e34550402396e2002416682c50676008c2608579153608040c0819916ee2e0c1d98aec95370024343c0c3000115e601184c1001200045de849b09f615c454d402380460cec0048001177a126c5648009169a2d543438acc80470cec0048001177a126c0bf857900462b2627d857109762a6e56484fb001e00443d0c2bd084225a42a8402382ca008c00486870d72014c0b2807b0c761aa475f87a1139d15e60048001008a15e41b68377173515e65c58371171d0cee00480010676014c25f8043008201140118bbd02fe2a6c2bc8acb160201ec0b5863d0c7606e435786a91e463afc1c68ef916292b2e0228a9b00a6008c0bf807b0c7a18ec35786a91d7e379c021817f177a11ac24c816d167a0774007801109360af421084fb0ae2154c4b48ac98a62028c299457982262c3219dc113001200045648bbd008212fc008842708562c240cc8e59067615e41f88e3095930024000804116252b06252804515812b1e02780c315e12b061cf8352954306e405249ef873e2e3a4d3c11d15de2b9c1cf81cf014925a60728427058a188a4aec1750aa9191e03780c8800b2bd45938ad716a20014012808b03c62a82002c07b1e6a0012308ce330c0d13e65a881e315e905fe5de8003830e2b04367800100062af40bf8647158d05fe0bf818709362b0436780010012058c0018abd084e0b1427c85eb1cd615e44ae89a70c4a0a342ed835b0c2105fe0018abd02fe13044b4417f9582061c3678001001237dc24d8163002e000c55e813f059610ac4f784f9049615f4247851509de0a444b482cd058a01b4100817e958f2d1c0c68b5e8d9f010c3674ac180062af45a0818f16e115e616682c51dbe3e2c2bc4aa396fe2d14598818b15452ae62e9828a8d9f129c0e781608007000c03283a88007000c01d86ce8007000c58f810f16112ace06080008007061c00183a900c601a40328ae5164a)))) (q (q (ReplayFast.packedGroup 6 0x14a47b3c5950c152d661878b5898db1114733860f0a2e14a46364f6586060a4c194423d8b0e08f27aec4bf091d3d6e15c82849a6f0c3469b463180c218c44b54707861605cc1498f5b0cae1c5c30b8fc70b5214e43834f5b85260c0422b8a9f024a029c0738f4b9e9613e2634c3030b8231a27a9c2f91e9b1a3c6f782630242059405381fa9e970b2435841ed850605940f64f4985e60c6279fc1d11e5b129c7964f3984520b4279ac1af1c1a074c0218f318942058a796c03d02c53c966f78de916660b245944f238942075278ec57f0bdd2ca61808b2895870be45614f098dfe1aaa782c5851b593c0e17d8f869e03012c69a4efb81e611441338f9302493bce0a48d2c9d8b0c141944a9183ae074c0218ec48b6716cc54b85b1152516ce2d785b315213bbe17a8f86959f15345674eed84aa011c1294eeb80760692773c4570602049254fc301153d3b9601f83a49c6738cc01e82509dbf0c746f88b629db314345374ed58dd61952769c3af1b053b4617a8453063a0c8c7b2494b81de03ac4a54ec98a72029c0ff4ebb890a11f42ee4ea5894614ca265c4cb0bb93a7e59d86189d37050c0a081fc8c4f117c3134d739ae6346c0e18c3a9d2f3e4c1314e959f8e0c0422b8f729c67094471981608b8b088c2cc85910b893a162fe8ed29d03126c277847d0a65398e07d80f50041398672d807103f52ba62fd8ae89cb708040fd84c71dc539461748fb283b71114733851703b5393e1ea8430863f0b5c18f4b6b861a2daa0a3c57f028d391637f86069667115c1808def1bd22cca71ec30f1f7138ce12884ab04a92b1e1118ac69a3b06a468e464d85be3daa08ac6530c9a045230dc7170c3538c622285230c25387e38b86570af1105617f867708292eb607f8bac9c070bd418f4de780d6040a59fc2ff167d376e230813096d3088c5b44d3788c203fc0984d1d8a7e19f268ac30906511b1e22986c69943018c03381fa993b0b2412181d283b717dc2588e7908c6130c0ed424b9eda0ca211fc5f705ce08fc0e984210496184a5a8c2f716a131865ff8d4d0316348262ec3531e7601140e84bdb8022007c06f4bbf898e154a5dec2e70b3614ac3064bb3898213ba59bc5a901ce2cda300c43d0c012ebe1e985b90b2215f259ac30108ae2cd47e34b7786022dda5d6c22305012ea62d48202974f2ffc5d2ccb3021a33ca5d0c10f17b52e7e2ce8252973701940814b97859207425cac1671ab52e4e2778e8f097a18825c7c2230b820a0a5c5c06502112dde0d781fb09ee029c29c8b77153d2e0e7c78fcf0c412dfe10081fb098e2dee0338ee296ef37ac7e34acd86262b325bac5c109612db65ff8ad91a992ade2908ab696d7171c5b4c0ff05092d96075826696c7115c73a4b4d84462c740fa85fb16992d7e177831c830b118c18a818496b70b643024b598ba6189a5aac2d7109d2d4e292846a96a316bc7db442f8a4a10ba5a6c22303ea0c2c2fe85c49697053c0ea4acd8a9e15345664b478a4e0752135ce790a8609aa0edce0501c9051e0a38252830b06140ed8ad2968b148c7334b3f88a63dc259ec17305052cee5658718966f185c59acdeb02492cce30b8f5d02492cc60a28af4965f06bc189854b05962bc426584f696533f1c7228a9e964f0e546cb4b2588323e8a591c2c104a12c7e2fe81b305a12c7617381590b32094a20ac41503d92c6e28481a903892c6608d82251bf528be05e8a2e962b219c0b38834830301c40c04b1388aa39d2587c2f30fda15e236bcdf1024d06160c286d700da09a2586c4731de5076e0ed86d700e204c2577c2c905760b345774b0985920aec1294a2f81760082496ca2f01da24b22bec2270af92c0e1298255008e05824e6c50913992c0611385911cc92bee21f88bc95f316fc71e4af5844a0082566c2e71bf6383c113848e8cfb39cc17e867c8ba317445664af183fa2bac1004aef9c1e318416849e585e22792576c0e702ca0672575c06d1dc5279617789e495d3089c1684ae785a2383c0d9848e847f0b9c11f4ae582b20752571c7ed1ce92b7e6f8831895b7059c6a64ad980ce05f256bc1af05ce001470181d095ab055c0ea423f83a608fc1684ad388c60c543134acf8a9e123a566c5cb091d2b2e31c831c95930bcc0934ac7861a0b42237c65908dd2b0e079845102492af62838fc48b8b123c2dd817b050516ee2dd85c5091d2ade1738159156706bc0e94aaf8a8a15242474aa1831e3d2a54dc5f51cc5298616c8fe084fb0dcc13e49ef85fe3ea2334c0290cd1273e22b8f7493670b9c7c149a780b2347230bc4570c2d1abe17d86ae88d70ba4235496b80c23d324b4c43d1f59259e1bc8ed082d712a40b54961809634524aec1a11ea51bce1c086f28dd301d437447e7860237bc6f487e691ef3eac73083208fcf115c30b81250b52039c1f847a1886e0f2423346b988ae1bfc3858def1bd218e40938fc703ce394a30bc3010c2d1ac60b98eb08d5f113c7b3466d88b60c3c3114647888211a2320c11119dd18562a58e78882b37a430c8615082a097c34b463f85860adc0e9457988a203b409244f986163d6a258c463062a188a237c3850876105a235c5970c1910be16482b9029e074a046c1fd040202347bf442b85ce0a740a78f6f1f050ea616c8f6a873f0b0c15b852703ad0cee2978e6685970c4c2a58620858b) (q (ReplayFast.packedGroup 6 0x1afc6d389bf07c20ebc640806b0256044c7578cbe865712e4337832b19021b346bc40af805202ba195c06b0cde04ac195818d1af10cae0898ecd197e097471c40518bd635e46ce85e71b5a0cac60589670d6a190c015895f12ca356c24a805500a2368c67e8f0709d609fa24ac07b030e12524b2c053031a01ea31ac11119f91256088827f19f90d860898cbe865717ac6bc895f0bd6179c6d68d9d092a299c25e8da7018e311c1c8832b0d5a1ad4743863512ca26144e38da300d20d824e3c3ad1b5626fc6ad86f5075e32024dfc4b91d4526161f08f4f1b460ebc0628c8092cb061c0d08ecb1a59257e2f58d9d097a0d9c4df44e19b7e0dac6e44097938e259426f8899012e2974270849f0936137c2f38a81130a1654294897f12be28ec4be4a8194ba08642f58d789477142c4e940978bd6128424d849f14ba28ec6ce8da91a5a141c2848096947729742f385eb09be127c4b28a3b043235e251dca67147529764e385e70bd6127c26f84d914ce2972531cb3b1f5d271e2f5849f09be367425e89bf86d60de46058f151b45259624d84d90942137c2f585e712ca26fc82d824b1502298c4e3821520be285c0a48d1a9503416c09b8409080a2a0a4dfc5e70bd6127c4df8a679b3a0f646d649bfa0c226fc24f849b09b2128426f85eb0496299c52e905d08122a02533c9d50a1a299a603c42308d1274e6e08dd4939b32ec0898c069387301c693818b1aa926fe24d85eb137e36a24e0c0c7074926fe4df84df0942126c24f850920ce41744e689c3080627024e6c409080a274a4dfc49b09b2128426f85eb20c204dc2848507139a092c20489be939b092c4e65061893617ac6d4496589c2127c24d84d909be17ac830906320ba2592125c2e3049525962f584df0942136424d84e120c2418c8328da90a1225942018da90a12419c4b1496592ca419e05081d4a0cb137c26c84e120c9418e09b906320cb260c20489a0a0c7418c2838da8a0c725f4204898a9b830f646e0506189c2179c24d905b1075417e1709037065141762208ec108d1416e172860ca0b3085c18f505785ea119c565cacb0db53e5e16c82170a123e5c18f5055842e0c6a829c2e5168941461898620a09f12fc1ae4f218a2e3c827bbc2d506392e3e0568f7680db01b47fd415f82ba057c00484731dc52bee1488b8e8b2b0bac2ca42cd88722bea15ec2cd000a140c15e81d6811b00a469d40579d360232003c057000d033603580cc8dcb0184372461188721842826c409080628ea116c11b0459412e2e383ec8d730bc435c4a5b87fa10242018a5aa0930bd417882ef13d1411e5fd818b1a8d41163a287630b061d72821cd4f031a3002820c2f30af140fe0388eaea07b01cc1b1503b85d2184a81cc44b1f5d40de16082b704a5033e06780dea06b06240c78bf0a06304fc818503385ea2a6a563c119158d40c60a181d2886b10dc21a89f09c070b64701502f8a060012627c1bf037a313a52cc40b14b140b624e84a104a540ae6f8831ea053100c468502788060ff4521502588060ff453e5023886e10d445c4c9d85ce3272810c2e91fb2184a29bc4770a6d406609f9018a03f027c0104f51894e3d42259c4730965407616482bb1c652b9e1738ae6a03710e421a88ce964f2c9c6d25019828206927cec03b04b1172e18785cb1f39405e16c831ca02b0b5c16c88548daf0bcc36b46cb8bf2088c36550138952167252fc40b0806102452f5011894239aa807c439086e250a806cdef1ce92bd67078af505a1402e6fc82aa973f04fc0a28b9e928f102c4a34e0985b238224a3c403128d2e7e246847b173d382e1d482d91c15193e3808608824f119c3278126a013102c2018a4694d710e421b843514d5401e1fe8fff8816100c53d46418c822fea5fbcbf7022632ba594cde91bde06bc1858b288a6b0bf408b8ffe83b70c540ed44a3894614d2802c149042a326a801c9611f76169c1d24f6f88423dbc0bf5001829208546904fff9bde1a3c34b812103d2098a708ce110c0d3ff61108ed884db0b4413681fa925b252c4964fb985f23ee27fcc29702e63c5c27c4ff7862a2dd47e981089feb058c0098477045d165629585950c19076e08c85f91c1e076a77dc2f91df53fce08b88189fe337e47454f5381d63d4a792c30b1e493fbe7b08fbb0c19045608a81249fdb171c0824feb85ca273e18189ce96cb14245b24fe983d635327f3c2290d613f9616c86069fc3077c1314fc596c616bc7dcc6530d262cda51bc2f9060228da76cc1a905b60ad270fc43f0d552d962c28602966f08845b246b1852e1ac24ecc3011c3e3e12339c701157908ce18581730602115c3588b370505071638086030ce60ad411981c4939b276428389cc93b33b644ec433b85d60cea582c2eb16093ede17582d09f5b054c0ea4fa983a213ec25385309f470c247b54f9f9522183276fc3011dbd3e7611582829f1705cc1858b769f0705cc18584f69d3f0bd474f46a384421a8a7bfc311090612242a88e9a845b17ec11682d09eeb37bc6f48b289c2f162c21e80db1c2d3dce16a87129ee3036c46449cf852a0ca20f6c2b3043e07b2389c2f5063909962d782648c630cb4318469b85de0bd451b4529888a14a2132c2fb0442045c22b8617139e1a6c38980a7034e1a4c13281fa9edf140c7e64f6d860a3dae14f83288a53) (ReplayFast.packedGroup 6 0x1bbe6a08d91031235aa372c30f052a17047ad89ce8cfb0a6c194462f96460ca22cec2eb0a4a183227bc2eb1ef912b60d480ad0cf90e5e1de8396892314947e6448b8a960802243c525156511be6fc87a287a3115408b83d108de4102240c31309ed11e61468c6488bb0b6458744318b2e0ba412a43438b06382219cc2210b623bea19bcd1f1a2e06345f4433585b22d7a199c3030501058e14e814f04ad04561878afa802f005c09b8734802f1b9400b811517b60e842728162822b04543b44163891611e42ce8333208a1d146e283db19a9045617a801708a6045438c8639063a0b6416b87631f221c9a08ac0170dca13943ae82f5066a0ce47d78f850b5218ac3a5401f8342058a00bc491002e0cdc1998339003e17dc221845d090218d424383430862111c22c873b1fae01e43b4871f0e960c043a2872d01da036c08a4487884e11a2240c48108f20cd419984ac88bb110c2fb8337067211721d0c443012b116c234401f89221cec09a81370742116c23484410eae120423c8335003e0ccc1c1808709de38f404a8b8b090e1fbc3f287770f261f4c3fd83bd043203cc677448797b6121c23c85310eae1cfc28383bd199a043c68444ad89da13bc04383828743124439d8757095a0cd41998383090e12042a883a10fde200c1de862e874304dc24384790a6212042a883a109d61da439f87350e4614ec28382191b150e8623c8481074112b62568479090e14cc1998441066e02841d146e589221cea315c45907d9117608c845c87df11641f745ab860a3a4a287c4931309141622184cd88b211a222ec45d0861025622f8094895b11047ee4491866a0ccc08e446d85c63e8a216c2e112cd0f7e1088e52812b0cd419c80948743021c27743438bf2116c7024341a08635b2196c5ed0b3d09c61388f10858f13ec27e820081e3269c236850e8183036c418406380aa00a407840379c6e0c2c7fd403585be142421c8606804f00dc1a1401180222eda012c0610aea12d4377858c802300940088381058d009600884ad14ce00940608a83065a28ec00889c7095e018c58884bb0982009c5b38ba3006a2d3a196c02514762ac2060caa9004a00444e380c1099a2de2060c0250182299c5c086cf16f200444e384af00c613141a08b61170a00d45a440258022271c2608011138e0cb40128aa50ac612ec55d4025865a030400889c714ce2dcc2b183df17720e8425e86cf155a2f04012827c87bf004425d89c6865b00444e3832d09760eb45b7432d8022271c1ef84bb065a0eb45ab432d818200444e384ad14ce258403185fd0bf604fc0c683ad17721b3c25e8aad17820094372832d1c9a149c4c143df89760eb455d4341802212b45338025068229721d0cb6f031a2d5a163cf2f00210306008850314ce258416782bf03ae299c008896101423cea01ac1e5006900460088a3b175500d60c680531dee2592008cbb7006a0b1c53385fd0bf604fc1d084a10976123c0088df707be0b3c15f81d7075e2bfc37a842d01822afa1efc5fd0bee15c429843a1875a2f0a1a0ca8315a100d601a8b98865b0cb43c583a113450cb627284d10f1e123a01ac2c7065a018c53385fd0bf617dc2fc813f153a00d41ef849109422edc1c7897d13221e143c189930682123c35684af09aa12ec25e84d1131e26342af8505178216ac31543df976e2a740318a670bfa17ec09f83df09562a041ed897f0f0e0e821efca9d058e018c5338ac515420f7c4bf8787156a17f42fd85f7027e129c24784d10a612b165338f429543299c5dd86cf15c12a7654e8b171e562df254ecb1715422a7255ac4a114ce17f42fd813f17762ad424784bb075a2ee255ac3d90f0d2ab61d68adc95430e441c78f2b15a2299c3678b80953b0b1c533882e950312ac5404a83808e3ca2540c5fb0bee1672216cb5d031a2dca1d0c4d5091d018e1b38063074239342168a8106e20db45c84a81956a0da4556442d80c60d9c1d08e4d14762ac45c6837717390e861b38f2f058f299c216841f07461b3c1d0406394762a0c5408a3b06ce299c4b08e4d058e0b3c031806703f60afc2fc8f7b0aae2a745ce8af307622e8a54ec2c7059e07ec2fc8557153a2bdc1d68afc953b17e42ab83b3075e2ec2540c367150118c609e863095072a0c1ba836b17392a0e5c6836f17212a067388a67833e2e222b0c561032129760128027158928ee2fe85fb027e0cd42508f5c938f17f42fd813f066612b424749c5871e124454e83cc8dbb12e40c489a70dba008a4dfc2e50c1d26160df8e8292cf0a6c762495f8792141c308453585e60b5411083190a6a1a7a30dc45705fe39cc2a086570c351b3629385728d7f02b468e46b585be1424308466f8bf22b32332c44d0872049a321c44d0c2118d617484431f6513861738dfb163e1552195c0651dfd09fe13f832b1835125624a837306f6372224acc1f06de306a08ec11d1b920dd46db432b86f236da13fc36b06e6305a08ec35506de1382035c387074d014603580510bd60d9c08e8c0b06e6368c7838634823b04746d1836f1b4d01ae02885eb012e01ac6058195807e1992035c5eb0c6a01442f5806b1b460df4783406b8bd601540ca806b1ab5065602885eb0bce36b404b827f09d6139c0ca8d791a5a125c0148aa1188e01146ff8da7069e36a42b281bf01422712035c5eb0656))) (q (ReplayFast.packedGroup 6 0x415f83288037000415f867d00020afc2fb801b05322e7a00dc001057e17dc5cf800100360004052c141027e2dcc5ae81891685006e146878d0f0212342fc84830bb21e542d78bc88003003c0a18015028a006c0e082e505a2001400085031cce0292193c141027e1bba0e0c1c10e49070e30c855f08cd070619383cb018e04fc0e08785187e070609f81c303823482193c3cb065a0c9c80c872105c20c9c80c8333066e05040a1878f0f8e030c3fa81fb0f5e081c6bc433788f612342cf8141027e1dec3d5833686670c9c80c82e106661dec3fa879886670b8480c81410286005400e87210f1e1f1c06181330fea07ec19987bf0ee21ebc08180eb02ce338a3c7c141027e070c3c747c7828204fc3e381bf0f1d1f1e0a0813f18722f2c0c58c328f872fac0c68d18865b0f2c23d8141028612340a2813f05a20ca455187c30e420a64196813f16e22d045e281bf0f551f0e14f87208c87190c3ff87cb0b0e1fe2321c6430f86160c3e443cb800a0f2c7074337866e2f046a4818b17f91f1605c81fa87970b8400780150796061c19387c513860314044837f0f8e04fc6338d3a93870b841e583270f8a1fd61938141027e1e3c3e3c1490e491f1609f81410f3204cc09b87c50f8e31840c3800f002a02243fa840b0f911fd63b8848908f6005400e833309ca1efc081853301d633ea3e3c13f0282050c10382150f5e1f1c0fd81fd018a15c44e146438b0a162c3fa43cb97b61c8417082d3091211ec24683270c86167c11a84e709d614cc3a787550e6e0f2c6e846438e561d7c0438133026e1cdc38d874f1e0a1d6427387550796190a5edc141027e1c8419381a497af050c0a282e3206240bc1684bc38a5e0bac8184bc1831e06245f947038282051438145118ebe142439243338282005400e8145060614441994bbb8312329a199c141028a0cca5dcc2f305ea1de25c4c2f5170f2ee44b44235846a2c865908740846b1d0423d848d046a169400e800f01ba1cac3af858b19a92c8606d872a86370c6c5908cc906ee3302590c36d06e2330a18dcbd717aa0da45ec42358e82110c1fd84cd0e8d07a610c8de283bf2ec4395801d001e2ec406e8b8703d21ccc0ef8b891c1d077e1108141002a007409f82ed060e0c1418481030e361ca43b2811701d62d8c2fa8c9319c633643288235056a077c67641e9803a003c5d880dd170e05040a18015028a2e2416881e90eca0c5418981030e361ca40758ce31642059c29a87210422139c3aa41e985aa3b7c38d82ef05aa08840a08311062a04bc39487650bea1d0406d8b07194e314c0f481e306352ee638586391eed2ec6007801d028a04fc06f82508baf120c0a0848d028a0a04143830f0bad1eae3d487990b0a1eaa5d5c45b1fa11b5e36b82aa8a233fb4141441d8a2210743128419084a388c15d8500883b0adc1618e23083a14025d1c3bd1f012e7625f8f0e8dbf080436f81fa9733080474d8a2e97230c1417083288fdb1fb40924b7b83262dea5c7c1b71e412e3629c8a9a971716f42a79050970b37c47394b8184123a2a591cb230c452df62e785c9091d2de616c8f9896df14e43f74a45835e29125b3c1af1c6a29160fd8e0d148a07425b0c45f0c3d2d5e6f78e72969f2e3c739464985aa1e8a0b7c0290316014c324816e839b07240e682d0969b12f42bd848e9693063475f4b3b92c23d441d24b3185d62c142ca8e230a32123a591c4c31c4613ec0724b178b8219b2013c49907b6009a588c06f06bd2bfe16c82191e912bf62ee86cb0bad01160228ac106a612a43094017802e37ca573c01715cd2bee00b902095ef005c5984af5802e2bd2579c0171cc52bbe00b8c6c8b8b005c2e24acf802e2b3a517c017145d19be00b866e95c3005c577426b802e09aa56fc0171699174600b85d080af005c02b42c5802e0b1236fc0170dbd2b7600b8fb0955f005c55745bb802e16ea568c0171fbd2b3600b8fda958b005c7f14abf802e3f6255dc0171f4d033600b80cc956b005c7534ab1802e3a7219ec0170679039600b80e4891f005c2474021802e0082556c19f202118be170862e9553117c2df861e803f00f400f4aa58dfe39fa550c06703363bfa54ec4c103362dea540c18f005209f2057c053015d0c6e746831a94cf3b64350464f8c9e1a8252ec76b0ede081c3b646278612189a526c2c9057609424cec04b12c2390c69a4827802e026c80f40c18182209a4cbc99d132e0ff44ca499d88060fec4ce49a7a04e269a522c017094e1b7a51dc00d1d69172e00b85cb159d271e05c8138934f29141fd8a4c9347213c28588dc93272cfc6f58e72932337bc820498f8c720cd24c6c0b9062238d23a2c2f5202d005e00b8744930b0c447b1475385ae0c723a2c75308061d124c1c45b0c3d25fe187862490070c0c401497d889627ba3a5c3090e95259e63c8fe91b1d2596292857290070a3478f47fb85ca3daa3f7c3090c411f960e181bd1b091f4e06182008eaf0b3c3ab47939a7640d4823478f9a26346c0c68be48f1730ac1c88c948f0f2b7c820447985c211e23c2c1bf186d1e0e17d8a9a8eef029c74a47699c223f1a3b1ce570c451d7617990588eaf00440e9474b85ca0ca239fcff704d11cee16c8abc8e6b0b545af472d85c219f2339c6730d411c9e18b813889170c4c24547238776119a38fc3151fa5) (q (ReplayFast.packedGroup 6 0x1c6e0a181450bf20c24168453385c60a6c5d842358ebe050c09f82e303a240c4281872b05ba028439e843f0c0e1bfc6f782350eb204dc299423585c608d44e781330e9e1cbc3ba871a890f1604243903105d614462888732890f0ccc2c08733090e1d5439447038bee3eda243c5250a210cce19985810282050c09f873305c61c0c2d543338b02122424181410286051409f85110bee0bac243903103a2140c00282d10626030c199473786260b42381c0c303a11606000879d00361dec10c820d0f4e1e5c2a880010f3a16045dc87ad0eda05040a187030f521dc418581fd03f614e43bb47038f1e1e9422b8141028a1c0c76f87ed0f36039c2e387368f1f1c0c587475584221d52146c48308f60a3480c478d97ae00023c4c2110ab23f223c2c525206116060a081430b011e0617584868ecb05046a68cf31b26259c13087b08e8f050409f80c718c11cde185828a8e4b18d411a45d788722de229ec53d1669162628887c08b030c4c2eb44718b12160423845f1861a2eb22cfcfcb08d114462cf876505ea14422cfc7250e8e1cdc2f8872f05de1446288859f0eb11df622d86468e6f14443ac871b05e6167a392c75f05b21c94587871a8e4b04d428887590a67102c3a745118ebe14443aa85330e9e102427287368d730c5c63545338a66110435c80950ec91ae609a871b0efa264c3944533846a0b640a1813f0e7a10fc09a871b0a661d943be87290d7218247f287250a0637923bec1410e821a7c6f78de90ee51d0616c87a28a670bcc0a081150e5e03ac22a87ec8a231d7c29982350efa0aac35087010f0214447f2843d0e811e0616c877d05561a843808abd0e7a050c09f82e7014207423bec2190efa1c84173829d176114ce3af82d9027e1d3c3c082110efa1ca42a8871b05e611344af873d014214cc0ea47818ebe1d3c21c82ab0eff1a9c36183208efb1c94109801b0e411de65c382af1c2d1dd62268e74850f04641434773953e3b247e347718f361db435b87ac8edf1c6c39786b70ec91dae20387da8e070b5c39246ef84120aac33ec69f0c8737a459f45f1861a05040a280ff1571179e6598d91046e34822ebc54b03f9006e00d855f8abe1d622cfc7411c161d7a2afc4070e8107ae0f581e71a8d006e000801b0e6515460a0814306221f1200dc55100360a7411a800102711546392801b0abe0a7411a829709ce15443a7455f8bd612c22a8c2d71efe412418e869f1bd21ca43aa897d0ec910562fa81a90a7a1052299c50314c10f2e0d18382866715440ff42878bf20c54707401ba0320004143801b010e1f5a00dc3cb00360a1c1999019090611ec0a08143010e031c06284ed0fd214cc10487b503fe1c0c0fd854b0f9a0c443f586b70ee514ce09f8d711ae631d42b883b11ae90f2e00d828706664064241847b028204fc04380c7018a13b41e587b50412350c6b98c7503d615c46ba43cb8282050c24681ff09f2152c3864333a032021c3cf42878036000439282870e660ccc09a840d08121ff2199c2d701ce406400a80c50282050c00e8145020a040c27c8333050616a42e98bb90a660f2c206861b100114ce206877486670c3c199876f041235e2199c2ed05ae0ccc10483cb8f7a115c3f6433386661034400433385da0cca143d019018a031c2af8733081a05041438143027e1f441e582090a661eec07581fb06221dd22afd019018a031c0a08143028a16a42af84f90502175c2e9830d081a20043ba861b0f75157e241848d0bb209a409f840d0eea1f44075853399da33640de8c2e866740ac773401b89d6139c80c80010282050c09f80c5066635e400d81fb062240dc11a8138866703140638001091211ec0a0800f0286179c1998bb10b2e0adc299835103f6006c09f8d731ada35c41ba879e8667000411a813909623dfc00d8d78865b1134094c2df12bd006e00d87970f66085c3dc401b80361e7410887a68037082410587e080030004181801b02520adc14d81df065904a6196801b00020c141818309060e120c00a801d091a176409487ad0ef21ef44008333020605041e582990be21e52199c2070f2a0a6480c8087081a1faa094c48d00020c2418184830bb20cb400d8305060e0bb40a08015003a0ccc14c81030abe297422b859f0efa1e342d780eb19d2078c0f281288b3f050409f859f0b5e03ac66e818919d1167e3d482070f75157e0a0855f0b3e16bc3ba87bb0be3059c0758ce08b3f05046a58cf102ce03ac3b7455f8ed61e342d780eb19e10f2e6bb8ced04c2350a19bc141027e1eec3be85af1ab206246954333803604fc00082b7028a0cca196c01b00020c0c15b8145027e1e6c196878105320cce128800f003a037a196c303060a1ec4103832d053635e2196c2b7028a04fc196832504a50cb618187d1091a0c2424185d9060a1ec410381870faa0c1c0a08015003a04fc6308d791b2616b475c81030f9e0dfc1f9428d810e13b20e0c541015a3f020ddc149040e3482052c53912ce079c0f28c7280370004182830306120c1c17687250eca1cac38d872f0e52088408b85f51db219445b140018002006c052847b091a17dc2cf8643178d029600081c1053e06ec052877a8377000400d823503820a7c14a80a50be217dc2fc813f0efe1e443ca87890f020b7421c822105f62a645a18b73037606fc34b8e448383) (ReplayFast.packedGroup 6 0x39d23acc2f5042237844f74109814e2e8a068c0d102111d0e21c8742838708440e183de821301c40844751898617dc76e821d09c211ac1118eba8e930eec2a090328e8f0f0c29d90328d6b0f0c35a466585fa0f0c05686648e87182471087228e7f165c82f423384460a3c1194739835e0c2c0fa8b7715d20abc0bd812c8e63070c701472f899e017a392c51d20b51c862e185b9003518162a1841c83df14fc17e81ee8bcb1794302471d88c20334098432f865e100c3a1471b8a121dba378ce6d06691b6618a85d316d11b1e30482091fe11ab62a38aa8816302d4058801484cf096c133465988c60f62197c32f0ea1179e0b3819c8bb3043c5ea434d8ae6163c072434b869a0d2c0048e90865f1d0c19784050e710ed61de83b48baf084416c83bd0bad0cbe19781350e39175e29f86d88ba3088c5b54417877a1b1a197c32f07421d9c197844308d2116420b83fb0e91105e197844308d2116418084170cae1c5c09b832f088611a422c87f10fba100477787f709ca1fca20bc5790fe10cc631b83b4865f0cbc3a483fb0e850cbe22c84690866106c1978743080e1d6a197c4590ec217cc08b8331065e174422a84170cb239d439885c707e2039c77387668ba311643b085f31fa616fc17683f101ce115408b8331065e105c32c81248b971f9c2e2c69f0e8116ee1708ea082df09840b741df83be04c22c6c219055516260d7858189ce2a422b3c1af09160b2c06185bd0b6e04b40eb455f85c63daa2a8c4430c2514ce62785c48a2301a40d1837f1dfd13be18582931c3112d62a08a9a891f2ab431143d986120b9422283d8808f011c798448d980635bc0c68d5083871a9c361869f1bd20bd422584390386175a244c0a11649120e05c81fe88f70ef4777853b0acd064e43a80db115502ee0c987708003000405d43f580021d621eec0010ed90f660008532879700042c0433d80021c6a199c00116f90c9e0008b30864b000441342c58002172a00bc001002d0a360008afa850f0004579426b80022bba0e6c001039908de0008ace83bf00045174145800209aa0a1c0010e5d050600085d0827f0004162412d80022b72072c001155d037600085ba819b0004568405f80022b3202ec001158901360008abe804f000455d402580020332010c0010679007600080e480370004247401580020082008c01102c1003e02e8ece8003000400d8187090611ec2778015001e00740268d79004a009a00ac0dd0906000400d818708f613bc392805f002a03143f0848902821cfc09c8f7f0f66154c1078966802b157c000805f0fc2037400d8141027e1c9400a879d042a318200ac0dd0002006c0a0813f17861e443c94001825a03741998001002a1dac3f1412d801e007402680df004d0056096801b030e003c00a84e5011104b600d8141027e318400d8141025a0624097c18f17e904b600d8141027e1f0a071c18d17d50376288805f800206e43cd801b03be1d1a026c01b0426077a012c0e3049a08c42f1801b030e050400a813f1a4235346308051064e125c77f838106fe364c1b38d7f1b060f640124033821e33b2013c01b030e05040078015027e32cc6908d7918c200cc01385e30bda17ac1938d93046e0f7424b85750b1a1bc4359808906ce0e041fa8d7e804f006c0a0813f18c235e46a68d21030e120c23d8015003a13cc770836706fe35fc6c1802700c212e43568e8700be0d5c25a8cf307c23bc46c9401b80361c843cd879f028204fc5b9878d064a013200dc0dd051a1e7c390801b0912120c0a1848d028a04e408c85510a220ccc1758703050e0c34096812f0aa617643b240dd8f3e35e4390814300361e9470383cb027e07441758589001e007406e879f027e17b42f347a58f3e1c840a0800f003a04fc06381a5053a03745908cb287971c840a0813f0f360a7c026428d8f4a1c94390801b0666120c23d813f02860bac0e884ed051a40c42218015158211a41e5845906c91e9609b85108f3f1c8400d81b903bd1e6e0a1813f1dea00023cccb851ca51e5e73a8df11bb91cfe00a801d0e7e04e23cac2ef1f2d1e463f087df07921f623c7cd5b1a5a062c60546cb85ce1b2a3c2c3110e05054e0a98ab28ef70014168414d8e02053447041579f1e3f3c30f40bd82ae2bda05dc0bd017600845798fe68153143c0df80a88eef10fc1c284168eeb003400481088ee300f471d476f85be085c80586068edb046c55d82bc8ebf3c041d24759861606bc0fd81790bee0bac3ac8abb02363ce23acc2eb0bee0c2c0d782bd1caa2d9a2e2c7e51879073614885c4802300440e646bf84161afa399c20b0e651d5e0298b488eab05145a642cf85c63b1215fc2c3059d007e250801e855f0afc3ab426d861609b20f6c2af03d9096e156825a8b8b0c2c2e2474f85b62d92351c2d50d451cf617c8fc48e670b7c58d472f85222b7a395c2f9166d1ca614a8c68859f0b3c570471b88be2df4311458188be0b941848533964639a2243c3091fa50cde5ab86d286670bac3c2423581422d1a0efc5810912120c0a08143028a04fc199848705c640c40e88503000a1c6c11a85250e06154c192830303be030c052c0a5191e078c6b441df85c640c428180050e36050c09f81d1090612343de87b1018e077c80c85d9066d08d611a82e32062140c002871b0a6611e43ac81330edd))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c21b81330806102c22484670da637bc121864313fd090e5028e7312b1079e2bf886e80db07940f38d67191a13a403642419b0e358c0f18c8a84070c7c2438a5f063e117c7348a0f08be0c2431185c90796108473484c3090e0b942fb82031dba11d427f905b0b460b441218245048218ba507c4db12f92836099831e8eef0ef450745b985d616e2253c5f30eed004625380108e4710dc39147b988fa1ee239fc29b0e7d1ad622486b48b770c0c2dd4a0985ae34ca4fcc2eb1c5910765a9841c8fdb06bc27c47eb85e61fb23e6cf77142e0cd450444bd85de224218fc7cd063e12f41df840314ad1f8629c8e9e897b1f3418f84bd0786139445f44bd897a1f361dd831e8f970eec1df8a388e930b5474f457f9ce6208218fc31f18ad147617e87ea895732346b381e31b110896112809d01bd10ae201840b11990c7e215831f080627c218fc42b063e28cc2248a6b05e2119c36d8639202e230a215ca33063e12ac215851d086e112439186d50e0221b4304883e8a3b0bc480a843708921d24737820910ad10ae255842b086e112439186db0c7221b43a2886e88570bc421b84490e921c8c36a86db0e0218e43e58f7711de20f44428fe516b6102c281857f085623b2255c4ab0f9a10dc22487230da61b6c3628639142614723e6d01505e210dc2248acb0e4512ae38f843708921c8c36986c514261b6c31c84ab0a3b21b419a885a895710dc22487230da61b1450986db0c720bc47bb840b0a3a1f2c5248a15095620e228ec883066a2832255c7cd16950c7e2558a33063e21844628541204640ca18fc4ab1466147421b831f08921c8c36d8639107e21bc16b8712863f0bc421b84490e921c8c36d863910ae082418f451d886e12ac51984490e461b6c31c851d0fc229dc5a9886f1ee621623f0c43708921c8c36d863905e21d247bb87c116a6221228ec43708921c8c3698de90a3a1f8421b84490e461b6c31c82f10e923ddc4748885042217446ee88968fc321a4777886e8a3b10dc20587e08957147425549c38546369a2e7c40b13f112ae38f84bc83b312c42e485cf1cf20c5438f811905d62924255857b0c1a080c27f8f37163e090c0ec451d886e112439186d30d8a284c36d86391466297428e885b107e0b5c5af451d946610dc22487230da61b1450981850db618e418a871f14aa181473c833d0a72147451889c305460aac0f18d5a94ab28cc38f8a5495170844104885094bb297438f8a77881621aa52eca330e3e112421b87230db618e436986c5142612ac52ac40b142b224c47282111bb912ae52483150c0a28542ce84ab0679283e29f8a0e94930c5404e809901861c72509c46116b234dc29c8a129467100c44e4a3185d2166c3064a0f8a16283a25ac2ff096928be16b8b80942b1f340ea46c785b21b1a397cbaf0e5d284e05389c2941f082c2b549ef9fea396a4f3cd791ab6063460542af807e0d4a138c1af02f60abc138497d8a8625f24b3c54300351ed63da8cfc814b02944b347f58fea36224e1c4491f0125f6184833c897b102c2018a68843b39d44f342038aae0874101447f88fe18321f9c49b1e450d661ac84bd07e5209e20c8ec090030b2406a8ab48aab3b742aa47d588be2d62355c383093e3a3a2e6c5cd10d515563ea85548b9b21b4355885886b7173400d407786b601da298c1d70fee14c22f4c403119516e62dc85e8855f17ec29682ae8bd3170c2f4857b0c190d861b08c0a8fff3c9c1f647fd88e6317a265c30505c63ab42d584cb1c2a384c7428ab089970c140d78e5b1d5a004c26547f988361f247bc83ec8fef075c25381d08feb359c0c68c1e8fe7160c45247eb815a049a19bc337064110c62cb87eb08611fc622f8fd08fd73bb473d451988be1464295866f0666397a3f4ceb71cf51f962bd846a8fc7102c53b47e191ca1d1c47647df9c420c823eecb611c020fb23c2c1af0f091f6e24a803f02391f6616c88ee8237046c72747d78706127c1a947d58366075a39bc5f9035e1cda23bcc051aa606346b8422f88e611dc23a822f1cf9049e226812682df12dc24c816e8fa319bc02b4101843a189207cc10101f200523e7c7cf142629542c58a468f9f292450a8583141d1f3618a85150a420cf23e5c20d0555174614885d08f93106c75e428b84460a2a296c52d0a36006a3e3c2230baa2b9a0efc31103bd1f0e67e811118151f062058403151508a611487028f7f059c13146279f1e3f3c31347bd8a962be2097c12f1a311eee0a082ca8f7304fc2a387ee8f6b043465f45bd880629fa2c4c40314f1034606881fa883b0bac29285890b39017e2a5841d1fa2106416585bd0b6e1ec402f8f668f67165409f47b1827e41423d7c2d510f51eb673c84b10a521ea23d5c595064e2c1411b85bd20a11ea62db82368f4f14fc759457b8a56146400d44cb9c2a08ba13dc27b0af6132a3b6c76d059213823d2c43908ce3884304426785e603ac09086531bde1a4c34f82668f3f10f47f2479d88a63a7a3cdc2f505de28ca3c8c5fb1ca91e3617a82f312a51dc6319832e88e30504258432f865e11c2319c32f0c6518b6197862c8edf0b8c4e740a38622046429382e7035e2adc7218ae9055e028c0728b1917311db65748afc8ed70b744af476781d628c23b2c6510ca60ad43498fe08ec3115429f80ad1ce637d45d1475b9f72) (q (ReplayFast.packedGroup 6 0xbd481984670a721b4c36d868f0c720ab4448905910850ab6156816509050f1618880b91bb603f407b8d37086e06bc71a802703f6396c29c8e070c320f143784619898e376c07b80fd0c311bc605c8d37035e0c446ed80f701fa009c72d8e0703f6059407386f08def0eec0948133115201b4094841d026602e469b84370896119c3698de9110e3c0c451461985d638540ad441d877618640368129017234dc09983111bb6039c07b80fd0dee107481480e7086e112c17a903308ce14e436986db09061a3c31c8165055a1d4c42142ad85ea098c15687128c3304a437b813309ca413220ec0b9062210dc0d7841d1c6a009c0fd8e5b0a72059470387250de20f1622582f5206618641e28719019218e404387cc8de3225c3518a2508921bc43914725886e22a439287cb0e87021c06447258f06221a37bc12900da0c4405c8ddb01fa03dc37b87250b9e0eec10187c105ae10dc22590568e4b009c4fc46f7825201b418880b91bb603f407b8d370b9e0eec21b86f70e4a1f0422587a50b011c96392840b13b91c96225846708161b6c4ed898f13611bde09980b9062206bc013862f9cb6381c4e145cf825204cc80445c38a721f522ddc90f0a1a25522dcc0b3016e0052094c12918ad157e16c881e886b0c4c22f86750a9a0cf431185c90a9e17dc0d782eb086a15ec0a98f9e8a330bbc82c443585d60c4c0d78b19086a108400282bd0a0602746f2861300ae05642c98236886b0c4c0d785191c86379404e81590fa107ae4808149122104a6215812900da07ac21a84b58806205221ac4872052113418284b5059210d47f5855f0f4217a22afc44d086e23dc2dc4435889a239c3d086d31bde157c73a889483d710ac094806d03d610b4182881f10160b9420e87fb100e038440a88051fde036c0a48ca483d710ac2439029085601b4216848702520c1421a85bb05ca3fac3fd8fef0602113421b83bb0e46049c54d86d3014e14e41d98def03fe139473a86f703d620a443881491a7116ee20484e5116916e63698def1cea224228ec2e51d8a0c140d7859d0f02149428e819f152115be10a856e8b03102c475423f963208fc281852b000a2b5c5748027016e1b7a28ec525047d0cb61fa80c313f104a628e832d00da121c09488211036112c4af842d0c5d04a6243844d0b0216e46f78e750b760a5479288e90252215a2ddc8910252210a2dcc6d30dfe1e8430488508b0311342438305035e10b425a88e90ed6221225ac44d1eea12d22afc29516651476196806d090e10d428e8821100e112c3a1451d890e113439186d30daa37bc3808e750c12210c4378856886b0c1421b81af0ede157c21a8821101a0eec3c18539099e2bc221ac305035e1dbc2268435096b1b4c39144359bde3dd473a8896865b01b425a843508161474472881d065a214a28ec5f9086e06bc2248a7108ce1b4c6f788e5103a141c3b58e75000a22042dd8892896b01b43f88435881601b421a84b511d913fe7ba8f08896b112c1dd87a510a510d622483050e4606bc36988ed1eea20721dbc20b03520bf41c2853f076d10c60a48fbe8823142c7b4440f88be39a44be849d0e490c7e728841908360a6c5d782e50fca1cb42e182c1086212fc1fb421d88be087473442ff85ca16742928b5309ca0bfc161858085ff0b9419485b909fd091617f85f51ff909060a48c9a80db01b418f8245048227ec24385ce84830914120806d063e10d42198439096a04cc207843308220f0c29f8b4f128a0f2c80744b594e60f2c53a4435848a0904036831f086a121c53a83210da637bc73984b4886b0c7c0368241086a04cc409443585fa02b4093840b14e10916120806d063e1ffc4fb843511ee1472120c06d10c20c7c03687ff0482121c2018a6c84830c7c03687ff048a04cc1204245886609144624241863e01b43ff87e308be39a44be824110251ffe036831f0266264c409451d8266246225ac133128909161e58a6a848314741df84db14b101b61dd806c8407102c42941eb8812211a036c1eb00da246c18f41eb863e07ac243806d026610dc25a882083d701b4120831e80db244c21b844d08ce1b4c6f7806d089a39d442d406d863e080c036891308f22162036c7ff04060c7c03681eb123501b618f82030ffe07ac21b8803090e01b4099824490070c7c10187ff03d609060998946843b09044be41eb89ca244c21b844d08ce1b4c6f781eb100639dc10e4803881628120f5c913086e113423386d31bde07ac10ec44d081608720f5c6d31bd2185c2d48def1dce039c40181ea922710dc28e47ff863e080c52f87ff12252166226886910da1dac42c49139226246e09988089227121c21b844d08ce1b4c36a8def0e02244c50386091cea26b43b789e8922710dc22684670da621bc6f78b6310b521be1818295139e0ae459947ff863e297c21b84870a3a12d40998409127117362908ae484830b8c68a84dd054907ae36a87010b99079612081eb18ee07946384643898e0602317c2dd1015168e04080c88aff141c285891289ff124420d84190ffe1f220adc0270af6075c0ea81b3156a056c00d424388062a22036c2ff171a01b2101c3bb04060c7c1218a0d09fe3fac21b844b08ce1b4c6f784b50806246c5b189e089ff21bc21b844908ce1b4c6f78e73048b100c4a4406d9ba601b46c442438406) (ReplayFast.packedGroup 6 0x8847f982e51032219c0758ee71eda19447f7883508a6090202fc0e105ca017c1848fa3090e2e0c4a5810710fa3dc458a8c90879711f406984630266103c1e5887d0947206439e88de848b3fcc122865116c62062207c40f0f6511f60a0888e88c7213c43e88a101a6050409c846308fa139c150447d81c23dc4657821309ce20d2231c2a301c23dc45838b0b111e0bbc110875110ce185465784530d423dcc471445385b61a2c7e182b4882b041c67e43cb950a101c54b414187960502209c8bd077222ba1e5cfeb063105064508141109d0d3622285230a520d3430542419ee209020a0c87d028203847b88835042605247ac8c9a828322845aa83cb02e6050409c84830a721e721e5c14111420bd45aa831d0d3e37a41e58b3f13550f2e37788668283034c4718605027212c426e814081a72374069813308c50ede29d853f140508f67ac8d1a81a7213c40c81390826153c182872d01a608f451b83b7079628d45b186570e2e3e1a209c23d02720b94069854f060a104c3fd8fef01c220d443e8f712009104e47188df07971adc447423d827211e411e43b781a6238a11ec13901a60edc43e88e30e0e0b9411e43b781a604e41e582e5076e11143078f651ec2104c2ab853b08fa052469f43cb8d7e280a069c84f1032034c23183090796105422f867f07b2188c29c85c9076e08dc3a58a310532140c45e888f106a0ef422a82150ad23b5473a43b7876e15ba20ac4630612034c3d5872d11bd0f2e069847908c5034e4278453088a034c20a84a314220f2c2098a1d04d6100451044a38272206422283d9088e0f2c44788d30a9e1d6c2d8826b11bd118e06988a088a7213c069881910fa105445088bd111e0c241db84550eb616a43f786230a9a10647e684a3137d105643e80d311420b947b2823d9fde400441a420388aa0ab2069c8dd109e2d542c7872701a6114c5aa8203117a08f40edc2e903b508f6135888f11be21f45af86a10d1608f2069c45316aa034c4f290590d3e085c4718867082a223a069c68f01a61114728831991be101c46440d38d1e1114393846308a6046410b85f706321c7c2588e790a520384261813f1dba0e1c3058e5701a609a40628bf68633114c4f2821716aa0c64350868b111e21f446f823d847a2322347c2031179114e5aa8727040622f4229858f0f5a02e469b87b288a71a3c5aa84528d1f1c9c5ba821710ce237c1788a2f0d3e19dc34780a71a6e1eaa35cc14911f915be49e86bf13e9104e209892688a7238c229856e8d1f1e9c433458f9a66238a2b7c8e30eb2219a2b5c1251bde1a7c82c454f8d7e219a23ec6bf12d909ae189852908fa09ac15c854f046e2e3c00d454f8b1e399223ec47d0a9e1ec228cc0ad0dad104e35f89de851b1a7c209900c84072374427828d0d72146440c8463042e142c16b8203111e1a7c352868f0dd60ef43bb856b10ce14e405c8e5f04d216a457684828a33237442786b9042e142c15586a50dd620641de87770ad615bc43385390a3220d2146c28d11c51f2e16082278592089c36f47b391be1eae46483f911a51c16283821916f10a364d1884f042e1c1202bc2eb035e074c70683130bf22c640ac80570a9e1534337842105190ede43383b7109d1a1e18987ab083219d4311854d0f6512060d7831305d60fd406180b70d0e38343fb87910af608dc0bd84808f7f0864108896c882f0e1429d8416876f0ef422a83b6878b115c08b85f5078a1f9a39cc2e70e71129e31c84a68cdb0504336435d8f7e0d7213dc7f104f51d46178822114ce28ba0ecc3151cf212c408c8bbd0cde07643a8422d993a2a420fbc1af02ea07dc11680268c270bac295849d0c25054e175852b02a51efe58887a4845306bc18582288f4b131471f81fe8f4312fc1c14783801202fa3b5cd6d1ae20e4461d4753894209623a2c5bf13051c9615985a916de07c2391c0ef01da24aa270c87701b622e2187c479027104562e08ad3022a131c1118119061e17e4270471985aa14ec74f4713836a005237bc2d50631151e30284f70b3a16543d984190a8d1bc61718d148c430884314461f81de03b4494410b8c0a12442ce810b093a05022a3c58f0c3e151c00d45778b3a149430282eb02721884258847f0aee127400d46db8a96139c3768b2e8da70d9c799462f90f6036c463462985ee1efa0a2c4d9028918862ce8605096239e4261804c891717e41898b19035e0b9c2458f8d01660f7401386d115e9159e2ce84910c0a013420c85471cd109ee0d782e3061217e42a58481130218842b3827b0e6d0376111830d02321c0c0d882e7163e03722f2c3fd00da173e20188c681bb0a442cb8b1d1dda03741438f1e8a3305cc24144bd810e15bc41e446787fa236a224cae901c9107616c82f50e8a28f43508de90e02179481c43c985ea0bcc4a243bb8a762cd2156c2f315c5080e18e84bd055501b60368403117101b61dd806c8253142c529406d855a04a438f841d025201b405c8d370792119c101840b089112f610b84bc8893112439186db0c72239428c889288cf04a4156806d017209a407e81331a6e0c440d78a490c5d10de5bd80c8883b173c094871f05590f2615681290c2a01b21e2c3cf0c5108f616d822101b608f2156c41d055a0f242f442ad80da04a420e86f7078a40a418880b91bb6039c69b84370896))) (q (ReplayFast.packedGroup 6 0x54c0be81f7038608a411284e503b508a6243845f1cd225f426d8a5e8387070c0a941db8806102445541c38386076c4c986650485076e114840303b508a6036810b044b264c3e041c3838610e419b85e8838701b422f83d905fa406c05681270786070a10ec207095907de05884b483e315cc267805c830b0b840c241e191b2235c20e88da83bf097c0f841db93262a320eccbaf0d5a2aa40e4c54309b2006a0e2c43911b1070e2018a868383414c2f2419d88be38f20c2c2991a2905f60588c5682f720fc10b8868816302c40998a3282ef0c1c39640b18162058e2018878816302c40a9c40310c502c620580b0822b0f0c46540ff896239e42618554819b12ec2ad40b1816217940ed85e502a60b9c07f83150bf2046408a8e790962130c3b684b11cf2130c0508317019a17240c2852d16960a9c4498b951071045608a84390bd21dfc1ef4115822a239c44a82111bba1a9c361901b0641054e07f82f12036056c2f484031f2e212a0a7c40307fa16247cb89d081ff051420188cc819b0c5469b87d50db2174c07f828b051e1bd2058c0b1019a0cec2f240cd819a179408588ec819b03343778852819b042c2f240b1829e0bc40a985e511da119c47784390ba2225c19a86a714c21b0c28180b1064223a2058cbaf01420b9c7bd85cd036606c4390801b0d9a131423082e703ae058c161871d019a0fdc1ea80b082a7053c2f2815b038617a416c815282b7100c467415388961f84366414f829e100c425414f8dde40a2090c4391105042e2228e508213045c07587650242078c0f0869081e70284293875f04690376179878681ab0b742f981c4819f08840b38ac301e63a5a05ac6b91219017e00587828087017c19d805f05d617dc0218153023202d40d7898501720c443c28ae9148a07ec58c809d004e131c0ba80710af6077c1168419207502d60a98133019e017c0a98043016a2d4c06e814f111e0424433883502ce2db46a68fbd1749033e0a7805f0086054c05a80dd1d8605f45a9888f0212219c56d8834816b053c02f815300860bac2fb8bbd019e14942ce84f7193a106c20c8163016a1b2408587b302b60b0c0eb8099019a035401380b1018e15cc03b84bb09e5056e08c870302b606c4066415b81aa02c4098410b849e39ec0e981d50586056a05ac163158e06c408580b482c7027456a40b583620c3420c841b050e200405a813082170c3412781d5013a0a1c08540cf829e054c0b182a702ee1ecc6ad84611c5e3f3c0be8ad900e20fdc0048c0b019e1ed20b1c14f0212010c02f8bbd02a604642fb8223061a058c2c987b30f8e34dc07f80c5050a09345d3416382a6017c0218bbd04460464175830d163e11c42fb8ac70362053c084860d0c1e072420d84191af2096441a816304ea09dc3718bbf19e6364c6c183f71b1e0edc1f48a8e82c70c3463087b70076058a085c223049a037c78f810b050105de58a888e82c70a1c145414f80be010c0a781770b2e0a74584816282ef017c021814f02a604641758bbd02ee14942ce842f0c7e164c58f84d3003505de021805f02a607640bb888f10ce237c45088dd11c62d44108855882ef046417585f704460c34563828f163e26cc02681770be2386c78b415b818604c20a9c04300be0bac2fb813902a606bc5c88305047d054e02f813902b6010c0bd819d16a611ac39f831f05363cec0e78107125a33d46178ced02a60e4467c419d8086056c09c81c100be05ec447881911be115473a86530d2603ac47185af162a06720e0c05f02f62ef41848567172505ee175814f05320ca482f824b0586164c703857b018e13047d241639c0e0a740b182251365056e187804282a729bc4fa820f1315042e0098c62821304243df8a01041a2682084c9ed14a2083c4bd40438216010c02f813302a60c143fd8feb0d0e238c447851d117a237440c883508aa2d8c7b7853b0caa132c31b810882a7017c085815302b6282c51089270d6e288c21a8a1d07f2286a0adc15b02a609020adc1530216017c21a88df111e206419c88d282a7017c021810b09020c140d783f5016e0f74175822911c61e440ad817b16ee2062085c05f0086042c7f580e10266054c2a382ff020e24b464c8f710c5e277c50589270382288a085c043021607dc43e805f043a04cc120c24111c50876248841905d6149423f859d043a1d2c18487628483128c447410b80be0bac08581f70a4a167423f8f370ab625920fbc0430266054a085c05f008604cc0858153917a237443387611031010e450805f048a090409c89f90f02010c19681af05d604644c280b906221e142a281fb13de07dc0a98ab0848321f402f824505461a1c17d888f0d3606bc09c80b9062207ec0b2831105aa237418e86a30d3e09046f48f028547091417d82a30796223c09c805f035e261405c83111c2a1c340fd8daf0c3216ca1e5c24505f6223c43e82450626017c0d78139017209a40fd80e70633059435142fb80be271c1fa4245848a0bec27288c9080a22ba17dc8a105f621f443382f50cfa3dda17dc24511c615dc02f4245914222f4433887d05e23ddc46e86a50dd615b2069c2e91689017e069831900be232423583fb0e5e234a120c0e701de376c54941418f4a392208dc11b0649017e427887d01a60504231813308fa0f2c02f80e111c6091417d85f51ee2) (q (ReplayFast.packedGroup 6 0x3ce2c1858712ed02c62848507136900ee2e38b3c806b00ec0b180f3006a1024201842b09ca22aa01ac40302b60b7421c85e5016200d4465844b022a1ad43a3861110962274281812681e702c409f830505ca1794145905308561fec7f7840301e617a209fc03501621794145842b069a17a45198403029d049e0508e1c81e7212c80088308163054c0798133006a03cc058844b0806049c44e40f381e612d2093c5410e9103ce0a98993006b40a401a842b0e3e0912066c2110f3100d662b80f30bca00d400a8121019a102c4404121814206bc17181d70a3607443fb8015061211b409f86231e02106421283a2819b00d407985e5014206bc17181d70a060334090812708720b743ef8606824f179401a833b0b0100d601a85e507b2117c079826b200d00d6093815b0872100c19086d50e0200d44254127819a17a2079c0f3024e19642f241278bca03cc1ec845f067603341fe822481e70ff40798127090e219409980cd090e23543328816824f04cc07980cd024210e4205886b066e2072090c40b11c903ce1fe88d9090e1602066c1330242121c121803b0bca0ff40da80f30392139c80185b70fde14e40938153019a26bc10e8972824f219442681bb1065048601d81c1026604843f8812707fa21ea093c54b1fa2111c16585a90fe217941fe85730a3e144c3dd88170eb62232090c1eb0242049c066c5e5019a0ff41848905124a39dc11a81f6824f17941fe82871cee19fc11a897d0c4e0a9426d851f024e279c24f89c0850f102c50f41eb87fa0a1c40b85e5019a39dc11a86270496102c0f542878bca03341fe8309089a3ffc73b845f046a188c12585a90eb60a1a140c05d074d08961128864846b19fc26e897c832f03140cb41ed8a7207b2066c2e305023dec0508527046a0e7c0d98b250652123c06641c980ba0722067c2fd019d07260e48572851f036c44e428b814214bc1758e0c850f216c42181bb105103ce27380f2850b02e4188898d035e028411a82750fda152421b81fa850313a407940cd819a1b3213ac527046a092c0508e4280af17e418982411632015c2dc85030a561f2c0028dfa84bf11545a741b7852e06da12cc0391dc9093680387b2849703cc8014241813a0902121c4730f7108fe20c87f8845310f41a142278a6634ea093c96f024e054a0fbc8f11246054c0b3820703ed07ae0f58901123e24bc0b38d188253143409441f185b605247da41b78626170459e41b58a960b2c2db81f082fb039c3f5412785fa02b41df812682f723440a7ca091095050e43f8f87110904ae2648f0e821736940df8d7081eb1abc1918734816f2a2c0bd409f857e140204dc7f3113900562fc831316320b9c0508015057a1cda00ac2e7035e028404d824103ae1fdc04f8014807700ec118817d085a10aa051c2f51f2d00ee01d8c56813706d405983890136023a04fc0b7044d025e2838396807700ec2f2404d9a1a0f946e4403b809a025c2738097046205f405c80a3009a0c4407a810b00760a442f68b7f05920aec11480891d8608fc12c403b80760224761901d194100ee04f803d00763b9412b8a4d0a3e164436f410b809a139404b40f5812e08c40be80b9009a032404f820509ca0d7424a83fd1159034620d8f94812f0344258823102fa0c440268b011cf2025c11b40d1846205f4026814f04460344358812b01e90346026823102fa04640a781330ba2050c08580d108ca269c1fe8589043206da11fc0c7167506de23289a7204a0ff42de87310b11053e0a7804d046205f414e824501720c446ed8e611cb206dc4d48482845300f47ce414f829e08a402684eb14b508a6118817d01720c446ed80fd01ee081419285a2840b02e41888ddb01fa03dc38e8325045105563da8c0a829f08c40be8243009a08c40be83110172053c0aa8ddb049a081416482bb049d05560aa87751cf6097a0aac0b9062203f407b832504521c7472d82c905763bb20a7c23102fa02e402681330216406c188846502aa376c4d3902507fa1e6c0a74155849608c40be83110172119411f8775132e39ec6fb8155149a2dfa11fc23102fa013405c810b062203f407b832504521c7406880b9062208fc77289e6849701c471b4205840a092c77180091d86097e6fb8256849f40b4581424d8bc217ba125c4d50e121304102424587fa173a116c311023206bc55b82e70892263207dcd891da631e207ac0f501f5013602683e1200d07863898e5a82ab37dc3c740fb851e3d2a07ac17309f203ec14780f5036a055400a41c5807a03220aac1551dd62932068c83b106e1ad4411406d85920342026c1330bca08c40be806d017208b40268615038a078444f404d85d238c42cd859301ca2e3c0ff84c1009908b605c83111bb634dc07e80f7064a08a4064871d010200f401d82a7149a396a036c22d00da3ffa121c0b9062204640d782e7131a02845748a44847f0b1c752406d846205f405c831100da376c07e80f7064a08a438e82410b4608fc52f4241835e0b9c368423f86923a041d2422d9ffe0ba4118817d01720c440368ddb088a03f407b8e25064a183c28b804d04521c7452f808306921e82114c1b5167105f61fe817c83871a7c2c6417d82fa070c058881705c2102c46b829b139e041c44680eb19f9089640b88d50d7e21320fbcb831a99076e4c988e88387) (ReplayFast.packedGroup 6 0x1a5432b857916c60a94243825a84eb035c06c822101d61cac13184b702d21dc2138c2bf02ce02ca136c2d905be0a2a125c22b05aa09aa11dc2bf03263b4412d423785f2045c34b81a71ea507163d28f1482bb068c27a40f381e605744d24173850e1c8c515414d826e05cc09982a3038a096c19f814d0b52185c38881f98e0207e20f9c215019907160a685d30b8209320a6c1370086053416340ff8886010a071c0ff18c20624071415d8bfe03cc4cc858b12e9053609b815d046e0b2c12d847904560a4c0a8830b052a064c0e280cd0292161416e85ff02660a8c11d824b04860b34286814d0ed21c4432885390ee607cc147424b829217fc12585a11a8108ee115832309fd07160d7813304ea0714151423782ba0a540c9847904560a4c0a8830b047604cc06682a3035e0b8c1a683dd046e096c5bb84ff04e20b3211bc1af05c60c2c1a683dd0f2205742fc87ef04da08dc06187f683f325a40db417388f208aa0aec13702ba13bc23c82cf1eb203341158ef302a1057623c830b059e04dc19482b9050605cc0fc8151019a0574779822a838b0b3427f415d838a05721a6c30b1f1107162d381c486330524066428f9eb234fc63783b11a7500ce0198cae825f0a3c4394119916a22644558b89116d03fe0978d4c810b0b5c327831c80db0d0c03680b3067e04641788509026601b407f808506462de208cc0cd01ff0d0c07f806d067e0b6416680b3048608441788f9a81ff04cc135811904560b9c19f806d0166084405082d90aba378c07f825a82330d3419f406d823203340368343067e263429c82d90f3a096a08cc34300da282412d406d86ba04641a180b904d2039c18882bf019a06bc03687c5063208aa1aec343067e046415f83230f29046619f834302320334191871a82330cfc1a185f9023207d4115834d8ef206da1a1c13304d50cfe02182c6866f204c82088ba865b33e40888c0482af25fc0ab4327983e0ebc5e8409985b20262101c2d904050c5651d828885cb03b444f428d9b3236941c88c44850f1c8c075893a836312a42a840998ce62bfa047c1b10132023c1c585308467239411988d48203116c16181af036604047a342338bc6100447240db90fe036c46541c38b5a06d617a8a62833b009c1f94085810a0a2c10882e480db09a418a85f9023206bc6fd8e611c0e292403640858416085c0424109826a04fa066c0b7100e04d414340b7850e02dc09b8844816f212c20388530212214405b885708ae033438c8840819b04244288457050e18d480a8759055a20fc421830b04660a4411188231666070a05bc40710a60424428828708b638f40da8843109a3f5441f80b7033a210431a80cd10a9067607582ab051a14d2084c84b064e21141798287065a116408488531c1607ac42a4109865a0c9c42282f3050e133420d84330886215480a85f3066e215c3de819d03b220fc421884101d608840848534866f0a1c22c845717121f9c15688410dfe210c1488b5b0b8e3c72196c3fb109906d6143845b1c7a210c17c8451208237bc34f874110aa18d4420875b0dee16a40da80b6864f04dc1434323887a06da11dc193007608ec115432190921424461431f8afe241c2848942861f16ec49f42d190a2104445f418b8e3e04ee0c98407036d02f617382d115ea02f404e82b9172d049622a8124815f264c12d406386e600a40c580af092e09f4031863d0c76392c354813b12d60eac766430786ee0c1a01ac0351ee10c3601a8412816b00d405a4043806a010a0a6c03502990c1e01a89c485ff00d449642fb806a3fca174c0350d350b9601a89aa858f00d447042c5806a0f3215fc035111d0a9601a88d2854700d440c4299806a2432145c03513750a1e01a884e84d700d4450425b806a238a122c0350e99090e01a88bc845700d443e41b7806a23220c9c03511bd054601a8834816700d44334085806a27b201dc03511b9005e410904111b500060008f830486005c0cf8192800300040b9803b02a202140d2403b861605cc1218f83002e08d415c82831d62000427587ed07e60b1405980f90df900061218f83002e08d417182b9035e381c3f6830b045612ec1f984ed036e0a5c000803b048a09ac14383ff04b50a1e53c8a7f148629f4283847a84d7101412d4245918a226c4618877171222e2115cf830486005c0a8819383ee075200bcf830ae21fb4059824303aa05440d78f83048a03941158e070fda05cc0cf84e903423ac47a28017092a064c65f425b90223e2c45b42458a423eb2121c0c30fd908d60d78fa91c1908968278d04843b039415f820083ef126c74c41eb888611a20e4c5fb0bfa006a0e0cf1d16b5058e09a83a1162e13ac26f81630efa139409b80950866070441281c9122a248448e8919122e0bbc38241c990da217417988690e0a21820e0c77d09ca2c5c1d08095026e07040e481eb1ce61d846f7869f11ce228c16c820d1e9107ae0fb81eb1c5507de7398def0d3e194c3498a2d148203ac314820d04b507ae7398def0d3e2bfc44d41c9903e204c40d85d7101d07063be84eb09ca0e8409b81c1120623d447f85d711f107064178761106d058e0b181b48377110c19341b586263d1a0b1c7a90d19056e250833e82a70adc698414f89420684278413f806a22ba093ce0b11550456594869e81e703cc4cd858512e1)))) (q (q (ReplayFast.packedGroup 6 0x58c25d84f10b321d4a05acfd305820adc14e825102c639740d0802102aa3c9c13f40a5880a0082044c1bf0926078c10d86830d021b8435480f081030c7c187404f81a22c941d383f1070e0d6a009cd3b180a063c6b8400d801a004c044403390d2076c40d400b8086002c07f82eb067611a422c80330102021c0108cdb016a0472019c0431f2200cc00583a105d603fc23484591c4614ac0628c27176602940ff886307f62192005c0ff0016184c01980431f2202fc25f84ed01fa3f5c0398ec3009e037606e810f02262f82027c0fd017e03fc005861300863e4401984bf09da3f5c0398b9d1d862e9c0648f0b07420bac0dc8e230c1e013c0e78e1b0466158c6118dc31bb234fc687816f1ad103f607f84cd008502fe00580458706070200cc019002602fa005c04305d60cec07a84a918ba0114005835281ef044c65d404581fe0bac02240f581fe0bac30740458142011206ecc9702222f62019c043006617b43734033808618d4070833b01fe0bac71185050dce16540dd8f9109ae04dc07a84bf0df213542608135004203dc79680c7032e074478b810701ba00cc08480c1177503de18d80c117ed03d679e8ac1055e3174005c135001600247d080c88183036c0978219018102e61e38020816f0e4c59340b58e1e06c41a740859e163c3c0fd406f829a0212001c22b0aba121c0c383090bf201b402180b9029a2e2c17f810700de3b8c5758013016a0b8c0908e351e6a000c1178e98816b061c036815f016a03d40a480b681eb07cc66b40b5830e02d414c821519ad01be2ae806d017205340c3804300de0a8c16e82fb0be60afc17c8221019a08542848275086101be2d58121018601ba05cc487030e0c24036808505fe041c5c180b3041e09c467040858dda1ca432186e480df06bc18282e31c3a053411a87fd15e100fe2d080c101e632f201ac99d03a9009e18880b9026a01b401d813301ea34dc6ed80fd01ee009c1428325040a03240e985a3038a0cac01f82590042147c01a8edb00dd00d601d8e6105760b240648035175e38cc0728e5903fd00d61508035197232dc1d78c52804f04d4036803b036a009c2728020804f02e409a80f50622376c07e8d37067e03dc0c581330282009c13582e9019a021412141418172032405c80f50622376c07e8367028207320dac0f501720c446ed80f701fa04d469b833f031604cc0da81d3004205040e141d38e86032404181e08387070c0e6c6f30239070e09a8133017203d469b818b067e0c446ed80fd01ee03240dac02704da08ec13540f5826a03d4126417f881a0082098c291039a095a07ac311017205fc098844704d204cc09a81d30402092c12d82a50456070c07a81b50a720afc2d48ff91c6a0a3c18c8150840304d41a141d3862202e40bf8131088e108c1348133026a01b401d822d007608040e9833e8403080427282c90576139c26784d9043a16442be8e6b049d074e1368539038709ac74f825a82ff05fc0108f57023a1f6c78d41c1892a00820bfc13500da00ec2728135049905d61468c41071e310a09fc41b180d049e22c859e821303040848119822a23cc07788fa822b03b4075897881bb05cc6768cd91926037467141098f16325a06ec189018100d601a822a812f041c51d8065052e0222047c6bd008500860848811011e22d409f80dd116e116c0108899012e04544588f91016e3f44104885e822b023c45a813f0042226409388b3042e0844423868710bd03760848811011e22d409f8127116618d443a8301012e046444c80dd111205d44588789042e3ddc42f8115108d05d60848811011e22d409f812711663e4405b821309ce20b206ec08f116a04fc09388b30c6a21d408c889905aa042476f8810812f04fc04b81091022023c45a813f024e22cc31a887505aa037428288ac82b337a47d54127880e22aa08cc137027d023e09f808f012f04dc44c408f811e025a05ec44f0385023e09f81271166023c44485c7026a204422c80bd116e0c5c2ff84cd0232106c21988750fce0a4437f81c0824f02f445b82f5024d02f609f808f11122c5c459813510220bcc0934097827e22b422e8096811f023c17780bd024e22ca05ec13f08b622ac1fd88ad099a16fc20d87dd0f91023e09f88b7011e025e09a8810811f17fc6fe8ede80e30e1412f406f9b4636741b48da680af08ac15f82a30672064a00ac06f0cd5001617385f9091609041898015035e015c58c85b903f6023c05e8175069a01c4134817f026e00144538895103e20ec47388c304320ef40758cee800b122c00a8057062609042fc8b190b7206bc0fd82e7011e02f40ba834d02fe04dc0388269000a204c417889b117e222c22a82190f2d0016245801500ae0c4c12085f9163216e471a81af03f60b9c04780bd069a05fc09b807104d208d404880971146141c002866f02b207dc0e94097812e2244101881a812f10fc04b869d0e7505fe245803b048217e41898b190b7206bc0fd8057002a0b9c04780bd00e209a41a681751c6a08d40488243058e054415f82a3087e141c17c817f072e1cdc360821f01d63d3205ec3dd017909d609c82a3057e03ac0d480b305660ac40d3830500863d3413a82c70d12064c2c281f084eb06a40598305057e03ac0d581ad05660ac40d3824502920b6c02182c71e9a1a240f8823904ea) (q (ReplayFast.packedGroup 6 0x25401d41ed9e8e00ea0efcbab0075075e3be803a839f2c5c01d41bf874200ea0dbd05d007506d6323803a835b3e4401d41ab9d5600ea0d4ce270075069e22c803a834b116c01d419588d200ea0c9c441007506160688d9482eb308c2b18c1e82df18ac01d4135826a00ea0b4c9330a0e24da0b3c16717422f8a0b3c113022232620adc0690cd5054667e83e51b45052627a805709d9051e25282ae828b3cec0ea84a51d3104ee0e180d117ce06245f7410b8216070c0688c1282730bcc2b541379a0e0f9c6e7413388820e0423480c7084a389a00ec605003904a61488f24823f328c0fb80d1032e36ca08dc39d0235014e0c680531e821d5a03dc029031e01ea086cd9700423012085c11f1b79015e250810d1a76015c24f849b09ba138c23981870266069478a8dd11b7e359c6c48dc9021606fc030865b0ac21aa40948dd28267043424f84e3033638fc097410b8216008a007c4b7001d015e0d1849f09c6015a097c195181e06d46d8412992d60774586411f80423072086c4e309ba04a408681cd117d043624f8129093612842718473023e0e941c681870186031c086815f17fe02dc5f58bd11c7e02245fa410d874a031c60b83a5018e02dc7248f271d86331c0868d02823f126c24f83a509c611cc063811f1c923c9c761812f1a0233140868c10825f07146104003826e000a094c4e3039d047e08f816f0362304208fcdb3038a3062078c93501d6289a06cc90b129a28244a940d7832e03446068bd51e4e043c5ef40d5887a1c6a067c43f113502de05b816f0362305a05bcc1b038a36da059c9f11452059c4c340b1825e03843e78cbc815f0a3405b817480e30b44066850b064101be45380b1137a142409488be80db0b5c066405780ae36fc0e18c1680af03440108c1e8087106420d8ea907d900ee02b8027016600ec12d8541000609ac02182c705b21e7201dc06d007605140c9800304d6009c05982f100860b1c70581b680af04e4001c06f057e010c1638003019a01c405980270546015c0c980eb019e1bfc05740cf85f237bc09240af8c9a06da02bc0710166015c216822a80af02bc03782bf044208c403880b3004e0a8c1828043058e000c0f980cd0be6064c02b82a504ca096c3f8803b046e1bfc3a740af80e202cc01382a308aa01bc15f822100e202cc01382a305f20bec1828043058e000c0f980cd0be60914075875b1cea08dc32886530cae1a2415a86930e2e069c0d681ab04c6059425b81fd015e14e40a88fc7053e096c05a8414815f08840a481f102d208e419780d901ae18ca038c06f057e01c411582210006033417b8043058e17cc09982fb05463b643288e7280e301c40c9872d02660a8c17d8003019a06a403782bf05ee010c16381f30be60c2412d8b630ca2195415a867b015a15040ef861a80e3178c0998070800704cc03782bf0006064c1718043058e0a8c35b825b061202bc05981af000a09ec115803b044216140788f53154902be0018071854601bc08f400385c601bc09982a3042a000c038842d053600ec059853d1a2a096a001c06f02660a8c15f822b000602cc057825b019e2d8c0a886570e2e3f24273803a819f0afc151821516c63e4c31040af800602cc115806f057e11b405a813302a20a9406782a28007010c16380af04b61b6c236803b00060542057c06f057e009c15182f9042a0c14115822116c6194c349826302ca2dda037c04300de0534059406f81aa02bc037813a815f04cc05782a281e3140c28381d70142090a06ac0d5019a0b8c7b240d5852604cc15182fd058e03c401d85f305f60c0c16f820b0352035411582e10446051c6f7867716661a5c2bc825b054a174c0f687d481ab06a401d820b058e142415182fd05f6035433c815a828f142433886ff0e66051c30140f181e208740c940f186061cb4115876f019a0a540a680b309ce05440a4820701e1047e17e811f03260afc10a86b704b60c2405684551ce61954329867b0d26087c0a881850456015c3ad8ba90549087e15f81dd04e2179c3928628843b04cc151814d0166264c12d8e7708020a9210ac2bf01d60a8a0cacc1f032a3722107c56502bd081622c904a806b00d41d2403f81c200fa079c18901e5080e336854312fd080610081c301a22fe2100cbfb004235f20fcc13f07dd06660cc8bb2801f003c13085b4801300241a841d184460b9c15e81af0482390c185801103a105de4b0864b0d9e389a038c2e30e5a0b0c7bd813705361bc40bb842d09ca096c059854104860a8c059830d00e107de6e3818b1b7107ce16f80cc83df3aac04a415385863cfc0a941e185ce075a0edc20d045101ee1b3807a83b30d9c16241d386ce0d5a010c3790041073e1e08020839b0ee401041c586ee00820e1c37b004107061ff8020836b0dcc01041b186e200820cbc36f004106561b6802083170dac010416f86d20082042ce470109057e015830682af19d40ab415b841607ba0a0c57103ed0486260815a823b127c0ca41098c6a010a078c1870479037e1528135102d02d605a845f08d202d43a2845f0b7e106c3e483ed00e63ba40b180b481a30dd401040b5890e09ac38f82a305e602d419f822b1eee07e435040bf80be006406f40b58e3e02d42438138816b117c2df8b170e3e02d411f8468816b117c32381d91fa60b0415b8745016a) (ReplayFast.packedGroup 6 0x5cc3b5807d013e0294200811501e208344f140a5902a245449488f303b624c204fc0ef01d603c440a8e0b12a101f603e8767129d0226044804080d3010403480898ae207c2034c1d7037e000c0ef84e50b5204d40348407019a207443588a507f6082405688d704ce39dc4494069913a22e446788630d8e033202fc14707362b0402f80c88083000c04f8135034a136c0fe84e909ca0a9c03480831d6e0324020815480d3069426d81fd09d2139415384d100d212140ef86c90aba022408387e900b20ccc1e9816f03ae06ac1bf80b3014a27341c78cb902263012052c0a5015e03da059cc01022632d2057c0a502be02a60898cb8814b2f4c5f683db0165022604f81a509b607f427484e5054e13440348485014a0cf4044803b06fe0e04054408989b613440348485014a07b43aa833d013e06940fe84e909ca0a9c0ef86c90bf203240448353015e33ec6768cf919ea083c5ee40af86a60a9c0b981190f1e0d0423b8161038e072c1c7877a8113157404440a58ae618740524089871a02840b0878f023233ec6718ced19b2022462c40a5813e069426d81fd09d21394153857309a2075c0938353014a1f5c054c0c7012e02bc0b940a586ca056c7618154813f069426d81fd09a2077c05284b100be00646f3809f024e3c3a052c1df014a04d402f40a589a201a42e4812b013f075c06287d6812f33e467b83af18b1024e21f88c480bb017404f408f83aa390c798407b83660782034c57309b6259a033c8a7113621cc70f88a480cb03d477c808e80c712ec76b4059834e065201ecd231ada366c0798d4e807334ec014c0290a1e197403d4009893e0024331402d80da3a7a010c0db1119001e00380a50382231a007ccdf1a0e33ac5f18b2d1656018c6884007834e080c003400d897613ec37d801b034a06fc0da8f5e800f003400384bf005a328c003c00d000e02dc0628c8903163212006c00701a2070c00680b71e322f3a006c19701a2001c0628ca31905001e01080a7001a032401c80d10386035c00381c1016e12fc0a485e302ca3b1c5ef810d1e5617ac2f6813b182a042c2ba800e8073001c05b84bf0292032401c8ec7065a17ac0938ec306c500e605b8f2701b9003601c800d00ce328c032818b00b200f469d4065800e330c0878d9719fe04d40d1806502b9019e6518132807b068401e8ca3051233240878d0480b300e401081e3031601640c480c700d212bc25f816d00ce312a034c007007200340348135021e052465181851a0a068c032c065012d01a66518cc880cf199c7258f54801b328c0c281a3001a2aaa01cc19701a2001c0108165014e00e425f84bb026607fc6da81e30ac6082a01cc007029e05240cb80d1038202940108ca3026634bc0c28189034617ac4ca813f02dd008600380390042024c06881971a8a357403484bf0292000c0548ca9021e353c0338ce4815314446a74093800e00846af818b1ac201a425f81490006024c65585111aa5024e6a3810f1aa6339c033c1350346003455380c08043019c6af802117e1019e06881c317dd00e604980a901a2001c03380bb154213040a4819b153a30d4278814b001a3fec01c8475033a0e9409880b91962327c61681bd019902a604980a50176019c00384c103362a7461a84f1029600347fd814d007212740ce83a5044e009c04789b712c627544eb890901322722049c007016e13040a486e9021a01ce72c85eb024d008e0d381b4800f001c01180c700e6024a003c007030e04d405b800d014a05fc0e080a901a2062c032811f044a043c5558cc8815302dc0638201000e061c09a80a900cb069c05b800d027e07e41f68065020609e40c240a9830e02dc006812f038202945328aab039a330c0878cfe800f04d400380d1032e02a4100802301ca070405280b7030a068c4ca411f825e139c53d40e5816e0394273813f03f200340fb8b9a8153001c039c1c301a2031c05b866300e63b0c2ec8bde800f001c0638093816e12fc016c20506be40f476180dc800f008c09980071896062c6244023805a03241028f4e800f00b4064855d000e019c05d819b1a763fec01781bd03ba086c34186451c96008c642808b012500b606280b7040a2c42003c0a50192047c6af8c85000e00b40178cc31a763cac6518184800f078c04580590aba001c69d81bd015206446dc85711b75001e0f1895d034200f40dc8289043633fc0038680823f15740c58031023e34ec4ae81a1007a328c0dc82891ac23224682808b03c6001c340821a823f00c42ae81bd1eaa126432f86610d0a1acc10d834503ca0e542b8811e8137026c453421580da0c72102c205043a17ac10a421d9946043210acf27024d082e05289fc840f0be400188a9162619446f787010d3e1cec477800b019a01b482a40db81de03ac40b40b981b602e4270420582fe0294466420183260e8c2128194825f04d418a40e59b6202940bf81cd14d102de05b812e813f006c072809e82e318b433381708277080409d8792840706d472e410d821a03440e18c00830b080c0cb81848407365c0c58d9e826704cc0cb80d11af504ce6c0818b1af900ee099803a83f307e401d417782ee00ea0fec203007507be0f7803a83ef081401d41f1930600ea09fc13f0075049e093803a8203040401d416382c600ea0f5c1eb007506ee0dd803a812b))) (q (q (ReplayFast.packedGroup 6 0x1f5a015cf0d00890036669800d19a100960038da7199e374472c8f2b001a359c04680531ba5007e022849f183e306c012801f184200341d68c22804b00241f28014803f001c022849f17fe007c60d802500562fd472c802f9e1a0d82015cc1b183e12e403081d30d7600ac34c8bcd07260762012c13507c20f8c0838a3b184a09e41b08025064d00362b8800c803f307c2ae81750aca0034610401583f2007c00a80de803f000c0fc8009026a006a00ac009022200ac08780e903f2001c00a8087008a307c06481671836015c0538049075a06ac74a8195034a236a00ac02b03f2001c0018015176a307c5db8da71b1231446678dc9018a323405580ad0766374c00f8249048e34ec0c1802f1ace0624318401f8f5e0aa4150879d09ca073c00f402b818e030c1938c1a802b0bcc22a81f9026a001c001803700561ebc18e869f1bde2b2405383af076203246d18dcd00760054020403785e6115416b831d0d3e37bc56480a7075e03ec6d18c4d199606f47958d388057002401b802b019900de0038009004200dc4f589b913260af4527801d02021b2a01bc45510ca20cc106851880570744010400f83f204d4001800902e603ec007893b131228fc01e820d042628644f981d11395003e00483e501da10040a881370bd62502004cd0d0056340c00480370de6127c1be8d0700a2059c3e183ad02d63cac687800f002a0662028c02b1a0600dc1be8d0700121bcc27483ad075e059c3e18d0f18b605ac79586f5001d00de004802b1a061bcc1a58be30362341a004c02b1a0600dc0048d07036204745f14009806e00ac0048d02806f00ac681837d1a0e06d40d283ad1a1e018c59280c3075e316a015c02b000e0dfc01580c518b60ebc683402b99e62f8c01581c502ce1f0c7958cdf0cd212640c78c310186316c1eb86d2804f13ac003401b85ca203a00cc0070006007400d802701fa203c00c8821017a037a013c003101e207c013881500360bd47054027800e0074410401b804e207200cc06d035a157a009c071030e004c00c8023003639640b380e11d860a4471b401b803201c409a8361207e1f0a00cc071006e001c0228187093e004c26a807301420142009c01b026a001c0388037008a0d2424f80030326061c5d9801300ba0a9c03a8961150602840e880c90032016477e816680eb01c401b8045093e061c00d8bb301c501ce4b080e28037006c003405d830e0aa4798878e80371394038803709a2011424f801b073201740c3807301a6404c050817700ea3b0c7fd80e280eb095c0718e5902cd01ce038803709ca011424f8349030e3cc400182a909a2006c1cc805d0f1e03840c08154802701c401b8073002635d46b783ad1ae1004e0098c03091a063c0908d2480e701c401b81870d55004e0398013075a11da009c121075a004a039cc09031e063469481211aad01ae463806580d60192038c03b000d01be30f80f080d7235c3c68e0b11b101a603288151486291c4ec8a4a80cb0fec44f405f83e640544534047855637e43cf4037806e001c1be82008037064c00d8387050100de003837d097e011c0c9818700be006c6ef84fd09f6019403a86e3006e1f4a032cca301c5017e1be849b036d01460c9801b0a5a01aa023c187000e064c25f837d0942006c1c38ddf0d9e06a2020c1a3055100fe3d1869f1bd23bbc45f403d91360b5458788ba805b1cec460402789ca001a00ac015000e000c27284eb0212019407085ed197e03046bc4015802a009c00384e5005a04d4040402d802a3be40138051026a375c00384eb1b1a36a42f6802d07020df44b08c211b962a0469e402d93a62052013c00702c6139400180150a72009c038803d08ae00b201ec8ef00da024c2378606804f14e403788a703e622a40678768803f2a5410c899e802b001c27281630aae001c25d81bb09ca007c01e837d0282000c0b184eb0a72009c0d780150bda17ac09f803f1e6a0adc1698085034e0fc403980e703f6029c020804712ae1e7449b4047902a274c023805f1026105c410405f85ea0f24283895a80832cd40208455024501066f7869f0f4622a201fc0150bda12ec0dd800709ca007c01e81af004e0df40a0800302c613ac29c82911bca3cac0b380e7007e010459a88c5040e225a020c81513a60104023c169114d0106402855f03d2208201fc8e9166a206a00ac007097606ec272801f007a050400a809d06c239ec3e14015835e12ec0dd800709ca058c26f84eb03aa005472180471c2a05542d283eb0bdd007e25d81bb0282001c272816309d6020c06384bb03aa023c00f807b0aa5005606481d503c200547808382807b0e0c3eb809d0289007603480030082069427284d109d215c415481f10c4a055c15b801d007a149c801803b0f1e00fa01ec4e5034a01a400184db09d20aa426880410ae207c431282b7003a1684058815701c204d40ef803f012a01f42e4812d00be3eec3c7803d06fe031404480971b3e0ec463d4097875a0ecc63e40899aea31fc6d08d571a52084c36e407d856e06940fe810700fa05540638152803b03fc00e407d834a07f429b84b30bbe17740f84069808201a42b88e7880d3069402080690a4207f41738515032a075c0df800303be139402f80891c520ccc08384d109d215c43aa82a70c4a094c12a82ed0d9e3b0c05f8365012e) (ReplayFast.packedGroup 6 0x37bc6f487e7112e050c0fa81e6801f00640028001001a003c3ae80cd0016005e461801311dd003e002869f0d4a1bac0078017034e0004477813f0fcd005e0028de90036002c00b401b803200040068fab1189005e0668de91bde00642858217000a000417980071dde04941de80e7097a1902007c00d0d3e37bc00c8005026a0cdc0098016800b0064000800f037e006c46c8b0f208201b46f7869f0009006e00780118032003409a801b0d3e1a846f787010e760cda007c001001e1d0400081bf0032003c3ae80050199003e0df80210002003422a80190d3e1a846f786c50e022b2400880231186007c2e1800e8047006400683a90059008600c8001001a233c45c80350e75006e3a080008033000400188a305e60064472801b037e239c70588ca8037000c00c8233034e228c00688e500020bcc45f88e9070a232c21d8e0b078a239c005869f0429006600188a3003221fc01088e9003603f44738b891195006e00188a3003221fc16a801b0001008605a88d507f6232a00cc0031146000408488e705b2006400dcb0f11a900660068003114604244738001117e045c05a801911d20f3c22b84a70e81006600188a30212239c00081a7016a172c47440138002115c29d8fab1bda0e141de871500220cc2007c385076900260018135016a073c03781070011000609a8815001a000c407881308760004066800f10360fec06f8013103a02d407e88210146207a009c135080e2052007c1350031000609a80010032206a000c1350016207c001880f0abe00344098abd0e1618e42c6833507be2014406800110110036007800d000604d400985231146008c00d8003026a203c0df83bb1151004e011801280230d541d780108027003c0018013114a100444f40138026003c00188a7001a140c0c9800709ca025445188a900421bfc300889c8043000c007813502b2203a009c00f0006229c09a880f0326001c01084e5012a228c454889d0b1621cc013882b00262ebc00d83ba8043003c001809a801f00bc006800f0a46001c272850300460084015858300621e7c2c186ff1322235a017c00f026a00640068503000e003c00e84e50a46149c0368003026a00bc46783fb00460192017c46f1d11003e00788cb005e008c119402f801e04d440d800d0a06064c04a88e908ae0fec46a80fd11ce0b645c4879f00660ab443f86ff02522242007c037001e00bc0068503026a00e440f803d002a00ea01ec0cd001a140c0178037001e00e409a881f000a1a7c6f790410077008c46c4005826a207c15586490422220c002886c807304d43bc879f01aa011c38580cd042218e43a0880b000a202201bc00f005e064c0018135006e01641fd8064806f001c275800f005e00342818037001e00bc00685030b1a086434f80471bd23bbc4774037826a20ec402879f006b37e43a04031826a2072007c1930aba00bc018800f00b2101c46b4029819a00a446d400f801601b409a809501fa042406c845501c2003c0be816680630fec017c02f119e002c0df817a805f064c01787410d3e37a404a8fab11a100be09a88148043000c09a8815113a00bc463400d8042003401188c6801b000c010889d001a232c09a8815002a0334005802f88ba233a015c3fb11b100a669988d48043008c01040258fb2002c03640218052001c0db83470692003409a802b07f623540f788db0a76282459a8993019a0084012886480570fec06f4029800604d4407800d1146001c0db8347069200ac05080cd0d7e21741fd889f005e030c0018135101e001c1a380e701d60d6444381c9005100ae0018135101e00344518007036e0d1c1a4802b003600ba015c007000604d4407800d114606dc1a383490056221c075802f877607bc454402b83263c4c1d380f9009e17542144029834e001c0638399023605e403b402581423e2c01a401f826a207c5898894801b003441381eb00460034720800300be001c272801d026a006400f8068801b001c1be83810019007e587806a802b11440768138802300440078c1e8023007c08880791b92011409f849f026a00a412e802b1cb209cc13c826f02de28ec0d58195002202343c980148023109c0cf80110049005600a827d1ac900ae12e807919de03747958d3b011a063c13e80151a1609dc673402980f2011424f801f022237240148cef03f2037479580491a7602340d5818f04fa065468581a50bd6176a014c135000e041c75b80230fad005602a8015000d007e03c8045022233e478680a8802b3d04766400f800e021c03f8135018e0314015837f0702003c00f8c511b9236fc6d3808b00b600c472c80151ace12ac0828107027a12e4065825d02e1007e01583af000e0dfc1c080c71b6e007c0144015827e000c02c804302de17ac153400f800e00ec062837f070200ac0638087002a003c1d7801e802b001c1bf804d002900ae06380c518523234003837f0702321c1c880910053001c062803b0106021c0078e7b11720f6c62a83af1995007e6e48c4d072236da006c00d003d0096022804b000e067c4b084890fad0036022849f000e04440898009001a369c6c48ccf1b92009472c8f2b00aa1fd401c400d82220024022802f022200240898045093e001c72c802b1966332c6568055075a06340068503005232941d7804b18aa06ac0618195164a)) (q (ReplayFast.packedGroup 3 0x17d41e88003800e0014272801d00020034001889b1152229435b89d9110e227c0d380fd114e10fc4c9838510ba0f1418586ff0c12019c066873916ee05e41ee4005801a000c002889b0032002400988a8801300140018009114a101c44e4005803200040068005001602d40078011118a0264013883c8023003c16c8001001a00fc0098018801f001400580fd003202d400680168017001400c80010022003c00a9041019a37bc005869f004e163441d400f8022236400581bf00da00a2002c0050022003a002c005001e17fc16c801900020bcc09a81a700b204fc010841f084210cc3bc802308aa3e5c37f82ad019a) (ReplayFast.packedGroup 2 0x3000e001400e80010012002c58789d90049002e001800d0012001c002801d0002101c46388d11172069c07e88cf087e002a004c003000e0014272801d0002003446088ed119a10ec00488d7034e03f4475800b870a0f142e240098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23956 : (runProg 6 (evenMask 217) (s23956,get4 s23956 0) p23956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h44 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s23956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),Z5577,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6829 u28 28),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u72 Z179 72),(R (R Z5124 u14 14) u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1407,(R Z5843 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2513 113),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩,⟨⟨Z558,Z5205,Z558,Z558⟩,⟨(R u29 Z1569 29),Z6178,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2731,Z7357,Z2731,Z2731⟩,Z3874⟩,⟨⟨Z985,Z5376,Z985,Z985⟩,⟨(R u116 Z1860 116),(R Z6516 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2953,(R (R Z7652 u88 88) u104 104),Z2953,Z2953⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5072 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z5644,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u72 Z289 72),(R (R Z5143 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1460 u76 76),Z5978,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7206,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3615⟩,⟨⟨(R Z745 u16 16),Z5233,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6251 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2773,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2773,Z2773⟩,(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R u116 Z1031 116),Z5408,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1971 u104 104),Z6586,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2995 u106 106),(R Z7701 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5089 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1337,Z5721,Z1337,Z1337⟩,⟨(R u109 Z2357 109),(R Z6982 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3357⟩,⟨⟨(R u72 Z380 72),(R (R Z5162 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),Z6030,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7248,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5282,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R (R Z6398 u64 64) u128 128),Z1735,Z1735⟩,⟨(R u39 Z2807 39),(R (R Z7565 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R (R Z4162 u14 14) u78 78) u106 106)⟩,⟨⟨Z1111,(R Z5466 u106 106),Z1111,Z1111⟩,⟨(R u39 Z2036 39),Z6696,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z3032,(R (R Z7762 u64 64) u128 128),Z3032,Z3032⟩,Z4426⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5106 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z5776,Z1380,Z1380⟩,⟨(R u109 Z2421 109),(R Z7084 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3495⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5185 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1527 93),Z6092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u116 Z2669 116),(R Z7320 u88 88),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3811⟩,⟨⟨Z932,Z5318,Z932,Z932⟩,⟨(R Z1814 u103 103),(R (R Z6452 u28 28) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2844,(R Z7597 u104 104),Z2844,Z2844⟩,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z1151,(R Z5525 u106 106),Z1151,Z1151⟩,⟨Z2189,(R Z6771 u104 104),Z2189,Z2189⟩,Z3051,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5059 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z5588,Z1203,Z1203⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6835 u28 28),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3183⟩,⟨⟨(R Z191 u76 76),(R (R Z5128 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1411,(R Z5849 u106 106),Z1411,Z1411⟩,⟨(R u113 Z2517 113),(R Z7137 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3563⟩,⟨⟨(R Z562 u76 76),(R Z5215 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),(R Z6190 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2749,(R Z7372 u104 104),Z2749,Z2749⟩,Z3878⟩,⟨⟨Z990,Z5384,Z990,Z990⟩,⟨(R u109 Z1906 109),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2964,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z2964,Z2964⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5076 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),(R Z5673 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨Z314,(R (R Z5147 u14 14) u78 78),Z314,Z314⟩,⟨(R Z1465 u76 76),(R Z5988 u28 28),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2556 113),Z7217,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z750,Z5247,Z750,Z750⟩,⟨(R (R Z1654 u88 88) u128 128),Z6278,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2777,(R Z7518 u28 28),Z2777,Z2777⟩,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z5422,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z6598 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2999,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2999,Z2999⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5093 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1347,(R Z5736 u106 106),Z1347,Z1347⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6993 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3382⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z5173 u14 14) u78 78) u106 106),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1493 93),Z6046,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2615 113),(R Z7257 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3688⟩,⟨⟨Z894,(R Z5297 u106 106),Z894,Z894⟩,⟨Z1751,(R Z6408 u28 28),Z1751,Z1751⟩,⟨Z2820,(R Z7575 u88 88),Z2820,Z2820⟩,(R (R Z4167 u14 14) u78 78)⟩,⟨⟨Z1128,(R Z5474 u106 106),Z1128,Z1128⟩,⟨Z2044,(R (R Z6712 u64 64) u128 128),Z2044,Z2044⟩,⟨Z3037,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3037,Z3037⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5111 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1384 u28 28),(R Z5799 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z7091,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,Z3501⟩,⟨⟨(R u12 Z513 12),(R (R Z5189 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),Z6118,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u116 Z2673 116),Z7330,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3827⟩,⟨⟨Z944,Z5331,Z944,Z944⟩,⟨Z1819,(R (R Z6462 u88 88) u104 104),Z1819,Z1819⟩,⟨(R Z2863 u52 52),(R (R Z7629 u64 64) u128 128),(R Z2863 u52 52),(R Z2863 u52 52)⟩,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z1160,Z5531,Z1160,Z1160⟩,⟨Z2209,Z6803,Z2209,Z2209⟩,Z3082,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5063 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,Z5603,Z1210,Z1210⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z247,(R (R Z5134 u14 14) u78 78),Z247,Z247⟩,⟨Z1443,Z5854,Z1443,Z1443⟩,⟨(R u49 Z2528 49),Z7175,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3574⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5219,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1593 93),Z6200,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2762,(R (R Z7396 u64 64) u128 128),Z2762,Z2762⟩,Z3882⟩,⟨⟨Z1017,Z5388,Z1017,Z1017⟩,⟨Z1937,(R Z6540 u104 104),Z1937,Z1937⟩,⟨Z2976,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2976,Z2976⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z5695,Z1307,Z1307⟩,⟨(R u109 Z2328 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325⟩,⟨⟨(R u72 Z328 72),(R (R Z5153 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1474 29),Z5996,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2587 49),(R Z7228 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩,⟨⟨Z776,Z5256,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2781,Z7534,Z2781,Z2781⟩,(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),Z5451,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1987 39),(R Z6616 u104 104),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z3009,(R Z7733 u104 104),Z3009,Z3009⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5098 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1354,Z5743,Z1354,Z1354⟩,⟨(R u45 Z2395 45),(R (R (R Z7015 u64 64) u104 104) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R Z6060 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u116 Z2660 116),(R (R Z7286 u64 64) u128 128),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3756⟩,⟨⟨Z921,Z5301,Z921,Z921⟩,⟨(R Z1762 u106 106),(R Z6418 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2834 u103 103),(R Z7579 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨(R Z1142 u88 88),(R Z5488 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3043,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3043,Z3043⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5115 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,Z5811,Z1391,Z1391⟩,⟨(R u49 Z2505 49),(R Z7099 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨Z524,Z5195,Z524,Z524⟩,⟨(R u29 Z1555 29),Z6134,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u116 Z2677 116),(R Z7341 u88 88),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3848⟩,⟨⟨Z962,(R Z5345 u106 106),Z962,Z962⟩,⟨Z1825,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1825,Z1825⟩,⟨(R u116 Z2867 116),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u116 Z2867 116),(R u116 Z2867 116)⟩,Z4202⟩,⟨⟨Z1174,(R Z5552 u106 106),Z1174,Z1174⟩,⟨(R Z2238 u108 108),(R Z6810 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3105,(R Z4651 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5068 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1219,Z5619,Z1219,Z1219⟩,⟨(R u109 Z2313 109),Z6851,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u72 Z276 72),(R (R Z5138 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1450,(R (R Z5950 u64 64) u128 128),Z1450,Z1450⟩,⟨(R u49 Z2532 49),(R (R Z7187 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5226,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6238,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2769,(R (R Z7500 u64 64) u128 128),Z2769,Z2769⟩,Z3886⟩,⟨⟨(R u116 Z1024 116),(R Z5400 u106 106),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1957,(R (R Z6568 u64 64) u128 128),Z1957,Z1957⟩,⟨Z2987,(R Z7692 u28 28),Z2987,Z2987⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5085 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1328 u28 28),Z5708,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2332 45),(R Z6959 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3339⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),Z6014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2591 49),(R (R Z7240 u28 28) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5276,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6368,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R (R Z7538 u64 64) u128 128),Z2787,Z2787⟩,(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z1095,Z5458,Z1095,Z1095⟩,⟨(R u39 Z2031 39),Z6676,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3028,(R Z7743 u104 104),Z3028,Z3028⟩,Z4406⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5102 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5758,Z1358,Z1358⟩,⟨(R u109 Z2409 109),(R Z7057 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3467⟩,⟨⟨(R u12 Z473 12),(R (R Z5181 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1504 29),Z6082,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u116 Z2665 116),(R Z7309 u28 28),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3763⟩,⟨⟨Z927,Z5311,Z927,Z927⟩,⟨Z1799,Z6438,Z1799,Z1799⟩,⟨(R Z2838 u103 103),(R Z7586 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z1146,Z5499,Z1146,Z1146⟩,⟨(R u44 Z2150 44),(R Z6756 u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3047,(R (R Z7851 u64 64) u128 128),Z3047,Z3047⟩,Z4518⟩⟩,⟨⟨⟨Z141,(R (R (R Z5120 u14 14) u78 78) u106 106),Z141,Z141⟩,⟨Z1396,(R Z5839 u106 106),Z1396,Z1396⟩,⟨(R u113 Z2509 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3538⟩,⟨⟨Z554,Z5199,Z554,Z554⟩,⟨(R u29 Z1565 29),Z6150,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2682 49),(R (R Z7345 u28 28) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩,⟨⟨Z979,Z5357,Z979,Z979⟩,⟨(R u44 Z1833 44),(R Z6500 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2927 113),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4250⟩,⟨⟨Z1193,Z5556,Z1193,Z1193⟩,⟨(R u44 Z2245 44),(R Z6819 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4666 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1199 u88 88),Z5580,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6830 u28 28),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z180 72),(R (R Z5125 u14 14) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1408,(R Z5845 u106 106),Z1408,Z1408⟩,⟨(R u113 Z2514 113),Z7128,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3546⟩,⟨⟨(R Z559 u76 76),Z5206,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),Z6182,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2734,(R (R Z7361 u64 64) u128 128),Z2734,Z2734⟩,Z3875⟩,⟨⟨Z986,Z5378,Z986,Z986⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6518 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2958,(R (R (R Z7659 u64 64) u88 88) u128 128),Z2958,Z2958⟩,Z4277⟩⟩,⟨⟨⟨Z35,(R (R Z5073 u14 14) u78 78),Z35,Z35⟩,⟨(R u93 Z1281 93),Z5646,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z292,(R (R Z5144 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1462 u76 76),(R Z5982 u88 88),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2553 113),Z7212,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩,⟨⟨(R Z746 u16 16),Z5235,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6254,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2774,(R Z7512 u28 28),Z2774,Z2774⟩,(R (R Z4128 u14 14) u78 78)⟩,⟨⟨(R u116 Z1035 116),Z5412,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1972 u104 104),Z6588,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2996 u106 106),(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5090 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1342,(R Z5732 u106 106),Z1342,Z1342⟩,⟨(R u109 Z2358 109),(R (R Z6984 u28 28) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5163 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),Z6034,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2612 113),(R Z7249 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5283,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z6400 u64 64) u128 128),Z1736,Z1736⟩,⟨Z2815,(R (R Z7567 u28 28) u88 88),Z2815,Z2815⟩,(R (R (R Z4163 u14 14) u78 78) u106 106)⟩,⟨⟨Z1114,Z5468,Z1114,Z1114⟩,⟨(R u39 Z2038 39),(R (R Z6700 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z3033,(R (R Z7765 u64 64) u128 128),Z3033,Z3033⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1381 u28 28),Z5784,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2424 109),Z7085,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3496⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5186 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1528 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u116 Z2670 116),(R Z7321 u28 28),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3813⟩,⟨⟨Z933,(R Z5320 u106 106),Z933,Z933⟩,⟨Z1815,(R Z6454 u88 88),Z1815,Z1815⟩,⟨Z2850,(R Z7608 u104 104),Z2850,Z2850⟩,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z1154,Z5526,Z1154,Z1154⟩,⟨(R u44 Z2197 44),(R (R Z6778 u64 64) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3052,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5060 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1205,Z5593,Z1205,Z1205⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z5129 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1412,(R Z5851 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R Z7148 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩,⟨⟨(R Z563 u76 76),Z5216,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),(R Z6191 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2750,(R Z7375 u104 104),Z2750,Z2750⟩,Z3879⟩,⟨⟨Z992,Z5385,Z992,Z992⟩,⟨(R u109 Z1917 109),Z6534,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2965,(R Z7678 u88 88),Z2965,Z2965⟩,Z4300⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5077 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),Z5674,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2324 109),Z6901,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩,⟨⟨(R u39 Z315 39),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1468 29),Z5990,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2557 113),(R Z7219 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨(R u80 Z755 80),Z5249,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6289 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2778,(R Z7520 u28 28),Z2778,Z2778⟩,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u29 Z1050 29),Z5426,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1976 u104 104),(R (R Z6600 u64 64) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3000,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3000,Z3000⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1348,(R Z5737 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2385 45),(R Z7001 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385⟩,⟨⟨Z406,(R (R (R Z5174 u14 14) u78 78) u106 106),Z406,Z406⟩,⟨(R u93 Z1494 93),Z6050,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2616 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3691⟩,⟨⟨Z906,Z5298,Z906,Z906⟩,⟨(R Z1759 u106 106),Z6410,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2822,(R Z7576 u88 88),Z2822,Z2822⟩,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z1138,Z5475,Z1138,Z1138⟩,⟨Z2047,(R Z6719 u88 88),Z2047,Z2047⟩,⟨Z3038,(R (R Z7790 u64 64) u128 128),Z3038,Z3038⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5112 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1385 u28 28),(R Z5800 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2490 49),Z7092,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩,⟨⟨(R u12 Z518 12),(R (R Z5190 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1535 93),(R Z6122 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u116 Z2674 116),(R (R Z7331 u64 64) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3829⟩,⟨⟨Z957,Z5334,Z957,Z957⟩,⟨(R u44 Z1820 44),(R Z6474 u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2864 u64 64),(R (R Z7631 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4190⟩,⟨⟨Z1167,Z5536,Z1167,Z1167⟩,⟨Z2235,(R (R Z6805 u64 64) u128 128),Z2235,Z2235⟩,(R u116 Z3087 116),Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5064 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1212,Z5605,Z1212,Z1212⟩,⟨(R u45 Z2304 45),Z6845,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3209⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5135 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1444,Z5856,Z1444,Z1444⟩,⟨(R u49 Z2529 49),(R Z7177 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5220,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1594 93),Z6214,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2763,(R Z7490 u28 28),Z2763,Z2763⟩,Z3883⟩,⟨⟨Z1018,Z5389,Z1018,Z1018⟩,⟨Z1940,Z6550,Z1940,Z1940⟩,⟨Z2979,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2979,Z2979⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5082 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1316,Z5697,Z1316,Z1316⟩,⟨Z2329,(R Z6947 u88 88),Z2329,Z2329⟩,Z3327⟩,⟨⟨(R u72 Z329 72),(R (R Z5154 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),(R Z5998 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5259,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6358 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2782,Z7535,Z2782,Z2782⟩,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z5454,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1996 39),(R Z6622 u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3018,Z7736,Z3018,Z3018⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5099 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7042 u28 28),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3463⟩,⟨⟨(R u65 Z447 65),(R (R Z5178 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨(R u116 Z2661 116),(R (R Z7289 u64 64) u128 128),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3758⟩,⟨⟨Z922,Z5302,Z922,Z922⟩,⟨(R Z1763 u106 106),Z6430,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2835,(R (R Z7580 u28 28) u104 104),Z2835,Z2835⟩,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),(R Z5489 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6753 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3044,Z3044⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5116 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,Z5812,Z1392,Z1392⟩,⟨(R u113 Z2506 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨Z531,Z5196,Z531,Z531⟩,⟨(R u29 Z1556 29),Z6136,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u116 Z2678 116),(R (R (R Z7342 u64 64) u88 88) u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3854⟩,⟨⟨Z967,Z5346,Z967,Z967⟩,⟨(R u44 Z1827 44),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7638 u28 28) u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,Z4214⟩,⟨⟨Z1186,Z5553,Z1186,Z1186⟩,⟨(R Z2239 u108 108),Z6815,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4659 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5069 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1224 u8 8),(R Z5633 u106 106),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2314 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237⟩,⟨⟨(R u72 Z277 72),(R (R Z5139 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1452,Z5954,Z1452,Z1452⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7203 u88 88),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5228 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6242,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2770,(R (R Z7501 u28 28) u88 88),Z2770,Z2770⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R u116 Z1025 116),(R Z5401 u106 106),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1967,(R Z6570 u104 104),Z1967,Z1967⟩,⟨Z2990,(R Z7694 u28 28),Z2990,Z2990⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5086 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1329 u28 28),(R Z5710 u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2334 45),(R (R Z6971 u28 28) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3351⟩,⟨⟨Z340,(R (R Z5159 u14 14) u78 78),Z340,Z340⟩,⟨(R u93 Z1486 93),Z6016,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7243 u28 28),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5279,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨(R u39 Z2795 39),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1096,Z5459,Z1096,Z1096⟩,⟨(R u39 Z2032 39),Z6680,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3029,(R Z7744 u104 104),Z3029,Z3029⟩,Z4410⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5103 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1359,(R Z5768 u106 106),Z1359,Z1359⟩,⟨(R u109 Z2411 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩,⟨⟨(R u12 Z475 12),(R (R Z5182 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1505 29),Z6086,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u116 Z2666 116),Z7311,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3764⟩,⟨⟨Z928,Z5312,Z928,Z928⟩,⟨Z1800,(R (R Z6446 u64 64) u128 128),Z1800,Z1800⟩,⟨(R Z2839 u103 103),(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4179 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),Z5506,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z6763 u64 64) u128 128),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3048,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5121 u14 14) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1401,(R Z5840 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2510 113),(R Z7119 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨Z555,Z5202,Z555,Z555⟩,⟨(R u29 Z1566 29),Z6154,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2708 113),(R Z7348 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩,⟨⟨Z980,Z5368,Z980,Z980⟩,⟨(R u44 Z1836 44),(R (R Z6502 u28 28) u104 104),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2934 113),(R Z7643 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4254⟩,⟨⟨(R Z1195 u88 88),Z5558,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z6821 u88 88) u104 104),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R u109 (R u93 Z3150 93) 109),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5057 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1200,Z5585,Z1200,Z1200⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z6831 u28 28) u104 104),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,(R Z3181 u64 64)⟩,⟨⟨Z183,(R (R Z5126 u14 14) u78 78),Z183,Z183⟩,⟨Z1409,(R Z5846 u106 106),Z1409,Z1409⟩,⟨(R u113 Z2515 113),(R Z7129 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩,⟨⟨(R Z560 u76 76),Z5209,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),(R Z6186 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2736,(R Z7362 u104 104),Z2736,Z2736⟩,Z3876⟩,⟨⟨Z988,Z5380,Z988,Z988⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6520 u28 28),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2959,(R (R Z7662 u88 88) u104 104),Z2959,Z2959⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5074 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),Z5652,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z298 u78 78),(R (R Z5145 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1463 u76 76),(R Z5984 u88 88),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2554 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩,⟨⟨(R Z747 u16 16),Z5241,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1638 80),Z6258,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2775,(R Z7513 u28 28),Z2775,Z2775⟩,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z1036 u88 88),Z5415,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1973 u104 104),Z6590,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2997 u106 106),(R (R Z7707 u28 28) u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5091 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,(R Z5733 u106 106),Z1343,Z1343⟩,⟨(R u109 Z2363 109),(R Z6987 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5164 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1491 93),Z6036,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2613 113),Z7252,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5284,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z6402 u88 88),Z1737,Z1737⟩,⟨Z2817,(R Z7568 u88 88),Z2817,Z2817⟩,(R (R (R Z4164 u14 14) u78 78) u106 106)⟩,⟨⟨Z1117,Z5469,Z1117,Z1117⟩,⟨Z2041,(R (R Z6706 u64 64) u128 128),Z2041,Z2041⟩,⟨Z3034,(R (R Z7767 u64 64) u128 128),Z3034,Z3034⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5109 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),(R Z5796 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2435,Z7086,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5187 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1530 93),Z6106,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u116 Z2671 116),Z7322,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3823⟩,⟨⟨Z936,Z5322,Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z6458 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2856,(R Z7610 u104 104),Z2856,Z2856⟩,(R (R Z4186 u14 14) u78 78)⟩,⟨⟨Z1155,Z5527,Z1155,Z1155⟩,⟨(R u44 Z2198 44),(R Z6795 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3055 44),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5061 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,Z5595,Z1206,Z1206⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6839,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5132 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1440,(R Z5852 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2519 113),(R (R (R Z7151 u64 64) u104 104) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3566⟩,⟨⟨(R u12 Z567 12),Z5217,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1591 93),Z6194,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2754,(R (R (R Z7376 u64 64) u104 104) u128 128),Z2754,Z2754⟩,Z3880⟩,⟨⟨Z995,Z5386,Z995,Z995⟩,⟨Z1924,Z6536,Z1924,Z1924⟩,⟨Z2970,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2970,Z2970⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5078 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1299 93),Z5676,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2325 109),Z6907,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩,⟨⟨(R u39 Z320 39),(R (R Z5151 u14 14) u78 78),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1469 29),Z5992,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2558 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨(R u80 Z756 80),Z5253,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6291 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2779,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2779,Z2779⟩,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u29 Z1051 29),Z5430,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 Z1983 39),(R Z6610 u104 104),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3005,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3005,Z3005⟩,Z4366⟩⟩,⟨⟨⟨Z88,(R (R Z5096 u14 14) u78 78),Z88,Z88⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,⟨(R u45 Z2386 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3434⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),(R Z6054 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2617 113),(R Z7267 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3733⟩,⟨⟨Z907,Z5299,Z907,Z907⟩,⟨(R Z1760 u106 106),Z6414,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2828,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2828,Z2828⟩,(R (R Z4169 u14 14) u78 78)⟩,⟨⟨Z1139,Z5476,Z1139,Z1139⟩,⟨(R Z2056 u8 8),(R (R Z6730 u64 64) u128 128),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z3041,(R (R Z7793 u64 64) u128 128),Z3041,Z3041⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5113 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,(R Z5801 u106 106),Z1388,Z1388⟩,⟨(R u49 Z2495 49),Z7093,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3505⟩,⟨⟨(R u12 Z519 12),(R (R Z5191 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1553,(R Z6126 u28 28),Z1553,Z1553⟩,⟨(R u116 Z2675 116),(R (R Z7332 u28 28) u88 88),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3830⟩,⟨⟨Z959,Z5335,Z959,Z959⟩,⟨Z1822,(R Z6478 u88 88),Z1822,Z1822⟩,⟨(R (R Z2865 u52 52) u64 64),(R (R Z7633 u28 28) u88 88),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩,Z4194⟩,⟨⟨Z1170,Z5537,Z1170,Z1170⟩,⟨(R Z2236 u108 108),(R Z6807 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u116 Z3093 116),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1214,Z5606,Z1214,Z1214⟩,⟨(R u45 Z2305 45),Z6846,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z270 u8 8),(R (R Z5136 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1446,Z5859,Z1446,Z1446⟩,⟨(R u49 Z2530 49),Z7178,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5223,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1595 93),Z6218,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2764,Z7492,Z2764,Z2764⟩,Z3884⟩,⟨⟨(R u116 Z1019 116),(R Z5397 u106 106),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1943,Z6554,Z1943,Z1943⟩,⟨Z2983,(R Z7688 u28 28),Z2983,Z2983⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5083 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1324,Z5699,Z1324,Z1324⟩,⟨(R u45 Z2330 45),Z6950,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R u72 Z331 72),(R (R Z5155 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1483 29),(R Z6000 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2589 49),(R Z7238 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5262,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6362,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2783,Z7536,Z2783,Z2783⟩,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),Z5455,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1998 39),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3023,Z7737,Z3023,Z3023⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5100 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1356,Z5750,Z1356,Z1356⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7052 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3464⟩,⟨⟨Z455,(R (R Z5179 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1501 29),Z6066,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u116 Z2662 116),(R (R Z7291 u64 64) u128 128),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3759⟩,⟨⟨Z923,Z5308,Z923,Z923⟩,⟨Z1765,Z6434,Z1765,Z1765⟩,⟨(R Z2836 u103 103),(R Z7583 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R Z5490 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),Z6754,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,(R (R Z7847 u64 64) u128 128),Z3045,Z3045⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5117 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,Z5813,Z1394,Z1394⟩,⟨(R u113 Z2507 113),(R (R Z7107 u28 28) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨Z550,Z5197,Z550,Z550⟩,⟨(R u29 Z1557 29),(R Z6138 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u116 Z2679 116),(R Z7343 u28 28),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3855⟩,⟨⟨Z968,Z5349,Z968,Z968⟩,⟨(R u44 Z1829 44),(R Z6494 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2895 49),(R (R Z7639 u28 28) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4242⟩,⟨⟨Z1187,Z5554,Z1187,Z1187⟩,⟨(R Z2240 u108 108),(R (R Z6817 u64 64) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4662 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5070 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1225 u8 8),Z5638,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2315 109),(R Z6860 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3255⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1454,Z5962,Z1454,Z1454⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7204 u28 28),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5231,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6246 u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2771,(R Z7503 u88 88),Z2771,Z2771⟩,(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z1029,Z5403,Z1029,Z1029⟩,⟨Z1968,(R Z6572 u104 104),Z1968,Z1968⟩,⟨(R Z2993 u106 106),(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5087 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1330 u28 28),Z5713,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2335 45),(R (R Z6974 u88 88) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352⟩,⟨⟨Z343,(R (R Z5160 u14 14) u78 78),Z343,Z343⟩,⟨(R u93 Z1487 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7245 u28 28),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5280,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z6386,Z1733,Z1733⟩,⟨Z2796,(R (R Z7560 u64 64) u128 128),Z2796,Z2796⟩,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z1107,Z5460,Z1107,Z1107⟩,⟨(R u39 Z2033 39),(R (R Z6686 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z3030,(R Z7745 u104 104),Z3030,Z3030⟩,Z4418⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5104 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,(R Z5770 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2412 109),Z7082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5183 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z6088,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u116 Z2667 116),Z7318,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3765⟩,⟨⟨Z930,Z5313,Z930,Z930⟩,⟨(R Z1812 u103 103),(R (R Z6448 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2840,Z7588,Z2840,Z2840⟩,(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1148,Z5507,Z1148,Z1148⟩,⟨(R u44 Z2152 44),(R Z6768 u28 28),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3049,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5122 u14 14) u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1404,(R Z5841 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2511 113),(R (R Z7120 u28 28) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3542⟩,⟨⟨Z556,Z5203,Z556,Z556⟩,⟨(R u29 Z1567 29),Z6156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2714 113),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868⟩,⟨⟨Z983,Z5373,Z983,Z983⟩,⟨(R u116 Z1847 116),(R (R Z6504 u28 28) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2942,(R (R Z7644 u88 88) u104 104),Z2942,Z2942⟩,Z4258⟩,⟨⟨(R Z1196 u88 88),(R Z5568 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6826 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R u109 (R u93 Z3151 93) 109),Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5058 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,Z5586,Z1202,Z1202⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6834 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u72 Z186 72),(R (R Z5127 u14 14) u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1410,(R Z5848 u106 106),Z1410,Z1410⟩,⟨(R u113 Z2516 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3550⟩,⟨⟨(R Z561 u76 76),Z5213,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R Z6189 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2748,(R (R Z7369 u64 64) u128 128),Z2748,Z2748⟩,Z3877⟩,⟨⟨Z989,(R Z5383 u106 106),Z989,Z989⟩,⟨(R u109 Z1905 109),(R (R (R Z6530 u28 28) u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2962,(R (R Z7663 u88 88) u104 104),Z2962,Z2962⟩,(R Z4288 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5075 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),Z5657,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),Z6887,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨Z300,(R (R Z5146 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1464 u76 76),(R Z5986 u28 28),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2555 113),(R Z7216 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨(R Z748 u16 16),Z5242,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1644 80),(R Z6262 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2776,(R Z7517 u28 28),Z2776,Z2776⟩,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z1042,Z5421,Z1042,Z1042⟩,⟨(R Z1974 u104 104),Z6594,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2998 u106 106),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5092 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1345,(R Z5735 u106 106),Z1345,Z1345⟩,⟨Z2382,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1492 93),Z6038,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2614 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨Z883,(R Z5295 u106 106),Z883,Z883⟩,⟨Z1750,(R Z6406 u28 28),Z1750,Z1750⟩,⟨Z2818,(R (R Z7570 u88 88) u104 104),Z2818,Z2818⟩,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z1127,Z5471,Z1127,Z1127⟩,⟨Z2042,(R (R Z6708 u64 64) u128 128),Z2042,Z2042⟩,⟨Z3035,(R Z7771 u104 104),Z3035,Z3035⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5110 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1383 u28 28),(R Z5798 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7090,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3500⟩,⟨⟨Z512,(R (R Z5188 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u116 Z2672 116),(R Z7324 u104 104),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3826⟩,⟨⟨Z941,Z5330,Z941,Z941⟩,⟨Z1818,(R Z6460 u88 88),Z1818,Z1818⟩,⟨(R (R Z2861 u52 52) u64 64),(R (R (R Z7611 u64 64) u104 104) u128 128),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩,(R (R Z4187 u14 14) u78 78)⟩,⟨⟨Z1158,Z5529,Z1158,Z1158⟩,⟨(R u44 Z2199 44),Z6796,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u116 Z3080 116),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5062 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1208,(R Z5601 u106 106),Z1208,Z1208⟩,⟨(R u45 Z2297 45),(R Z6840 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z244,(R (R Z5133 u14 14) u78 78),Z244,Z244⟩,⟨Z1441,Z5853,Z1441,Z1441⟩,⟨(R u113 Z2521 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5218,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1592 93),Z6198,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2757,(R (R Z7394 u64 64) u128 128),Z2757,Z2757⟩,Z3881⟩,⟨⟨Z1001,Z5387,Z1001,Z1001⟩,⟨Z1936,(R Z6538 u104 104),Z1936,Z1936⟩,⟨Z2973,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2973,Z2973⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5079 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,Z5693,Z1304,Z1304⟩,⟨(R u109 Z2326 109),(R Z6921 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3320⟩,⟨⟨(R Z321 u8 8),(R (R Z5152 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1473 29),Z5994,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2575,(R (R Z7227 u28 28) u88 88),Z2575,Z2575⟩,Z3633⟩,⟨⟨(R u80 Z758 80),Z5255,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6350,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2780,Z7522,Z2780,Z2780⟩,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),Z5437,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),(R Z6614 u104 104),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3006,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3006,Z3006⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5097 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,Z5742,Z1353,Z1353⟩,⟨(R u45 Z2394 45),(R Z7011 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),(R Z6058 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u116 Z2659 116),(R (R (R Z7271 u64 64) u104 104) u128 128),(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3741⟩,⟨⟨Z920,Z5300,Z920,Z920⟩,⟨Z1761,Z6416,Z1761,Z1761⟩,⟨Z2831,(R Z7578 u28 28),Z2831,Z2831⟩,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨Z1140,Z5480,Z1140,Z1140⟩,⟨Z2083,Z6738,Z2083,Z2083⟩,⟨Z3042,(R (R Z7796 u64 64) u128 128),Z3042,Z3042⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5114 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,Z5807,Z1389,Z1389⟩,⟨(R u49 Z2497 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3506⟩,⟨⟨(R u12 Z522 12),(R (R Z5192 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),Z6130,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u116 Z2676 116),(R (R Z7335 u88 88) u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3843⟩,⟨⟨Z960,Z5342,Z960,Z960⟩,⟨(R u44 Z1823 44),(R Z6480 u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2866 u52 52) u64 64),(R (R Z7634 u28 28) u88 88),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩,Z4198⟩,⟨⟨Z1172,Z5542,Z1172,Z1172⟩,⟨(R Z2237 u108 108),Z6808,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3101 u108 108) u128 128),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5067 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1216,Z5615,Z1216,Z1216⟩,⟨(R u45 Z2312 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5137 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1448,Z5867,Z1448,Z1448⟩,⟨(R u49 Z2531 49),(R Z7180 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5224,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R (R Z6232 u64 64) u128 128),Z1606,Z1606⟩,⟨Z2768,Z7498,Z2768,Z2768⟩,Z3885⟩,⟨⟨Z1023,(R Z5398 u106 106),Z1023,Z1023⟩,⟨Z1948,(R (R Z6566 u64 64) u128 128),Z1948,Z1948⟩,⟨Z2985,(R (R Z7689 u28 28) u104 104),Z2985,Z2985⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5084 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,Z5701,Z1327,Z1327⟩,⟨(R u45 Z2331 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3335⟩,⟨⟨(R u72 Z332 72),(R (R Z5156 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),Z6010,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2590 49),(R Z7239 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5264,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6366,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2785,Z7537,Z2785,Z2785⟩,(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R Z5457 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2001 39),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3026,(R (R Z7740 u64 64) u128 128),Z3026,Z3026⟩,Z4388⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5101 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1357,(R Z5754 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2398 45),Z7054,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3465⟩,⟨⟨(R u12 Z462 12),(R (R Z5180 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1502 29),(R Z6070 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u116 Z2663 116),(R Z7308 u88 88),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3762⟩,⟨⟨Z926,Z5309,Z926,Z926⟩,⟨Z1789,Z6436,Z1789,Z1789⟩,⟨(R Z2837 u103 103),(R Z7584 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R Z1145 u88 88),(R Z5492 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2133 u106 106),Z6755,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3046,(R (R Z7848 u64 64) u128 128),Z3046,Z3046⟩,Z4514⟩⟩,⟨⟨⟨Z139,(R (R Z5118 u14 14) u78 78),Z139,Z139⟩,⟨Z1395,Z5815,Z1395,Z1395⟩,⟨(R u113 Z2508 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨Z551,Z5198,Z551,Z551⟩,⟨(R u29 Z1564 29),(R Z6140 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 Z2680 116),(R Z7344 u28 28),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3857⟩,⟨⟨Z971,Z5350,Z971,Z971⟩,⟨Z1831,(R Z6498 u28 28),Z1831,Z1831⟩,⟨(R u113 Z2921 113),(R (R Z7641 u28 28) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4248⟩,⟨⟨Z1192,Z5555,Z1192,Z1192⟩,⟨Z2241,(R (R Z6818 u28 28) u88 88),Z2241,Z2241⟩,(R u109 (R u93 Z3141 93) 109),(R Z4663 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5071 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,Z5640,Z1254,Z1254⟩,⟨(R u109 Z2316 109),(R (R (R Z6862 u64 64) u104 104) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z286 72),(R (R Z5142 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1457,Z5974,Z1457,Z1457⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7205,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3614⟩,⟨⟨Z724,Z5232,Z724,Z724⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6250 u28 28),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2772,(R Z7509 u88 88),Z2772,Z2772⟩,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u116 Z1030 116),Z5407,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1969,Z6582,Z1969,Z1969⟩,⟨Z2994,(R (R Z7697 u28 28) u104 104),Z2994,Z2994⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5088 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1335,Z5719,Z1335,Z1335⟩,⟨(R u45 Z2337 45),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3353⟩,⟨⟨(R Z352 u103 103),(R (R Z5161 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5281,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z6394,Z1734,Z1734⟩,⟨(R u39 Z2797 39),(R (R Z7563 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z1108,Z5464,Z1108,Z1108⟩,⟨(R u39 Z2035 39),Z6690,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3031,(R (R (R Z7747 u64 64) u104 104) u128 128),Z3031,Z3031⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5105 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1375,(R Z5771 u106 106),Z1375,Z1375⟩,⟨(R u109 Z2420 109),(R Z7083 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3491⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5184 u14 14) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1509 29),Z6090,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u116 Z2668 116),(R (R Z7319 u64 64) u128 128),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3774⟩,⟨⟨Z931,Z5317,Z931,Z931⟩,⟨(R Z1813 u103 103),(R (R Z6450 u28 28) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2843,(R Z7589 u104 104),Z2843,Z2843⟩,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1149,Z5516,Z1149,Z1149⟩,⟨Z2156,Z6769,Z2156,Z2156⟩,Z3050,Z4534⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5123 u14 14) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1406,(R Z5842 u106 106),Z1406,Z1406⟩,⟨(R u113 Z2512 113),(R Z7124 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3543⟩,⟨⟨Z557,Z5204,Z557,Z557⟩,⟨(R u29 Z1568 29),(R (R Z6168 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2720 113),(R Z7354 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩,⟨⟨Z984,(R Z5375 u106 106),Z984,Z984⟩,⟨(R u116 Z1854 116),(R Z6514 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2946,(R (R (R Z7651 u64 64) u88 88) u128 128),Z2946,Z2946⟩,Z4262⟩,⟨⟨(R Z1197 u88 88),(R Z5569 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3158,Z4722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23956 ok23956)
