import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080144436) (lf 107759119499332) (lf 57349)) (node (lf 3691421747) (lf 1117024659587399710) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 85221278810120) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 81372987424776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 110512261111941) (lf 1135024762163740739) (lf 110512261111941) (lf 110512261111941)) (node (lf 136902151184565) (lf 131952938745900) (lf 136902151184565) (lf 136902151184565)) (node (lf 123159866687688) (lf 1130534357884059662) (lf 123159866687688) (lf 123159866687688)) (node (lf 1121531563521802424) (lf 7231862345302922264590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080563207) (lf 12080283700) (lf 2080563207) (lf 2080563207)) (node (lf 17114325175) (lf 7896107283534492270646) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 16845668388) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490079) (lf 90170020102166) (lf 3490079) (lf 3490079))) (node (node (lf 15503646889) (lf 136354475212896) (lf 15503646889) (lf 15503646889)) (node (lf 57730333745221) (lf 963882476215369804) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478797) (lf 1130533262130511942) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359067) (lf 1107975676206317604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 873778601320824964) (lf 14362001475) (lf 1098987168514834502) (lf 873778601320824964)) (node (lf 101716973740181) (lf 7527172394363048755240) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 882780300735184904) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11610988677) (lf 138549069316126) (lf 11610988677) (lf 11610988677)) (node (lf 94905178124558540946620442) (lf 7527172397661583638574) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 891794094777655316) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 9530114062) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870386419851398) (lf 138550679928886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 680003) (lf 9372080996614564446262) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 134150821412912) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 107762206408726) (lf 3359031) (lf 3359031))) (node (node (lf 12416524425) (lf 6641602572536254922782) (lf 12416524425) (lf 12416524425)) (node (lf 5302231115) (lf 16106815566) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 138005084799056) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309923) (lf 1062958370958917680) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000375941) (lf 86867056287774) (lf 129749620686928) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 8265105207707556298792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1062934733606715404) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672231) (lf 6051207673089068548108) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10671480967) (lf 95669054717996) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150015983770) (lf 9372062977818008420398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 85222217875478) (lf 8389369941) (lf 8389369941)) (node (lf 1148555359906676926) (lf 7231862348601457147924) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 123158724870216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 918844288368394372) (lf 1135012667535818816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 130854233006190) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 135249997512726) (lf 3227973) (lf 3227973))) (node (node (lf 59926672416781) (lf 7527091324072197799966) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 1144037459110920276) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438094895) (lf 14496522328) (lf 69826438094895) (lf 69826438094895)) (node (lf 3228021) (lf 891820490707484740) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1122439) (lf 918844288233209928) (lf 135255768875116) (lf 1122439)) (node (lf 16577405111) (lf 1080963977670213676) (lf 16577405111) (lf 16577405111)) (node (lf 5973401685) (lf 137998239137806) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 105564793733166) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 1080976072835170356) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 16845553686) (lf 8523603999) (lf 8523603999)) (node (lf 3227913) (lf 891794095449096212) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 1966158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1144024264971239496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023655) (lf 1062957274601717828) (lf 2023655) (lf 2023655)) (node (lf 3178833) (lf 7969876235535350530084) (lf 3178833) (lf 3178833))) (node (node (lf 91277957943850287122169870) (lf 7896125284738862252062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 698139315229851656) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175186156) (lf 1099009161364930670) (lf 16175186156) (lf 16175186156)) (node (lf 3506557) (lf 14497022040) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548871) (lf 13087719478) (lf 972885278631592004) (lf 548871)) (node (lf 16308936883) (lf 6420241649148895789096) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 1071941932593037320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 90169080578056) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9597722763) (lf 95668115193886) (lf 9597722763) (lf 9597722763)) (node (lf 1116998273120780468) (lf 1135039059036438572) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354476007624) (lf 1130538755930636302) (lf 136354476007624) (lf 136354476007624)) (node (lf 1024123) (lf 9076536752677232869390) (lf 1024123) (lf 1024123))) (node (node (lf 47832447049751) (lf 136351522422836) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 918834384776822838) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 138001863180336) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 1107967979624464406) (lf 3309861) (lf 3309861))) (node (node (lf 100067236446342) (lf 16913399932) (lf 100067236446342) (lf 100067236446342)) (node (lf 48933703852041) (lf 1144026463994544204) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429788191944845590604) (lf 1130538759688732742) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490139) (lf 134151425392676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 1966147) (lf 8781623065464292442182) (lf 2483101701)) (node (lf 134702322573461) (lf 9371846801737359360040) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 101165472776204) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511283) (lf 972852292208951304) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 918828891447050372) (lf 98967321215016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548443) (lf 9150503890549486485550) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 137998642053140) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 9530310670) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5972877321) (lf 12885540928) (lf 5972877321) (lf 5972877321)) (node (lf 1728707) (lf 1080973874617188416) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 2056240) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 972859988790345750) (lf 3359035) (lf 3359035))) (node (node (lf 3154485291) (lf 7527055295275178770462) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 131955757334606) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 1269840) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260777) (lf 118753162035248) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13221666949) (lf 900812289282998307) (lf 852048) (lf 13221666949)) (node (lf 1499191) (lf 1135039058768003112) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1098963530625744908) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440055) (lf 828752500785184780) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 96217938911367) (lf 109962706092076) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389140541) (lf 9297978767246163886132) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1130512368188047382) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 101165002260500) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 139651399532616) (lf 10671546511) (lf 10671546511)) (node (lf 1630279) (lf 1080987068756918336) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 138005219573878) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 972867685371478052) (lf 3211591) (lf 3211591))) (node (node (lf 103915460010125) (lf 1080963976730689566) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1135043453861691476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735783) (lf 130852286480488) (lf 140203907735783) (lf 140203907735783)) (node (lf 3252619) (lf 108863999836230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 963880277192015939) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418967) (lf 8265006130714777223212) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 891797947900542990) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 9395896332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 11677630510) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 1135006070466002996) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 882795697320525860) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 81370840432660) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 14362001492) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964805) (lf 9150548940839411433544) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 1098986071620747332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342673) (lf 7969885242734605287460) (lf 3342673) (lf 3342673))) (node (node (lf 12819226767) (lf 963857187447881758) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644899552838074382) (lf 101165472743432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 15973179502) (lf 1990771) (lf 1990771)) (node (lf 3408255) (lf 1507432) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 13154189380) (lf 1204357)) (node (lf 1089971177462849682) (lf 774711500521963560) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972254741) (lf 1107970729612066824) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 891813890416492552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624270987) (lf 109961766567966) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 7379517380278345973806) (lf 516157) (lf 516157)) (node (lf 761883) (lf 81367081902100) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 9529851918) (lf 2072827) (lf 2072827))) (node (node (lf 100615985488007) (lf 109963377180726) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702576) (lf 100061195911222) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 16844980272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 101165136740374) (lf 3506479) (lf 3506479))) (node (node (lf 126456052433030) (lf 139654889193596) (lf 126456052433030) (lf 126456052433030)) (node (lf 119310502125765) (lf 9298167931624653324364) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 118757658394704) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408225) (lf 12348882992) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 16912449603) (lf 13288407110) (lf 4630618117)) (node (lf 101716973625493) (lf 963862685006020648) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 891797947766325260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440148023) (lf 972852293282758664) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43432789794823) (lf 11274928168) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564827) (lf 131953072914478) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1062934734143586324) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 7305586274501646270484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153937533632520) (lf 16107700288) (lf 153937533632520) (lf 153937533632520)) (node (lf 97926681115943860034904130) (lf 105558754050112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 138001998348358) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 972859989864153110) (lf 3408193) (lf 3408193))) (node (node (lf 11745452171) (lf 9371729702649489375262) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 139654083887182) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 138003205652568) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244397) (lf 655408) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1006706695) (lf 918841537910636588) (lf 16509747280) (lf 1006706695)) (node (lf 11437512784544503578646) (lf 9371729710346070769708) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 10403020812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 738667311682322444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171593) (lf 117659287601196) (lf 1171593) (lf 1171593)) (node (lf 12953559221) (lf 9150449850652492824628) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 85222218334230) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 101165002522644) (lf 3350935) (lf 3350935))) (node (node (lf 1843359) (lf 123158993305676) (lf 1843359) (lf 1843359)) (node (lf 98530627489893313900199942) (lf 8265060189303468556360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 1130512371275055172) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 882806693040783396) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877763674276) (lf 7527172388865490616350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097415308) (lf 1135039062526099552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 135250333057128) (lf 140203773452463) (lf 140203773452463)) (node (lf 3449251) (lf 13289062470) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 112155823800387) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 1080976072298299436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 972862741193359374) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583256) (lf 129751768203276) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10000416900) (lf 136351119769646) (lf 10000416900) (lf 10000416900)) (node (lf 8523341871) (lf 9298122882434240004148) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 972867689868099620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 118757188632596) (lf 3375385) (lf 3375385))) (node (node (lf 810742502202318980) (lf 16912449620) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729796874311) (lf 9371954905720602493000) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 13154607172) (lf 7449976939) (lf 7449976939)) (node (lf 3424597) (lf 9076689887159191650340) (lf 3424597) (lf 3424597))) (node (node (lf 26941189365801) (lf 131951999221790) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 1130511267736879112) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 16846323828) (lf 16443662547) (lf 16443662547)) (node (lf 16107724835) (lf 16510287990) (lf 16107724835) (lf 16107724835))))) (node (node (node (node (lf 1597575) (lf 1597518) (lf 972886377069412422) (lf 1597575)) (node (lf 11363716799950764785700) (lf 7379517376979811090472) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102762089264516544363790356) (lf 698136016963354636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 1071957875511640072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797121270128132100) (lf 117658348077086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516147) (lf 1080963977804431406) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 101165472841748) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 891790796914212878) (lf 2072701) (lf 2072701))) (node (node (lf 819742003734659206) (lf 117659958689846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624304824) (lf 1135007169977679926) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 16845176880) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 12349259798) (lf 3391797) (lf 3391797))) (node (node (lf 57727112224777) (lf 7895963155152276619294) (lf 57727112224777) (lf 57727112224777)) (node (lf 118760746303684) (lf 9298276018015710412876) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091621) (lf 138004547862608) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539297) (lf 972885277557686320) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 783713201077731358) (lf 135253218738246) (lf 9463472261)) (node (lf 134702859460773) (lf 1008898681950863400) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 972862741059141644) (lf 119311441748167) (lf 119311441748167)) (node (lf 113038991888536552793096246) (lf 6051171644292049518604) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9961593105863866925062) (lf 16107503656) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056371) (lf 1135002771931168814) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1098963531162615828) (lf 6510321749) (lf 6510321749)) (node (lf 140204310388927) (lf 9002686729286012026900) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 112713432342661) (lf 1135012667535769664) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 12349300840) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 10067181590) (lf 3522881) (lf 3522881))) (node (node (lf 1417261) (lf 810734799982854174) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 131955757334612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130534362850115672) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 1108004263508508720) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 918841539252813888) (lf 130856380121176) (lf 4764852231)) (node (lf 135802102669491) (lf 810742496161595436) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 698140415144149006) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 76971183046668) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1130534358420930582) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 882786896194338836) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 139651667968076) (lf 417827) (lf 417827)) (node (lf 118210990497927) (lf 9371864833728054919240) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 972885282054144068) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 1071957877390688292) (lf 3457357) (lf 3457357))) (node (node (lf 1433647) (lf 8265042151815214858270) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 698134917183275016) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788341934) (lf 1130534364192292972) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3375485) (lf 1507408) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11342520455) (lf 117653516173379) (lf 11342520455) (lf 11342520455)) (node (lf 106115288719529) (lf 1008900880974069804) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 137998239596558) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 6051207674188580175886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12080816260) (lf 105565196386356) (lf 12080816260) (lf 12080816260)) (node (lf 12953575583) (lf 7527136373262611120182) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 1071946881670430756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 7231862349700968775702) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682631049348) (lf 136353804124246) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 131955086180428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 972886377069330459) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 8707836070477622345764) (lf 3408215) (lf 3408215))) (node (node (lf 1369121227842879528) (lf 1080981568916996126) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513262256791076936) (lf 85221278613512) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056519836713138) (lf 828743704423596040) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 11543273516) (lf 9002902928456405270596) (lf 11543273516) (lf 11543273516)))))) (node (node (node (node (node (lf 286725) (lf 13087703092) (lf 1071964470836330564) (lf 286725)) (node (lf 92487031301390908245950482) (lf 1144046257351671838) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 137997836943368) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 828744803935240200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13490266249) (lf 136355548954659) (lf 13490266249) (lf 13490266249)) (node (lf 136901614280873) (lf 9150548925446248644652) (lf 136901614280873) (lf 136901614280873)) (node (lf 136354476007638) (lf 1098963530759962638) (lf 136354476007638) (lf 136354476007638)) (node (lf 1121531563521802424) (lf 7305649321597894688782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691241495) (lf 117659824472116) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 8265042165009354391606) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 12349300784) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 891795194289455126) (lf 3522847) (lf 3522847))) (node (node (lf 12282355847) (lf 138553498501216) (lf 12282355847) (lf 12282355847)) (node (lf 48933166948361) (lf 131955086229580) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 1071965573368102982) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391835) (lf 11006705700) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 14362894422) (lf 1107994367903793222) (lf 1089541)) (node (lf 134702591025331) (lf 900812289685913640) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 1130493675819008012) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 107761266884616) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472325) (lf 139648580960286) (lf 13758472325) (lf 13758472325)) (node (lf 1564861) (lf 918829986730311726) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 891797948303196180) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 8781623034677966864398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 139650191573046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 138005084799024) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 891795194960723990) (lf 3408183) (lf 3408183))) (node (node (lf 101716168319113) (lf 6715389548831227346974) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 136347495596110) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 135250333057104) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178857) (lf 1071965570347876400) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074117765) (lf 963877533244899358) (lf 130849266532432) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 1080981569588084776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 1130533258238197772) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672215) (lf 828744804203675660) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745222791) (lf 98967589650476) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 9372080992216517935150) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 882790749182656534) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 7305649324896429572116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 16107765832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 1144019866924777536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 138004682702958) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 101166076002340) (lf 3293509) (lf 3293509))) (node (node (lf 59926403915789) (lf 819741998834958366) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 136355548954708) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 16846094424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309941) (lf 107764488208452) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355786375) (lf 109964249645128) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669463) (lf 9150404810258172526636) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 138001058480142) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372063017957162926262) (lf 108861046964236) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013723795) (lf 109962840309806) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 9371864822732938641460) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 90170355744804) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 7969885233938512265236) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 16643981390) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 963880277192114248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892551) (lf 1130533261996294212) (lf 1892551) (lf 1892551)) (node (lf 3211601) (lf 882795693897973796) (lf 3211601) (lf 3211601))) (node (node (lf 11142328850567594852366) (lf 9150503881753393463326) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465414) (lf 738675560167014408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175186156) (lf 1130537662861443182) (lf 16175186156) (lf 16175186156)) (node (lf 3539325) (lf 130854232637544) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 9002983993249698086980) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 7379472340983537303592) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 101164196954120) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476770955) (lf 98966650126366) (lf 11476770955) (lf 11476770955)) (node (lf 1116994424628740264) (lf 9298276000423524368428) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778333) (lf 16845488142) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 90169483231246) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702576) (lf 7896125297933001785398) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 108862053597232) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 10066722838) (lf 3326245) (lf 3326245))) (node (node (lf 126456052433064) (lf 17047617662) (lf 126456052433064) (lf 126456052433064)) (node (lf 57729796874249) (lf 1080981572004003916) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 13288824902) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539291) (lf 108863999754288) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 1966275) (lf 118760544075846) (lf 4630585349)) (node (lf 103916265447589) (lf 1080976072029863976) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 138001058463756) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511271) (lf 74773770665992) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1171471) (lf 105564391079976) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 9298077843139431333934) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 81370839998484) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 130851414065166) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5972860937) (lf 12885590080) (lf 5972860937) (lf 5972860937)) (node (lf 1613893) (lf 918839882334961728) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 107764488822852) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 82470352060438) (lf 3391803) (lf 3391803))) (node (node (lf 11745468587) (lf 783713202218582046) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1117010363385823310) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1007696) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309929) (lf 6979977264) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 918841537642201128) (lf 15838576720) (lf 13221798021)) (node (lf 65424633258007) (lf 1144046258022760488) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 7231862344203410636812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 783713206178758790) (lf 112161729380396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074925) (lf 864790089736650804) (lf 4094074925) (lf 4094074925)) (node (lf 138553499295948) (lf 85222218137622) (lf 138553499295948) (lf 138553499295948)) (node (lf 3219847) (lf 972858889278455828) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 13690847308) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 9298167925027583557696) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 2056376) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 90166933192740) (lf 3227975) (lf 3227975))) (node (node (lf 130304812884133) (lf 9297978755151535980574) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 1144050653250650196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 138004682096744) (lf 132507192058031) (lf 132507192058031)) (node (lf 3277175) (lf 972886383511928902) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1237127) (lf 112155421147171) (lf 1237127) (lf 1237127)) (node (lf 12819292311) (lf 7527172396562072010796) (lf 12819292311) (lf 12819292311)) (node (lf 66526963769429) (lf 1130512367651176462) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393817) (lf 8707836057283482812428) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3556941843) (lf 117659421818926) (lf 3556941843) (lf 3556941843)) (node (lf 4228309023) (lf 1144013269854961716) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1130511269615927332) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 9932767252) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499013) (lf 15033172052) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 9298122893429356281928) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1130537660042870852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277139) (lf 891802893152731172) (lf 3277139) (lf 3277139))) (node (node (lf 16040583343) (lf 131951999172638) (lf 16040583343) (lf 16040583343)) (node (lf 44535523156041) (lf 138001058430984) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 16846274670) (lf 7986913395) (lf 7986913395)) (node (lf 3441023) (lf 15839199340) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 13690830915) (lf 129755526299716) (lf 1597573)) (node (lf 1482805) (lf 1080958479843557416) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130538755527983112) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 101164197216264) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7453250302387237781643) (lf 112160789856286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499763) (lf 7527091332868290822190) (lf 499763) (lf 499763)) (node (lf 778323) (lf 85222083657748) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 972878684111962126) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532423) (lf 112162400469046) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223028272) (lf 963870381587415094) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 118757658394672) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 972878684648833046) (lf 3211569) (lf 3211569))) (node (node (lf 1384489) (lf 6346436652957855711262) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1117024662674407500) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 10402725968) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440993) (lf 130854232637488) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 16913031292) (lf 129755660517446) (lf 2483200005)) (node (lf 134702591025317) (lf 131952670261288) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1130512367516958732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260727) (lf 118756383326216) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 43433863667727) (lf 11274977320) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056383) (lf 1144009971320078382) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1130533258775068692) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902398014) (lf 675621313334919188) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 963875879145553984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 12349300816) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 9002983967960930648086) (lf 3440961) (lf 3440961))) (node (node (lf 15772016811) (lf 7084360459103108497438) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1144050653250650190) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 1130533263338471512) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309933) (lf 118754235842608) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1543577607) (lf 878307492130979886) (lf 1108004263508639832) (lf 1543577607)) (node (lf 1396180759362289686) (lf 6715425585324827770924) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076770979996205891734) (lf 16845471756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 8781388846397831544844) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1155209) (lf 123156845821996) (lf 1155209) (lf 1155209)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 137998776467478) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 972878684514615316) (lf 3416479) (lf 3416479))) (node (node (lf 1843393) (lf 16107798604) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 1080976074177347656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 107762542051396) (lf 7986864231) (lf 7986864231)) (node (lf 3457353) (lf 891813892295540772) (lf 3457353) (lf 3457353))) (node (node (lf 1062944631225090188) (lf 900806792127774750) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 9372063005305799114848) (lf 44535523139655) (lf 44535523139655)) (node (lf 1144046262788374758) (lf 138005219033192) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3539321) (lf 118759604551760) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4899020805) (lf 112163272949836) (lf 4899020805) (lf 4899020805)) (node (lf 106115288719541) (lf 9150503889449974857772) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 972855593092710414) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264484952) (lf 130851279847436) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12080816274) (lf 138550143057966) (lf 12080816274) (lf 12080816274)) (node (lf 8523341855) (lf 9371954894725486215220) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 90170356203556) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 9932963860) (lf 3424537) (lf 3424537))) (node (node (lf 1026919682631073957) (lf 17046683732) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120453641) (lf 1117024662405972040) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 16845930564) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 108862657576996) (lf 3490133) (lf 3490133))) (node (node (lf 35737416622125) (lf 1116979577060229150) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 891787497707888648) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443662515) (lf 16510050422) (lf 16443662515) (lf 16443662515)) (node (lf 10603749406) (lf 891820483728162884) (lf 10603749406) (lf 10603749406))))) (node (node (node (node (lf 1204363) (lf 688195) (lf 108858631127110) (lf 1204363)) (node (lf 11363716799950764785684) (lf 819747496795750440) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632852) (lf 698139315498287116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 12349145096) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11610988683) (lf 123155906297886) (lf 11610988683) (lf 11610988683)) (node (lf 516123) (lf 9150404811357684154414) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 101165002874900) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 7969885230639977381902) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963857191810515078) (lf 123157516910646) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 1080981570527608886) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 129752774836272) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128457) (lf 1080956280149180446) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514207752328) (lf 9372062994310682837068) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057823949) (lf 130852286480464) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162467) (lf 13153894448) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 878307491057238046) (lf 118754235842640) (lf 10000343173)) (node (lf 134702322458773) (lf 131952670310440) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1130522263121756172) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204444672243) (lf 78074720927756) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9961593105864873598982) (lf 136350717116456) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1400987) (lf 1080987067548958766) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1107970730417373204) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678942) (lf 82473304375316) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269899) (lf 13422411848) (lf 1269899) (lf 1269899)) (node (lf 125907571875973) (lf 1144019866924728384) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 16845832296) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 129752439291926) (lf 3547567) (lf 3547567))) (node (node (lf 26941055131685) (lf 7896017198347805163550) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 1117010363385823316) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324303) (lf 1130537661385048152) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 14496235568) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 107215269249088) (lf 135254426697816) (lf 4764917767)) (node (lf 12819308727) (lf 7896017206044386557996) (lf 12819308727) (lf 12819308727)) (node (lf 53332287348821) (lf 1130485979371716622) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968363734) (lf 972854491231944716) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3422740499) (lf 139649520484396) (lf 3422740499) (lf 3422740499)) (node (lf 16980091053) (lf 918833285265195060) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1098963531296833558) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 688206) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 963880277192065096) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 1130522266879852612) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 1098979475154960420) (lf 3490125) (lf 3490125))) (node (node (lf 26941189349391) (lf 9371846796239801221150) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 1130480481410842632) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 1130537662727225452) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391869) (lf 118759604682840) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490004103) (lf 139646433083459) (lf 13490004103) (lf 13490004103)) (node (lf 136902151184567) (lf 131952938696748) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 1062934733740933134) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 828744804337893390) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 864791189248278582) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401323098192) (lf 1098968479434702884) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 7305649325995941199894) (lf 3408159) (lf 3408159))) (node (node (lf 12282355881) (lf 138552827412566) (lf 12282355881) (lf 12282355881)) (node (lf 48933703852101) (lf 1117004865827618892) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 1130522267014070342) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 8781623046772594769956) (lf 3424599) (lf 3424599))) (node (node (lf 1369129474381430828) (lf 9371909846634584522782) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791060552) (lf 137997836746760) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007157) (lf 7305577260705321746440) (lf 2007157) (lf 2007157)) (node (lf 13087637548) (lf 9076689904751377694788) (lf 13087637548) (lf 13087637548)))))) (node (node (node (node (node (lf 90119) (lf 12214255651) (lf 1107993268392165444) (lf 90119)) (node (lf 12282405043) (lf 9372062969021915398174) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1062934733338279944) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 82472499068936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 900812293645844612) (lf 92369580261406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136902151184553) (lf 1080987067414741036) (lf 136902151184553) (lf 136902151184553)) (node (lf 136354006221000) (lf 1130537656418992142) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905708208312) (lf 738668411193950222) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5838725143) (lf 123157382692916) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 1080973873946099766) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 16845832240) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 82468741185558) (lf 3195173) (lf 3195173))) (node (node (lf 15503646895) (lf 139653010145376) (lf 15503646895) (lf 15503646895)) (node (lf 57729259970569) (lf 1117004865827668044) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 1130534361642156102) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440987) (lf 9076870031144286797860) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 15033172035) (lf 13288210502) (lf 872488965)) (node (lf 99517816152213) (lf 7896107275837910876200) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 85221546786828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982748852) (lf 891787498379329544) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13758734477) (lf 94569274638376) (lf 13758734477) (lf 13758734477)) (node (lf 1548467) (lf 918829987132964910) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130512368053829652) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 9002983963562884136974) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1543675913) (lf 109964048269376) (lf 1543675913) (lf 1543675913)) (node (lf 1630403) (lf 900825483825446976) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 135250333057072) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 891795196571336726) (lf 3424567) (lf 3424567))) (node (node (lf 101166412497032) (lf 7527046288075924013086) (lf 101166412497032) (lf 101166412497032)) (node (lf 13758980235) (lf 138546787287118) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 138005219033168) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211625) (lf 1107994367903711280) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221601413) (lf 1134993975838007326) (lf 134148204068944) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 1080987067146305576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1071941932861472780) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672183) (lf 82472767504396) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11745353871) (lf 100067101294636) (lf 11745353871) (lf 11745353871)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 738671709728833556) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 136352864600136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026930679425286276) (lf 9150548936441364922432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 134152767889524) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 882795691481890852) (lf 3342661) (lf 3342661))) (node (node (lf 90673421238057828838834188) (lf 819741999237611550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 138554572243028) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 129752774836328) (lf 140203907735787) (lf 140203907735787)) (node (lf 3162487) (lf 107764488405060) (lf 3162487) (lf 3162487)))) (node (node (node (lf 10134610055) (lf 109956800512067) (lf 10134610055) (lf 10134610055)) (node (lf 12282388631) (lf 9371765739143089799212) (lf 12282388631) (lf 12282388631)) (node (lf 6510288983) (lf 882790748645785614) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 972854491232206860) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 112161863598126) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 963869282075787316) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 137999715532836) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 891794097059708948) (lf 3326217) (lf 3326217))) (node (node (lf 95119098552453) (lf 16912449614) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 131954817794120) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1071964473856475204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244369) (lf 8781532974780047196196) (lf 3244369) (lf 3244369))) (node (node (lf 11745452175) (lf 9298077834343338311710) (lf 11745452175) (lf 11745452175)) (node (lf 100948774286038799349235726) (lf 85221278351368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974510) (lf 1108016360619688046) (lf 1974510) (lf 1974510)) (node (lf 3359103) (lf 134152767570024) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 118760409858116) (lf 1106053)) (node (lf 16308953267) (lf 7527046293573482151976) (lf 16308953267) (lf 16308953267)) (node (lf 51133264076869) (lf 1098963530357309448) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 9127198728) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624254603) (lf 100066161770526) (lf 13624254603) (lf 13624254603)) (node (lf 1116998273120780456) (lf 9372062976718496792620) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761939) (lf 698140415546802196) (lf 761939) (lf 761939)) (node (lf 1007731) (lf 972855590743572494) (lf 1007731) (lf 1007731))) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 8265060179407863906358) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843811) (lf 138001997414448) (lf 843811) (lf 843811)) (node (lf 3457325) (lf 882806692101259286) (lf 3457325) (lf 3457325))) (node (node (lf 126455515512966) (lf 138555109113976) (lf 126455515512966) (lf 126455515512966)) (node (lf 57730333745161) (lf 9150548943038434689100) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 13288562758) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 12348686384) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 16643981379) (lf 1098987168515031110) (lf 1409392645)) (node (lf 103916265447573) (lf 9298077839840896450600) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003799) (lf 882790748511567884) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 1071931485487497224) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 25840603750411) (lf 109962437656616) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 9371864819434403758126) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 85222084116500) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 828744804740546580) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 153937533648916) (lf 117660629778496) (lf 153937533648916) (lf 153937533648916)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 138001864130628) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1107967979624726550) (lf 3350935) (lf 3350935))) (node (node (lf 11611234443) (lf 7895990176750040891422) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 1135024762163740750) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 2056272) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342697) (lf 129749620490288) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7231862348606289805445) (lf 107213658636328) (lf 15972810832) (lf 7231862348606289805445)) (node (lf 1396149973036711958) (lf 7527055302971760164908) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 9076798002144061571270) (lf 1107970729880502284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 7305649320498383061004) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9597722761) (lf 11543363628) (lf 9597722761) (lf 9597722761)) (node (lf 8389107765) (lf 864790090139303988) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 137998776270870) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 882806691967041556) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140077751713934) (lf 13690896460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 47834057990151) (lf 918844280381472840) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 891820483057057819) (lf 7449944167) (lf 7449944167)) (node (lf 3260743) (lf 1107975676205858852) (lf 3260743) (lf 3260743))) (node (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1144052852273938516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735727) (lf 134150821412968) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375481) (lf 108864000032838) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355901063) (lf 112163272900684) (lf 13355901063) (lf 13355901063)) (node (lf 16577454263) (lf 918828887218683948) (lf 16577454263) (lf 16577454263)) (node (lf 6510288981) (lf 85221681266702) (lf 6510288981) (lf 6510288981)) (node (lf 66528440295513) (lf 118756651761676) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704687637) (lf 123156980039726) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 1135006070466052148) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 891802896575283236) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 972858890352525332) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 1966164) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9371909869724328706120) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 1107993270875504708) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375445) (lf 8707755005684329529380) (lf 3375445) (lf 3375445))) (node (node (lf 16040452239) (lf 1116979577060179998) (lf 16040452239) (lf 16040452239)) (node (lf 53331750412365) (lf 882780298318929928) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986896979) (lf 1130538762775740532) (lf 7986896979) (lf 7986896979)) (node (lf 3506559) (lf 1108019661100728436) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 13691805772) (lf 130855037943876) (lf 1138823)) (node (lf 64324987297813) (lf 810740297540993064) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 10402988040) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 972878683709308936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1155085) (lf 10603839518) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 819750795330633774) (lf 499739) (lf 499739)) (node (lf 614427) (lf 81372115238932) (lf 614427) (lf 614427)) (node (lf 2056435) (lf 12349194254) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 12214452278) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223011888) (lf 131953609785398) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925349) (lf 138003205521456) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 101165136936982) (lf 3244337) (lf 3244337))) (node (node (lf 26940786647049) (lf 6420223629252828135454) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 1135039061183922252) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639725) (lf 16845176912) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490145) (lf 1507376) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 130855172161606) (lf 4630683653)) (node (lf 134702591025301) (lf 1144006672785195048) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 85221547048972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162423) (lf 9127657480) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9961448981879698046982) (lf 117659019165736) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466539) (lf 131953072963630) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1071941933398343700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 7969669061156398088212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253979) (lf 138551351017536) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 131954280874048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 16845832272) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 118757322850326) (lf 3473729) (lf 3473729))) (node (node (lf 15771984011) (lf 7527082316872943042590) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 1144052852273938510) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 1071975468972752984) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162479) (lf 1062968266563715120) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4764803079) (lf 95663149309998) (lf 14496366680) (lf 4764803079)) (node (lf 1396180759832092694) (lf 7084360466799689891884) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 9076798002144061472918) (lf 666610811988508686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 9076536751577721241612) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9530605704) (lf 16107536428) (lf 9530605704) (lf 9530605704)) (node (lf 16980123837) (lf 7896107282434980642868) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1062934734277804054) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 101165002719252) (lf 3449251) (lf 3449251))) (node (node (lf 15033958558) (lf 136353133035596) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821732469624815622) (lf 9150503904843137646664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 138001863278660) (lf 7449927751) (lf 7449927751)) (node (lf 3391821) (lf 972878685588357156) (lf 3391821) (lf 3391821))) (node (node (lf 1062952877763674252) (lf 900806792530427934) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523139599) (lf 1144050660901109880) (lf 44535523139599) (lf 44535523139599)) (node (lf 1080995317913796782) (lf 2056296) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3187075) (lf 12348883024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899282953) (lf 5637783619) (lf 4899282953) (lf 4899282953)) (node (lf 101717107974313) (lf 9298077842039919706156) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120967257) (lf 1130522263255973902) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988130267224) (lf 5534689832924518449166) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 98966046916740) (lf 139649654702126) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 9298276004821570879540) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1062939682415673380) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490073) (lf 129752305074196) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284316102788) (lf 123159664394326) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57730333745223) (lf 1135039060915486792) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 108862053679174) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 11006509092) (lf 3539285) (lf 3539285))) (node (node (lf 35737416622121) (lf 1134993975838146590) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513254010252525640) (lf 891797947497889800) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577880275) (lf 16846340214) (lf 16577880275) (lf 16577880275)) (node (lf 13087522846) (lf 7969885260326791331908) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 1597579) (lf 1597524) (lf 1062958370958999622) (lf 1597579)) (node (lf 11363716799950764670996) (lf 1080963977401778216) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762974708232082422267924) (lf 1130484879725854732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298276040563618513076) (lf 882780299124572168) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13758472331) (lf 16107421726) (lf 13758472331) (lf 13758472331)) (node (lf 1007679) (lf 9371765740242601426990) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 108861181181966) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963870386419851410) (lf 16107618358) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 581699) (lf 9371954895824997842998) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 138004547862576) (lf 1990887) (lf 1990887)) (node (lf 3473717) (lf 882787995705966614) (lf 3473717) (lf 3473717))) (node (node (lf 12416524453) (lf 9371702681051725103134) (lf 12416524453) (lf 12416524453)) (node (lf 118760746303624) (lf 9372081008709192351820) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057823917) (lf 138004682096720) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195235) (lf 108857020432432) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074084997) (lf 918841536971112478) (lf 1108004263508508752) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 1116985074618368040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 85221547245580) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538391) (lf 828743704692031500) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671480971) (lf 138549740404776) (lf 10671480971) (lf 10671480971)) (node (lf 2056363) (lf 1117024660661141550) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 16845537300) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443678910) (lf 738671705970737172) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302559) (lf 13422461000) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1008911876090396736) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 129754721378412) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 130851950936086) (lf 3178821) (lf 3178821))) (node (node (lf 26941055082509) (lf 9297969747952281223198) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1135024762163740756) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 1130538760896692312) (lf 69826438324271) (lf 69826438324271)) (node (lf 3482023) (lf 130849266532400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 963877535526600768) (lf 15838576744) (lf 9597689991)) (node (lf 135802505339063) (lf 9297969755648862617644) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 738675560569667598) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372063017957968363702) (lf 12349177868) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10134659219) (lf 98967723868206) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671898681516) (lf 918833285667848244) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523604047) (lf 10403102742) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 882786897804951572) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 14362001486) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 131954817744968) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958119) (lf 107762542248004) (lf 1958119) (lf 1958119)) (node (lf 3359055) (lf 12349374500) (lf 3359055) (lf 3359055))) (node (node (lf 61026184060943) (lf 918821190637289502) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 698136016694919176) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175186156) (lf 15838961772) (lf 16175186156) (lf 16175186156)) (node (lf 3416479) (lf 1098997068683182168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342520453) (lf 117653516222531) (lf 11342520453) (lf 11342520453)) (node (lf 136901614297257) (lf 1116987273641574444) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 1130533258372415502) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708437720) (lf 82472901722126) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080563219) (lf 112162266251316) (lf 2080563219) (lf 2080563219)) (node (lf 12819292335) (lf 864791189650931766) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 1107975678689460260) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 738672809240461334) (lf 3440927) (lf 3440927))) (node (node (lf 11745435783) (lf 139652339056726) (lf 11745435783) (lf 11745435783)) (node (lf 57729796874309) (lf 1135019264605536332) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 108862053875782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 118758262374436) (lf 3490135) (lf 3490135))) (node (node (lf 1369129474381430824) (lf 1080987066475216926) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1728595) (lf 972852292208517128) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 666607517010395144) (lf 68727597867123) (lf 68727597867123)) (node (lf 11677491246) (lf 108864805060676) (lf 11677491246) (lf 11677491246)))))) (node (node (node (node (node (lf 286727) (lf 12214362166) (lf 13153992772) (lf 286727)) (node (lf 12148170899) (lf 9372080983420424912926) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 1130533257969762312) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 828752500516749320) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 94568603549726) (lf 1006739467) (lf 1006739467)) (node (lf 864792845495992488) (lf 1117024660526923820) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1117015867454570696) (lf 1107970730014720014) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905573990584) (lf 8707601871202370748430) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5838921751) (lf 16107601972) (lf 5838921751) (lf 5838921751)) (node (lf 17114325151) (lf 9371846809433940754486) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 107762541953072) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 972859988790083606) (lf 3227941) (lf 3227941))) (node (node (lf 15503581319) (lf 16644964472) (lf 15503581319) (lf 15503581319)) (node (lf 57730333810761) (lf 1135019264605585484) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792233005) (lf 1130537660177088582) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473755) (lf 130852890460196) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 972886378143219782) (lf 1409359877)) (node (lf 134702322573477) (lf 1080973873006575656) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 137998104920076) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 108860778528776) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 95668786282536) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548459) (lf 1080976072432517166) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 85222083919892) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703804) (lf 118756785979406) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972877333) (lf 112163071557696) (lf 5972877333) (lf 5972877333)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 138005219033136) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522871) (lf 108861718052886) (lf 3522871) (lf 3522871))) (node (node (lf 1400875) (lf 7379481342685233922078) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 139646433132622) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 655387) (lf 139104127590573) (lf 139104127590573)) (node (lf 3228009) (lf 13288128560) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074183301) (lf 878296496611885096) (lf 135247849914448) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 1117024660258488360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1130534357749841932) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440087) (lf 738667307924226060) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 96217938911371) (lf 105564659515436) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575917) (lf 819754093462863924) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 891797948437413910) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 90169885884436) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 138551887888456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026932878448541828) (lf 9371909865326282195008) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 138005085356148) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 891802890870849572) (lf 3162439) (lf 3162439))) (node (node (lf 130303739125925) (lf 7896026205547059920926) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 139654083887188) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 138004547862632) (lf 132507192090799) (lf 132507192090799)) (node (lf 3211639) (lf 13154844740) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1171591) (lf 963880277192015907) (lf 1171591) (lf 1171591)) (node (lf 16577388723) (lf 864785691690139692) (lf 16577388723) (lf 16577388723)) (node (lf 5973401673) (lf 1130511268139532302) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 1062926485121794060) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 11677581358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 1116991671688085556) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 101166076878884) (lf 15101321375) (lf 15101321375)) (node (lf 3195149) (lf 108861583835156) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063557) (lf 17046683726) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 1117002666804412488) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004648) (lf 1130534361507938372) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293521) (lf 9002893903664964468772) (lf 3293521) (lf 3293521))) (node (node (lf 16040452267) (lf 9371864810638310735902) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929465358) (lf 137997836484616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974508) (lf 1130538762373087342) (lf 1974508) (lf 1974508)) (node (lf 3383707) (lf 135252279214184) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 13422362691) (lf 1107993268392362052) (lf 1138821)) (node (lf 16308920467) (lf 774711500119310376) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1130537656016338952) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 882806691161735176) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 1116998273120764072) (lf 7527082325669036064814) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1007709) (lf 738675560972320788) (lf 1007709) (lf 1007709)) (node (lf 1007723) (lf 1071934784022118414) (lf 1007723) (lf 1007723))) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 9371864823832450269238) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 10402529328) (lf 942187) (lf 942187)) (node (lf 3457327) (lf 891813891356016662) (lf 3457327) (lf 3457327))) (node (node (lf 126456052383878) (lf 139654620758136) (lf 126456052383878) (lf 126456052383878)) (node (lf 99135164195684672269221896) (lf 1080987069562224716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057873101) (lf 16845946950) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375457) (lf 118759604551728) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 16644595832) (lf 1107994367903989830) (lf 2483134469)) (node (lf 134702859493557) (lf 9371864816135868874792) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1130511268005314572) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 9127460872) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43432789794827) (lf 112161460944936) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564843) (lf 963865983540903982) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 137998642249748) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 7231799298206673846292) (lf 2089087) (lf 2089087))) (node (node (lf 153937533648904) (lf 123158187999296) (lf 153937533648904) (lf 153937533648904)) (node (lf 55531042086981) (lf 9298077853035035983936) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 108864000450630) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 10066984982) (lf 3375425) (lf 3375425))) (node (node (lf 15772000427) (lf 1080959578684112926) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 136355548954702) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 118757658525784) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195245) (lf 130849266335792) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1105927) (lf 131952669949987) (lf 16375513168) (lf 1105927)) (node (lf 1396180759832092722) (lf 8264925065921484406828) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 8191327264458147414166) (lf 1130538755796418572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 7969732107153134878732) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171597) (lf 11543412780) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 8265006135112823734324) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 972859991139221526) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 891813891221798932) (lf 3326211) (lf 3326211))) (node (node (lf 1581215) (lf 117661435084876) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768226848834) (lf 918844280784126024) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986815079) (lf 891820488761327684) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 11006246948) (lf 3293511) (lf 3293511))) (node (node (lf 846771849111306380) (lf 7896071241543333707806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 9150593984532266614870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 138005084799080) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424633) (lf 1107994372333289542) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1630343) (lf 112155823800355) (lf 1630343) (lf 1630343)) (node (lf 16577388695) (lf 918828887621337132) (lf 16577388695) (lf 16577388695)) (node (lf 5973385289) (lf 137998239399950) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077785) (lf 9396092940) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98966046916740) (lf 16107552814) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228243487) (lf 1144013269855010868) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 9002983966861419020308) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565637) (lf 16643981396) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 9150593976835685220424) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196222757233557544) (lf 1130538759554515012) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391829) (lf 8781541981979301953572) (lf 3391829) (lf 3391829))) (node (node (lf 1071961176664260750) (lf 1144001175227056158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 882790748243132424) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 16375832692) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 16376070260) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 639043) (lf 135253084520516) (lf 1204359)) (node (lf 11363464594523139899412) (lf 7896017203845363302440) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974726248130400632900) (lf 16845438984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 101164197412872) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1207006482449645572) (lf 10603888670) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1007677) (lf 7896026214343152943150) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 101165002088468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 107761669537806) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145159) (lf 12214501430) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 1135007169977630774) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 10402725936) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 1107986673470193686) (lf 3277107) (lf 3277107))) (node (node (lf 57727649128485) (lf 756691604454309918) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 1144046260438679628) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307900154029) (lf 129752774836304) (lf 130307900154029) (lf 130307900154029)) (node (lf 3514795) (lf 107757508788272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 134153707094086) (lf 4630814725)) (node (lf 103915996881045) (lf 963862685006069800) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 137998105182220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975031351) (lf 129751499767816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961593097067773902854) (lf 123156577386536) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466523) (lf 1116988373153251374) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130534358286712852) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 675621314945531924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302683) (lf 139650862661696) (lf 1302683) (lf 1302683)) (node (lf 125907840344261) (lf 1116998268757852224) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 138003206307928) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 1107967979624923158) (lf 3506497) (lf 3506497))) (node (node (lf 1053937981860438154) (lf 810734799580200990) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114947140) (lf 1008923970718318676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007367613317292) (lf 1071975466825269336) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211631) (lf 1098997064119550000) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1543626759) (lf 878307492667850806) (lf 129756868477016) (lf 1543626759)) (node (lf 12416639155) (lf 7527082324569524437036) (lf 12416639155) (lf 12416639155)) (node (lf 9076798001593970114710) (lf 698139315632504846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 891789696731316236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1071941933532561430) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 138552156323916) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9298077857433082495048) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 972885277557686299) (lf 7986798663) (lf 7986798663)) (node (lf 3440973) (lf 101166076461092) (lf 3440973) (lf 3440973))) (node (node (lf 1062952877763625100) (lf 7896107270340352737310) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 90170356359204) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374702) (lf 1071986464089030764) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3219847) (lf 135252279214160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152082650513412) (lf 13086916686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297269) (lf 9371864818334892130348) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 85221681463310) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 828743704826249230) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966046916740) (lf 100067638165556) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575599) (lf 9372080995515052818484) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 1130533259848810532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522841) (lf 828752501456273430) (lf 3522841) (lf 3522841))) (node (node (lf 1026919682362613892) (lf 16107880534) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166964745) (lf 112155823816780) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 138001997496390) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 972867686445547556) (lf 3359063) (lf 3359063))) (node (node (lf 35737416605737) (lf 1144001175227105310) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791076940) (lf 1130512367248523272) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16577880243) (lf 5534689829625983565832) (lf 16577880243) (lf 16577880243)) (node (lf 13087604776) (lf 891820485338775620) (lf 13087604776) (lf 13087604776))))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1071965570347958342) (lf 1597587)) (node (lf 101716973740197) (lf 1080969474959999016) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 698140415009931276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982863540) (lf 7969876220142187741192) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112711552835723) (lf 136350046027806) (lf 112711552835723) (lf 112711552835723)) (node (lf 417835) (lf 9371810776238875213870) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 78072305549326) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 136351656640566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 1144046258962284598) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 138004682096688) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 882787997316579350) (lf 3506485) (lf 3506485))) (node (node (lf 11342749833) (lf 6420241643651337650206) (lf 11342749833) (lf 11342749833)) (node (lf 118760746287240) (lf 117653516222542) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104396091597) (lf 134150821412944) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260771) (lf 972886377069330480) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221568645) (lf 107212987547678) (lf 14496235600) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 1144006672785244200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 137998105378828) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538359) (lf 81373255860236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745222795) (lf 139649252048936) (lf 11745222795) (lf 11745222795)) (node (lf 2056347) (lf 1144046258425413678) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 738675561106538518) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443547838) (lf 828752501322055700) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551816850382935736334) (lf 117661166649416) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026932878649893058) (lf 1116998268757901376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 138004548485228) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 134150485868566) (lf 3195205) (lf 3195205))) (node (node (lf 59926672416805) (lf 7379517371482252951582) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 1117015860944044116) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291535) (lf 14496235547) (lf 69826438291535) (lf 69826438291535)) (node (lf 3195253) (lf 852016) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10134560903) (lf 918844280247222339) (lf 15972810856) (lf 10134560903)) (node (lf 12416639127) (lf 819749695416352812) (lf 12416639127) (lf 12416639127)) (node (lf 66526426882133) (lf 85221681004558) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957968232630) (lf 107761535320076) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12013707411) (lf 100067235512366) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 7896125296833490157620) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 10067337238) (lf 6375989279) (lf 6375989279)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 15033172046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 1117002666804363336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 138001863475268) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 7305793448880598712356) (lf 3457359) (lf 3457359))) (node (node (lf 11142328850567662002218) (lf 918821191039942686) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 52232104501263) (lf 1130481580922486792) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175186156) (lf 16846258284) (lf 16175186156) (lf 16175186156)) (node (lf 3441021) (lf 1108004267937939544) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13490004101) (lf 1117010368419266646) (lf 13490004101) (lf 13490004101)) (node (lf 106115288703145) (lf 1144008871808450604) (lf 106115288703145) (lf 106115288703145)) (node (lf 136904298930377) (lf 1071941932995690510) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708437688) (lf 828752500919402510) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838659603) (lf 12080234548) (lf 5838659603) (lf 5838659603)) (node (lf 12819292319) (lf 8265006136212335362102) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 11007123492) (lf 15101305049) (lf 15101305049)) (node (lf 3473695) (lf 8781388851895389683734) (lf 3473695) (lf 3473695))) (node (node (lf 15503581353) (lf 16107962464) (lf 15503581353) (lf 15503581353)) (node (lf 44535120437257) (lf 1144026463994495052) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 138001997692998) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 1071946878650482724) (lf 3539287) (lf 3539287))) (node (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130522262853320712) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 666607518621007880) (lf 68727329415253) (lf 68727329415253)) (node (lf 13087653934) (lf 972885277557784644) (lf 13087653934) (lf 13087653934)))))))
set_option maxRecDepth 524288 in
private def p31065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a61308679051908b62b0818a81f308b407c51a78f221dbe3ee876ea2a30c6c2979150a33b0c748ce51a58ac209841af51a38be212d40728408866b0c6c19a51a180d609bc89c519f8a5a19bc8a1519d884a0d528cdc25f0011466603490b4a32f14bc2a68568a2df15848b75195809244228c9c15102391b8e3d5878d0dc601da8c8c06f2165463e84d91428f6f153c2b447ad8dca1eb42b444478f5a1b92221c44708851e762e185110f6e1f5c3ce50e589a643923d7c7d70f5d463629c84150c151bae3ea86ea8f731f243dc518b838214d41da9178a313032c0ec81f8a30f00ec04247298fce1ca415051858aaa0f841a951838c96114a8b4d16922890d161918344a3030d4c8bfc0b90dda1d2a8bec5150ba945ee25584a5089945d6191804522e908861168221058145e62b8858aa2ef147c0105175878a0d0a8b9c3c3077a12d2221c443096917ce31d852684db17cc160426784ce09b416051718fae1e7428847438056103c88f86090d9b1b343a147c58faa1f128b7c261031d45b618d802b066945ae2b985d4a2d3053c146516783660b028b2c02b223d458e18e855708460d528b0c00d002e03c28afc73f0e91455e3a791570ac9457625283c6a2b714842ed5159a2aa15aa8abc78d0f55455688a87a2a2a7148430d511f863614e4207833488ab0c941c9911e88a7114c2518454a17301bc85c515188220cd28a7c5452241176619185d8a29b155c2178354a2971e34371514980be02128a3c55f00c60d82376c7c90dd94516008800d02312976006811a86bf17bc33b866086b70c941ad424780d20d7a121c247054a090a004c06f0011295652e8ad3059e295252ec2c9058a0b1c52e4121893e126418086be823b048400b811c8c4b191486d461f808605c22dbc6250a2e187a2d9c5b70a2a16ca386c7bd0e19450e2a8856aa28306a40f0513f8a9205e212ec5ef0c39096612e8259058144f606e811a8f5b1cb43d6415f82ae00bc0e1815e81eb037407a513b8ae616d2331c5ef0c41197e32f851d0cc544e62b08190a26f0c8c26283468fa309443f587258fa21c9289ac65d0cb609bc22747bf8fae1efa899c1ad00411d1e02a874686a70c741a94fed9fda19bc7ef5131840a0b02335c66b1fb544be2ae8526a25b06842ae806103191c1603b87050fae1b7a895c7a70e2b1f2438a47678f1a1d9a894d1150ec11d1e18e835300ee1d1c3ea86dca24f19a46d25125882e448e3ef87718fa21dc2890c323072e447e01f8344a23b149c34a85f509691f6e171830c8da71f6c369879109e9446e171830e8f9f1f7c33886d58daa1f3a88cc2c90d390cce18d8332a22f0c741a751158faa1d1a889c15702bd1a76344869ca2231a24166869c8be31a542f8510f863614bc1be8332a21b1ba438345f18be212d2885c52f070215aa884c0dd01e1441e27683070d8143de87b84f4a20b1a4c27486570d7d440e13086bca20304d41758103028543fe09a82ef0166051286bc2e321ad43f6345862d0d6143ee16785870d4143e627b90f7862243d63ca87970e6d1aae34982fb09ca1afc2ac82d5098e1aac2b990e8a1e71394878c69305f61b02877c43521db1dec37e50eb89921aaa874c6910d521aac2f7853f0a4d03ce079801101f1068e01e85470466068c0bb46cb80920d02364c00b0d961b221b1c06d06c5439e349863b0d7e128c2fc50e589ee1ad4871c7e50f1d438609887930de71f443794363864a112c2af8362a1bf0c1436150dd8a62057a86dc3010d79436610682c0a1af0b241884fd79fa63f543368fd6a1ab006c08d50d381ba047a361c6930d854346191804b00411f0e2a083c1068d1ed63ea87b48d9b1b343e14c7f990231fc25a50cfa1921e92866c54900960d0a865c78d0e8543263eb8704a18f084c14440df81be0b02385c047047603d2368c6d10e15024e09d809286bb0c941ae50c1864a0d7a85cc32521811be685c86f8a18b16e40f743e587ca1b5e36b86fe8d371a2434d50c38d2606442ae85610d8543062b1835ea17f15840c750bd81c6046285dc0dd023142e63f3878ea16f06ac0f750b5864a0d8a859c3250ac60d8a858c563032142be0d585a103a942b63a086e98f921ba23aec7e70eb91ec63e487b0a15713141e450a9898e429e16c90a58d221aaa39fc7d70e7d00262b1818e8003002400085350b160ccc851c7b10f921d023bbc78f0ebf1f9c3bb46d78dae1d7a850d06f0f211df63cb877c8ef71b543bd509f8e861e34384509d85a6423a35ec6930d79426e39f87d70f49426630182cd0d3d1c6e38d87d10fbd425e28e85210ba5425628985150ba5424e3f287d8a1230a4c128508f83560752846c3a50969422e34882db0b561ab236dc6db0e420942844c2e10e71421e839830ea10b41cc186508382c60b5c0e7508184361cc438cc7dd0e3141fe1938329096941f61ff8434a0f70c942ad806d06bd41e61029074a0ef0b244a3507583560b5c1605073a0de1cc23cdc6db0eee10d239cc20104a117662a283448baf175c28d85d88db31b6439c46c78d8e1e6c288470f8f7a1c3a838c0dd004141be3ee87daa0db1cbc835c7e70df141a63f687018f2e1c023f2c7e70fc9419e16b81d0a0cb0c445c9c7e50fce1cba18ac4d109aa27b2189c31505220c4a27dcb9307da2eba27cc4fb091613e2831c2e10625) (ReplayFast.packedGroup 6 0x15942828f430b863d621a1c5610319025e05a8f750dd611641ca83431dee034c72680870fba00c41d887410dd2025a375c061016a3dd47a981a100fe3be46768cef1ed63da41cc86eb1ebe15748db818f04be3bec09380f91d851bbe2b286390f0a1ea2375c0d31c9a021c8dd8f710cda3d1c7ba80b506ca1bac7b781dd0f6a0fd41d583b316b63db2375d1bb1ee219b42a781a100c21574896818f03b2092412f8efb00ae478405c86ef0dd61e143d191aa9ea73be47a9509b8366149a84cc7b507e93d9e29f86869ec3426c2b64f5fa166476a05dc25f017606227a8d15706a5170e0ee85c29e8b146c2d64ef980c242ca3dac54d0ec21d943da87a70b8614142b2408b8af6022c0db4ef79ed60e547bb4ec58cda3d0c8dd8f4c9d83426c2b24e898ade1f72725c535010e00c40e08099215a0cca364c13d01b313bc0aa402d8e7e016418e8ec11c960364043802d0d913a161d7910e86873a141ca83429d0b3da41c98f609d070c04160402d8fba00b47604e81a12e199273fc4c70d4939e629591569c7314ac2b24b5b8a820d1a433c55b21690d0e1cb8f5e816b3dd45ad909900c20d7405a8e791d060d0c042803f00723a0471c8e8500b6457c2178e8922de39fa1a1c1a11cfd02d6030835d21322d6c7ba8ef700ae0d0c0428023007e00e401d80b507b2219c7628f830aa20d4c3a591150eca1e8c1fc84ef090e199c33d85650a5a14bc7b34ec59df23d147bb81271d893d162a883530e921d2c39f876507f214bc3ee833508da393a77ccec1024e3d82433cf571c923be47a848499e963d1477c8e46816b015c7b58f5f1c9a3b0c18d87dd0762021c06c873d0e821bac00586e910ce212404c8105016a07c47a343439eea2d6c84c8ef700ae01841ae819303423d4c1ec807d01a643ec7ab855106860d4c33391bca1f73d5c7aa855106a60d0c3a5847521f51f7601887dc9def01841ae8ef7010a00fc01c8e409def068477b49d78a720cd24dfc9bf13ae040c58049bf820e04144df51bd890e1d2c27790faa13301841ae8f750faa00fc84c80849eb7180c7ad515f806215443ee915f06a93be601887dd0aa246f2720ce411dfa3bec77c855107b2016401891bd0fb9478621284271ee115be3b287408adb15bc281856ca3bf39042128e4ea3bb1e8c2b251db87b60f647b751d980c60d728ebc4ed029947561d28092a34733b467784b4a2b30ec419951038666140c1a94b5b96b6004402f8f7522b2047c881825f1cfe0f647a9519f8eca0fd2881cb5b1eea00fc49d805f2205456602f835ca2a3426c8e4514d9ea20ec4724510386ba1f563ea8f6b06fa3d7a5adc05f010a017c1ae8f750326440c06981a11cfe3d5c7a980590aa20f641a1835316b6199c3a584690eca3d541fc84ef090d44d68e4852f006a1e9439f8334a207017c1ae90999eea068484c50fd8aa20d4a87dc76507f143ce3b387aaa1bb156c1b050999eae0dc47a94e878cd2159a3f3c55106a644a41fc47dd8762443a3ebc6870bde1a123eac37106ce3d8a1a1c5510ada1e8c3d391150eca0d4c1fa8059075638e41d883b31d023a1c2a083428f973d242118f4c8f9315740c647bda0fe468a3ddc56122691e8603591588e870e0c3a1479f8602440a3cbc375233d1e5618e914c8cd719a4335478d82ae43723c5c68921f51aae35590f28f13136487e413f826a04fa0a2c13502891a8e34486a282c3055c0b0433186360cc20a3c135028d050e09a8142828304d40a04355863a0d5235bc68b0d6d1ace34586b28d631a2c35847878d12426234fc6890d3d0d4618e83508d431a2435046b58d161ad239dc38122a11c9e39d87268e071cec38146f78e761bda38bc7970e2d1dce3cb87948eb71e5c3b9472d8f2e1d6a37ac7970de91b3e39686ce8dcb1cb4372474f8f1a1d3a3acc7bd0eb11d4e3de87528d8b1f7436242a18fba0a823aac7dd0ea91cae3f3872a8e431f9c39044018f761002101c7bb04051e163dd87ca8ecb1f243b246e78fae1b9a005c7d5001514463d085108f071e7c28844978f16125a3c0c785092d1dae3c384968e571e0424b47178f12125a362c783092d10063b5840085431cac15042038e2e080a005c6c500151b3e367800aa3a7156c1ad518580b24612123c325048d057e29b815ea1d71a4487550ff89be43fa365c3230d951f0e19187c281cf04e407345f98d2a17e235dc6930d751afe34986be8d831a4c36043a9864e0ea21a0c32306810d1e19183468afb1a5c2be46a98d221aa2353c6910d4d1a9634886a486c30c941b04409865210220a6c13702991ab634886ac86870c8c1a1433f86460cfa85fc06b217d44161809104a20f1a4c88350b180de42c2866c3232199422e264908aa2b304740628188869f154418e9159069d474605e8020a2170e0488541d78342466a0e9c1d3054e075a8e7c64b0d0547362b183952181472e1c990c0a39314bc2b451c7807e0e4c04251c580c643028a8c03522a1470e03191c18ab643028a3c395064a10f48a351bf8ae616b28ded15f06a545d62a09174a0f30bf483c51b783420184896855d03ce07ac8db51bb80c206848b751b9874a0f328dbc18f236b095c16051b3807e0e5c8a451b189d2437a885c0352216426c8a850bf84de42fa8d7d1550ad146b61cf90c0a35718e428385648177076408e813d0175)) (q (ReplayFast.packedGroup 6 0x4a2c61683af18694a2e191928aa5131464191928903822144945c3b50766354a944cc2102ea06746145287837e3082941c13b02724344616803d008e2f6460d8385226a10546248547185206749414141820a0502942c56300de3e12941c23302e54a060be817f216949fe2c7859b0a4d49f625e90870d4149ee170824d061e49e63928732a4ef0ce41cf5275821a044c010527386460c9c1e352718b321634293526f8c221864293526d89a6474487184f4968f133c2698b46a4d714742898620a3a30bb48e85269895612942285267828a499637c84f4a4c70d9c1bf8e10a247130430386a32246106a930c5750751106e1ff84610835497e2a38178a4bb0c1492dc64324b313a435f478b897647ec3c552578b3e0f1a900c5cd24a9479635991e52401495618286c0a4a72e4c3595251897a1e1a927c40501cd493616a90a4a497126c228522b80ce06223efd22b0fbd492617984e10d69491e165815d043949162a18174a48717d420441bb8376085a920c25f00d642ea91bc67123ca1aca862c0ab2189078691b81e0a47f0a4c126523d8a8605ca91dc6450d7d48e615087238e46093291bc7010e2148d625c846b09e148ce0b985470a861ab28e8c4d323a148c62c384c30d4548be261878aa45b1854354522b8ee2106a914c59d0b22149a902c4d92409489e17386b2a44b0b34303869ea4471df421a520b85b6482a90fc0a1243d48860b1823ca43f026c010521d840a090290dc4a5079948660d580caa42f15041a247178e2e1f82842d0850d3d476e27091daa36f130433891b70d3d485618690730d41484e25583cca4230b6c26386a8a41f0e841db471b859a1c6c34f520d8e4a1bf2905c4c723f9062e2ae818aa4131734182806703dd481e3f286b48fa71b643e952058c5a1aca0a3c4df0166051a901c163047d4806302867087cf0e841f351ff80ce00828fec5a1214947ee3f0877309e147e62d191f7814a07528fac06d21751b5e36b83e69d03156474051f385e20bcc4d351f18be218828f7c5c10d691c6e38d821aa3db41bc3c351eb856a07428f4c4c10c021a7a8f3c67123cb1b543f551e38ee2105a8f0c6370d65477e0838250a3b70bb48e8c62f0d6546f606281eea36f1b543ef477d8efa1fb28d7c54702e546ae1d484b4a33b073c0d785aca31f011c0b8517f81f6189c138516380da0d72728c53d1ca1457e01e8174a0e3019483851598e0a39428abd14b0f5615b28a8c0670a0d453601487051edd450e28381ed022a032a89ec5310ad144b627286bea25701a48e05103846203ca87dc3b1115d275e20a89d6a19f105489a40f980ce03e27a9c5491ea542ce21f90b4816f02dc0b050ad808603527c2c54900961baa7c0c18d20f2063a7bfc06b04be063a7bdc0470a8e08ec0bb4f778a8a0d1a7b8c44921693dbe2988e509ed7152402583469ed31c540fc4f658aa20de401485310875148629085150c413d8e298854d0e9a39427afc02500a201da7acc19d23353d5621f839106b93d4e02583448f5b00942a6843b8f5a01da21cc43b087212d2729c3ab06651dae2a683d71ca51d6619a8333097e0ffc1dc87590ed53d3611881769e9714f48ac4ef78aaa009477b4eff874615f277ec20504e13bee3a286e500ed3be62aa8ef787ae1d1a762c563031939561b885689ca746bc1a94e51805e06f48894e478a8e05da720c03706d60584867914299d707e4895856c9093126422847cb8a2643023e4c03d01091ee616b908e8f6b02941e5478580c202123a6d0c90f4a15a23a5c3d90fcd1bb620883348dd7063c0c6817720f205d22e1c54902ed0f462a4817487970f2c24e83d08aaf168c2f045098a5e463c3ee450783da15740c8450581ba474489e40f983da1f2205dd1510fb902e617f8270816f084c07940b580b6467204bc60d0a4d00b674580b506ca3dd404b83d900b21bac8dd80d3005a3e047288557010e0d4c3a586ed017207648968f7f03ba3d2a016cf75012e0f6402c80b506ca15441a991150f461d2c3dc87650dda1d2437580610342034c1a480bb016e0e5c72083f909de212401685650cce120a016c55101a60f6428285090a5e170c6758ce9005a3d948db803b01f102de7ba83d900b20d942a883530e961bb40d080d323761ed405b874d010e1ea405c850703b244b23a6ce4f0cda3952283cf850cda3dea05bc0590aa20d4c88a87a30e9a1e143a587b90dda46ec0d080610aca141428385c3016e1574896818f03b2092405c80871caa477c31c40b780b20d4c3a687850e961bb47c28e531ef63bfc21180870c72040c05b47b580b215441a991150f461d343c2874b0dda01847a48ec50f963d347238565010e141c05c863903b209240c446eb9eea02d41b280970dd60e5c3da8f6300b20f6467780d31ca13b0e17a831899df00c41d88cee9c9313d4362879099df0fd43b187610e7e445488147b580b20f642a883530e961d941fa80d322991bae04b80591eea0f6403080b506ca1bac7bb8f4b0106034c72880870f523dfc2ae818d031e076405c86ed0e960d448b184251f0209bc77e47a980b246140ee917e8dd7025c05a80591eea0f6403083650aa20d4c3a586ed1eaa1bac2ae808301a606340ec80b9010e3922375cf7507b2016405a83650aa20d4c3a5876507f211d402c855106a644543d1874b0f72) (ReplayFast.packedGroup 6 0x338c0e1803f17ca008c0af87070e121ba48a58d171a1e0ecc1c58099000a01da1e7c125198105ce0008c251a36214415482bb03aa12cc250832b076a0f3c60281c319c600f40238be5192605cc0958d1282e7011c6498c4118f605cc2a38d21082a253263dc19d1a05310601e8be518820e1468b4c419272011c649803d17ca04e409b81251982340c8a2811b04e611e40aa4c05894212cc19583cf0002309468d83b505520aec0ea88ca800300044288c7b180a00f467a8cb11ac231040118d3d19aa37141be8d969a7b065c6e24cd59ca21c248658cd498f700044288cb11ac231046e2819b070a31ec7b48dd70a9a02ec6cb4c7b800221446588d61188237141c2819b18f63d7c36f873f0fba365a66acf4b1b2d32c601f8049180a32c40928cd5026e451412f8d3c99af021c04c400185520aec0ea885100024a0c25984a119ae0f345fc81c10766232a66bd2830966128401f83cf007e335a941c02317b200fc01e8c2d250e308461e81970f1a1c248658e8518690006000885125064a8c6188c3d2536066c2ad8023027204ec8688047183630b41c2852b186a3a1439f87a50ad204ac2a790b5187210f4626529ba50601c44288023250e308429b819525364a82951d28310a2008c9468c3ca5434a1c8898c20a51b0154295819b06f2154421d5283838201c4428928307664a346c9804b03363dd47b7929b8e0e1c5494cc1f903b24a2406a5283896612841e682a9057607549414efb9df60cca7b4c13b026e392e0f680ca98130ed472540ad80e20352000c001015a066c61e84a10966214415d8001015a065460483cf0552075466bd28d250531fe3d990cb066530260258cbe815b000442880ad18120cac9508c7e981302b45ec81c105520aec0ea84b309420f3c94d8bee815b0aec15880ad0e2703440f74001857602b40ec885105520754000802318121c4c5ec803f007a30b49438c210a6a335a389c1c103f21c4c3d790c92316057c63fcc7f009600fc5f14c7f97de00f46744c09896612846228c09038200fc1e78c7f1ac9000605681d910a2008c0009287253214dc66bd113048f3da4383400185760ac405681ef10a20aa40ea84b30272128409d90d1079e011c09d813921a2076401181370002091c66b92a3038207e438987af23164a9e64e8125198634ac952c25f22894a8e616836d2549335e09d813921a201dc36f86e10e7e1c540fc81c1185a14d49468332848f31146b281c1076a28340ce8d40800304ec09c90d1048e014c02a813b0272434409b8cd700020464951825f1a5d4a8e02980011eb24a8a000c571183e000466152a38ae230a4695800183820ed40004cd780a601546c18cd71eb23502123c05506ca4a9495182471b054a961b2824718614a8e0e081f90e261ebc8c58d4f048f158c1235299a50e308467c81f90e261ebc8c58ce9197f01246478a09827204dc09288a599ce32fc3d6c25f023102b63d688a525324a8c5f182a90576075442880ad250e008c50492a5254e0642954c4d524cd4a9e0118be3254a0694679825f197e014c9538077070a04946748049191d4a9e2a6852b096612a425084af0dc2452c38a87ab253a15a462e836506f2091c8d152a58a96158c6768cf300aa14ac1bc843a941304ec09b8a0903ba032c62e52a397c6066c6795299914a4a640ca92a1832e300294cd29905520aec0ea88510f5a02b42b892870a6e057c38387b10b160ecc38a929d027604dc0658c6ca533229415482bb03aa21443d680ad250e2f6461085370046065488990c90f4a30f42a68569070a0de41c68c2d186230e40248f551836049460f48a585520aec0ea88510f5a02b494388a518424a6494fc19718794a6629b803f0ae2008c94f9112914b12842598851007e0f3c15482bb03aa1eb40568571250e229494c853702be4a7e38387b1251a162a94ec1dd03f14a6601f8ce918ff0ed403e8a0c914b00fc0c988a5253e33a2452c03f032e232c1da8d5c815b4a1c25984a1188a33e405688a5181200fc1e78d65076a28340cb8dc8914b02b40ca88a4815b311401184b30942064c0af87070dd20f346cd83b3096612a425084af027604dc52689a5013202b40658c7e8f5b0aa415d81d5096604e4250813b21a20f3c3d68d65253a3112941c1c111951eb625084b3027604e486883cf10a200f415482bb03aa4a643d68bd9031a152c61e819b25051eb60e087ad253f0ed452684a9056206342b086c314ee170453647ad97de06342b18d4f1aba01541bc852b03361eb294cd299253a04ec09c90d1033a34aa94ec1c125370ed44655299832630f42a69282a52f0154945c077088f111c8e45287a5164a1c620528b837a070467a5289827604dc065485185520aec0ea84b309424a2468d8c2525160f3467181c310a20ecc687528b984a346c15482bb03aa12cc09c84a1027643449498021079e341c0c98325076a14d40188d0b252e218419980830e8a2f94372928aa52f0dac68b5293827204ec949529581060e6a949c17525231464010528f85ca0c3a428c13902762144010528da51a0ecc1d78c2ca51b30d41da8d52a5130aa415d81d5096604e4250813b00420c8c28c83cf251231049468cf502ea067469e528d864635840de88510762365a945c05500ed4a2625084b306460f3c94484a109660c8c1e781bf10a2))) (q (q (ReplayFast.packedGroup 6 0x35d41918f550042332c0248125194d111e6da91971ab103d605b8c15033603d42838c39114a3014610853100522fa48a587ab0ad2152c2a7873d088d141e05b8c150a0e330c25984a1027604e428390d1079200042a18c15016e30340cd8325004230442b985b1037205945138c1f0dc21c5494c80b6944f0e7c5134c118966128409d81390a0e43441e480b7182a303407a8c11184a35641cf83b116a5309605b8c1518f6141a608c13b027243446c88c251aa5141e05b8c1501ea31442838cbf1822320a65fc0b7182a31442838325033604e409d8f7519b633e42a680bb19d232fc0104cdb816e3dd407a8cf1182a3144283819b183e1b7c39f87dd19d20e4489580d498a300940cd813b026e154402a8747229a3dd477b8cda981b02dc60a819b01ea000409d8137181a00946288cc30a0e154442887471eea0f5c66dc3d919f2392c62e4507833612cc25484a1095e468c8a68f6300a2014c6c18c69198e03e4283825f034933566a7885119d1330e012819b096604e4250813b026e43441e4839b1986353c6a985510e8e3bdc1ec8d651c963192661c025198635d42a8929698a3305400080b701ea30342598139094204ec6288d91190633c48688d5907920e7c661c3b11271320e0cd914d1ec601446da8f6918e1314600080b701ea30546068c510bc931ee1928139027643440108047184a3274091812519853096192819b18f61e9439f8c250fba04940918cca98f7465c8e4854b0a9e1cf46f24c5198220c94012819b027204ec2b9855b183e1b7c8a5873f0f5633fc2a190d1184a149c6b887dd2392275c2a78d9f0bde368a612c139027643440108047194e1f7464e4c1f804a3d7c03b805302463da462c4c11833606f47b7914d0e0e0144029871503f20764091928918b130360cd8c39114a0c946028c210a6200a45f486df22961cfc86487ab02c230342b48c2d0a9a153c1c88c45088e10f486e4c0d833615b43338213184200a429882a909420cd48cb91c90c0a31142a5854f189215cc22390e90b6d2fa603b805317d130160cd88a5064a04e409d8021008e306c0928be98246307a452c139027630c4452855100aa43446168a1580564a2a452cc211862214602a8f648f53021c1f087a88f5b01648c0473d887a42d21e7c1971edd03de21e91a481eb03dc60a80b703360f3c07a8c2d0ada00940cd87a50f5643248a58f6f00ee33a409480551a56330c7ac8d4e81eb02dc0cd81390276434439e8c210a6200a42b687a52192058410981290256307c60d804901e91cf639e813b0272434409c81370252229239ec19b1ede432450a43cf816e066c0008139027619bc3368d7121a2111c1e78c491a8a33ec8a68f6300a2378464182610a0d111e0cd8c4d19fa45347b180511bca3da464343cf827604e486883230336314467f8f63079d03de05b8c150336000405b80f7088e1eb439f87a5239202dc00080f7088e1eb439f87a5232e19b42a5855110a2362a223c66d0dbe452c39f87ab232e111c2a88d8b064a1cf25ecc05506a903de07b819b22ae03dc0cd8f610f5928563d2856c90a3116425484af027642d442884511bca31348a18f5f190d21461b1812919b91eb60cd802b06561cec88f87ad18521f7469947ad80ee01540948139027621440ce8a15194601343d64a15826e2852428c13700ee04a402a8851142b4904079823519b52146651919b191903de2978bd917d200c407b8193032e2f8c428873b223e2f847bd8c0c90a345bc608854f1d8103de07b854b0a9e3044130916f032206740ec8be3037a33aa07bc0310a5e04e42b5910b0f4a2f8439f90c9223e39446068be3046a011c07b47ad864a008239ed1651bde37cc1e7c53f0bde37a415bc573225d02de6818139026e1eb405b8cc1056e31ec1e742b7816e330415b803b079f049c64942b7998204a45f240b79a2e309409b8c05016e0adc6858551079e2f9401f8d0706d6340c68791bb0fba4a94692873d1982445402d842f06a90f3e0cc8ce31a06011c6498137254a0f3a15bc0b7180a345c4288be503320adc6718047192521468e68d12856f06646718d031eb20f3a05bcd17180a02dc15b8be50716343a15bc03f1a0e0df46874123827204dc21f811a816f301461284b3094202dc01f8d071a1e0f241d888af010224e205bcd17180a1edc15b80231a262f940918077016e340a3dbc52f0a62341c0258ce2816f1b7c864873f00461edc692867910a2341c05b80471926275c69085ef0466188205bc02319c602dc02648518046012c0248ce31926058410982150cc634823dbd14b0f561eda384c16b039d048e09c813700aa014c6858cc1087e048c12f8d02856f30140118d17184a000429485410a8614fc6838cd5056e013468b8be5070a338c4288709016d21468658850856f34846718d0705520adc01d8c93048a105410a807d142933566718d071a420aa415b819917ca00ec6498245082a08544804cb1832606646818f4d19c531ee09c80f0980b04e409d8c05004131061be80ba980b343c68b8c250966128419183251a0e0f24685837d076221841cd87dd0e821d941d8837d01a20fd41ec8c5e90a33d2c6874743827204ec8bb45398a721d0a0b9c51b0b690006428800102e6341c025803f19c62f9460281991a2d301642880011a3630940b98d070096) (ReplayFast.packedGroup 6 0x1e34099875996b633a2257c68f144612bc36f807700aa01440678c68895f02545118ddd096612a425084af02761cfc8648c0d0eb2443c1d580a9037207343c68133234530366ee854117af0f141a347599446377466a8d4f02b615443a380cf07b23032347c0430082011404a8a23026e1a3c36f807700aa014c66392a51a5d1a3e5118cd521921cfc511852f066a04cc6518ced0d1b03b40b041338a5e0c6c511813300aa154403b87470dba452c88a87ab06aa1d64346868f17ae055c363475989ae15442978e5506660e843ac4c11878a354a606c13b18ca31741e281cd015130161e2839a97cb000403380ac94d714bc1994a239bba064c5f28c050a86283c000800d144605dc118806b14d6066c6068cac94d72f940c98c05141e00040358a6a980b301468b819919c530160cd819519e52f96452819301022f946008a0f032e2f8a535c1931982345c0cc8ce30a86283c000800d196204946494a239a72066c6814a0f8086283a508c3db17511b36366918c941f150c0e68174941b01ec4264a0b827204ec94848a580c221360698000909715642ea4847827204ec03780208e0b14f401b870522251f9e069839a8f5313840a2474d8ade0cca3a5c06701951c4e836830e8dcf01bc7624523a2de11420fdc3710e9503d627091db20d2440205dc025251902de1b98ef681030004040806717b9020605580d4800302046c980f5184a02046a985230aba000409c84a9095e04ec05d818f016e150c01e817700420c946ba8d3322de3dfc0d1823104ee368c66584571b3e329c2178669082a2eea05bc081016e02ec07a8c251aa612cc25083c905760aa40e78c7b1eea065c4238a0d00fe282c1968a10817703d404081a11a65020607a8c25016e04e409d86e703f6064c0cf8081017635746798d7d076200c40de853d22260d9c84f8332817712cc25484a1095e1ea438987dd01761d142a886d1079e468a389cd4f19d215441e785310e9907ee07a8c250e261f9c0fd87a986e20df46a741fb8fce1c4c291855d031a076437385b901ea30940fd8d4f183e154402c808707b246020fdc13b02721ea401085190fce02dc38985230aba06340ec818f01f21b9c25984a101ea30941e482a909520ac4257813707621f744258741032e1c543b283fb09de0554184831903f645bc7bf82730372115c0bc802c8f531f9c05b871301ea309429180f90dce0aec154803d039e1ea41d887dd0e821d143b286d107ea0f3c62e83d919d91f9e07a85230aba04e409d8325141e00823d4c03d180a29ac03f8a0a8e2712cc25080f5184a0f2429180f9016e1b9c15d8139055204ec6ae83b10e260c94010803d039e33cc0de88ca8e2731dc6128d5d027204ec6be836707b221b46418b4c8dcf30f405b85230dce03e460c855d031a07640c780f5184a30b40008139027604dc1be87130a8600f40bb8021064a30c41ec80590fce13bc0aa827318511c4e6128c2d06fa306409c813b1842065c3898021064a30c41ec884c8e2730840cb8c25185a00dc297803b183630a48b78c4d0a9e472489a87a50f4e105420890c90e2a312461c816103fa19ec1098309051d1b9e07a81a11851148e25980f5094230941e486e705520aec0cf81cf000201f42914081864a158c010808121811b9e07a80b7027204ec51186e7186a364c38983251d8a00840ec803d1eea065c3a1c247079d1c4e3738d931b3603d46128d53186a02dc6ba836b0f522292373c0f505760ac4373803d0e861c4a373c0b701ea288c25984a1184a0f2400082bb0552073c29186e70ac6283e03f90c08dcf12cc25083c90dce29b45078a6b07624a7c6104a6b9aba065c67446e78dce30441d8807f14d60d9c1be8d7c9823353c1eb8d648a4704e409d80210a32148c2f285b0944706e46088a2318f5304601e9292944730946028a2306fa30f40de8cf2944730946028139095212bc09d8a2318a20c942b18021007630440de8ce7233645bc85a90c1072a1142608cc21187a311460d81970a9a44d42088c39072a22b2511cc25180a04e409d83491822308461e86e7032e21345118c8380fe0082608c1bd076233cc67c8e8918211c4e389818c98f730d40de8f74980b3014616400587620012636c0ed2245314625984a9094212bc61881bd2345309609c813b064600fc0104c05837a33a2452c0d118d9211e09c813b108e0082373cc25186103d605b80f5114a3012002c36700620fd46778763000a1b9c04c4c2587ae311260fcd6501f23192608c3d707e930162598139094204ec61e8c011b2635f41b98c05182206f460f4c11987a30046c98d7d180a0dcc2598139094204ec6088c1f99e643441e4839b12713046602805506e6009409d8137032a3bdc03b8dc90dbe1b9c66b8e4b18ed301602a8373004a04e409d8137076235748688cf3032a06f403b91590dc2140c38a874707b2462463b48a581ea3004452813b02720c940108049195a04946688f551809229605b80f51b26300461e813b02720c9401080231aba22946798047195a303409d8139064a00840118c3d1b2622946798f591a7130360928cd0914b0dfc452909f1e9530160958dae97d34a946684a27a21a0262452c1951ca11cf65fa836b17dd141e28383850716354a283cbf906fa2fba07ac0f5182a04e409d838d070a0e2c1bc8d531b22)) (q (ReplayFast.packedGroup 6 0x90a6b0c5a303a51bb688385c50dd933e683f90e880cf019c67c8c8c9abb167c8754d5989ba47ba6a9cc7b0fdd353e85c84529a8b00242294d41a0d2050a69ec6b322fe050a660c1ab060a173439d8561198134e692490c50f5134ce24c921a9a5f0ab411e4d2b8d2e06bc1604d2585ae05b430b823e9a4316e42f04d1ba0de1a82064c139040e41d2063c0c9018d345e3008471236d344e2fd869e8d9b17ac33486cc9a1f0cdc1e54d0b80d60632265c4cb09692efe2308bbe9a0f186c1204d03a146162a67fc5fb0ce133f6172871317b9019e8d090c300ce1b9267dc51322f933e68a890c300d6053267ac1071e3133ce15a82a70576330a678c2b5054e08fa063c0c7004133be10485f88d9b1b344eb4ced847e0904023817499d3082430790e699cf130c4a84ce38c8646c266dc2070041335683a82090a4d078687f82ef03c1320e32a8c8299a33274006803f216a0e72660ccc103dd332e1d183a5036d331e022839e9987426c1604cc180ce063a65fd20d04a532ee10482c099730c8c19283988e0f1ec43834cb580d6430a658c16d03a532b63899100994f41b41854ca38036047a2fac5f50a4d32761cf839900c642d264cc0610311324e04781b6991f05ac0e9421f843e0b02646c4ed060e1b0a643c5d10a4d320e327852698f71b641874c778b9a177a638c2ff0581211e0b18847047931b638188a498d3042426d814298cb05a40d24c5f8356419a62ec1850a4d19261028c348bff17fc8b8463f8c7e192429340b9840a02e262cc2d702da06ac0e84c578b8e172c2934c5186ce33ba626c68b21c9111e0cf844698930b2493e476b86e21daa622c53d1c8114261b88508941b133c5064c3d8a9a38e2099c52d0265025629d809498730b34636414189b6050261ac2d7240530c60cb8f6290a30664428440186421002101c15904051ace27086b298230bb4608484d85b22132616c4c1244930a61c1916493af00d44eb4c218ab63dc260fc2cf24611e5602d879498373fb4334866d1fb907362a181cc8a0f151428343d180960f4260cc04b227d3056179906b0fca138435981430c4e03ec22846b385e61aca608c4d923c1303631f864924fd300626c82e70c5a494c1894bf989ca0c0435f4bf5898a14025f7c4d309e92fa62e6910697cb30ec61c84b497c743bc0a14be1855e0a8c0e84bdd89b604140a14bd789ea29ae87186b2941b116c83e4a0989da0c1c35f48a5874212fc24b484d8c2a1a9a423c2b5054a058c0e847b783de02248ff478d85ae47ac11f475985ae0a0c0b191eb24051d1e16491e88e7b16ac875473b860a173435e470588521b122f9c6410be51bb618384ed220e1afc2e485f28dcb0c1c8eb468f85c20c2a0e6c043039a05e2346c3bb078212d212ac53f056d094e12a829904a5141e0248346888f01842b08f848267153c334856a812b08540b0408188fa1a12027c0650195008e027802300c62132027c0951829008e45280950266141c6ee808122ea1cf45f7852f17ea15445118bf91caa1e943d19115009e432439f852f00460104021833517c21a345f1404f812a0204347804f088e0d4a347c68f088f0f64223468f827204ec43180208cc715048904507812a22946004133941a02540998080888f033c5ee41339bba03dc1cd4123819e000204ac0711bba2f9404a836522ea141c04a8be51bba0d948ba8d5d06fe364a04ac09517ca04dc0998325108e048c69c805317d1048e04a8be5024635740998325108e010c679853d008232b4037802b144601dc36f873f21921b9419a4133824635740158a231bba04ec6be8055026633cc0e6804301520eac03b8d930dbe1cfc19980cf0a0631dc1ec8746826701540918d5d02660104656853d00aa00ac5118ddd026e01dc36f86dd1a721cfc864911513ae1bb40b08dcd1b5e084c29f867b0c4217bc6e8879517d104ce0918d5d0a7a00ac511813b00ee1c1436f81b90e7e394c05441239bba03de2a0804517ad025604a8be5144604cc347800d008a0104021875902463da4331852f0f1a465c8e4856d19f232d42a786671bca3504130913903b203dc3a087450e2a1b440fe81610612431a07bd19713ae1cec6f080f7088d1e3600681370f4a1eac39f90c922960cd403b80530dca32349528c988dcb1a345044663826e4a9a091c045008601041928a231bba048c6748c9d18ca14c402880770dbe452c86487ab02c215a410a854f0a9a35a46b6878d1ac9048e00680430082288c09181370e8a1cfc37287a500ee472402880530a9e3164643826f2289048e2978a23066a198c36f87a500ee15b4028805308e231640918c708cc714bc19a8a232192198c3d5914b00ee014462e868d18ad198e864852f066a288c6ee91c90ada153c33387b7191e32ec0b082130c0a32e429f86628f6f288c8e4854f232e43242978335064a37744eb868d19f233f467d878d8ae617bc29f912e8eb32f94099868f008a010c0208a2319c6341c3db8c93019e317c02880770dbe1cfc864868d06691a3e04a84af864a211a099c095064a008c423409597ca288c6ee8095004600ac014802702660f1466a8c9d0a8607340bc82311a5504ce09d80a9039a1d6204ac4af0d1e288c6ee8d7500aa01dc36f873f012a0eac5358c10812b288c02a80770dbe432439f8ddd012a04ec05481b9039a) (ReplayFast.packedGroup 6 0x3c2984cf6b07354c1e1738c4ca6074c0c6825305870a3ffa638c13718e14c0e5f5819b1a754c0625d84b9154941f6164907ca5ff150c2da52fd9ea60f2a97dc0fb08a5399e0df81bd1ccd4be6866833f0d96151412152f79c2a066c7ed51538a7e454c2da4b41897a12e45a052f5a0da43ba979c46d12e52ef6236846517794bc63ad8736a5df0bd417b90b0a5db12ec25c894ca5d718bc48c4873897612e443952e985b249bc3564bd789a62f5a973c2ef04554b960518020a5c7150c8af41738a2605ca970c4bd097225c296fc541067d4b7601d8244a5b70b241875265858e0b2446c422b89aa49940a1421f8456087a741c693040a3a0a96cc2b5054e0912618cc311ee92d9e23a846d08e62d9a597c4bd09762cba96bccdb05814b563b984f6a5a71474289861a93e711d44f95085859242124f9c46d13e5421e3a382c9210d3d26837922e9cb7396c0e18f48a4cf13dc37c8144933f11d42368b3e932b12f425d84b9170d264e4cf899503e6264a4cfc1f503ee267a868c4d505ca499a683d0d11a0d4b463b984f8a59f11945ddc47508da2eea339c4750ce5328e2678430968b119423a8b44802b005465152cd8a4a147c3304d398fca41ac0d582fd1a71478617791e0a58704dc961814ca44b0f4491e861f0795288e250922514454b2e84986a0a593080495352af85d64aba963c5470c394b162a38622a58708441604169850605a2134c3071bae496c08f421184d208428e6c2e123994b0627486c08beb41fc2fa84b4a57f169c30986a699f304dc67c421181c617dc10851a385d6468a95ec13511354aee83987daa27f0bb489f51db85fa476a8d7d1af247a1a9a95cc2d525070bd4941421b858a086a95bc2c90d414ace31e92b2a56b18f43239228a567191c93f511d8abe4472958c0ed08354abe37e87250d8d4ab695386faa5570bac1798b1ca54f06a416582a0a54b130c3c346c784021b1a951c2cd0d45456e2898543213d426e28e915a971f0bcc84d9204950b2f445c78a848e7b0b6c39e52a19b5e49e4129424f84020b846d79279049d4a7e16d82c0a537150c2d6529985f648328bbc2f322ed45661739158a52f101c2fc527b840249ea949c40701cd4a4634a820f05814a3683587e51a714a2e30384c101da1c6a944c2c524f944fe26c913ea50f03b44b5528384f60c620b2c165014e074a93ec2e7061d494e2cf86a4a4831cbc3f292048fd718bc3f5523b85c20b9c58e5231820a04b2901c4c924051fae17682010d661fac392824ea44b15fc926521b85ee48361428318a40716948ffc6130d49366e1808d9a812f132487586a90b26169404b51ef85ea09e418c51eb8c0a086a0adc5fb02b5325615282709923324464a82a09fbb0bfc7ee51e18e4209328efc45902591bd637a871ea3bb082c1604f9183323e428edd06b0fca34f415a8d38843315fc2f3415b82b608628ebc5fb0d0147368449279061534e61798d3898d30bac63451b78fb21e1a8d8c22d03161b0a7f7c6031fdd170e02585c2a347042426d8251241a050a8cdc15d1eb9465e17b83189c8f010c723518d8086010411e4c878b9e321a2e9c55d0ba5450e884914284830904023823ea313138417981428f530bcc3d45181807e0f2a8bed143007a08f28bbc30f20da18d25c7c587171d0d5e1ab839ca2eb0f647d3424b84961f628b3c53f0b5d45962b08660a2b3354c35a515789d21b0a8a6d20d0499450e11e90d102e944fe31b86b6a273185c3078c5c9d831a5c8b3424b8fca3b0434582eb026a41ac3f287a9049602ac39481a703dd44d6088810b004144ae0359122a18b15fc862424b85da1384359824b028532ee34a8cbaa24707bc88fc55d031d443e16c922c976f11c45db4cf9899243ac2c98cf8a21b18c48ef510b880a12d2877c2c70621439637e86f30259372617f8dc89a7b1384179906b0fca34f286ec3012475434611e854704811ef60a587bca18f01b408f4c71840a31c2729c4db08c2394a862cd1b0df533b611f854319d9430e16791e8a1471fb435b509f834a01840c84ccb99960b0284dc7ed0e022f7283ec2e7062129e61788a789fdb13ac0a64dc5840a37127eec4eb022a053253ccd5914f13dc617d83189edf14fc2ee4f698b921af26b6c5c51ad93d96276907e9ec718c41ff8be389b62f8a7b0c7b10f4d33e63488a09220e13b42ac8cf89ebf18bc3384f55868e3dac02281ce9e97004c00f80f09def0b5c30c85a70d4d3b162d085de9d8316e49244e898bf608fa72ac4030c7a183c6774e5387fe2f8a6a0c2f309c235049244e099c6a065c7044e5188ee04ba700c1271c01392e02f81189c830ad40e74df389b60bcc60881091a8137be1789204844b08941604de980be047a6f2c18b045a1af21a1c061068537860f7855d1bbb01840c746f18e421bc266ac30519a9375e3228a089ba30c0c83a4c598b3a31626e6c46120f937263258dc5822a09c2363c10304a118d627091008c6718cc31a86c723b936d611690b1031201ac2294d75840a349483c86951ae936be170830e9b47041c31b825280cf13b418380669b3f0b2434f4d9b8cae1b0a6cbc1ab05b21684356823303a1364e31386b29b2313744af4d83858e234a6bec5a1109935d683c869718b935b62c78efe9ad3058c0e94d658ba2437a66ac5d10b9e33520b4c61702d2)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1d88c4307ea144c02982bd056601840c680cd03dd0fd602e83b1216605dc62180531a7e011c72387bf1bb610545d041778d2e1a4494d4005a16601741a483d70b12014c34b86950d22178450785430b6a0014914886310da0e6c1d88c2b008e068c3df8c4b082a21da002c05d07ae014c50790b30d2e1a442a185b503720014284858907ea0ec4613819b18562f6c02381a3007a15843df8c4b02ee313c366c2130d990fd602e83d700a6283c85986970d22150c2da81b9000a14bc2c4874f06661cfc1fa4005800a30fa3a7c54300a6283c01a8031183a011c61543f587ae16243b183f48e9b0ebc5bc405d9abe355428485890aa20174633861b0e9e1eac684858900a6066c6968bf1034601848b7874d1ade1f2c2b2405d98821544284858900a634240cd8d2d17e201740d1916f0e9a35bc3e585650f46445488b8795084233143d0c25f0f4131066aa805307ae0f646b380f918cd186e02c83d921f914266b9861b0a1242cc0298dad075e28aa30dc2190a1336b485985090c36371c029884f941e30fa30dc05321f514262a88c41109e14242a88589219e45b2284c6950d22151c30d86671baa14246ef805318a7283c629516d80a6376c5078c4a909f213c65e91031a693d460189364909f32f442783b1075e440c6158053141e34fa659c0d31885213e8598053115d1efe02983af076232cc5078c1c8f63151c3d8465d980e066c68e45ff8b76213c2ff8a3a8c131a54349856104c219722c0c52f0bd619a42b287a50e7e1efc8b68335066218242c08c069e9b31f46b180590a5e3d42023c0471e9935de33386691b761ec634a86910c3516261b287b1235a43342c48d7706e60db46aa4d7797f60d9c5f845898f620d948d690cd0b122fdc6a8837f1aed46b61b28f532167014c258849f0792283c1e347b180c20d943d84efb80a60af4155817102ee150c0ea450380a6140a50ac5490a151f2e33386691a5a4b1c6b547c99bce19a46f145898b12142a3d8c0530f9116261b2806f0f95140e03187c880a7014c1b290b92629014e029819d1a69014e50a819d00a6151c2c44053a6ce06740cf81930a061ec498a85630a164d7429490b300a615a43d2873f1a8e34b2029cd5f19a600ac1d780531df5327e2b487a50e7e351c64f8125198942ce03785632166158c03791aca62b28540ce8d309a8f00ac74247b1833a1ec42a18d3e8f6328540ce85899a62142e34b8695064a4c52281c19d142a4d9c2a5935d033e140c34b86951a7e150c29383251b1d140e258849f0afe0f1c2a581930d2e1a5469683af0a063194293832507362182281c4b1093e15fc1e385030a1600ac1d783330e821cfc3d887a50b1234ec2b68d470c02180c56e5367833a067c5f54d498f5e17fc2c44a15833a067c50a8bea8b0316040019170942b28540ce8d3a942b28549ae85610d2e1a542a48323225e0de42a88055033a064c6a18d4926ce15b43d1911506a60f5c69a4a1586f2154402a819d03262854696536f8d2a1a4c33c936ea6e30dac4eb52c78d2a1a44963536f8abe10f432d536d9ad619bc6ad516d8a5e0e148b6536b9b0e19a46c44e879d0e0e2c2b44e878d2e12c415f84a7093e35dc6d0911d1d0e3692962c6950d2208cc96252c784664b1a9b4c69709620afc253849f1ade3544192911c804b00940138c1ca6cf1a44333866925a6351a9b2c3b506654d8e21f9162a6c30344635535f81a2318a9aec6970d2a0c8c2a48526a6b714cc20783af06611d36297852d1ad514d61d785350e9a0fea9acc1bf2225393e0df8e4ea6af0a048cb458b8ae2070c2c5535585ca0b14100830b23c21cba851c4e105e243fc2e0870121454d4e5f79351a1ea36ba9a7c2e7097a4ce29a6c2e509aa43e266ac69319a948b616c84c724594d2e08190e52201391e1198e46a693017c8c35347a68e4d247134377a6960ddc8158373207d0dde1bb838920494d2e7198e2f06de389a8c5d18b204a3ff41bd902aa6933ff41c1902aa68f4d1c719836d20194d1e1b483771c45462e8c5900d06ce40fa8c5c34906de4d1a63fc3b5006231fc8c55347a00e0da48124d539aa6489a96ac4d325aa489a7a1c15d1e854d16251850094d7134c5355343814a074a9a0c2d1261e0c6299fc2d50d4d4cf608182eb04554cee1738c7b09ed4ce61648bef18f731ec3cc52358f9e367a1d6c46b0c02130c34483ff099e48d43c787910ede41bc20b869f0d360a541d6872aa66b4cd4187533785aa357299ad2d10e6d4cce18286bca66343d493e4eff8b263bfa997c2f324094cb6162830ea65702cc36b52bf899e118c27a47df985a181c3ef529785e22f5a0fdc05903f5356616d92be99cf12f4673409585e23562019c0330129083e1079296984301b461053298576008c2bf82a903a94c9e0148f748a0b019428251e585ce4792948c13925214c9625c920789a6481c27a5321a64202a2718c46508e611b45b14e1f9c3e0df47185323859e1a7a990c01b01e14c7e1638d52933b134c26a899ca63b48bc4634d1b8592346a98dc81d10661804417531989a6135426789faa62f0b945ee53158ac6149a97bd0bf08993e3e97b8f8e86c3144c1b052d5a5aa1fb2535ca6b09ed4c4e2698bef05ce481e903878ea623134c913530f855a0a8c11f530d89a60b9c87c530b89f243d418940e181c2) (ReplayFast.packedGroup 6 0xd41d78d470e7e1e940288d2300ba4c0c1308d270a9e19a42b2405d944204cc1cf8d2726de3412028cd470e7e1e943a08715075e00ac0cd81fd145e28b42b68535008711d49a740359a5a36b40018d090336001c002850b0a52014c37381d9001216247ac82611ade1f2c2a78ceb193e06e42824007806a1a5434b8005064a010c6ec855b0a4e151c6ed80031ac600ac6e3858900a61b9c07c81d9000e347463e805100ee1b7c370914b0e7e1c543d58c2903fa04cc6d9830920c246a469f4043806a358c0028dc70a5e0c6c2c480530d221a4c2dc854d0a16151c6ed80070bc247245258a490f4a17fc519403580ba0012003c007000a017468e4007800a0c9400190b30d2a066c6e38177000e158c9144005800601c46d690b3000a16240298d511afe0e6c01a8d81141e30cc68683b10336288201ac0051aa235fc6d6800300e20e6c859858900a60ebc510819b1a19000e002800317ee001402985891aa235fc01a8d811a1a010c0698c32808714bc63f8c091b0a03e46354035800a35442978dad216616240298a0f000e30cc0dc803107621f743a0873f0dd21e9466b8c6b01f236142a685651a624b148dd936a8007000c01a804300ba301a021c05d1966033415f804300ba36cc34a8697064a37642ad85270a8e376c2078dad21660ec434a8697064a156c29385471bb6018c0c642bf864a1a5c34a8d631ace150c2ad8526819b033402e8d62819b16242a68dad0a5e010c06685650f4a1cfc3ee805d1965033619290b30d2a199c3d880cd0cde19b46ed8ded02ee001c2af9228819b0c9434b84b1057e129c24f8db31b76150c334911d1b79010e031803d00a6010a01ac00300ba371a001c589006a000c0668d5f01a231e40698d19181230fa066c063007a014c0668d6700861a5434b83250ab6149c2a3936d1ab635ac29580630b12014c00482491a5a3d648b78cc51ade153c2f584270ddd033601e8053019a142c2a3858900a60cc46918de301f2321460480d318950cc66d683af0afe42cc19885e10a2236e2198c0630b12014c25884a7093e12b407c818d081e345463a8c0901a62f920c6c50b0a8e014c0048563216a063469b866f239e2e120c6c053094e12b47ac8522819b018c021c3950109000e01a857f064a36b4859858900a61a5c34a8c0318162fc4295855b06360ebc2938547181e010c0668e390f4a1e8c39f87c51d0a4d6c198800317fe3524287855b001201bc12490b5084210f431c8c12819b300c2a78c1300de45bc98185e71455010e334866f18262ffc9b78bea806b00d45f38dad006a2fc41d7831b1806153429585b90afe0c94859858900a60af41598691057212b40c68c7f0bc22a9c5ed8a2b172a17f4021930300d23d648b787b7258a039c6098c0f046216043038ae0806b36b42dc857f2166162402985710a5616d42f085d3075e31fc5a983950bfa033401a8c3b0a8e142462545fd8b720af415985fc8ba716e415e82b30ba603342fec1ef0dcd174e2bf82bd0556075461783b3038229c22dac5891b5a42cc28585470b691426284935a8b6b16e42bf8d090bc2348c1d78b53072a144468a4035807a014c0ba81b90a5636b40028589006a4da461787cb076630f47b09178806b00f402981750372129c192849f0d2e12c415f911d0a9a14ac0318dad0b120ebc8bc87b30f5e432c3d287dd1d0a38e462780350cda35dc60e8395230d15c66d6857f1abe0ebc6af85b9216616242f08b53072a36c428585471b9e14462078b828a131cfc33787a518791416118918e831b0764373405d8a86142a003c6970d224bfa002c58900a6142402e80051b2a1544297818d1b4214140038511186e187c69a823119524dc439f87a51a22066c5fd85652376449a288d0b30a1201740028d95031a368428280071b32154418e858900a614448c782311a6914462978f510e7e1e9486583b51b421a44654841514de21bc5c385830a2217f42b245058b12014c50785431a22066c5fd8d35007a46ec0238efb1b4a1b346544007837201740028d950a5e16246cc85b51b3a15c40038c37076a340c7a84007800a36646ca85b51b3a15c4284805d031a36842978551063a16240218d110bc2066c5fd8d35237636942f58669187a1e943d1873f22e244544eb80070fe20d543ca918519521084666850518dd16d6002850900ba36540c68da10a5e15442c480531a22066c5fd8d35237615746d28f7f0cd233342b291550f290636688819b17f6068c69a400580ba014c0c683af076200144278dc6800b01740c683b100a6314c002805d031a16d42a883af0a12162432e874d07b234fc7a691bb034641843348dda831b063400286970d26174a3a6c5510b12014c63e8c610aba066c5ef8c632376068c7bf8c89190a316c3348e790f2916d602980f8831b179c8598543000a014c0c643f580b20f64628418d8d2a03e415b886d07b2322a002c05d0a1216240298005031a37645078c471a3e0fd46058dcb0aa214bc3ee873f1a861e940d191bb0f9215921fac19b1b9506362bf85e100ba001485981771bb20ebc1a4858900a62de45a983d90736320401e818d0a2605d415e82ab019a07520c6c3490b1242cc5a9839b00a6129c2568d431efe46ec22b8cd91bce10bc5c54005a1660f5c0028b79216601741a483d7000a16243a6817716ba)) (q (ReplayFast.packedGroup 6 0x4b2c92443259056168c2bf873f00260c94191883710661fec40c84d3097a0b3c1f786a110221f841cc87730a15208e062912290070dac71a47ff82a6209a24fc49f0d991d3e00181d08c3b0b5418c440f859243da194c2c51b5d09a625e933c803f0bec00cc2d114e1004e366840f065213bc192801f00320c8c240839b002613b4183826901a20532009c4ef00260c240aa457788ca187498b452588ca041411545238a3e11d427a451f859231ea28cc30513ad140e1f684f6881f004c184869309de055409b8a49096e146420985031032134441788330fee0b2423a84f50f221e6420786d91b5e0c4c40481f703ea08143fd8dd10ffd140e009830909de055409b8a491e961cfc25b8323103220bc40a881d09a20e8423a83ed09ea3bac6d58da70a06401a28cc81109de148a207d06f100620bc3c38832803b0c1c92d4013901a007428f8019002609ec142818e8027203417d801d24b6149428c801f0032004c7b882d305a2053c0bc811b1eea2b842bb80530fed007640684ef003200740a787f5081e120c27492011045103e406814f0a4a1d3c882840f207d1d3e40687f5003200743a785cd1047032c411405380a63f522bbc51f0aee0a142f285cd213d208e29288190ffe02cc75047b1a3da1e423a7c2fb21e21af427492cc8df303b49a5461d8df213ca292c74f04261ec42778519003e0064292873f10462034882814f02362b8430e840f0f2a120c98d8f3295c30c0413d8645192a4a0a411c7b10e9e203439f82fb106620641f7881108262b8492d85e7104615fc61c881c95c320cc10985190a4a20bc30e828b1fdd1d3e3a78809101a1604401474f8f621cfc406880310660bec3a7814f097a0c643fa8281105e11d499e4a7185020c623d8c7b11029160613985808e9b1d3442c4a6f9a5e0c62375c0030dd529263498f6494670b6c2d086a6945f0b6c8fe473f89921cfa516c46f00ea04c2291c4890a450ca692d8307065128ae09886f30e660c3a194c325003e0064194910509d2190c08c845694434c5c08290e483c306a405981e0942b168492649d78b9a07ba43fd073251d21de26f813507fe31b498b486f858a33f23e2c2e70f89213e1398ec28fe30b2467e47cb82ea090a3e4c60121091f16162924124f91efe0a787f48f670b246d7478b87da1e2a3d8c3ed10311ebe9988bee8f430bc49034795904604143fa476b8342063a3b1c2e717ad1d3e168880289e3438c278474d87da216a281c5030f1d1cfe193832324ad1c5626386ef89ca1402366c32506460e6429188108cbb138c22641f983f23e7a2ffc4e3089d17f67d08f470386395a2e9c53726b116d626385b189c614022c4c1bd1cd516061688f708aef1464009850925320b440bc457185ea0c6495c82d1106630b4401454d8afe177a29ac4c524e514462888325064e0ca4291849f09fa13fc1b38d8b1b1e12d2291c3250646462a288c3250646462c19184fd09fe35cc6b8907e8a1f13ac0aa450b88b213d2284c2d32531141616893568a07102c395449f89fa13fc6d48dad20fd104e19283232529103e23a846510fd0cc627f82bf8d26139483f41fd8072331a0fccfb9085e3c1a0c6c0d31cca3dd40de8fa882ef096c8da41338ae615dc0f740cd8a26146c2d840b781da22ca02ec061230d014e0cb8f8c806b42942638154804b012c00184af2509000e0018dac800b0e4c8ec4003804a0014029800307a206e49ae85490646162434b8695094e1a4c25684551ed6448489785610aae113402e8a3b149628cc5218035016e0f5c2e08d7b08be33aa02ec4a7000615240028455224212b49ae8561089a014c1e88f6b0d2e0c8c34a912f0aae01740668bb9026636e46a181a3008e378c2098cb68267000c2a4800508aa01741eb83db26c1033625384ad089a02dc1eb83db1a6235ec6c48c6b084e1e84664405d894e000c2a4800508aa4484256935d0ac2113402983d11ed61a5c1918695225e155c5d4805d016f36146f384231b71017601280030a92001422a91211ed64d742b0869706461a5489784a7095a113402983d10aae2ea401a869317622e841d585c30b1201740ec8185162a18dc6de845f2131017664c8ab103ea077459a827326bd00d66868d2708463452012c00500064d7402985490646009401a83971b6234ec0d180471b9e32bc2098db11afe1a5c34a84a7095a44bc2b08dcb1ba611341eb8423173d009600183930a0500160018005004a28546bf402580ba014c0018549004a011c2e18233000a4d742a583d103720c8c34b8695016e361c652852d1a1a066c74387a7225e1c546c281f9253a04940ec8c6b1992097c91540b7942a000a02ec003000a15242858bf6804b0014001935d0ac634c2002cc1700061a5c19186950a9244bc06693031a860014001858900a60f5c02e8ef914663dec01280f70bc1001600280531b8e372c50780b7187d033660b869700060c8c34a8549225e014c2e182331a5237540cd8deb00bb015400280b70ed614b48b6405187a2029486640359ea6000a003cdeb07ae363a002c0030afe014c1e882bd05560754029800307a202947b54003800a014c004806f0ac6000c03882b30572001c85c90b5073e10fc21e8cd304e204948818cae800f001428585470a52014c37381d90012001c00180711b5a42cc2c486910d26) (ReplayFast.packedGroup 6 0x310e2348a20988311b456a47d38ce21f4c1894c3f897a421261ec15d03e23d3a39cc6370e7130ee100928a986f0b9c5f8cc2d0fc71f8c36c932c8afb2fc4189449d8b1a12743608499094a4294153857c893b0a8c15790a5093a15f2619c85b21b530be3298bde985717343614c29856e07ba613c19b1c0d308e5a98398983b031c0f74c1785ee0b4418c4c1388be3d8a389c7130285303e0cf8ddc981b1a2426086c4981706cc77f4c098b723132603d06d21fd1f6e0f987da9807119427a45278a4e1afa5ffc4cf15a92fee202810d08a12fde329864d09592fc687a84f497d70b2490a4be78b72144241ec1ab10792f960d590b7107b423c41e81ce97bf13a435d4bdba1ca050a5ecc2d90d512ee627284c70d7e149c3604b8ba65643fa5c3c1051ca52e0e0eb839896db097c64c41c7838e072c1604b6b8d5212642f986be8133070404c47df8a36147428987de96d30f4497183ca96c7165425645278ab242942b9852696bb19145fc4b538ae6156c2564b0188fe19f256ac4b909e929c616491e920e61eca32dc6611d06196a022c04501ee0d1c2a286ac94df15d404683a88027004c8384a5d80264ba2524c01319b5290600992d69473004c89a4a3780264aca512c0132569025e009809693af004c89c48738026321a063c013018d21b60098cd490c7004c6614861802633ca376c0130dd921760098d7490b7004c64147b780261eda2f9c0130be521660098c0c856f004c15b425580260952411c01324511f7e0098c5c8f77004c62b463f802618fa3d1c01324e91e5e00992708e37004c93f46e3802649ba355c013243d18ce00991328c13004c897456b80261aaa293c01321d112b600985268043004c010441185a229ba206c4e90c861aea1a7c34f1d460f64814434f87ae0f6c74d432380c6472a159c4bd09a60c8a131c4c10fbd055e01f83408067000c0198ce5184e070c68e40dda54e1cc205acf490e6101760f685da8067000c02e803319ed01760df81bd188500ce0e08c228053375485c8d8f063a352c0018d0102ae129c34984ad0a6200a46e1837500ba37ac0198df5089a108c3368b6d16d22164512834f04fa16ec3198b008067352c0018d01006606648dd8c16806701746f590b91b1e00a46e18d4b0c120dd42a880031a0214c433386770ad637c43d287a32192445401980b5230a32f46708c8b01ba098c032811f084246ec5ec8c1680bb42e46c780291b860dd42a88d4b0006340434a84a70d2612b42ae805d0f7609848dd86770cca305c6f8842103322f648aa879680bb004c34a86972172363c0148dc3225e0dd46a584a70d2212b46fa844d084619b45b58b690cfa185c2fd854515aa2d8c6b9840d08221c6c65e820100ba2c0413e8a248053352c01486790c1100a61598c1710b242e46c783790aa2000c680913d06f2000c680805500521b8a159c8591a960af4159885b00be068412f91491932208c8a2485b9bea42e46c784a7095a338422b842f2172363c6a581a100c22894042836b007e35ca42cc0031a02065c694405d9a52064c0018d01032a017460b485780260bf41029079019204ec994918d03060082429c2fb22ad213e15a82a704791d0e0cb81bd0e851f563ea8f749087004c04e92e4816f02dc454483f907e28e42328a36907f11b42308a40907b004c2a182b69077004452e483787e20fb45ae483383ee0c4a415c09520d243fa413c62d23c91dc631692268eaf1dc43ab481da0d64c5a40ac6d90f65103e17384d3097a103a408c0c5060642da406c4bd05921ffe63d84f48fef0b9c96d47f585e21e562e092068e9f0c0c8de474d858e0c3a39fc4e50d751c1618086c08027004c41546d385ea1b4a30ec2fb0c3913c627891d08da709cc77e46cd85e62f722b8c285034914d616a920c8a230bec35e4325838606f47d6401380261792191c6d30d410afe15e874e8027144441583230026209c29a85a3098a15fc01182bf064a1cfc2dc880d106620dc3fa926505ce138435a87e920de1a84260881c86470c8c288c0130ffd0c8e191880c86631a2443b43258026054441343238646004c41381510d9a16e4288881108f220dc17383250fda1c0417387f509c21e540a14325a4921ad426c88428647004c4138325102a0c8c36683af00460cc2191c6cd064635c4198449f832e3fa2192c013093e209a009c74d00260c942dc88730ae24c1c3824571864a21cc3a680130b7215c2382c32510e61d3400984d30b72313427b82f305e21fdc382883b10a620660628fdc8e9b0c9440c883d13ae004c2dc814f0e9a21cc9894819864a206441ec83d10da0fc4431483d87da0fbc430481980260c942dc89d710320bcc4399206903320fc1f6883c9013329c98b48039faa3f0c1b58fc88ff73eac7cb836b1f39004e4158013106d1fde17382ed10ad1c1634585b90f1e1e443f2875d0d6a1ac414d82e710b2217442d83a10e0a0f8a3dfc2d1109d15c63df8c4c8827134c35843c785da3132192c82b0e7e20ac009883709a60c942dc8833097a313427b829105ce0bb43c8880d101241bc34f881d263609ec2b843279c46200c713432590560c9c191873f064a0f1c3da87fb096e20ac009883709a620cc2dc881907de204420987f7149220344eb92070f7f0bcc3df4a4985ce07dc35a8b9320f9275e22c8cb8905f))) (q (q (ReplayFast.packedGroup 6 0x12f462e878688df0c8418f87ff05360a7472442518d1e094222ac4ed1909106633d86a886370c6c1b0c14510490c6e23784d90842051418d831d097211dc1b08d571a9a12041ca841917d90d862378477097213642108145063a11542408d7906c210645fe445588de11dc25c84d9063a115420cc4f506360c8418e878f0f221d7c3b78433024a106222ac4551af20e5c5f9445587220e4c5fe436180c60d8422a4477897213643458321063e3922237c46f028a0c8418e831f104a20d43f984cf08ee2ffc313878f191a1d743af85b9086603ec37280ab07d2205a23bc321063a328c3bb8bfe87cb03b41f2446f828a0c8418f813509b60414697877f0ef61c0c0a1829d0f0212e44124145828a054c4054467a4920f6c3d44431a5e210721f2c605083905163b681510fe6205c0a283e509be11dc4148d55098a0c6c40d84311aba167c16c86a5100217ec076841d26961dd440386d9220a4a2441a443187ca206c69b8830828b051440943e5905a051440983e5098a30342d88d5487cb051421883e5098a217c2378870886316c41f28430882f178c30687ba828b20a40a8841709ca480441c84670ff20f9438a850109361db4418814508de34dc416840d0c861724228844d00da43020a2c85510ea0514420476d87ca203a233c3e502a2119c218c43110ca118443444678ff2105c38a87f30ef22112218c46f08ce21f20a2c3eb0289105e0a8841710360f94237880e882f206c41a8431097e0c8418d868b063e1fcc09a84e10e561db420b85fb08321b1437d82e70ff234ec0818d3101da201c400864b10f709dc3404431905a34dc41a87f90fe610c441847f98ff211640a88d550fe520e617182e5107121164408d5110891fe6414847b10f6206c41a84e3220a480440387fd105a0b845388831241605443fc87f3058e07cc185872f20d643fc40b4d5b867e4b7c2a286a490f730346ad847b09c204d4173868b06420c7c414881b097e21ec39588310e5e482c18782c70ff1356e22c8d559aa220823abc3b70eae105a6a8c4db1a5e43b498b4145816605126a4c30517710f961f28c0d82a21fca43cc2932219125e1028dc887cb125c43c87151819051618e831f09be0f940a24c0d981a20d26a3c59f0bcd34c65ee8820981b21e424b8431898e140427181530862443c410880b10de2002218c8210d1610c441644979062125c3bcc8211036136c09a8321063e11846068778892f21e42718501096e126c41884971a8e04d440d887b905a11c4698449789c620c43448879026a0c8418f8d4910f6125c3819101100e192c22880fb231220d26a4c4e310621a2443c925b0c860b7c22880fb1a76351e26f88169a7704d4190831f092e1c0c0a14431863a11a42188d3a9a87305469fc72f18c134ee09a8321063e136c23486c50ef31de4697487b89be138443d4d3786360c8430084c1224a1d1a218c4310efa4cba43cc47908b2208426d8d2f0efe1c0c98b88791a6e20d42b5880a9a6f136c697877f0e061b3243cc47910f2208426d881b026a0c8418f8c0d106121e623c8d3709be136c43c4d378ef2116469788209a6b0c045dc4d3186360c8418f86890c02478c3c04d2f86420c740828432883f0b44898441d883a123420f4d2d825a45fc3384d298bf641bc62b4d2788ea2cda691c4752615347e68f901106da40c268fc38506f23ff22d8c47b0b61289e83587e5144d124e0d585190e76033c320863b10460752218c48d091618b4218426388da30b413187e109261dcc62046ad898e1ab2192ce67064934762e08c4c9a33168c84e4c8585f60b542648c849a2b162c8a44d11884e108c7874d0d8362024a684cf0f1e2e108c7894d0591f603b449e4537833e14da681c53f0aea12b2680c19702c133de0e3817484db09b43544cf38afe3482675c4c924a5339627190b4980f301c86b4cdba20241b48314cd9856212a43604cd5810e00ba669c4e308f62fd2666c4bd23f630b2664c2d71d0508b600492f68317062c11686ba998f17942b985e6998b05ac5244cc384d609941604cbd8416493a023c19d008d174e2a48046848f174c0df82468f9f130c1d084968e0f12f430187cf0f0d162e008800d023d14de01e878482bf0ecc29b815f0e0e162a65cc1390d564ca265bc1d31967170c1e5405380a63dd25f2c2fd0356060c34882db17ca1aac09c91dc97cb0b6c34882fd03564ca486c8be4995f3b4c0928e14864b0c9472c424f858a093a0e3c003038d304e1758c128ee3134c3b84ca9826e3742223c003088d2fee2758bfa994f0b4c8cb4c2b860a30aa30dc3710c352186157886094df0efc53742bf85560afa652c2fd23691a3e149868e993f0b148e64c99858a49ea42ec27710b932569ae8f84843f000c10f46c785d61b1a430c2bd10c1322e2748bf70d7d32262748c8785aa0bec642420d841a17e2642c52721e1320e17d925a99030a4c6d74c7f85b616ac8fb4c7d814a358263cc691253d31d618282c0944f1ea40ee9248805f00bc513911298df080410d4beb897a2faa636d24b0a0131ae122867b0479319e2728bf498c713949004c6185924a3a62ed0a1257d2fc65f882992515316e26a910098af12f46cf4c5388ea49b2628c4690c6219c2609c1031825313e7198f35024a3bc2235c46b15a9312e26a8475097a13d2623c4b92679) (ReplayFast.packedGroup 6 0x366c7ee85b91ca513ce882806683bf249c470899f003a12ec2758931125624a449b846d09a20e8434582f10b8213cc3c787910f261f943ae86f30d6e0f9c1f1862701560d240ef88f901e603b409680fb1fda115c22982a307fa126c20c8c970d89267e4cf88e09a3b391c49b499f933e12ec4948d1d126d267e4cf89288c330b6430c86a6933f28244cf91070b72189c25d84d109e61e3c3ae872107ce02ac37280fb220a094c4874d1d85e234723edc5990c791cb616387da8e2335cc0e9431d85920c720efc84d1afa18542bf85990b1a231c31e81a90cfe19f4141847d115624940f8832d03be483c39687109ca702ac1f34e47921e24cc6afc47509e3134c2784b3b897a357a57dcb3716762bec693926c99e733cc8ac4e399caa185c2564e1da03e410c1b590029c3749946ca8a549c2b06647a74df5807e0d1a6f8c0fb0ff137b60cd81951f0537ae2e28dda9bcf168c2f34de386720e6a618cfb1209a39a4618904887cf13441f34ddf8a7e09126edc2fb19152e1623a846d17092a6e8808a9a943b49b450e4dd98bae212c92c4dd5a4d61a9a5ccc4751731374e03290bc843f087c0e74dd1893245726bcd16b1af1373e2748d9a8807100c34647878f0e23c26bccd790ba91e1e479878711b9194632884ac841b100c106444fa342113a6e5c1d51b3a16b265ec10f19790836328820c9b9311b44b64dc79b8a1a1a6c0cd811f6d37161cc839d007e3dda6dec5131e8936ee2368b649b730bdc0d582d3213a367409985ac81bf04e406f4db3a33a074a6d8c5e5198e176a6d2c63d0d09368624d884923ea11326cec1d50a86073a2cbd2910b2d366625e84bb155536561668934871b0e341c08e1c9b2718044994d8f816635da6c6c3991b1700fc1ce4d8989d248026b6c1af1ad9211e16b8846973711d45cd4ba785ce0b844e64b11974e2e8c8e88b1095670b9c1718ab29b0f132452e4bdf97be41ec2264d85897224aa6c0cecb082a3e626bfc5c1125132de1bb803f231505961648990814f029c0b28cb693ab11b44ea4d7b8272442a6b7c4030b2d27c623689f0813f35bc04f80209af306bc0ea4c758d2606ac63a4d7789aa499a360c84b0d81045e08b810f004135d60b190669ae70c1c2c8859d191535c60fa8312892f09dc24b4849893621222d4c2751df9165e2d48597095935be6b78020844b000c1124d1f9fc23c640948e1a84c703b413143279a3e0c9a6b7c63323a935ae00d84052355359e2d38620979711d42368bca9aab12e46aa4d6388ea11b45d14d61841631e26afc2c92619355e25c84bb13bd355625d8b8899c717346714d51875247c23e8c62f0fa247426a6c85b0e7534ee2f985c90a212f3e69e878e976f4b3c5db8bce9a6f181433a4d318b4228cc6ac8416886311c40768430893b173424e920109321cec320863b1a5e1e5c8ff4d2f8be64cca651c46d21ed321e162890298ef35648838a090c7621ca62ec0ed025930be07290c696c7169c5b14c1da59e120c7dd464984fa18543244c0d82fe17341828c770d7a18ec41146cf8d9e23aa133c2670bee45925fec339079528de26a8a3697e712f427b90a1245d2fb64bc92eb12f928de26889e8809b0ce4026425185ca040c09f86fd20d61c9439782508cb70b5c32d49fb89824ada26ec4dd22b1220617382e513f51b3e4be809512b905160a286ce80170514005487d828a45c23c1c1450f0521d60d68a3890e311fc343486985a64a0a432d1011625217e2608607254521568808918908b0c0c09b85a305ae06ac62c87b919760afc05387bb01923072420c4c5107311fc377455f8732157c64e469ba0de17ec34d4835819241e408f483188ea2eaa383c4750e0d196e65d865a8f3b20c44bc4583828a0b3c3c787910fca41bc92486b326461a842f585530a66160c3ce48318f0e240a3d8c4bd0f62312a416c7e51b2520a68f4909323a12096320873e8daf134c1f683a121fe02cc2e086d6901f4abc88040e381c6203a410c5c122b1206e17382c7012a07cc8324817897a204e1598cf3240d11ae8f490a108d5203e035811e90170fb42e09306900f0b940f992f521fd200630a93408ffb06ac17e907919760afc0c2882286c7157c1b147f98cae1b4a3f9c85b02411f8e2cc933e86c742d41b180690dc91e2e887884d05b2185424d84990b3216345b585f3055a17e435d85c90f2d18f6323863d09591e061398c168ef30b5435447778b8a12721b0c4eb0f4605320a2c14506c11dd60d781ad23551db63f192b68d1f1a1451b85e6828b0514236881a88df43d43d9443da2b233cc6244431858a1814218830e87d31724617432189a21e2a18fc3070cae371218ed22f03e64aea18dc5c9081905160a288250eda0514412831b09a61a2c190831f07d20c740a7880a87d30514412831b09a611ba18ec68f0fe50c6e18d8821028a2094190831d063e20d427483e90fe604d426a877510160bec3bb86bf1c92363421e8dc08eef051441284b7097a321c4184775906a0fa43f9831b104213a441492010ffa205c0a28825016643443b6c4b910350fa640b8145104a13441f48c4110350fa618d8821060e051441284d1063a0c7c3c7875d258216e41f480ab0dca2824220844b205502f606080bd00411a3e09a8e4886370c6c40d446f86420c7c27a846f0f1e0a5c14a872a88ef)) (q (ReplayFast.packedGroup 6 0x34ee903924905e2222267bc4f90f1e41ac4b3832f11e92af60a78abd08ea053c67b4abf8fca34ea4d7c9af157d34ee04a8a2713d52af625d831509ee1e3c8358abc9a03258447785c113152af65008baf21fe2af267fc4d107cd33de27c878f0fca41ac47789af17ff02544b049af940643fc5d84411954a104487f8095140510464d7933d153108a608a84e905f61afc32690f10ab22e9c27482fb0d7e193464484a121e2156464182d50d2237648b585150af64cfc31082c1044e08a41118410974f1e5c2f34b6d96c633fc99f4b59829e04523e8c2ed0fa1202e25d880a8f9f1a243e745038a8633da1f3c4bb0a0508de1f683e6844b08dc1124b578a3634ea400c2811001116e22d8bfe87cb11c41f245318a62340220fc2f5083d1ce6176873896ab0b146ca4b4f85ca2e9a56cc2db215d2b160d08b6c8e270b943894739820e1ce242bc2d710ad15de26d8576956711b49924aa1a65a2b643d98ac493630b8c17382e51361277e16387fe83bf0b8448e411593be252c4ef81df022a0fbc2688aa115662d544e890ff20d61e3c5a74b559542134400e8b59012a1fb43b98b4f98822d3a559cd9913be04540ef83ef15420b8c26884ef16aa148c5ab8ab302a9148e25e852293bf077c1f8811507da24ea3c6c46d09721e323cac9a91aae277c3ca89e697372ab45cd80b32551205e3bb88169caf16e48ac4cf399e61db2645c2e515c52de61f684bb1ac6135427a87990db231844b24add88da256a552c9eb162a2e84410c46d2679045608a80d8902f0b6473286e309361a9c2cc879717ee33ba08acadd022a3664552801d1cf220845be8b7f16f2205c2368b76904300742688aab11ca20844ac4aab8592255a552cadd022a36645528b7b15462df4171908716ed2a9656e81151b321344645829105c62aa4555846b1549322e4ca84d112ae148c4aa4ae388ea1ffa56ec1151b32322c4a5801d1cf211f44a98e5725da134456e82c50ffe11b44a64add95ba2a3c571879588da1e52645c11512962ace6cc895319162acc73cc2e305ce2ab2559c8e512aa25642e092ed1ccd045608a81df1b322acc73c48178592205a559c3ed12c20074559896512ce0b24269843c9cf304540ef8d9907da25944b188e705c6421c4ad4115822a077c6cc83ed003a2acc23e84bb12c2395c4b384d312b623fc595c46d0f1b0b143ff411583be366459583ed156612ec59289671ac62fbc3cc86d9265a258c5f787990db249b418988e711fe24540fa81f3022a22c43c688cc9657077c6458b2587da2582591cb2516560fbc5914b2587e20fb45924e6b85de02cc23a92a89ccf11d49034e6585b21b8c3544e578c2a3954426867d0c8e1e5a6ccc1df12520fb44934c8b860e1ddc64585990bcd363e87f8bb29aeb0b148ac4d2d932222fc46d8923121a367c0b18283040a0b5c7444675917e236c32489228a9f213c2fd80e91a590cbe87f88a2806f0b2c30280ed07ca19c433a821d0262491c01b832f065a153c21d478d8b4208146ba816304ea0abc0d7878d04e219643714c7ba20a2c2259dc7990db2446a3acc2e30eb1267e0d681af0751077e0ef80d88b530bbc6c7454788da11d44b741df8b52151c0ef899f1556366455184d109ee1e443cc906f0db21ecc5498aa50e8e098c5548497151d267e2d4854703be267c268894a933f265417184f70f321b6496d89568eb307cc2c38bea8b53077c2a385a88d6f11b49a945a98b521adc3ac88e709761344281879120de1fde479922f11811d663ac896512ce23340f98b3a8eb30b8c93284bb09a2202c87c81f311b51ade2d486b711ce12ec26885030f321b6447987f711e91ade25d82e30d6e25944b382c91676134c72981f509ee258c45887910f3241bc36c92b71b3e4cb42bf85fb0eb223fa35bc2e30976134440585030f221e6483786d91ae24cb44c888bf121a0b2495b8d9f1ca615fc2fd8759131d16a62d48c7b11ce12ec26885030f1e1e643ae86d90d6e267a63dd26505c631ec729801d12c531ee17184bb09a231ec28145a98b52239c00e82e312ca258c1648e5388ea4cd2691c7b3123916a625d84d10a061e3c3ae86b70f321b642d4899f91e61ecc46f45a98976134428187990db20b8c9968d9b1ae20c3c164890b117a26246b98d688a8f151c0ef85a911ca252c4ac85c125da4c1a2d4c54703be16a425d899f11ce134428187990db2230447a8d21858e49f24cfc4bb133e23344b382c703e64c324cfc2e30976134440585030f321b6446d81f321dd16a625d854703be267c55988e712c2259c26992d509ee189c3cc86d9265a23fc6be89631ac6348c27881f5122a22c417f81150b51267e25d854703be394c4cf85a111ea3484983499f8b4212ec26885030f321b64171880b265a267c6be890c933f0b8c996898f121a348c0fa88bf1ad2058c050809b17c2267a729c8ef0976202c4c545478a8e0c1c00e8e6512c1151e72b8307003a077c2a38e531ccb1ddc8828c8b0b32186472cc2891fb1394e5538e5312a9151e2a389529caf12ec26885030f1e1d7435b80669ca7348c597c1f311a91c4646f832911b9151e6cd83070eee1c4451985471915077e494892703be2382279d31d1269077e26881df165e13cc281878f0fca025449b4e47926a24cc92888f89b370c1c050809b133f033c1b046b789d6) (q (ReplayFast.packedGroup 6 0x2652411cb9d142a29da3cac11504521a6c3578795135213a487885c91bd6179c28b8599104629d24d4c9e705de2e6a3cacb7f152a29b2357c9a9029e0bc435789e5257229344158794949b27745bb8b0908da311a4f2cb7d105627924d4c14f135212dc526882b13ca28544d24a4d96fa285453649a985e2252c4158a5e8d3708a408a84bd0d362a8c52684d114a22ab46418aa9220a053c23a8a93267a26a2528ca5110d2053c54989a9151f040c6ab8d4094a312f4554847509ea49b43c78791152641ac3f2906f14a24624359925101f6189c3698a8e8d370454114869b1536320c4ac4a9b822a053c34d811504522a6c4f389a5152b13a454a90f095371a6c25e811504520bbc5358b9b09d243c46f585e70b3a232a535cb7b16fe11d499e8c7a8d3704540a7869a93e72dec6298b088d370bc426986af097a045411489f314d611f42f285e71b6216e42bf86470d6a19f434d87e894d70bc453589dd13a217041f78c4c94d720ac5a68a6d08e621a499e8b0893e70bc425e89f313ba297e4f189f78b82399a4f9c2f1097a20ac5bd847501ea312c94b822b16121e4431380fb20de1b4c9288ada8dcf09ec342422984521b9c1f688e6845308a459286e684531b9c114811514d60fb44b289f3029e297c4fb8a9187da22541f684bb09aa13d43c8906f24a2259c47f933d0b0224524f9c9f314bf11d44fbc3ed12c527ce1f684bb09a613d43c8906f0f1e1f944b191d124a22a4494b862725ce03ec48a86d311fd26be23a88d689e3235c27888c48fb7134426989ee8dcf1b9c3ed8c09022920de1028d3d11e91b9e3ed88ef0976135427b878f20d61f6c41b811505de43fc6bb814301f627cc64185d7220226bc0948b1508fa09ec37380831c16077470c46e78dce460a4f9c9af0976135427b878f20d643fc6b149d3897627cc91789d2935f1f6c4d78b0693e74cf458b49d3a67a297a4d7d10509aa12ec27b878f20d643fc4d747db906e08a408a89d30fb629424e9c115045220dc3ed84bb13a6320c23e903f157a053c23689f693a7045411488370fb6274c0a789f293a70454114883713a61f6c27c879120de17940a788a317622a565b18dea93a704541148837029e13e43c787e5012a22543edc4bb09aa13dc3c787e50fb6274c64185e50b72492447a49d393a61f6c25d84d509ee1e3c8358a95153a441454d4a9d88ea2b0254ac9d30fb612ec26a84f70f1e41ac54a8a9b89aa11d454d4a958f1e1f94359862720d6462407d86d316b1274e4e987db152a23d48828b5e952b1f6c5af84bb09aa13dc3c787e50d66189c835918901f61f6c3c886d317691f6e25d84d509ee1e3c83590ff0fb6358c535cc83144f36c42ae85e48fb71f6c4e9c47d207d1f6e25d89d3220a1f6a4e9c9d309762c1c26a84f70f1e41ac87f87910f7e41bc55249d389762af241bc115045220dc4e98a2714a3053c4444a27990612ec26a84f70f1e1e44835906f144e2b0c917910114a221a454e4a278976135427b878f13b641ac31a88de93b70bd413d9283054a34f24e9c115106e12ec5138c8314d6274c0a7847313b5274e6418a6b05e231342e0814f08e6274a535c45905de35dc0598a6b08e62d82513c115106e289c6418a95029e228a513c4f90f1e41ac87f8115106e320c5134c09829e2272535c4d305e229ac27b86270f1e41ac8c490b925f52ed683783b6976716746584bb1914248bc4434b638b3a179a513c96709f21e3c5138fb096bf12ec4ea4b598f2241bc3c34b53a67a248a583c4bb0fb52a965d98aeb24a22ed254ac14f09f21e3c3f289ec94b348bc4b1925114b12a460a789ed812a22524ead33d11bd26be5a98966906f2d9c4d747db89f21e3c83590ff0c674cf448a45dd80fa03521dbc4bb0f0d08a608a82d5106e27b4114845925060edc6da441185aa18544268d7d00320a041568cec876f0a142f38cc70fb61a12197c47313a908a608a89ed106e104411484bb065e0fc416a814f25060edc4ed933d160d0ede0a791f315490cbe4f68115106e104411484f90f1e41ac0a783b7065e0b54941814f09f21e3c3f2906b012a225431a8914876f23d416a9283029e13e43c887550f1e1f9483584bb11ce34ec54a83a10b7217742bf83b70c660cb431a8a9093db10445ac89ed07e20fb423a8b5e96b30454208822916b20fc41f688e31292053c25d84ef09a613d43c784891f76289c4e94b59882226be2778489207d20de208883708e636ea41bc411106e13e43c7906b022a08a40a789af16a623ba4d5c89d134f4cf448e4633934e0cb44d5416f8d562d8c0ea81d3035e18cc0b784ac889f113c2264b5389f21e3c3f28bfe865f0cbc4b34abf88da2f1a55ec2f1156330242f24411845204542088b5308fa2af41f68bb115622e84269846d15aa1e3c0a78abf1f752d4e25d822908220fb459289671ac6239c1788aa59aae481a502c5a10bcd1046114811513da11f45ac8abd140a4ae425d84d309ee1e3c3f2906b154a2a542368410952b26ac31a8a94954b134c27b878f0fca02545524abd8bce17942cc909b18462d4c6c58346940b12ec4b384d109ee1e3c83589ae93db08a408a84bb029e2af47d88cf708da11d418a84f70f1e41ac5028ab70fca025451389ec940b2b046c78a0499ef04540a78229097613e43c787e519ee34ec6abc5b90bc9) (ReplayFast.packedGroup 6 0x3fb408681130d56448c84180fb08dd1f4611484f10e9b053c498416f85b6425c0b744f18452045418180c51fda044c08680fb029e3f7427887d10fde1d341f68967097623341638a6315ba4d4a531c229022a03147ee89148e9b1fbc08a8229018a3f740a783031fda03ec086811309e21f443a688db058e248c170830f0e6e4bcc968474d81f612ec26982e709ee1e3c3cc87210db2298c3a688c494c70b9c126829324f91fbe3f783ed0452053c49447ef822a08a40a78937029e03147ee84bb1536243a3e8c0c5060612ec0d58d31216e1aac89185b921061f4423783f189a60b9c98386b507e21fbc06a86d901062a82237c9231932259c57b84d108de0f9a3e8c4bb126e1f445918815810603523e8c3c7121d13c61148115060603147f68113021a3f7425d881514c62b6c27883ed0fa2259c16384bb1516258a3e8c303018a3fb407d8fdd14fa29fc14988c50fa2235a278c4bb09e20b1c53282c70976134c99d44f191b6235c23a84f094c71aac56c48158452045418180c51fda044c0868fdd09762b6c40a83ed14c649944b189671517134c1738ae294fb29fc26982e715c629f2531c3ed07e2031418181ab0d56448c06a80831275205625d8b0724ca20545318a65931e394c170892294c7134c1738bf31ca6263240ac815151a29941708e52902b134c17384f71ca61e64545881514c52c1e0a780c5060606ac3558afba246420c72c4adb845204540a780c51fba12ec56d84bb1a392b6e1f68afa958709fc8cb4ac1a0d6462407d8d44957b0bf489849eb8b96179236ec3ed13d5002e00586dc956302fc0618020806f03b401b8101025908a611480d8955b0b1c4614aa9918a48bc4904aa784ee215a552c2c911412a3e26a84bb09ea0f9c27b8b791a4d28b634882fd03560b6c56c8be50142026c061802101be32f24f8c46d13cb11d45e4431589aa2792114c315190608a408a8a8f154a228c55282f709a6228429a801901e6225c4f88885111611b407687931de21bcc23e8a2d112127c625d89f109e92a9626a84bb13124ae45528dc909e92a9626a8a4c951f0c541148115151e2a7628282f71142222c16a8d310a6a221c0798897110a46bc076815d1d8d2a3e18a8c83045212ec547899125724bcc5a94a8f862a08a425d8a8f25722a74551c2f309760fb45584a9d922a20844ad4a8f953a2a3c4904a9d89aa276c3c783e712c929363c7906b2202247218ac315113a0c5425d8a4d153a261c23a89a6953b44144c54a4d89aa0c5408a82f7153a29343c787910f2641ac37986d5220224743f286b30c4e41ac8c4810101f61dbc38c86d3130e11d40d588d5120e00dc4b64a4d89aa12ec27a83e708ea2eba18ac1151b1208a425d83151146227c450847524da0b5444687bf152a47bc4458887110a46bc0ae824b1ee90c5608a8d89045212ec18a898f132211d416a8b530f7e2a548f7890d11b622fc8d7815d149a3dd218ac4d509760c5408a82f70f1e4a340f385e4952b2f940678ad8862b13d41f38c4108ea2e8a114c229062a045444e8c8309aa2a8c54a906b2202247413d91db13152a563ec8a949547320c17b81ab13162a7626a928d0f1e0f9c4b04229862a04546418a930452228c44384d317e6092e1f688948453320c25d84d5153a13d41f3896705ee116411488cd122a48bc167824a953b1e3c3c8906b20de440491788c513b6236a549c4bb10d22a4c4518895111a0fb454dcd57078d2a4e17b81ab10d21354549878f07ce259c5478914952741ac946910112450c5608a83151526261a54ad22f11a92a4e44e847509764cf45498c1704e62472549ca930f2241bc928890695231efc4464315822a362408a831508ea2a4423a86990976297c269926d09ea1e3c3c8906f245e494444388c5118609cc8ed4a9189762a443c7879120de494453588a3111649b460b8273111929ae0d582f7251a2d4c3c0890c862b045418a898f14d6258a549c475097613d462584d113d52a4625d84f509f2134c5484a77a51a46da535c4d307da2fcc46b4315862a0bdc53583e712c529ae0d5878f131e4a3444f432192c20c8446a4a5f9322259c19088da94a313a417d86bf0ca619345d34a4d87da259a4f3c47d0451279623686f8935323f437c89128c8f185472a884d05021e5c323867e904707c48a0479585e21a2c96446e782ba3af234dc4d109f70b3c23542298c961b9a08ac69b04522a9c3ca869b0452045427d84b7097a2e546448b9689f71e5434d8229022a13ec6418b9689f70454114869b0f2a13ec0a7889289f70bbc09e8823016635dc954847509f5208e5bf910514991e5634d82290f2a2a9a340c27b2506192c34082c31a251a6e11488e50d36045411487951046320c5ce814f2572279c5878d5510422e22411c11504521e544d4814f104526a625b89e512b1208e08a82290d361e5441189a909d243c46f5889305de02cc2f392a90b322e62411cb7f16fa208c25b8c888f2b08a408a814f129620ac449469b8452239434d82cf022a08a43ca8a5f190629440a789e694a3320c5288b7e94bf04540a787950d360b3c25e82291046224c528c4bd21fe43142f3482394d627723cac69b059e08a425e894b012a1fa4357d06f04321a8234dc22911ca1a6c08a82290d5e208c0a7879519062e745028a76904712dc41189e59912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23bc55389868d6f16846be84bb08ca2fbc3cc86d90ec618b431386b70d9e22ec6b888f08daf12ec4bb84ef1afa16845db876317de189c3cc86d90d9e1adc45a8d7111d51b3e348907910ae12846cb46b782c609d46b4884717c202848848efc8ce721d405c4639806e03bc25d867308ca13e425d8bef0f321b6417392070b7218e4173830f059223cc40888a08c7312ec405863912c919ce26986730e6e1dcc35ac3e718822e7a340cc4112d119ce1738671861e0b244bd45f9806e03bc2fc86710ce6241c25d846505ce481c34084bb08ca2fbc3cc86d905ce2ab418746818b723b12339c9030ce34a2426987370ee60f9c17384bb058a1ffc2368465173d17e601b80ef0bf212ec2328bef0f321b64944890b0976119431cc2e7267117e64bb84bb190e134c48182e722b225ec2dc854d0ed917b631b92228b07119491844f3952e44044d64037806e262c01b80ef1262053c4bb84bb09f22272251c06b106910f62fd8c5083bf48bc541925114b500de25d80ef03be00dc21e8b47126e24b423284f50f1e24a43ae87e50d1612ec1d083ed0bca16e435a841307c60a6c214872a887b03bc0a784bb15264c6421e846509ea1e3c3c887e520de128c34c92b9153a18e45a944a388ca160c52f443d913225f4551895c806f077c25d80ef006e2d1c5a28937125a24cc2f684f50c5a49b418180c50f1e1e443c9890f0fca41bc36a87890b7242dc3a7817b09e60ad41538185030619cc33885fb0bc21e5c21e8ced04be45bc0a684a30bf110f645588c711f20a3c91e815d1e8600b46134037829e12ec21e897d1146263c23292bf16a61e443c987190ede1bcc36a868111b61efc486803712e51a0695f878f16a62a545358477132110f698c84bb087a1a0423284f909ea227c3c7862d0fca355c3584681a63212ec44c897911a203d423a891909ea1e443c987bf0e321dbc37986d5120600dc4b4443d85ee12ec0d5843d08ca13e444f926d111a1e0454a888b08ee228221ec89912ba4a343c783e684e332ec3dd41df897603bc0ef8271029e24dc49688e108ca0bc46bf9206880324845f988c484e312ec98c85ed080209c423292b909ea1e3c3f2843d0c7313e4608888c8bdb24dc49684f9111d09c698c84bb0802119427a878f0f221f9483782710b0712ec60884f9114222349178869110d13e61798524880322644be88eb0dae25721f7d06b10c9077e25d80ef080211d41f7814f126e077c49643ef88020fbc23a931909ea1e3c3f284f9171e37bc44444f9a63213d43c787e50d9d10063f78400887b2d4c451440191e225e40b7889e83bf077c47043f1829e24da1f7c97d04e323d40b788a283bf18b494b416f85de149208ac4d1194503f61728cac81df05bc07e895281bf037c07740fd83be04540b780fd25da338c1f78d3104e203147ee892707ba25644a686b712250fbe08a81df19c605bc07e895909a6249c1738aab087a255a0efc16f03be254a1eec2c71195077e08a816f03be09c45f4895883bf04540b780fd03be09c40628fdd124e255448988cb058e0f1e8e88b9324f9077e08a81df15b228b4050809b07ba0fc20efc3c7022a05bc4ca8271060603147ee8fed13e6043408983ef03be24e21e3c115078e2b64050809b04e20f7618180c506c10f1e4ca8115035603f40b78271018a1d3c7ee85b9260e0f1c57c427181b203f607e816f12a503f608a8d8902de25640a7811507ba03f4282816f1126134c0b7815881fb0f74976811501fa0bdc0b792b9250609ec3258957054a09c44a580fb07de10044f389d088030bcc4ed822b0fb2116434043dd82de0f7408a8d8912b10f760a783dc87e305bc4aa889301ea244a1eec16f1296224c97682f301fa05bc4aa84751cce0f6c9544159929a11b44d440fd81fa04540b792ed1b12053c4ac84d309ee1e3c835889313b6295a07ed2ed022a05bc0a78d8912b2134c27b878f20d6298c0b781151b12053c4ac84d309ee1e4438c80fd05aa465c43587bf04f2232c4aa88fd115e0fc44a640fd829e134c4ca84f90f1e41ac53184d309f21e44837878f0fca41ac17b8995029e21ac34581d9084209244d28583112604d4179928d23121ea492486b3034e03f42df85bb07ba1b144ab85ed059e1a84394858502b221f43c187c7080247a431c486b89a60bdc0d58a05132a13e43c7928d14c2278a414c2cf105113e627b84f9097a2e622c1cb7d13ba2dec4358a6d097a160c6254a6393c6295e880891293c7278c6af89c0934b1e44837878f14ea2694539925123b609cc52b4a619a72224a114c44b087e19f20efc1ab0d562054891416f83be05bc114811517d22c920efc16f045200740ef47d194c224542688bf31241077e5318229022a03147ee87d102de29f454682c7130e077c7294a8d818a1b9407d8fdd11ae11d427c878f0f321c8436c88c505c229fe91f8dae94fb08a40b78115018a1b94089814f1fba0c0c0d58d9b15f5299660780d4815b02b40974a6384521f443a647ef829e24ca3e8c16f04522fa408a44f187fa1caa237c2cb040203b48f5416782ce06921f8c0ed0c0a491a0b7c229022a03147ee84f10fa205bc4c584bb11aa0b1c48e8dc926a505be18180c51fda044c0868fdd097606ac85b86ab224616e4841816f07e211ba0b7c55d1fda0434089816e88df03147ee81ab0606) (ReplayFast.packedGroup 6 0x1e4c379878f20d613bc082933d0282160c0978f35100a23dc05880af004e121c0758365001510a64bb84cf0976119427a82d50f261bcc8f791af113a119427781050b0604bc2418c1d016e06547be440182de22721f1c0ef006e077c4bb84cf09762274292846509ea1e3c14e933d026a1d74200896107420fb439587d10c8a09ec31285b907c610a47f8440181de00dc0ef897704cf12ec23284cf09ea099c3c8420b920603b44b441df8976077c267846509ea1e4c379820b0802047421e83ed094613ce446888b020e317444b44a3820a3cba21ec6331129100630e82d523de46bc21e83ed0946100427944a3910e2214251888a89e712ec0b788c111ba229c251c15d1ee910f625d889502de239c200c5cd0f3d082e25d84cf08ca13d43c8906f041610044e9889488030fb45d8933d0801082e277820b04f6191421bc62515c2157439d883b1a161a1433f848124be020c2b8420b8976133c23284f50f2241bc3c7875f20d6082c2e6873b0c4e10f45d88105028210dc1f0826f1e7910f652c8964841712ec267846509ea1e448378bb102de1e1a0efca3703be1ad43c7906b1132316c48c41df946e077c95c8777087a082c47585cd1a9a3dbc3f141df946e12ec0ef827b0c8a1cec47586850416142a0efc43d0f2241bc0ef897a887b12ec67f883109e9082e3c7906b0415099e8378989120e49444c3424b85d209320bbc1770496099c21e449385ae18544268d590b2a2daa21ec03701b20c1c09b869301de10f406284a30dc910f601b806701b1106e51987771412441c2ac86e286bf1a4c18280c903560b5c28c9209017e32e435587091481099e0a78267006e03bc08e835f04b212ec232891d020e4cf436e8f2e86bf00dc17d82d7063209fc6f24267806e03bc133814f006e03bc17d801917760d7c25d933d11310d7e25d8a971626271c1f685a8849705dc01b80ef049612ec496835f08ca243c99e888f10221734498435f925a24c425d84cf08ca13d43c8890f0f261b54837876f0bf20eb42d0835f15a210f451943ad96c61bb21afc4bb099e119427a879120de391a125c17704960d7c01b814f01de096425d846513550d7e01b80ef04cf09640a78a370dae1e3c83586ce84b306ac16982fb0d26173466c86bd0926099c63a424b82ee03bc01b824b06be302425d825886bf12ec16982fb1ee2053c12c83ad11422854519849921e21afc2e4835e875b053c25d825905f60eb444f85091bc90eb623b888a84b311940b789d48497053c51b86b50f1e41ac279820b92ba43fc44c4177841605dc077892d049600da0c0c20504ea0602125c93104961ddc77b87f3145d092e25d8465099e13d43c8876f040a0b5c06c824b02d608fc11e85fb01d2106c495416b82c605aa125c277126a24a4499892b07da0eb20b5c69305ae31c40d68301040a04dc695816d02d6216c51c8c8d01f21b920c0cc3503021b8a105c1770b0200da0bbc24b006e03bc0bb892d0976119426784f50f1e41ac10580ab018a0504447420b835614644984177849600dc07786a1029e00dc0d582d30d26082c5f2861d0186048c0bb420b8976119426784f50f1e41ac0d582d304b222740a080ab1b72060c3558cb9041631d2350c1ab05a625dc12cc6930b9a3dc49998cd904b1092e01b80ef04961a8412584ed21ba092c0a788f90976133c23284f50f221dbc49986a71255002e00580768d4f181495845a19c8e0b6c2d086a70bf64ac449546a1829e24b2125c4bb0d4217e4434824a8bf3223c0b788e084971db41258465113e227416984bb099e13d43c986d50f12228450a85a1146604846ea85ef0bf11e2623b83ad13711db625d816f11de0b4c7b8876d142a28cc8d281208edb12ec267846516b213d2350c639146e12ec27a83e7106221a459946398f1e41ac31c88988ceb0fb44ae463991d643fc4ae45f98c4e2db2124c4650ffd00de2fc8037097603bc124863912fa248c46d84cf08ca0b844ef463981de00dc2fc84bb049225f4267846509ea1e6436c88db0e5a23d4419817b117d153e26784650a9d092625d824912fa133c23284f50f1e1e6439086d912460b840838a7e8a9f2cec27a4249897618e4102897d099e119427a878f20d64c5c124854f0d22228c65488f48a9f12ec267846509ea1e3c835931704921e448378205114623d44c88ca905921a842bf82be849313d43cc86d90f261b54379820505ae09240dc8d710eda1a4445188bf0cea0bfc638816304ea30d42a7898e8edb13d43cc86d91ae20b8c3c8906f042606e44c88d2d0d6f148c4c74639897618e44be84cf08ca13d43c7906b262e23d445180c517ca24344c88bf112e518e625d82e312fa133c23284f50f321b64996890c8bf300dc35b86390bf212ec2328bef0f321b643b186370eda3484462476d897611945f787990db2348425d84650ec6189c3c4876d097611943b1862d11ad1e2625d846517de1e6436c926524f91db613b86150cfd1ade31c803701de1adc39b877309a61a0235bcd2111a1192623689688c7317e401b80ef0c72192435b84bb08ca1d8c3168637123a35f448f46b789761adc4bb46d787ce2ea2367c85511311ade2778d7d176e2fb43b146498c7217e401b80ef0dae1adc25d86d708ca2fbc3cc86d90ec618b434886cf097611943b1862d130e192445c46cf9ae2)) (q (ReplayFast.packedGroup 6 0x422218ac4f3091a4cf20acc03701de002c18a84cf02b2224a18acb0b13c22b7c18a8b808aef041c08289c08a9f1194449933d1225147e3bb8e6508ef144c28f40378a12002c23b80370a9e254c3bb9107141217242b8c64f10b61e5c30c454f8a1200dc6eb800b01de13bc5c2848301e63bc447e80ed129900de27780370f7e055201bc4770a12002c077894f112623f4437892712a600dc47292ed02dd147e2e48c3288ef002c4a9800b0a1203bc23b894f124e2654057878f20d64c5c4498957099e375c4aa852305c605dc472451988ea15f223bc14f01de002c4a7847704e60b444ca8893232e05bc4724477932a03bc0058509129e224c0b788e512a611dc2e6862512a9142e0a789e08977119426982ed0c6e12ec2468bd68a13002c243895289e70bac3188be28977304408385ec89271b649444487a5da121c00580ef0926253c4ac8465015e0b9c3b187990c5a18dc36c895512264cb414e88fc89272aac4a78959099e119417387fe890f002c2498486894706c40104493829e249a23bc95708ee23f2243c43d00164bb4057878f20d6224c3668958887b03bc005894e885320845c04411820e37321f6c2c5061506de02093208163441c2e28be914120c1c09b86930bde17dc51982c1036e324c05843e785a63dc21f1c7770b9a35342cc85de806f0b549008499006d0ede08386371b990c8613e85e50bce331c2cc863f0cfe183412a429d8c2a213413b85990b1a0a6e31f867e852f1bc462e4295a572141430a8281100210447b58687090242c494a42678c0e4ac211fc2d7026e0bfc13b8205243a090411f8d2b1a4a089431f867283031c043f6913e82832e1c4b940af899e300a01bc7771a9a1664852400b806e02bc0a0800b097603bc0c082c70852375c13384cf08ca13d43cc86d90e5a36bc1db891c84cf257448c84d126a20f9a0c0c4bb11a2233426783ed07ce15dc3c78799110e1c8436c8dd71412231431382e1020e42446d740af815e0504005803701de06041f184bb099e119427a87910ede1e6436c82950e5a0b1c6d78267130e258457183a105360a7436283ff12d9099e3bb8be9220e282447888df0b92193c42d87970c32099c46e42958976133c23284f50f1e41ac98b8887119a0e8414a88c117d2235214ac4cf08ca13d43cc86d90f220c8414b82950d8a0ffc4674181897625e4468895d08ea0b1c26887ff03020b8c17088eb123205dc4bb43b797d2375c46f432185c61cb457188d6830322644bc84d5191502be0a0800b24ca00dc25d80ef085202bc267846509ea1e443cc906f0db236bc0c087f7155205dc190898882ef13b40628c2b02ee1b920c0d2650976153a057c95d09a202bc1f3417782f642fa0a0c0ef006e002c1848141140a12ec2778181099e119427a87990db205dc1db8155060e375c63b84930e210ede25d8465099e13d43c787990db20b8c996906b262e22741838493120d099e35388e883bf0b8443c8dae82ef03bc01b800b028228140c081770976119426784f50f1e1c8434983e3026e077c4c388ef195241e40ff891d05c244320efc4bb08ca133c27a87910ede261c48386a712d905de25d8465099e13d43c7906b262e227409b8307164a12ec23284cf09ea1e6436c82e3265a241c25d8465099e13d43cc86d91ae20b8c3c7872105b6261c45c8e53052644340bb891c830328144bb4177840a34ac0c04141801600dc077814103be05dc4c484bb099e119427a878f20d64c5c3cc86d90f2241bc62b85fb076e099c44e43b7899e11944838b25199a25b2133cd23026e332413b816b19e105de0ef80ef006e002c4c481410976133c23284f50f321b643c8906f0d261ecc1f18137060e441c504855902ee0edc0d5865b04cd0ede42583b7153206bc16b8c7083bf03bc01b800b0282077c21e83ad090d10f625d84cf0016119427a879120de086495b442987c6002a0efc0ef006e002c0a08429087a077c243c4bb099e119427a878f20d64c5c450443d885200dc077800b0282077c25d84cf08ca13d43c7906b262e227c23b835f111510a607780370016050421488f30976133c23282e312ca26341d08ae3052e0a5472483ff12e110a625d80ef006e002c0a084cf08ca13d43c8906f02ee23c43a388e882ef12ec0bb43e3861203620bbc4cf08ca13d4171851e828305044bb8237075a18e40bb42378b9a30343128cc082ef33fc4ae414192ee050425d81df0cea05da0efc5cd102105de0bb84d117562eb455782c905c6394a0bbc4f70f321b6433882e311d505061848177028225da0bbccff151e27a20a0c97b09761e44837863906be1e72058c0150dc902ae2ae85d4801700dc077800b01560364005c14f006e002c0bb80ef0162119417d84ef01d6077c0a08f35020e2a420efc4ef08ca041417d80eb1e6a050600c848281d70b4408e883b040a09cc8f791428163002c01b82fb003203bc96784bb11324cf43df8918815f1e4483788d1245e25ea005c03701de002c0a780ab925a12ec267846509ea1e3c3ae893117d2282488389290b7208dc05591a10dc9002e277815502ee00dc07781df07c625dc25d8465099e13d43c986f300164ae427984bb08ca133c52684f4801725dc25d8465099e13d43c887190c3a10a408e828b087a064c0058887111a222c44f846f112d002e23284cf09ea) (ReplayFast.packedGroup 6 0x92439e800a8493092400584f7131d092612488d71036258a124c4f7001508fe12482e30b7e002c4c8898f097a182c4be80af03b61e4411f89228c172644624857f1316395405282d723f22ecc0d781ad0c7a12b42ab855b09d60b5c0ea83b9055e177e1b087a308ae101405e45bf8492002c2ef84bd05c616fc4b085c11b92481a2dfc2c90b7d177e2698965012a1fb43b98c4112e116fe2698e570aad092617192650492236446d88cd097a1704903846d119d092617181f3049226444b384bd09a24bcc87b4249903609244b2404391e6010c47a45bb897a242a2b8c62d17ad14ce25c896e84931d64124452792c6148c4b2451f8d6e264211fcd29047d13de264910e84930b8c39681f30e5e1cdc61f8beb0fca1dcc29984bd09a602549888bef09ee31042f584730c16467c3e041db899e0b8416484bd049104fe09a8103229a04fc0ed9238894302942d18cb318f912761728808828f0bbc0a344958b9a179223bc5bb0b7e21f212ecf6f04b90e3691e85de871311dc032c065071a0e0a032c37b070e0e24710404f80ca435402744779c3e38a2237ccd11eed106e007841a87db01fc03d802087cb0a743be913e87c7039c05e814c8773028464743b78ab212b21c7cb49157607d452242a1894212a42938cd8845308a45db412192fe2814090412d8c5a11a48f39204824325fc090812d052b0b646ae4217a66e0552090c8d3025a25fc09082170c8e0a5210bc21712a10a7626c83b6842f048414e892f058e25fc090812d12d6085c176910f0932126c42685990b1a185415089750c7a19fc33e828308b211f445b894103ee01d4196830b0e6a1ccc3a986f3025e03ec22b8349038a0e3a150c4d90c6e041c6e6877f0e4e368a14ec97f025a0a7448d421792fe0484096878b130904864c0812d0242053c10b889b0f7e03d448d4297997e4622114c469177d085e096897f042e0fa44c24217825a04843df814f0a3d048610b892e81630484058421793020f8c11482e7058e085a114c12d02aa25fc114898501630b6488383e90b9202c2114c12d12fe04844c24217861e1cbc3f2891b0c5e364491341bb85e618b45c341a79af6210a096c8d3120a25fc0d38217029e08a4096829701e6261415082ed0d164a1c10092bd05aa226c47681032312486c37d91af116e06ec30e429785aa127417d92991bc904b6114897f042e069c0a78297025a241444d87eb13010a8695e87950df618d444d412d825a2bca14bc14f14a2147a114c1a71235085e4698905125e25fc0d381550542246c10082e1250e03cc09e82cb12d60f944768417018a0c0c2b889510d1612fc14b89751fda03ec1f687230e321d540dd8c6f042e12546558c550bf606fc0de8229077207ec65043ed84020b8418583ed193e1ccc2fd86270de6477c33e42978e72041c230829687cb0b2c0d481f30e5a324439842a1851203cc9438c971936246c170820101ba23b45f48ec903761cc4944898483770b2c38c81bb054104b65e089ff17a62c740768471020611bc37a812c834f25fc23b82d523de46bc33888d3034e24120e2c95112be0fac4a041a78c9e057451182d505ea0c6499b92b90d224a1c165896b12a22604302821d0e3a1c7c386875b07ca3dd41d783b1194a069c0e2467188ee0b548f791af11a6241432780f30c3a07c4476464f85aa47bc45b4477925e11dc46944178992167c90184170d49187694386e688ef24144bf864f01e64a1c45b81f702ba3af491e85e687c7193c4bf847707c605540628fdd116e07dc30e464f82f611de23b892f05ce360c187872f0fca193c53c8a4e8c9f23b440d895e88ef25fc4c2877708ee0554504864f174d19862388d368cb704146a0465585261b6a31cc4df01f918764c289751802260204bc3052406187404b82a50c4a21cc60584ac8c4b1834873461d8a36174469746198b26169442d46078b4a361a1f6d08107d917e61568209856a08246144571930a2fa444d451f9136246c4c0896b182625d21f4c3e9102d04863bb851f024219542b845ed905a2b020b6c2db0356074484783050d2603240b687b70ba2173c43684a114b917562dc882e8b530cb41f590068b430b645dc44f189c204d434584f1182906060c08c688b070b5c3fe457d8db21f3a2a7c7030f9d146642d8bf88a1718443cb44f3a5be179a246c5c9104909666c4825881bb0b8c10080dd0e5910f642d86c28707400481d83831c5510de0d582fd1ac1106e00680ca882336cc15a8dde87bb190c39f40b1941202c4330429f853e189c5f381e2806f191413d8869086d002e279815903be00dc284800b087a133c1ee910f141212dc31380af0f1e1d7c20843dd8a1610f426784f30852077c0ac85090016255449382e1091a106c46583dd03e62b8c4a98be92601106e20d8952891b18c40838465099e418c28c872f091a1e6a279c0d90853053c0ac850925da00dc00580ef09de0474489842908ca15dc79a801f090510a621489e083bf10f44ca81df0016142c4ab80af0f321b6400587b3124d077e0ef8159003e14220efc00b01de13cc4a7850b132a02bc3cc86d90f1e1c844aa81df124d142e0058037122513ce0a7899501de002c01b854f16162e3423a933d0a15104648984111299056601b8509001603bc0ac814f1412189c4a788fd1226249c083832924f2))) (q (q (ReplayFast.packedGroup 6 0x36c0b580eb008602ac05782f902de12e425e800b015613dc00f8bcd1be62c62057c16b0f7e02ba17cc2d1250502be005816b008603ac06d80ab09ee0a0417c83ef081a18a425e80af0f2241bc210811d08ca33d44d189cd26464a5c2fd86270cfd0fbe4e584bb140d0be600f80ab80160fbc1778bdd02de1c043f6843509724b8499b80ab05f225ca21ac3ef084204740828465084213bc2418f34881b272425d8a0287df002c44e93370b7e1efc150c0af0f1e1d7c21084ef0906119408e8f35020e271423284cf07fe227c21a888c81570bec34982d109920a8492680ab0c3214420f8c1071391036e0f8804301d605ac2ef80db07de076c44c8473003210340054629881a00621f7c1db0b02007c30a84ef11322edc1f74473977611ca06dc0eb02d607c42ef804303b62264314861505a2234440f897b12fa036c4bc82812506047448c81031e31036e23a80da8c53185417d858100322eec1f7c2ef09aa13d4954878f01660fba2efc1f112ed0d8e1b188a28b7b258c48a8d6324d90d8e44388a1113e225c414888c865f262c415896083e303ac0b5832f03e2113c1b1447385de135423984bd0bbd11ce4b2882b13210d8e07786290b7a0a041b184728c5318dc31441f183e203aa239c46d08e624f22c2d2e1267a24820f8c1f10b0a18cc56e882b157d18ce25e862985de13542efd2a909ea02cc3c7863305ea08141398d3d12cd16162ef85850166135431b84f50f1e1f945ff89668b0b16142efc5df08da18f22efc0ef09ee16f66b1882b179516161778637255107c664181f10b0a02cc6b184bd05de08ac07d87f90c6516160f882ef097a372495441f181de13a46428c8305de4b840f880b31ac608ac99e80fb0ff22c5a0f8c5df255107860f881e081b70b3c06d432f82d603ac0218585113a03bc27b8c8305020d8c451832f0b7e1e842e088948b0b05ac0758043113e2274227858488d70b3c23588968b0b227423a80ef266e16fc3ed84f50f1e1f944f688a2889f03bc27490f1049237aa101d0b1089d036e0d4868905de135409a84f5045649b45eb920705661e3c31586290b7a1614394878301b6080a323d1510bc918f65d2882b179918de25c89731056256a27dcb3716722cc427d8a66881b0abc15191f88637190c18d840d0b8a38e433e461d8972225a30ac4bd12f5177e2368bc48b7f12f425c89f48af712e44b64291897223a20edd337001503e627490dc81d7237402180eb02d610a427b801f1112076c47984bd09aa13d407c878f05020bd441b40f9911223cc13488de81d7010c0b588f1111203ac23a80f905ea081413984d511d223d45e78ad481f3237c07a88f481d710a4444847509de03ac26a84750af64cf447988df01f20a44292822b1be223aa075c2d109921cf464490eb01d6120c79a810502062a5c30c86d2862b041423a83148af712f425c8ab882d7010c06c40f981f223c2021c14f02d6010c470416b829e05ac02188f88ae3403482a8f7d188a40aa293c47311f50ee623e8da486c711f4347431186c6219c646416b8622010c2b8874d0016053c63e83b902d60eb46c28b451252134427a878f0ebe24cc495890f0a4e24b22b8c74d0ae2177c0a789351252231c499869b125515c60a789310c16002a293c3ff086b041c31884348a1313bc2448b671f7502ae055857b083d118e23185708623010c0a78310896322ec30088b28623142449b831109ee24cc49584b905e227dc4944311926a24dc495846d125212f43fa42f985e248144c341df8962332a0acc2f90031010e02188dd02b2010c483415983be0b8c021815911fe13446a385231215077e021815903be010c483860b1211077e021890d05c623fc48085c1156502c605285a325fa31f2021c0b103be002c02183110bbe23ba188c04311ea23a425c8a8b058e16fc460404391e60b2402188eb099e03e623588e88087010c47982c9097a03e446f82e115c6134447341df801602c447881df0c1623ba0efc1df11d6119426788f505ce13dc40688f283bf007424b88f509a6237c17084f711e620340edc46d11d1030642c8d0f0c7d02c60ed800b0622185418880b11412189c0ef92650182345c4b641df814a0b5c50491070ab235e2058c3110cce02c40ef82e30622199c05885270c6e13b4183861d0b4631f40528d6902d646c230ec4d105c6499430e463792ba259426785228a4f199c05882e301de0ee4932852709a218769708ae28a4f199c05880f9122a2594243ca7112b50c4628483110e7a08fc171848711b625cc16384b915c5121e24384b90a3f233c40d895a890f0b8c5718e67058e1704466431186220b8c11f852313110c461888de7090d0c469328667062207cc46d88d9135e4d3a188c667047e0b8c188872f0fca149c04a851e847f134c268896683b708fc00581db0c2b0b6467c45df8f1602c20edc1db13120b8c6e4880d063f13444b040c1a5c2499417180c112e211b487b84d112c903060f98a88817b030405e884317f9076e18f81df075a31f40b583b9131a25e40ed891e87730b5c8fc81ad0b460ee43da80a5176635b463e84ed060e2fdc1b08f530bbe02f41c88bfa863f077c30582e324ca26344b188d7097a13440f990f708da25ba07ccfdd1b9e0c7c13a80f88c171bb4124c59b0bcd08fe124823e8b7f13242d590a68493) (ReplayFast.packedGroup 6 0x30401d827707aa378415a82a7077e02148b08271048900ee3c280a3007a00ec8c08243109e166c3078c28818302ac056813309ee4b84109801f018a2114181813700fe01ec1b080c104ee0f546f084a3056a0a9c15e811102d217848c892e3073209141e083bb01d2038425a84cd02d601c487084f482d3084c0f3801e822319e410786188183084c00f80ad026602ac0628845060605d4088874f1bc2171c06980c10cfd02ae109801f015a04cc0b480c501aa028c1b08241217213bc4228be90902199c10985e70156485c922883f0ae10f5630b860f0f7617920b4c213003e04cc1818845018a0fbc088874f0b7213bc06a80a306c202b4120848109ee4b845f486830c4e42fc0a684cd07aa05a441f84f50f1e1f9420988be87ab38c41ea43ef8426007c09980c501aa028c1b080ad048242e4277848117d2185c30785d90f761d3c0d989d7268e24fc0b483ee8483031406a80a306c246441cd83c50bcd044615a82a719e2090467683d1022105d63078618815709dc206823302ea02ac33e43ef943212ec514416989de05a2117c49b242505a624084651f1d04ce0998a090426007c06286e5060602b4674910710e6375c00e858b221205a485f41338426007c117817b015a13dc109801f026e08bc42e849709de0c0c45c87df040a09dc0c190b5018a352c7ca849f07de120434387d70c2e04cc4318239081a034c8c0808487df0be4016840c85f30f441cd827181a62da2117c22f0426007c05682f9086a0a0c1f7867d085a02ac740874f056a0a9c8b7800d22c209c2216c67d018a0a0c18190bf1fd90fbe1178213003e13bc05682f9086a031414184f706060fbc2408009085a034c6f08ddd072e06cc28985af079510b61cd83d1117210362068ded1c1110367df8e151c190fbe109801f018a02b414183031fda044c08683612256210c15a82a701aa0efe01e92dc845f084c00f80ad05f210d414184f7060604dc33d822f0466088c7609167077e05ac82a90571f763df40df819714250efe06283031fda044c08683611086460406a42f98426007c21a82f90426007c2778473018a02b427b92e1060604dc0b38361077e1a1c33f84590c4e24c49328763124625f408392a087ab13d43c787e50d6225f21dfc1670c2e183c0bf88610cca12b43428481010605f434b8815034a027411c8a4086c303141818fed022604341b0884301b5059e03e816685f3084c00f84350426007c0628303015a0efc17c814d09323fb427786870cfe1204004856107de063c1e8916104850be6343867f088202ac2c582f8877f02b43078213003e031418183bf1fda0f5422c86850ac219921eac213003e031418183bf029a133405685fb029e13dc97084f50f221e6483786d9126249946d78c5724fa2c821dfc213003e02b430b80c5060601ac0c7855d077e162c8698175109e07ba1dfc0ad09ee084c00f806b031e146c8b3810d10860c0c06280db06c24604109801f018a035217cd1090f950906120914284e305d4122416b88ca19220a3c083180a2052088cdd1029902b6056800a82170c0c09b81ab18b20b5c138881081df3ec48ba8e90815b03bc2678421259e051c14a92e109ea1e4c37984ef090605ac05682611fc102b60778421259e084c00f80c5077e03ec0858111108602b20b5c147052a084c00f80c517d203bc210865f099e13bc24192cf25c23a9c6df8dc1207e416c27a878f081a0be40b583d5216a1cac036842d1e690efe2109191077d18664f585df8e36179a2a7c03d2159128e25191228a9706cc0f744fb9e5210bc80c41478426007c0628213003e13ec0778421028e1b948c8817b0cbe0efe21084ef09064b3c2ef41478426007c077842109f613bc0bd80fb09064b3c1df8a09028e116c313878f0ebe283417c8ba0877f002c0778421259e13bc2418213003e133c1df92e109ea4b3c277848323220be420644fb8426007c06284fb0dca42fc50444fb8426007c062800b0426007c2a580ef084246442a7814f086a13ea2efcf35205610bc82d44fb899e10842778483259e116c79a902b05f21e3c21784fb0fca4c444b3454b8016153c109801f060610d42a582a703de01ac2ae91231efe042c42180db01aa28e48c08b69007604cc121454b8426007c0778421029e153c21a8303026e13bc24192cf0a96370c102811102162af442181b101aa28e48c08b69007604cc122454f81de1084109801f09de120c96783bf0015152e146854e877f0b64348842103b2132487586a90b264644371902b0a960efc2ef8f35085e158482d45df826e1ef21dfd02b1d4e0eec1df918b1cda0be404387ac88b7116c4b645bd807a03522a7c58b01c6450a252c40d17de28d2077c14f01dd11ce1688ac2881b1e3c3f28b1112ce12e42de40ef81de084c00f840d232213bc062895d176e0be221ac303026e06ac16b8811014a32ec41e440d81de13bc24141338266459a1f7c4a50fce0f22188c1ab05ae1c2217ccea720560f6481f414780da0c42077c213003e031418180ef1fda044c086884301b60d840a3845916ce01fc93b4147860603140778fed021a044c42180db06c23f740a385dd051a3f820b5c3db07b241642ad902a828f0c0c06280ef1fda0434089884301b60d84277848900fe035206dc1b123a902be2a781468157145c2898664803f)) (q (ReplayFast.packedGroup 6 0x422a0b5c0a50b560b6c84740a7814e05ac0ea84bd02ee001c24a80eb02de222a0eac1df014e001c4854177814e05ac003888b121a13e425c890082d7029c23284cf0016010c25980c5000e05ac0ef84ed029e05dc3728c2b1c3603ec31381d5097a13d43c7872104a623da0eacad325422b220b5c0a7000e053c47c8465099e029c00580430966001c0b58417121612f427a878f0fca243446181d5081e09060bd81f7115105ae0a7816b014e001c47c416b814e001c484800b014e010c2598007121a230c3b882e7263d029e05382cd097a119426784f50d5e1e4206ec9330f5e263a053c421014e077c109800b09de03744508135020a21bc49a8241092a00dc6f388f3023a24840b588d905de337c1df424183be09044c640dd829e119405381df099e002c49a8b55049e23cc13982e3131a1ffc6eb848f0922379c49080dd11b1093e27681771856093c490427383be090617f897083bf351c00540a78016029c12081db1322053c45082f325c21492053c0a708ca133c16281df13224b843d741df80161cf420b81df0ffe12e4148851f12e509066a38934814f0a840538273048224dc43788a284e709cc4c7897305ff133c62084b907c509ce00584b304e60b2c26782ff126624ac6c28c4107c718148d392b085ff119426782e70f8a14cc3ff40a7814e0a860ed898d13222e3c0a788a0814f029c49a898d0f8a2642053c4ef014e0552120c241171e21bc4994241911e1f1444f40a7899e029c49b898f058a077c5718223897225ca053c2130842002c25d82a1044609cc0538241121d088e17882ff07c624cc40d822287c712e43e2892a85ff119426784f508c61e64249893284e709cc46342a185422382053c2ff0992167c05280a718fe34cc1e682b5035a12ac51c80f307c513de0bd84a08967031440880a518fa12840bd85cb14c91296996907324a112862d18c7d092e02943dc416d8d260c1418880c902da2ac42bf85a70bf2008c83a445f88be209a24fc4df1715126601c918084534b3c114406588b2019224bc4a12449099e260826687ab0b941ea431181420c4221bc139086d11ce2898b56803f084c00f446b85d24532233c4991b4110ee26087c8886b04e46b5426d8d2a09b2216c3251ee9104e2098e5b0382393a209cf790b123ed20ccc385033210ea1f7c2e5058e43bc9a683630e5d0f5617982ef153d0efe10092ac874b07bc0c2886086c741ac3f28466865307cc60342a1854203aa111c22312cd0be6247849101b90a8647587c511e109ce46b87c511b5093e313824e84e30b9c4f742418f8a06cc48f42238f8a258a10fcf051f5210947ce42099e5a40f4212902283bf0b8c17388f483ab243460888f6836730445c98328830f133c268895c82ff2cbc47741698752132a0b3c4b303bd051e6f98afc826704cc48b41239b2624aa060c4bd131900ee349830501920b5c052803b265231d201dc2d70356029404e831103aa36740bf8020800f002c2778213003e00ec003815505ae06ac17b8c17014a4ca410f4007800e002a056c2e71019001e05680070426007c2828546800f048c06080070426007c26a84bd09ea1e44837878f0a0a051c2c0827323b6263c46d90c312e5051e99b84d5097a13d43c8906f267a245c0b481338c02247a091c0c1000e4cdc109801f0a0a00ec0918581113e00ec45184d308d6221a091c4bd000e084c00f850500760d8c6c482a1113103060918007266e084c00f81331b12160406041338246001c99b8213003e1414099827309aa4b840a38c4113ca13d20a3c78f23b62642099c123000e4cdc109801f0a0a27c42c24123800e4cdc01d88a0800f00ec27781550426007c282800681832ef42c240ad80760362003c00b0426007c01d84ef000e1e040aa400789de00ec0aa8213003e13bc239800709064b3c60e9055117202b42898186815b051c82a40078426007c23982f7000e4b042e78ddb015a11645b3833700120e62056c213003e001c099847309de02b424485091172061c82a40ad8426007c17b80072582173c6ed813308e6048a003cdc90426007c23984ef000e12242849055015a144c06092e102ce061e0cd8ddd1c6502b6109801f08e602b49708167028f065c0cd8f7d22be38ca056c213003e0bdc168831908e600ec26486a9046602b40cb8f7c800f084c00f8473000e144c091c337001237741cd40078426007c239818725c2002417c800701a610340b340078426007c239803b030e002417c82f705a20c640a392e106ca02740d980c301a2048c0f681e51bc610346188a41000e12920d9c009013a03541f68de1237610140d9845308ae16bc1cb8dd0830f084c00f82f705a20c6401d90eb09921aa42c98223046a08cc7328147249e01340c38842809b02741f680d501860134010414781f615ec0a3822b05e60bac58f409d836202fc1d2809d012505fe061820882d725ec634892082d34b842c2933d264623120b3ca4b143a291a0a3ca03139249b450041338ba2194c429411190860002056c99d015a2b543c7899b0bda22fa060c5130a2a181a056ca1b147a28fc07a8996807700ec00540aba07e3cbc2129024807702b4109801f09de04cc062803b050605fc0b383610156120434386170c1e21843dd874e81574a040a385e6807704cc109801f018a211405683030156) (q (ReplayFast.packedGroup 6 0xb3415992070afe16e42f1889c815b01340608043012e134c00f80ad05da12ec06e8115060603147f680fb02ee32645a04177809a010c060809709a6076a08ac8a1101a223a06ec97b101a24b2056c4d3124202b44874097812e002c99b8c0881b3053c4464097803e025c06c84bb01ba045418180c51fda03ec64c8d84822b007c005816b110e223c16583c7113e105c44e40dd8016007c49682c5078e25e420b897681b3025c25c8916812f002c00f816b09a600dc27a87990db24a2448788c718a60b2c06e84171261010e060803711460fc404b803713220b3425e804d0086248a04bc0c1009a00dc49188a3047e0fc400f800b02d600dc46d82cb05c2025c3ff40c1809a030406c92e105e6481c99e85b912420b34159854d134d036600584c9003e05ac060804d0d920bdc16a933701b214d407991af063210647be8fbb1de241540cb80b681b3247407a8986818301340608037124609a44c840c1803e002c0b584d5006e248c46d810305961c4c0c3404d81b2085c026814f02ee2282026c01f042e036408a84d30436036409e8115042e0304139801f02f6002c07992e1009a125c12a40c1803e134c060821b84f6476c3c792e109e9030627c8b8f0181085e06c811509a64b840edc1db09e9036600580d9266e302406c801f2572002c99b82d5042e03cc264816b022a05ec91989770af6013665e82f30016007c2778bd70456189c07d8183108601342448d4e81b3085c08a84d3003e036440c892d05ce25a43c6892c842f045410b92b90436053c17c889e843713e45c78532842f029c08a845b0f321b649448930822b03ac01b800b022a061e49b93371315045601b801f001604544c784171315045601b811512e6181411f821a81d700dc4b982631321010e170823f0ffd007e10b80eb003e010c0c384d304464a2439b8773188223a2111c0eb11c1061e075818683b71e6436c928905fd03ae00f814f01d6007c02184d30446310449581db12b5088e3c787990fca1b6404a92891251085e0a7801e822b03b44b940eb803e053c04b8037003e010c4b9893705c608fc595401f81d62224075801f022a222c0bbc263112d04560bb80eb003e187417884d31116225c595888f022a22720edc5c11ae905de0758037114503ae0bb81db01d6098c47441db842e05dc14882f301d6135447988e9165623840ed88ee842f05dc0c3c03711e905de0bb8187003e20ac47f826312b5077e2bf85d482ef007c0c384bd006e05dc131897282ef0bbc01b817715dd061e0c3882b03be259400584ef042d077e01b832e830f00dc177809725e64aa4059896682ef11b495480b315d504560ed88a0812f088c01bc0070532025c01b8be9008500de14c849503be0a64005809701d60a6c1718037137a12f41648de7134226dc4dc81f3022900de14d81df0532029c0058097006e13540bb8de714aa061c07e82a101f2294c1948ac68543296c1948ae4830f2bc407e80f9159105de26a829b05c6025c0bb8523121105de26a829b05c6077c04b8af508ea05dc059818721a10a6e0ef8097006e26cc56984bd053611b4566429b85de025c01b92a901662b2a0efc1df0533001c04b8906830f12e4576417795d2148c57340978542002c04b860b0535056e44c88eb12ba201c46840978626056c150800b012e26220adc31313120a6c14c800b05421a6400e815b02ee061c34042ff926a098c49542a180160bfc1508d47130d0bfe150800b1a8e0bfc4b6800b1a8e11d40768605063e086a17fc00b1a8e0a6601b8930843712e41628c410ffe1e4414c871904350be617f889685430a8417c826312dd0be615084bd006e11d438392510c4e1f843b984f5099a134449484a505be0b8c36188e70b9a2582150c98d042600dc23a831512f60a6c1508a09220a031414486e508823f82150c2a105f20efc4b888f306560b8c21842f9806e0a8418a897b16aa441417c43bf80161ed42d1898885f323644b288f31242134417182f915c50c560538988854300dc49a429b806e036212ac2a1131100de01b8255000e241a12ac29b001632142748255012e00dc4bb898705fe25b214dc007053600dc4c4831384c625b214dc037120d09ce189897a84ab09cc12a845500150956214827305aa43ac2d2859309921de464284e9006e25dc14d860d0be60954288429b84e610a416a90eb0b4a164c39e827305aa00dc477889d130e23544b082ef062a43fc059891d0dfe47bc619870f117216e44114273806e007c483829b04e600dc641897684e7053c139803705410c4e4bc87b111310a8644e87b1130d0a6e0a7803704e612f420088ee84e7262401bc14f0536320c239800709de002c0538037092a379c2ef8273244a18ec28885b9062603ac1508a5b15ca078450b431391d6234461e88b48537001c0ed814f0536362418980a712050c4e2e69201099a1cec3138d890016029c2f1859b0b1e353444c880f12310a86053844f13750a6e053829b089e226214dc0a7089e23ac4bc86151cd62572057c135015d09f613e829a80bf017c08d428581a200b2139c2850bce17942ae909f22b605e40068190849f03b4495410998d20424100846a83ab19047b441778016029c021845b02b70b143c887990e321b64996831305320b8c0bf88f3014a056a0b7c5ab0f69056e2d581d302b6) (ReplayFast.packedGroup 6 0x411c1b3900e86db0dc41b590048627408c7fd837d205d0bfe816902106fa3fe2165cfc31f920db4709426d8d5242941368d6685370a6c16582ff18760c4a0edc1db03de18bc18a40b5858e02d4187441185ae074c20881ce8853088c26e82728843053c148441782420e0a1f7c4e308f603021dfc57907990e9e1648638871f02cc4704389872a476219ecd111f9d0c06180843c8637108c2128f36863320ec8a442ed9e563c941b38f1e85ab15dc08189e0857708f4635828c853b0aec3ba4093835a026c04983a71b9508764988987033225da07cc9891316261c4b6847101f106be27282af035606bc360912c8333199c0cc821d02420b543f883be843b066410e891d130e2274318931720d6468c3978c80843b06644c3889d18860b9498b906b0e021cbc3f6920513160c0410e85a10527241c076896c843b31844c4419982a2085a080c62d05ce354a015c47101da181417282c509c24a248f28bdb0e621ccc2188a2b0c56040438c86d500560874330853d0331099e2638bd884430a0c91041f182a201320bfc461063104fe30084c1246903e631782ed0c023d7c68b86550f9902be04b888702a20a4a04bc293012e054c4634097919e02bc46b809711a902be172817f0c4e02bc46d80f9027e2342057c47105ca0a4c0dd88d1015e230c07982c501da10c47788a2b08f23bac1bf88c8815f06ec46882e5210e236446a8293098e0b6485280af052a11e446588cd11924b7c2d4417f85260b9484388d9098e11c43338b8711a205fc46d84e123ca07c491b417f85ca235c467908711b211c41849105118a040c09f862702fe02bc1f48441118603cc14480ed1d5905fe149822102fe352416188cd09be1c4a110c293098e1f4c64f81f18bf62f64461413fa20a231414982e5210e236423880a3027e05fc66d84df119904fe88288c507d2230c46684df0df103e61498b871826189c5fc88c4812f02bc0f888c7052611ec23f88d11192233c4668105012e4c5a057c8cf03e2231c1728293015e138c07c88d7210e030446c40f9815e07c446382e5052616c424d84b7098e236493286890442236c67180f90636230446288c30206080409f935484430a4c27184e1186e305407e88c30fb2231413b8d9f0c96475a057c1f1118e0b9414988d109b6041498b83ff170e118437d86fd0c4e1dbc837877b044202bc46d829d118a099c91688c3063303b4510426791b2499426082670d3e230c2fd887a815f0a4c6318c670e2a230446588cd015e2362110c1f1118e234498b86fb20de0a4c46b81bb0e8e236c38a88d8812f43b404b41f182a60a4a0efc4c104a906d67018f1302563ab20a4c10503e101f60a782b3141201f414690bf060e3fb4062838f1f2901f6883830700fa45447f6407d80ce0acc0a78a090882112c0868149022601f43269107060e1a4c09b8873036a210c40a8361067a4d1c02641b582420fbc2d98feb20ae38dc144812b1dea079c110407d82420acc0a78a09060e13ac03880d101a601f4041814d0f4606d41b083ef0b6646ec7f541b5860e053407d8a09220e077c8ea81b510950ace27583891856019a0efc2b30e661bcc18c82411ca2077a159c31905650e260a7801d0c4e04841c1824105220b2468b825486330e0c149821b063a0a42159c38906321ecc159440f8a82179a200c2d70582290466280a1054a39021fdc0a507963d4c9a143f99056088a1fbc3a1097e0cb41f58756800f001c94341c5800e07121c7c007071d0486003812087e7001c95e43f1800e4aaa1f7c00715090f8e003923a83f7001c0fd43c7800e0fca1dfc00717a10e260038b908707001c4c14359800e0fea194c00707f10c7e003891a8633001c5864315800e2c0a189c00715fd0bfe0038b3c85f3001c4ba42f3800e2762178c00711350b5600389fc8597001c5a542b3800e2cb2150c007164d0a6e0038ace8533001c5344293800e234a148c007125d09ce003898484d3001c4a84263800e241212ac00712d509060038980847f001c45b422b800e0fda111c00712bd086e00388ec842f001c4bf41ef800e2dc20efc00716a1076e0038b6e830f001c56b417789c20b94081917722020a4c8a6416b91464c5c4be4145993a0d641cc41159db23ba41b58ee081d7003c0068311019503763298d6481b31eec43081ee8183131c28040ad8d2a1a5c25640a7a3ae367a051c3052259025e26b83ff08ba0d2c2194065828a1da2026c0071281010e843893c806f00dc60d8fe4806f17ec3358c1b1fcd007e1c48065003e0e0c1bf9008803f0e2c982400b89b2117a003c0070016007c04e8043006e243404b85bb015a029c481804d111603140a784b306c2206447c8a550022028c47b80d526a60fb4293404d8086013402180c111f202b401b890d012e16ec485801f0016036446182cf05e6204a06cc0a51a310306021801f015a002c47f8097121616ec01b890d059245dc47b84f7118609041f740ad8086241a04bc043006e2434005801f02d6230c48380a7082e4cdc481890911f20b9c16388ff24fa394c1e3872f06c623dc40c888a809b11b44804043809a010c6e4846d012e0b3425e80eb09a602b4495814f0bce17940ef8896815b0b341738cf2812f11b44b8404d8086007c0058547082e3722021c0430182013404b80ad01b20bb40a788a10b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x48201dce7b1e1e3c540fd8f10806b07c4448803b128e013401a894909ca15ac492806b1286482c04b920103e6238a01ac06b011a249403e8911128607c4448803b128e013401a89452416025c0fb8321115901f601d8947009a00d44a2922d11f6023449282c503e245dc448406b809a01f40f888910076251c0268035128a48b447d82c5093a0fbc49f4035928607c4448806b129200ec4a3804d241602bc0538911011a249449e802b11f60b641338611006a1e5c0c2893b100e238a053c06b01ea2522035c04d00d600ec4a3804d0ad6249417280a711f64cb4437872f127e1c8488289110402040c363862723c2028c47140a78076251c02682d91a6a24f44888c13127e0fa44a1408d82a6013201dc04d007601f60a98924807700ec03e404389b2040201dc04d0086251423d803b1222192c0a8889109c602344a483090d3216c4218849b096e23ec60a82770fb2029a021c08d12920b9c021408d809a00ec4888b5d128a054444882e5008501f6026893f0fe201aa01dc03b12860b8434c907703e201f4021894480fb22440268c6311c6139449e807d127e16c423d864309362f7c424407d82064c5c24e810908c211ac0f981f511f628840ff88c9115a03a416b8220807701344a4803b00d70544448403b8d3241dc8bb40398742127a019c03900fa0e7c06e808d015a150415f854506760af4155869105720e9c12f806b031e06740c8803b006604340a8874f029e03c42dc8417048a0a64214829a806700e403e839f01ba023405683370676150412f806b0232006c15f80a90065023612f803900fa0e740c383a7088a11241cf806b01ba063c0ce8191007603ec04680c7228a42f408c801b02a6032414480db01aa45440f481e514820b6407c868d16b503e62f080f881b745cc05480f718bd03260a9801b033a0a0c06480d522e602a407b8be10bce05dc85b8d7b212a44da064c3ef22a207a406781e50bca0b0416e81d30d1a15042d691370aea35ea063c151011b097c01c807d073a061c1d3844508920e7c03580dd0322023419c9173019204343d180c701b5032612f818700d6063c0c890bd019220520c3c137228a12ba0bbc3a90af2152a046c03900fa0e7406e825f00d6064404680d5018a374c064c1e50191023609083a7007201f41ce84450892037412f806b032207f40bb87a3011a132a0bbc25f00d642f408c801b015206ac064c155062e4bbc160407d807201f485c825f00d600ec1d380fb03e20324313889112920a5c48840dd807200ec1d3825f00d60d5c2b1856106ee07c4064c0fb0232039422684cd09c60bcc0f7831507e2440437e872504a609340ed8201030e0a040bb82a080730e9c12f806b237606845628f7f007208b425384a909c613ac72590bd217603740aa81210a26068417b82d105020324160915f25a64b6206ec28b0242144c28e86230cf900e612f806b0342447c0eb83a7237645ec7bf8ac50936039408c80dd0072053c14340dd84be01ac0728119074e06847bf8513158a075c6c68b830f4602741a34039810a00e401f831102a20f24090817300cf178410b403b874e097c03584e900ce03743b5803a80cf13a403580670406039408c403b874e0844274825f00d603740c78283007609fa03ed0b906ed00ee01d815100f909fe108825f00d60e9c27480dd031e0a0c182827f0d26451408c801b0272039422d915103ca437c520844b05b205541bb839d18c6100222dc693060a032409c801b02aa13a406e818f05061a4c631871501aa02a48b9801f073e10065828b6516522dcc5388b7484ff13a412f82fb04fe32d406e8f7e84230e9c20084e904be0bec65a869300d60c5c92a86bf22a2079c2e7821125862fdc1609145141510061d3825f05120074274806b0232039492e8202874f4644200839d074e097c0f8811c8803097c03581a11bd23774562811d223e345409c80e5102205441cc8121042e1d3c2f082bd02e6052c34643a784be0d941bb81a11a290d7e34483a10e2e307a0b6cfd11f8e0d9c7ec409380d2219a01dc35f02da26241af803b02da0c14188869301922ac40d582d7012610040c1845b02a6258403586e5126224741d3889c88b70d7c10b440199721002227c4e10e250e3626f822285330b24167829885db098c162829085ab07640c442cd85da0df41b88f1a83bf0b542bb8b0a82bb054c231814f05e20574139841703be189c35987e904bb41bc232415d842e0b3465381df0c8a05ec20b81210f7e173412e838d047e02bc131824102ba3d6a166c26103bf054c09081df070509e6263812083bf054c22782170e7609cc3df826304f208fc17e827b0482116c057815d0c060b340a782f10446077c22f826919ce161c41785b903ca110222fc15d0d32125c2db8f8883bf098c0ef8a7688b706ac0a784a108be0bc2227c45b089d1196616825488c71efc131445b82a6116c0bd87bf194e0e340578263233608fa22dc7bf194e054c0bd81ed047e02bc22d919b04c5117e6738a7688b7116c0b8445d87b2088a22dc61f0b7911560ae80ae806700cc057444f82a6085a220c38d1f0e3a2c1ed8f74887b0ec43ee856f06b1093e12788f88863251c492893d186e25221b6c36d1dae3b941c08ee286db0db477683691db90db61ba836c81f303e448e436d86d63b6a189c31306da) (ReplayFast.packedGroup 6 0x138c6bd401383ea2ad2008c011002e0212007c12100a21cf4905869105b609e4007801301a613f435490a50b2a254c8a781530122073c01e81a3014200d424284350e1602fc03c816300fa49ac86040bf806a0214031880307d62582050c0a10241024634882db04f20484905800f0026034c02884fd0e7a1aa4852914f0bf615fc9948153035e0244050c4790439024614e83fd0356175c4cf895308b200d4242843912c20fdc1f58ab5178e170470e406991de0cbc44e4051824209e428084e300d101160da8caf024e04a46fc4013808a007c022827902420b6c00980d509fa4294354857f0b2a169c53780230be2014425640698242482c0a9800f043901462b180f88027004c0658069018632e405f81ab008a05bc007827905b602841888d9d211e16546a886a88027004c03480c3197202fc09081530356001c022800f004210dc06d82890122047423c843f00a200d2048c27905b6033c6ce86a901224a4c31040db80d2030c05f8cb905b606ac34881e91481004e0658069018632e405f81ab000e01140b7800f024209e416d869101e603ac52480210026038425a83a90aea1ab408081d0819713f4090409185b60ab4103826c80d309e416d86a9012e024408680cb00d2042c13c8045021a04840b782db0d22033c27e9329214a16541d484b50be2102423c80da821b003c13c82db0276026c0d681cf18f21aa4113826c8123025c0858045024209e416d86910562043404884fd0d5212d42f88409087203e2086c097019601a402280f88217006c00b80ca820312ac1d480e704761482022c12105b61cf408585451eaa01140808346808b09e416d8044821709e416d86a8808b029402240dd82a60482007c27902420b6c6ac92110e7a42940a880dd1eee03dc6fa800f1ea9007e00f839f0069037609083ef241648b4908873d01e60b6c13c80dd083246446e2803505260db206ec121245a1cf413c82db214a0fbc9088d59241603747bb80f71bea3d54080c151001f003c006921901a903768c880f300fa00d423f8dc680fb0a4c03e40d99486287c0cc8a46818b0d2c01a40b58bfa02d472681bf1cc102d60de81c11ed901ae201871a80a30b2c9318e0f06e63f02003c303018a054410b814f00a23f747f68113021a01ac259884306c2035408085dd0a9e42e49a4803f093200d42cd800722d205b2003c21722560a9c15a80d5000e39548be82bb01ba0362003c287000e3b4471e8ecf1d9a0fd473b406b818a054410b805106063fb40898fdd082e0434159814f0242042c03586ab05220f8c05780b504d1042e2e590b702e61782035c0c501aa076408581a1033e01aa085c0c500a20c0c7f681131fba063a080c81501aa01fc251406b9eba39747ca87431fd1014618180c500a2053426686e5029e054410b810102160bb4111827305f2098c03581b30b720c7c0bd90b70882115411f410b82a2108203ac0750069040618180c500a2053426686e5029e054410b810b042e179420b82990b7201aa046c39d011901ae148915904e501460a8821700d6120c240866717d2014408080d32322045407c4051a322047c0a8821700d6120c0bd848117d2199c0a78121018a03e403f910900a2097c0038ecf1cee1174768411f82a2085c03580c509020e5c06a811581ee179a035c151042e01ac01a9163231632dc071c40f068902361bb803480d7054410b80e30cce2fa4035810101a60232080c58b2212053c0a88121018a0c0c0ec8815225601440d58007050e05c47648ebf1daa1d0c71e406b830a3344071825f04de1a0c0c28a39013a01aa071c03302a208a47f0405181c6014416182a70e9e16e4214829081c7081407140518482031418181371d82040489582bd00a1040613b89d72439014609b8303058206c40a58ec1042e042c062858b02020314181912b054e038c8b18d15006a03540288c6b06ed014602880f88203040405480d51bd203940b44101820203545b48175048904064f585e7078a283c6358c9c81f30e6c06dc327006903261968034818f0b8c21d40b789364d12053c4e318d901f603e8114802b00542f2409782a2048200ac0150241001e003826280d711bc64e40158bce029c00a806b0cfa46ec343406b8bce167c00a858d0b32131c28084e707de48b434c8667012e474c19f80f306ee3414035867d0ab218fc3cb811d137e17a475c8eaf1d6a14e46fb40a78b32183415b4097802a0fbc046d1910739005623f83ef23a600d400a847f00d633ac73f92df07de0c9c0a88319002a11fc0358ceb1cfe4b7c0a8922d241648f43ea858d0b3203cc1f780a700fa082c04b8105011a18fc189842f05fe08544da83eb136d029e04b87fb100619e41898115016e082c0cb842f20350056035847f19d639fc96f858d0b320fbc13e80152326029a03ec07d1dca0d9c76e40a788fe42e404b832702a2077c0d0880307d602344ae407d86e201f204bc2cd012d005623f806b1cfe0fbc06390b90b321eec2e5858d04fa131c35482a9054633ac91680f30d223414053915102fa032408e8015023e139c0bb85f5041d03267598eb71d6207ec73a40c780d639fc2cc858d098e1aa415182a50aba0adc31285da814f05444df40979e563c741b58f22811b0b34082810703be0fac4e1407d86fa3b5a035c60d0c26331c304404d9cfe)) (q (ReplayFast.packedGroup 6 0x3f12063c89f018e2222004c4e3001208b42ff412187220d02084c2c7015d02562798292807304241118007043600e413985c100320a4409083830592137201cc217007202bc1d6824100320a44003821b05c604841c1908704a900e600c8291007209cc08480070436206c111403982420e0c01c831f00320a4404a821b220a001c17c87f105e1025604a82f100320a440f981210706301c111409582420e0c01c831f00320a4427690dd0482025439641098032055201cc41700320a44163803905e20e3407e403980320a44003821b03e60b84163803904820c3404ac73120de04f201cc0190522001c10d81f305c20b1c18e830d04d21cbc0da87e5012900660e0831f02420e0c01c80af0032086c00382f10212090408181430fb204f20a1c2eb20d60e340a1413da1860952084c0190436042428282628213088c00c821b000e0bc426f81c1063e080400c821b000e0bc41758103229a440200cc1c1063e00641318201007202bc174812107061a240a783f305e24a9c37d81c4803304241208019029e0bc401c80af0352070418f82e905f609cc31a86ff0e1e088c05985c103c50426333814f021100e60a781c1063e00e412082f101ea09cc09e821b04b2085a09ec0390213070409e82f08073042401c8216821307040a781bd05e20c7c13182010392086c1748109038e09ca084c1c90436098c0e0831f003a053c17c810905e107260e48273046e085a0e4c1c1063e001c17882eb037a098c10081c7a29a18d20e0c1c1042d071687f8222838307140e08240838b0bd400c814f02ba0bc410d822321fe1bec83785e704c600541c1857f10be095209ec2ef027a090418f81bd01ea09cc11180b321fe1bfc37e870f0e4a0c7c129829f049507060908383029e0bc40ae821b07f209cc2c0822304c643fc30186fb20de086488841bd863e040c17841b5860e085c37681d50a2e177a0d9cf0b084a3e9a08fc52f0062047a09bc55507ae04da0d8c20909f6109c2118f22835f1794438868516c6331c0ba41ad8a16022a0d5c5190b8a1c120d1c00f1b7904de09b811283431d940a5410f80b20f640ce810e833f02dc2ff4137a25204da0ced129029900360068344832338b482180db203d063e684818f1f9610bc7ef418f884a0cf20acc20505ae4ca40d583110f720bf428181ce80730a0400c80390bce16441568d250d0e1a140ba85e480730b4c00c82af23f2054c14083e702b221a428285e50b720954139831f00720f9423e82f8807309a417882230436071401c41878bca11fc43885e70ae605d4342417d88f216d20bcc2cf015d02561398095044505de89b86ee82eb17bc1db417192b6258c843896482df10b420980bd016905b65588d0c80ef0d9403b416986ca15920b1c3650ad105361b283c682970d941ac413786ca0ca208fc365066904661b28332822b0d941aa411386ca0d4a087c36506a101ce1b2856c806b01cc01a410d870a00d2080c381006903c61f5803481d70dfc01a40df86fa00d206dc3790069032e1ba803481870dcc01a40bf86e200d205ec36f006902e61b5803481530da401a40a186ce00d2048c38b006901161c38034804b0114012408f86fa10f2045c26702410206916812080fb02b42fa406d85f2054444c405192ee007603e847b09d2140403e83dd08f613a4321849b098a2124226806d238201f4321847b0cfa020400e8b5d00a2320c0539145050e3ddc044c083073d02161bd803480fb320c148801d05e20b94028841704c64cb412e873080f3106c08580f080a300740288c8302a90146274864316ba11ec00e805108ce1402028d25b05460ab492e8b5d09d2014411e82830315014623d86430d0a08cc33e404b83f210942118f08808b0c6c798842f20a500de78181f9084e3e92012cf25204e109c8174017809615241a38003009612bc01b85630646035401290b100de029442183c50786306400b808b083e011420290b4808b158c0379173007a143c85a40258a92012c01b8025068e158c19183c501a9009601b85630646035403c80030a92012c25790b9004a067401b805103d6079c1c885630646011411281790392037a03cc0030a92012c2578025006e05ec0288c2100f201f48b98445185d01f601b85630646035203cc0030a92012c2578025006e05ec02881eb03ce158c191806f0006001c06a90bd02320b0400d81c9015101462b1832300de178410b913701aa01441a38017877a005a028c843068d00de01b81ed00a2178410b8549009642e41c89137007a1402028c56323323dac01b81e503d2000c02584af0a92158c0428ab100a205e40e5859680a3081c112924e806f3dac012819d0006012c25790b90ac61524858803700a201e41dd807d0886022427580b9096a35bc0bc4089806e042c012804b21720e440ce8563064603c4022407d8ac6466203cc54921723dac01b80510722158c8cc90b10ac6033c033c22f1a660f3422883a30ca1014685883910ac613141e091991092195c03385e70bad00de8588563006e043c8cc4037809612bc858805104ca46847b5800321720e44012819d0ac601bc0108089011e330c03c8c1904721a0c01b807d23724664042c44508921a3203ec4c5048101e604481c705a646e426280bd02a901460f4826b216100f62b1806f19c9005e2f08217216a) (ReplayFast.packedGroup 6 0x23c33690168247048c2388fe082470b5447840e983e207bc10582110bce00548a9817301d208641038215141244ec15682a30112150c233824481d307c40f784b70422082c00c85e7092a00543138151027a03a40a08123015e227c478896312660b945c381f3016625e41289105123d048e24a85e704220544105801522a6006423880af027e24d40d481231dde01e4752413f88e204fc0aa4141925625344b888e9063a02ba074c0e9020d04f60e087c301ee043620d80d4820f225c24a892b11d2256c40380ae81d303a41089153092a02bc083847103aa04340f9813f11e5043649a8927111e24a4091813509be402c205835e820f24cc44f88f1100e258a06fc1fd2321036e7868e431e223c3c1fa8e7a818b24544b284871251005600a8221044a007400685e7011333443e18c9c802b0314044800d01be19dc00a825f014d00562f3808904ee17942dc857f02a2036c00a8107021a07244b888a1121605fc4bd410d92fa26444b98c391219041e49a88f9125630e449640df8112331c006820f0c9618fc207855e81b709ec062c5e7044614fc0c340b585920c2c83986a2811302d400685e7198e074404485410a7e007c8dd820e811317940a885e704560054044913a816b005406f86270bce05442f2857f0b7202d45a780db12fa050445140b58bca16e42f3857f02a2006400a8935126e031405a40df82a2037c08380150bce17942bf85b901b7072406d8920820f00642f285b9018a243a06fc0df003224da06fc20f0bf600542f3857f02ca037c37d816a81bf41bc4c886a3098225ca06dc97b03022282062c0c5139e0f9444b40c5830224b2044c00d035e379c66385e50bce006405b8a25041e077c053855b228a38e41a38089050d02d60e4890e815324d449388f9254a24ca03ac109008501460d6822c806b02a40838105111900360fc81ff006a01d402890491c5e0434006900680a302d40068050816b03ac06f8e3480a3388c0489010806b00d40fc815f0cf2028c050403583f200d409e81ff0712014204ac1491636040c4fc407583fe0e22028c1f9014200d60fc80db006a055c97c86cb012a01d201ac03501b607e4071803f02bd00d606d81f91ea605bc8908541006a4d0c06981f9015e014406280b482df036c0fc815e81b707fc0fc800c819f08040fe81ee818706440618fc901223f32061c0db01863f5203ac0cf00ea3b940618ee880eb033c03a80911dc102e60b793632366057a050c0a1017105be9b181d3014305bc05080df2061074e9b180b9a00e02e4824415f83ba057c0e980c31c690776824902501b638ba0e9c0bf02bd06467098e11017e385a0b7d0071ffa02fc8084143851e050a05cc0b92049050e0a180a101be3f320a1cfc5017e3f02090c5e7047100361ae835b0a260032078c03f0241033e0a18dfc81470e5c01f9121242e144c8e285e7014600d203ac0db017e37f201ac0f101a603e42a480f1019e034c84a81d3006a030c05f8e34806b3dd40c88e2f00ea00d406d8e9f1f5605bc82041d382be38947ba81911f3a407474c8075006a05be0ee824682bf40c40488e2681e3425407883cb0a8a15241fd81d302a605bc81990311f4e40d47b98e63032e057a0b7c0bf02de41747df8f83037e29ea0a9c04d1eea0c948278153150105be05f816e83a702140ff80af016a10b405f80c5175205be1eb905e818b03144b040f181e2433429b80f881e3254c0e980af12c203c42164085810a3d4c1198085007e034c90b8233046e47640e9816e815302a448c416f82de02ba11cc019043908de0428233040208240ab4233a1720232080c0d3003d021685c80848197048c49a40c182120c3a05ec1f903fa227c4b7898d12aa24cc4b1833112f102a60838103113102160608085008a032a042c0a9017a02147fb40a9a00202a480d40cb8182032c0808ff28277068c09d908c834b005c0d240c181823ffc7fa80bf201103060609019017240ea060c0a101be409a01cc0c10071002600480388147028c01c422da15200e20d7c1af0071067e0cf8038835706ac01c417d82fa00e20c3c187007105de0bb8038807b00f401c422b99a600e205bc0b7007108a62da8038814f029c01c422787de00e2112c48d0071088e4388038844320e401c421b908200e210cc73f0071085e3778038842b44b401c421198ce00e2107cb010071082e38a803884132fd401c420797f200e2102d0ab00710806271803883ff11ec01c41fd88f200e20fcc47f007107c6272803883df140401c41eb89fe00e20d1c4c5007103360d180cc83d313f401c41e781a6079601c855d098a0adc1df84ac83c70f5c2aa819c83bf197401c4147828e2d0a0a8c1510071076e01c84e30ac2158c22b4129989e04a47008e04825304ac0948eba83af018c43341d588e236020e8c47d1ece0ee20e7c4770eca08aa0e5c2c9089d072616482e7061e4564398848b1a35071e843889682d343cc0b441c5a16202320cec19d022507062a08df4804304e401041bd9e4e109c81c404b84ee476a01bc04b006d069e1e181a682a72a243008a8681471cfc0518cfa8033054c00c40938bca024c07c41b5810606920d4c929071e223a0aac9651142201c479414fa0260ecc80341439bfe02fc6fd413d828604f407580df1c2d050e7e18e13021a3f5209ece0f0122))) (q (q (ReplayFast.packedGroup 6 0x1b62558f3907223c9c2a8804107563cbc0f481eb03fa337492184091e8217c479f852d0cd205a40a54041872e38141c88f2700823ce202fc3911e4e3ce402083ab07223c9c79c85511e5e017c79d852b10a2052c78087670f56058c0c985d31e31017e02481e919ba3384070868c80833dac4288f00802f017c00f804119ba338401e801700de158c0f782090f8606dc0798d1f1f0209d462f81c480bf381479780df012101760cd8f0a80a707c48a391c30d75010e00680850106010a023c1b50bce17942ae8cc700fa3dac1e2805d1029010e00f81a5011900ee8259033017e4172016c5730169002e05e82c9113e00ec44c400980122264451803b05ce04b400581070bf6022c4454025810a006403e8025005a08a444780091146010c036403b8c5a345a016c019111e22840168897004a0b9c843402d810a01f44514025817a227a004c109140a2a92003c007000603b40464003800e03b407c8025000601f430c8a2680070544003840d03d2009400680190012064c147828d03fa001c00183d1014a056406a810b081204ec3a54025800e03b40af401385ae0354007815100f2341a004c00701da00940098f931c163e2c0048f8c8027004c708819b1f99009600380ed032603e4062833707a202940f240138026030c5d48b3503322eba009c0131c32066c7f1401387ae384c008c19b1fa9002602a83ab03c5001e0a8800700e200240088013002a01f4016803b0032009444b83d5020a2f7437e86f3025e11a44b7402580ea04344d880250aae16e404980e9059213744c7403b8012004c0088015005a006403e8969006f0444086402d8b3e0482012c0b90326044467e8993018e2282009c009002203b401a8399066e001c03d80c90026009408e805f009e039401685d7043608e2016c1a30076340434981f1096a0e8c180402581da001c00480350022004c4bb8037043e189c1d5814b0ec24454012846100a6225c5d08ab50436428c5e340259f663e7c068861b1d19004e06880070012004401a80ed12ee009400c801308c22b147498fdb1f9607ec7e9402580f603241cc83371b1a064c1a18189004a065c016818f07a2011c12d8257014a027c0738503045d014e2348461178500ee7d78fbd1f4607ec7474035801203da008c085001a1212004c007032603b400480110686028a008c1fd014100261008208800f186404e80070022064c07680d101b60e5c19b83ed00a6049c01a803b080a002201dc11d012a00ea01ac0d1032603b4008801901b6014c19b8127072e001c8dd803308a64ccc1468287010200d4229896112ee06c406e834e824f0bf41d240db807e064c3c2405380220cdc0f340118032064c02980ed00220e64006828d03fa001c08e861901a6034404a80da822325e4440908712f504364968937126606ec44740b982f2499449a405381a606140ae801101da0e640fe800d07961c6c10e4011832603b400880850172003424282010a6e0184421918707960814255845703b646ec6818ddd00a6090c0ae81428027004c49540f78032003410e40eda1724644067c1a3019d0376230889709b6051c38982c91311018e03191c6819304e40884029815a0cdc01440c5818a381c7a7819b1ead03160628e17032e382a062c1951f21030e04681fd018502de0938eea816b14fc0ba40b183663eea04bc1bd205501d600c807512ce025c0588295016e01f407b8667090a441406240b1816e01f407b8667090a441404b80b1092a03cc14488ff12b603b449488e7015e07cc764409780ea03dc333892912ce125447382e302e201f405b80f70cce121407b807d04f2199c88283e91ab603cc144894b12b6032476680ed11fd01d603a80f70032351c33380b5125101d603a8019125101d603a80f70cce02d203ac95b140a09e403a80cf01ba13cc49480f7012e252c44a80af019203d40158f9b1f8e245447f81f704ea22c203ac0f7140a00644ae8075125102de00c8151010a01f407b8667021a08a449480b702e104364ae808500fa259c0a880f7171e225207bc963017b003400a8084816f0b9413840b585ce05c2049c97b1142196c4c8408981a601fc0b683ec80fb07c424a807d040e05040c5407d8bca172466385e70afe008c0f880b50032125435c80890346166c2d1859f0e3601f416e85f702cd022605b808902a2179c24a8093072e150407b810d068d02de05a8019002a09841444093811207f405a85e7016e020c0da81cd012502de044849503fa46441a180f8811317942e481f10bce12540f780b70112441410140b582a202f4041813f0169050604185e7092a42c432380f901ee205209fc1f1035609d463240b5816a07f42f380bd0106191c40a80f7027b464407c410799fa2282074c7f1038d02f600a80190bce03a429f85430282189c24a80b5049216742f285b90b32041c05e80af027e04f20a0c207042a0a34987413d925222ac057888f03c22382091c68d068d03a60f884950356062a049c09301a902d60f881ef0bce03a405a91071ae6172404440b583e2179c074859d0b2207bc1088495027a02d45fb855e816b00640f881ef092a179c108813d01d216740d584b7016e082c2bf8015043208542e48c2305be051400f8cef0106034c2fd828d0246050459f8bc9156e28f40fa80b482833f5c72e8fe11fd2) (ReplayFast.packedGroup 6 0x9e000857f000a008c03e80150b3e168c057810900320544013898d12e226440dd8471006e4a3c0fe801f0e5e020c971818d06c601d2013c87f2231008e00c800512da008c067821c8047054444e80010afe068c0068217131613840118977044e26241648c3713f601a407e89070fb2012c48e4023a62e05fc37d890720de02044fd8988803f00140fe8201000215fc0118005003e0d5c014806a802f05444c688a103762642009c151113d00062f38001001a006400281fd0439004600c8151112e24ac00889688003179c000896c80231fc44b840018bce054444e80010982179c4c48011065600042608013002e179c00c821d009a02042fd8977262e118437d876f0526107200bc01902a2223c49a892d0416118449b86cd03761bec499876f009a02042fd824f0839004e2f380191262000426085e70026009a000c5e702a22274000802d002d004e009820b0bce2622016c00500220ce419b81770027179c0a8898b00d2004c48e810322ee072c084800f1311006e0b2800f021100062f389770036005c01684df026a00141d58151262e0ffc23081050df61bf43bd843306920d3400081e307b20f4c3628db7199e31cc0f6804e805b179c013c1511139006e2f38960802f00642f389308027001400883370672005c0698357015a004a00bc1a323720f3408b80670cb249a2009c201077a060c0d3401182020f2a001c0890009000600180011c5d000e038808d000a07f4008801702a2000c12f811c802301c407c801300223e32009c01700263c440218019000a00b4023821c8027006c0098fd48037005c788801b001a009a00dc019003500b600281fd004f3f4c8ca812b1da1006e00280d9148e28ec0fe84711fa5004e0028071011a0034812807d10a23dd42e183d126120b5c2ab80a523f2128415a909b0025005e7ec8fb1002e06547ba819b024a440c7744017802e4c9c01391031dd5005e09290251dd6001402a80770dbe43240798213046a08c47ba853102c214ec82240018036000406980850106005c81f8fb1209239a40168003005e3f6402b8399204a02ac2a881150e9243241e78f750ba602da016c017000200cc7ec40178002034400b802d00663fa2016c001010a01fc0a880d1002e442407d801b01a600640168031072600d403e85e5004a16e46108d41007224dc0b2871309be01d201ac293006a25841ed9015011e39ca01ac085184201b40f7803504f216cc8df8543082100c60fd80331fa100b601681fb07263b9a00dc00101a23a8400b800101a200cc74a4001806200f4002803120920e5c8038dad1b5200040fe807f00f6020c0a880d303d607a408d8e690036039402483b5096a0eac930904a8063034c000803b000a0e5c0fe807b02a2034408d803f01ae01641ec81fb202239bc01883b1010e017c020814c8003034400040358bce254c02283b1006a4042022ce5f075e39c2016cedf1de6023c71f40018076000c02d8005072e01fc03d808308b201c40698001008a36ac6d39049200e3a84734855100920eac1da904b00a61d443a28113022a047c1ef83e1085e10ac452904d20a21bdc016904f082a04c2029d0491f621b441e78f750a861bac2ae85e50199012604380310a5e3ec408c87410e8a1ba43688cd701320f3c0dc904b248a3dd2022c05b007e0f640fd90111cde00c41d88087021e017c0a680ff00831434032403f9d5238ec0478e96807700141ca8397204a3ff4818808f007500f60688ea0802f00bc0cf8003002e41547549031084a0f6403a8ba8802f00bc002839900c230940cf8003007a00fc74e8e91002e016c2a88137022a3aac3a480830aba432464a83cf050900fe01e802f000a0e640308c251b1a067c0418151007e01040fd80451ee61524375855d0bca284481a4045832e1d0c51880b313310106077895c807f00140418061184a00bc0cf80b103f6025c2238343050a07643a1403d807a034c71d403d805e07ec01dc0d31cc500be002839301a600bc8dd80a7232100d61e58953029e023c1da904a805f3fa472e8fd9011e3f1a002d0b90142001401f8085001a453c01e803b02ae44847a9866301c60fec1d585290a2e0344069803502a602fc017403d810a451c051403b810a453c01f8fa7206e40c4296815722423d4c33180e30756145c7b9803b01a2034c01a81bf1d3a3354731402f9cde41747548f83010e070c01740179d4e109474e4005a172057a001cf2f00823c840228003000a02347938f3901a207ec73e40059e7201140208f21072638140018f35000a04a40248507002e017479f8e450cde01cc3d38765007a052c0f783b30f863cea022c00500823c8479c8091017e01147028f2701e23cd2002c005075601047908f39012202fc0228e051e4e3cd48a7914700c600348e180531e7e3d040c98f3d0a5a19a42a985eb0ace17943d287a71106073c5ea40058756010479080cf1e7201bc70280051e4e154402f80d11cf9017e02c805e80df033c0208f21000601c48c8808c80db033c00f81d7073101060208f39011e391202fc3d9033901060698e0501d601040fe832b02790106195801e8007010419b8391072e378c70281e91e4e3ce466e8ce1000645cc0918e451e7602ec785400387223c9c02083ab1e5e0e5c702805500be3aec013806d080e000c03b81a10dc1)) (q (ReplayFast.packedGroup 4 0x238427887d9245e02a40578583030632e2003c0030032001449882e5000e261c10e81fd0012082c4c4908712d900260028019000e08740fe8201126200044c3800305ca254c4c58961074225b425f908709e22624007872f0181001e00c8931000e241c005898b0012089c4c48c3712d9002600c8931000e241c16280090005002e0038907003224c4001801d12ee05fc4b64007803224c4001808113120b24003800999fa25da003c001003224c404089890006254c09a801d000e262c1fe84e118c215f44b04007803224c40408989001a000c100801d1a86262a001c151113a00640a8888f112e001403e8015004a227c0fe80088003001c00080190006167c49840038032001c0a8888f000215fc002893500160044499801300fa168c49b80b9171e1a7449687d9040207f400f906b182a1ea42558405000606a2009c007003224c2008c00700320044002400b800e0064002800b00230054498400b800e0064065400780160004011859f000a005403e857f000e004400b8601004e004a00bc01712f5009e4fd86010fb220744bc4007800a008c00a80010b3e002c2fd85a3021205440fe801f004a020c03a84df01fa009c25880070265009e45e8921000f0834003400b80020014011807d0b3e05440138025112e228c45081fd0015) (q (ReplayFast.packedGroup 3 0x8040fe822912e201d4261800c801f002400182e5000a001c03e9087001e26440be897c801f002400182e5210e004407a802b001d00460008005129e05f44ab400f897e0024003800302a2001403a882b07420044007817d1206056c4f58050802300240028007002a01f400180171242242c479820103fa13c40bd872f251e042418881590136160c0c18020801700240028007002a01f4001800112aa263c4b784bf001625e410081fd0452263403a800d874213c469f400b80061a2c004800710ee01d2004c005000e005403e8003000200644938937126603d45c7890f125a08040fe8229126a24a4261882b0742) (ReplayFast.packedGroup 1 0x9000a001c03e80030016000467e8b8f00350006004800100160014003807d0006003c4b48973129a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31065 : (runProg 6 (evenMask 217) (s31065,get4 s31065 0) p31065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s31065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4139 u14 14) u78 78),(R (R Z7742 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),(R Z5307 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,(R Z6006 u116 116),Z2107,Z2107⟩,⟨Z2958,(R (R Z6763 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z183,Z4687,Z183,Z183⟩,⟨Z1452,(R (R Z5490 u56 56) u106 106),Z1452,Z1452⟩,⟨(R (R Z2290 u76 76) u106 106),Z6156,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3101 u128 128),Z7085,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u12 Z517 12),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1592 93),Z5666,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6400 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3465,(R (R Z7319 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z971 83),(R (R Z5184 u14 14) u78 78),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1832,(R Z5796 u106 106),Z1832,Z1832⟩,⟨Z2742,Z6584,Z2742,Z2742⟩,⟨Z3733,(R Z7555 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4167 u14 14) u78 78),(R Z7773 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨Z1336,Z5373,Z1336,Z1336⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R Z2996 u106 106),(R Z6842 u116 116),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5071 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1483 29),Z5542,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6197,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7151 u64 64) u104 104) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5136 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5707,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6482 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R (R Z7361 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u83 Z1023 83),Z5209,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u45 Z1873 45),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,(R Z6620 u104 104),Z2775,Z2775⟩,⟨Z3773,(R Z7655 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u106 106),(R (R Z7803 u104 104) u116 116),(R u65 Z66 65)⟩,⟨Z1356,Z5403,Z1356,Z1356⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨Z3030,Z6918,Z3030,Z3030⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5088 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1499 93),Z5585,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R Z6246 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3261 u128 128),Z7205,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5152 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1760 u106 106),(R Z5736 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2554 113),(R Z6518 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R Z7397 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z1111,Z5249,Z1111,Z1111⟩,⟨Z1967,(R Z5846 u106 106),Z1967,Z1967⟩,⟨Z2807,(R (R Z6651 u64 64) u128 128),Z2807,Z2807⟩,⟨Z3845,(R Z7688 u28 28),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4556,(R (R Z7848 u64 64) u128 128),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1395 83),(R Z5450 u56 56),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u12 Z2246 12),(R Z6124 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3049,Z7004,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5104 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),(R Z5621 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R (R Z6292 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3353,(R Z7257 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z907,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103),Z907,Z907⟩,⟨Z1815,(R Z5767 u103 103),Z1815,Z1815⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6550,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3689,Z7524,Z3689,Z3689⟩⟩,⟨⟨Z1172,Z5279,Z1172,Z1172⟩,⟨Z1996,Z5962,Z1996,Z1996⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6690,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3878,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4144 u14 14) u78 78),(R Z7748 u116 116),(R u1 Z11 1)⟩,⟨(R u93 Z1287 93),Z5313,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z6014,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2967,(R (R Z6805 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5059 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1462 u76 76),(R Z5504 u56 56),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6164,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7093,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z531,(R (R Z5124 u14 14) u78 78),Z531,Z531⟩,⟨Z1606,(R Z5672 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z6456 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,(R Z7341 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R (R Z5188 u14 14) u56 56) u78 78),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1836,(R Z5801 u106 106),Z1836,Z1836⟩,⟨(R Z2755 u56 56),Z6596,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3739,(R (R Z7565 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4175 u14 14) u56 56) u78 78),Z7778,(R u1 Z38 1)⟩,⟨Z1343,Z5381,Z1343,Z1343⟩,⟨Z2203,(R Z6058 u28 28),Z2203,Z2203⟩,⟨Z3000,(R Z6856 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5075 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1487 93),Z5556,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z6204 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7162 u64 64) u116 116) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5713 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2522,Z2522⟩,⟨Z3589,(R Z7370 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u29 Z1044 29),Z5226,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R (R Z5824 u56 56) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2779,Z2779⟩,⟨Z3797,(R (R Z7660 u88 88) u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4273,(R (R (R (R Z7807 u64 64) u104 104) u116 116) u128 128),(R u65 Z70 65)⟩,⟨Z1360,(R Z5413 u56 56),Z1360,Z1360⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨Z3034,(R Z6948 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z343,(R (R Z5092 u14 14) u78 78),Z343,Z343⟩,⟨(R u29 Z1504 29),Z5596,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6260,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,(R (R Z7227 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5156 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1765,(R Z5743 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z6528 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,(R Z7505 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z1138,(R Z5254 u56 56),Z1138,Z1138⟩,⟨(R Z1972 u104 104),(R Z5850 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2818,(R Z6658 u116 116),Z2818,Z2818⟩,⟨Z3854,(R (R Z7697 u28 28) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4567,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,Z5459,Z1402,Z1402⟩,⟨(R u12 Z2252 12),Z6134,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3054,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z459,(R (R (R Z5108 u14 14) u78 78) u106 106),Z459,Z459⟩,⟨(R u29 Z1564 29),(R Z5630 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6362,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R (R Z7266 u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z924,(R (R (R Z5172 u14 14) u78 78) u106 106),Z924,Z924⟩,⟨Z1820,Z5776,Z1820,Z1820⟩,⟨(R Z2651 u56 56),Z6558,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3696,Z7532,Z3696,Z3696⟩⟩,⟨⟨(R u83 Z1191 83),(R Z5286 u103 103),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2003,(R Z5986 u28 28),Z2003,Z2003⟩,⟨Z2893,(R (R Z6698 u64 64) u128 128),Z2893,Z2893⟩,⟨Z3882,(R (R (R (R Z7722 u28 28) u64 64) u116 116) u128 128),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u14 14) u78 78),(R (R (R Z7758 u64 64) u116 116) u128 128),(R u65 Z21 65)⟩,⟨(R Z1304 u81 81),(R Z5320 u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨Z2979,(R Z6830 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5063 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z5522,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R Z6185 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z555,(R (R Z5128 u14 14) u78 78),Z555,Z555⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5680 u103 103) u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3542,(R (R Z7345 u28 28) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R (R Z5192 u14 14) u78 78),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1846,Z5809,Z1846,Z1846⟩,⟨Z2764,(R Z6602 u104 104),Z2764,Z2764⟩,⟨Z3759,(R (R (R Z7637 u28 28) u88 88) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4183 u14 14) u78 78),(R (R (R Z7786 u64 64) u116 116) u128 128),(R u1 Z42 1)⟩,⟨Z1347,(R Z5391 u103 103),Z1347,Z1347⟩,⟨Z2210,Z6066,Z2210,Z2210⟩,⟨Z3009,(R Z6863 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z318,(R (R (R Z5080 u14 14) u78 78) u103 103),Z318,Z318⟩,⟨(R u93 Z1491 93),(R (R Z5562 u56 56) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6214,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),Z7179,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z5144 u14 14) u56 56) u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1733,(R (R Z5725 u103 103) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2526 49),(R Z6500 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3615,(R Z7377 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1082 93),Z5234,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R (R Z5834 u56 56) u103 103),Z1937,Z1937⟩,⟨Z2783,(R Z6632 u116 116),Z2783,Z2783⟩,⟨Z3813,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4336,(R (R (R Z7817 u64 64) u104 104) u128 128),(R u1 Z89 1)⟩,⟨(R Z1383 u28 28),Z5430,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2238,(R (R Z6098 u64 64) u128 128),Z2238,Z2238⟩,⟨Z3041,(R Z6953 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5096 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1527 93),Z5605,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R Z6270 u116 116),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3328,(R (R Z7240 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5160 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1787,Z5756,Z1787,Z1787⟩,⟨(R u49 Z2578 49),Z6536,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z1143 u88 88),Z5268,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u104 104),(R Z5864 u56 56),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,(R Z6666 u116 116),Z2831,Z2831⟩,⟨Z3861,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R Z4595 u106 106),Z141,Z141⟩,⟨Z1409,(R Z5477 u56 56),Z1409,Z1409⟩,⟨(R u12 Z2258 12),Z6142,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5112 u14 14) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1568 29),Z5641,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u64 64),Z6374,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3432,(R (R Z7277 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R Z930 u81 81),(R (R (R Z5176 u14 14) u78 78) u106 106),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1824,Z5782,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3710,Z7537,Z3710,Z3710⟩⟩,⟨⟨Z1202,(R (R Z5294 u56 56) u106 106),Z1202,Z1202⟩,⟨Z2041,Z5992,Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z3958 u56 56),(R (R (R Z7732 u28 28) u64 64) u128 128),(R Z3958 u56 56),(R Z3958 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7769 u104 104),(R u65 Z27 65)⟩,⟨(R Z1329 u28 28),Z5353,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2158,Z6030,Z2158,Z2158⟩,⟨Z2990,(R Z6835 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5067 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),(R Z5528 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z6190 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z7137 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5132 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5691 u106 106),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6472 u88 88) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1005,Z5202,Z1005,Z1005⟩,⟨(R (R Z1865 u104 104) u116 116),Z5814,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2771,(R Z6612 u104 104),Z2771,Z2771⟩,⟨Z3764,(R Z7645 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4199,(R (R Z7796 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1351,(R Z5398 u106 106),Z1351,Z1351⟩,⟨Z2217,Z6074,Z2217,Z2217⟩,⟨Z3023,Z6887,Z3023,Z3023⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5084 u14 14) u56 56) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1495 93),(R Z5570 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6222,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3255,Z7185,Z3255,Z3255⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5148 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1751,(R Z5730 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R (R Z6510 u28 28) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,(R (R (R Z7387 u64 64) u116 116) u128 128),Z3619,Z3619⟩⟩,⟨⟨Z1095,(R Z5240 u106 106),Z1095,Z1095⟩,⟨Z1948,(R (R Z5839 u56 56) u106 106),Z1948,Z1948⟩,⟨Z2787,Z6640,Z2787,Z2787⟩,⟨Z3821,(R Z7671 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4520,(R (R Z7829 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1390,(R Z5435 u103 103),Z1390,Z1390⟩,⟨Z2242,Z6106,Z2242,Z2242⟩,⟨Z3045,(R (R Z6974 u88 88) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5100 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),Z5615,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z6280,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,(R Z7249 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5164 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1800,Z5760,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6542,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,(R Z7518 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z1148,Z5272,Z1148,Z1148⟩,⟨Z1984,Z5954,Z1984,Z1984⟩,⟨(R Z2838 u103 103),Z6676,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3873,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4627 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1444,(R Z5483 u103 103),Z1444,Z1444⟩,⟨Z2273,(R Z6148 u116 116),Z2273,Z2273⟩,⟨Z3088,Z7054,Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5116 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1582 93),Z5654,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6386,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,Z7310,Z3460,Z3460⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5180 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1828,(R (R Z5792 u56 56) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6573,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3718,Z7547,Z3718,Z3718⟩⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z5299 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5998 u104 104),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2942,(R Z6753 u28 28),Z2942,Z2942⟩,⟨(R (R Z4131 u14 14) u78 78),Z7738,(R (R Z4131 u14 14) u78 78),(R (R Z4131 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4140 u14 14) u78 78),(R Z7744 u104 104),(R u1 Z6 1)⟩,⟨Z1278,(R Z5309 u56 56),Z1278,Z1278⟩,⟨(R u109 Z2121 109),(R Z6008 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2959,(R Z6768 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z186 72),(R Z4709 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1454,Z5496,Z1454,Z1454⟩,⟨(R (R Z2291 u76 76) u106 106),Z6158,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3102 u116 116),Z7086,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5121 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1593 93),Z5667,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R (R Z6450 u28 28) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,(R Z7334 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u83 Z979 83),(R (R Z5185 u14 14) u78 78),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1833,(R (R Z5798 u56 56) u106 106),Z1833,Z1833⟩,⟨Z2743,Z6586,Z2743,Z2743⟩,⟨Z3735,(R (R (R Z7556 u64 64) u116 116) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4168 u14 14) u78 78),(R Z7774 u104 104),Z35⟩,⟨Z1337,(R Z5374 u103 103),Z1337,Z1337⟩,⟨Z2197,Z6048,Z2197,Z2197⟩,⟨(R Z2997 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5072 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1484 93),(R Z5551 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6198,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,Z7154,Z3183,Z3183⟩⟩,⟨⟨Z564,(R (R Z5137 u14 14) u78 78),Z564,Z564⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5708,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6484 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7362 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z1029,Z5210,Z1029,Z1029⟩,⟨(R u109 Z1905 109),(R (R Z5820 u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,(R Z6622 u104 104),Z2776,Z2776⟩,⟨Z3793,(R Z7656 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R (R Z7804 u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z1357,(R Z5404 u56 56),Z1357,Z1357⟩,⟨Z2229,Z6084,Z2229,Z2229⟩,⟨Z3031,(R Z6921 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5089 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1500,Z5586,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6254,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z7206,Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5153 u14 14) u56 56) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1761,(R Z5737 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R Z6520 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,(R (R Z7501 u28 28) u88 88),Z3639,Z3639⟩⟩,⟨⟨Z1114,(R Z5250 u103 103),Z1114,Z1114⟩,⟨Z1968,(R (R Z5847 u56 56) u106 106),Z1968,Z1968⟩,⟨(R Z2810 u56 56),(R (R Z6652 u64 64) u128 128),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3848,(R (R Z7689 u28 28) u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4560 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1396,Z5451,Z1396,Z1396⟩,⟨Z2248,(R Z6128 u28 28),Z2248,Z2248⟩,⟨Z3050,(R (R Z7008 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5105 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),Z5624,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z6354 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩,⟨⟨Z920,(R (R (R Z5169 u14 14) u78 78) u103 103),Z920,Z920⟩,⟨(R Z1817 u103 103),(R Z5768 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6552,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3690,(R Z7525 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z1174 u19 19),Z5282,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1998,Z5974,Z1998,Z1998⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6692,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨Z3879,(R (R Z7719 u28 28) u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4147 u14 14) u78 78),Z7751,(R u1 Z18 1)⟩,⟨(R u93 Z1292 93),Z5317,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z6016,Z2145,Z2145⟩,⟨Z2970,(R (R Z6818 u28 28) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5060 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1463 u76 76),Z5506,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2297 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7094 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z550,(R (R Z5125 u14 14) u78 78),Z550,Z550⟩,⟨(R (R Z1627 u16 16) u28 28),Z5674,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2495 49),(R Z6458 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,(R (R (R Z7342 u64 64) u88 88) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R (R (R Z5189 u14 14) u56 56) u78 78),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1837,(R Z5803 u56 56),Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R (R Z6598 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3741,(R (R Z7634 u28 28) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4176 u14 14) u56 56) u78 78),(R (R Z7781 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1344,(R Z5386 u56 56),Z1344,Z1344⟩,⟨Z2204,(R Z6060 u28 28),Z2204,Z2204⟩,⟨Z3004,(R (R Z6857 u104 104) u116 116),Z3004,Z3004⟩⟩,⟨⟨Z300,(R (R Z5077 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1488 93),Z5557,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z6209 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),(R (R Z7169 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1712,(R Z5717 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R Z6494 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R (R Z7371 u104 104) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5228 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z5825 u103 103),Z1924,Z1924⟩,⟨Z2780,(R (R (R Z6627 u64 64) u104 104) u128 128),Z2780,Z2780⟩,⟨Z3799,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4280,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u65 Z71 65)⟩,⟨Z1376,(R Z5414 u56 56),Z1376,Z1376⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨Z3035,Z6949,Z3035,Z3035⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5093 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1505 29),(R Z5600 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6262 u104 104),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3320,(R Z7231 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1770,Z5745,Z1770,Z1770⟩,⟨Z2575,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2575,Z2575⟩,⟨Z3645,(R (R Z7506 u88 88) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z1139,Z5256,Z1139,Z1139⟩,⟨(R Z1973 u104 104),(R Z5851 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,(R Z6660 u116 116),Z2820,Z2820⟩,⟨Z3855,(R Z7698 u28 28),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4589 u103 103),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1403 83),Z5464,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2254,Z6136,Z2254,Z2254⟩,⟨Z3055,Z7017,Z3055,Z3055⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5109 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1565 29),(R Z5631 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6364,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z926,(R (R (R Z5173 u14 14) u78 78) u106 106),Z926,Z926⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨Z2652,Z6560,Z2652,Z2652⟩,⟨Z3703,(R Z7533 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u83 Z1192 83),(R (R Z5288 u56 56) u103 103),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2031,(R Z5988 u28 28),Z2031,Z2031⟩,⟨(R u49 Z2895 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3883,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4155 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1307,(R Z5323 u56 56),Z1307,Z1307⟩,⟨Z2152,Z6024,Z2152,Z2152⟩,⟨Z2983,(R (R Z6831 u28 28) u104 104),Z2983,Z2983⟩⟩,⟨⟨Z244,(R (R Z5064 u14 14) u78 78),Z244,Z244⟩,⟨(R u29 Z1469 29),Z5523,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),(R Z6186 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7121 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z556,(R (R Z5129 u14 14) u78 78),Z556,Z556⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5681 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6466 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R Z7346 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z989,Z5193,Z989,Z989⟩,⟨Z1848,(R Z5811 u56 56),Z1848,Z1848⟩,⟨Z2768,(R (R Z6606 u104 104) u116 116),Z2768,Z2768⟩,⟨Z3760,(R (R Z7639 u28 28) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4184 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1348,(R (R Z5393 u56 56) u103 103),Z1348,Z1348⟩,⟨Z2211,Z6068,Z2211,Z2211⟩,⟨Z3012,(R (R Z6868 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z320,(R (R (R Z5081 u14 14) u78 78) u106 106),Z320,Z320⟩,⟨(R u93 Z1492 93),(R Z5565 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6216,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u64 64),(R Z7180 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,(R (R Z5145 u14 14) u78 78),Z618,Z618⟩,⟨Z1735,(R Z5726 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R (R Z6502 u28 28) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3616,Z7380,Z3616,Z3616⟩⟩,⟨⟨(R u93 Z1083 93),Z5236,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z5836 u103 103),Z1940,Z1940⟩,⟨Z2784,Z6636,Z2784,Z2784⟩,⟨Z3816,(R (R Z7667 u88 88) u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4380,(R Z7821 u116 116),(R u1 Z90 1)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5431,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2239,(R (R Z6100 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3042,Z6955,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5097 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R Z6272 u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,(R Z7241 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R (R Z5161 u14 14) u56 56) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1788,(R Z5757 u56 56),Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R Z6538 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3656,(R Z7513 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5269 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1978,Z5867,Z1978,Z1978⟩,⟨(R Z2834 u103 103),(R Z6668 u116 116),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3864,(R (R Z7705 u28 28) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4596 u106 106),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1440,Z5478,Z1440,Z1440⟩,⟨(R u12 Z2260 12),Z6143,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7033 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5113 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1569 29),Z5646,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),(R Z6378 u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3434,(R (R (R Z7282 u64 64) u116 116) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R Z931 u81 81),(R (R (R Z5177 u14 14) u78 78) u106 106),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1825,(R Z5783 u56 56),Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,(R (R Z7538 u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨Z1203,(R Z5295 u106 106),Z1203,Z1203⟩,⟨(R Z2052 u8 8),Z5993,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2928 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R (R Z4123 u14 14) u78 78),(R Z7733 u104 104),(R (R Z4123 u14 14) u78 78),(R (R Z4123 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R (R Z7770 u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R Z1330 u28 28),(R Z5356 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2159,Z6034,Z2159,Z2159⟩,⟨(R Z2993 u106 106),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5068 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1475 29),Z5529,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),(R Z6191 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),Z7138,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5133 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5694 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6474 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7353,Z3566,Z3566⟩⟩,⟨⟨Z1008,(R Z5204 u56 56),Z1008,Z1008⟩,⟨(R (R Z1867 u104 104) u116 116),Z5815,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2772,(R Z6614 u104 104),Z2772,Z2772⟩,⟨Z3765,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R (R Z7797 u104 104) u116 116),(R u65 Z63 65)⟩,⟨Z1353,(R (R Z5399 u56 56) u106 106),Z1353,Z1353⟩,⟨Z2220,Z6076,Z2220,Z2220⟩,⟨Z3026,(R (R Z6900 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z5085 u14 14) u78 78),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5577 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6226,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3258 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1754,(R Z5731 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R (R Z6512 u28 28) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,(R (R Z7391 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z1096,Z5241,Z1096,Z1096⟩,⟨Z1956,(R Z5840 u106 106),Z1956,Z1956⟩,⟨Z2801,Z6644,Z2801,Z2801⟩,⟨Z3823,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4524 u103 103),(R (R Z7832 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u83 Z1391 83),Z5437,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2243,Z6108,Z2243,Z2243⟩,⟨Z3046,(R Z6975 u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5101 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1535 93),(R Z5617 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6282,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,Z7250,Z3341,Z3341⟩⟩,⟨⟨Z883,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z883,Z883⟩,⟨(R Z1812 u103 103),(R Z5762 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6544,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3677,(R Z7519 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z1151,Z5276,Z1151,Z1151⟩,⟨Z1987,Z5956,Z1987,Z1987⟩,⟨(R Z2839 u103 103),Z6680,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3874,(R (R Z7712 u28 28) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4647 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1446,(R (R Z5484 u56 56) u103 103),Z1446,Z1446⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,⟨Z3094,(R Z7057 u28 28),Z3094,Z3094⟩⟩,⟨⟨Z512,(R (R Z5117 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1583 93),(R Z5655 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6390,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3462,Z7311,Z3462,Z3462⟩⟩,⟨⟨(R u83 Z967 83),(R (R Z5181 u14 14) u78 78),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1829,(R Z5793 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2720 113),Z6576,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3719,Z7548,Z3719,Z3719⟩⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z5302,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6000 u104 104),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2946,Z6755,Z2946,Z2946⟩,⟨(R (R Z4132 u14 14) u78 78),Z7739,(R (R Z4132 u14 14) u78 78),(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4141 u14 14) u78 78),(R Z7746 u104 104),(R u1 Z8 1)⟩,⟨(R u93 Z1281 93),Z5311,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6010,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,(R (R Z6778 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z5057 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1457,(R Z5499 u56 56),Z1457,Z1457⟩,⟨(R (R Z2292 u76 76) u106 106),Z6160,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z3103 u116 116) u128 128),(R Z7089 u116 116),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5122 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1594 93),(R Z5668 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),(R (R Z6452 u28 28) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R (R Z7335 u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u83 Z980 83),(R (R Z5186 u14 14) u78 78),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1834,(R Z5799 u106 106),Z1834,Z1834⟩,⟨Z2752,Z6588,Z2752,Z2752⟩,⟨Z3737,Z7562,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4171 u14 14) u78 78),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u1 Z36 1)⟩,⟨Z1341,Z5376,Z1341,Z1341⟩,⟨Z2198,(R Z6054 u88 88),Z2198,Z2198⟩,⟨(R Z2998 u106 106),(R Z6848 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5073 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1485 93),(R Z5552 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6200,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),Z7155,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5138 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5709 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6486 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z7364 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5213,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u109 Z1906 109),(R (R Z5821 u103 103) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R Z6624 u104 104),Z2777,Z2777⟩,⟨Z3794,(R Z7658 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R (R Z7805 u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z1358,(R Z5408 u56 56),Z1358,Z1358⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨Z3032,(R (R Z6931 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5090 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6256,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7209 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5154 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u106 106),Z5740,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2556 113),(R Z6522 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,(R Z7502 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1120,(R Z5251 u106 106),Z1120,Z1120⟩,⟨Z1969,(R (R Z5848 u56 56) u106 106),Z1969,Z1969⟩,⟨Z2815,(R Z6654 u116 116),Z2815,Z2815⟩,⟨Z3850,(R (R Z7691 u28 28) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4563 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u83 Z1400 83),Z5453,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u12 Z2249 12),Z6130,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3051,(R Z7009 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5106 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1556 29),(R Z5626 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z6356 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,(R Z7259 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z921,(R (R (R Z5170 u14 14) u78 78) u103 103),Z921,Z921⟩,⟨Z1818,(R (R Z5770 u56 56) u106 106),Z1818,Z1818⟩,⟨(R Z2649 u56 56),Z6554,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3691,Z7527,Z3691,Z3691⟩⟩,⟨⟨(R u83 Z1186 83),Z5283,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1999,(R Z5982 u88 88),Z1999,Z1999⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),Z6694,(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩,⟨Z3880,(R (R Z7720 u28 28) u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4148 u14 14) u78 78),(R (R Z7753 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1293 93),Z5318,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2147,Z6018,Z2147,Z2147⟩,⟨Z2973,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5061 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1464 u76 76),Z5507,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2298 45),Z6170,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7111 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z551,(R (R Z5126 u14 14) u78 78),Z551,Z551⟩,⟨(R (R Z1628 u28 28) u64 64),Z5675,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2498 49),(R Z6460 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3531,(R Z7343 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5190 u14 14) u78 78),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1838,Z5804,Z1838,Z1838⟩,⟨Z2762,(R (R Z6599 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3756,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4179 u14 14) u78 78),(R Z7784 u116 116),(R u1 Z40 1)⟩,⟨Z1345,Z5388,Z1345,Z1345⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨Z3005,(R Z6859 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z314,(R (R Z5078 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1489 93),Z5558,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z6210 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7177 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5142 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1723,Z5720,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z6496 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R Z7375 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1076 93),Z5229,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,(R Z5826 u103 103),Z1930,Z1930⟩,⟨Z2781,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2781,Z2781⟩,⟨Z3800,(R (R Z7662 u88 88) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z87,(R Z4284 u103 103),(R (R (R Z7814 u64 64) u104 104) u128 128),Z87⟩,⟨(R (R Z1381 u19 19) u28 28),Z5422,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨Z3037,Z6950,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1507 29),(R Z5601 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R Z6264 u104 104),Z2382,Z2382⟩,⟨Z3326,(R Z7238 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z776,(R (R (R Z5158 u14 14) u78 78) u106 106),Z776,Z776⟩,⟨Z1783,(R Z5753 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2576 49),Z6533,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3647,(R Z7510 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z1140,Z5257,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z5852 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2822,(R Z6662 u116 116),Z2822,Z2822⟩,⟨Z3858,(R (R Z7699 u28 28) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4592 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1404 83),(R Z5473 u103 103),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u12 Z2255 12),(R Z6138 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3060,(R (R Z7021 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5110 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1566 29),(R Z5636 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6366,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,(R Z7272 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z927,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u106 106),Z927,Z927⟩,⟨Z1822,Z5778,Z1822,Z1822⟩,⟨(R Z2653 u56 56),Z6562,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3707,Z7534,Z3707,Z3707⟩⟩,⟨⟨(R u83 Z1193 83),(R Z5289 u103 103),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2032,Z5989,Z2032,Z2032⟩,⟨(R u49 Z2907 49),Z6704,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3885,(R Z7730 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4156 u14 14) u78 78),(R (R Z7765 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1327,(R Z5345 u106 106),Z1327,Z1327⟩,⟨Z2156,(R (R Z6026 u64 64) u128 128),Z2156,Z2156⟩,⟨Z2985,(R Z6832 u28 28),Z2985,Z2985⟩⟩,⟨⟨Z247,(R (R (R Z5065 u14 14) u78 78) u103 103),Z247,Z247⟩,⟨(R u29 Z1471 29),(R Z5525 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2310 45),(R Z6187 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,(R (R (R Z5130 u14 14) u78 78) u103 103),Z557,Z557⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5683 u56 56) u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6468 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,(R (R Z7347 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z1001,Z5194,Z1001,Z1001⟩,⟨Z1853,(R Z5812 u56 56),Z1853,Z1853⟩,⟨Z2769,(R (R Z6608 u104 104) u116 116),Z2769,Z2769⟩,⟨Z3762,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4187 u14 14) u78 78),(R (R Z7793 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1349,(R Z5396 u103 103),Z1349,Z1349⟩,⟨Z2212,(R Z6070 u104 104),Z2212,Z2212⟩,⟨Z3017,(R (R (R Z6873 u64 64) u116 116) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5082 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1493 93),(R (R Z5568 u56 56) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6218,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z7181,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5146 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R (R Z5728 u56 56) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3617,(R (R Z7382 u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨(R u93 Z1088 93),Z5238,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,(R Z5837 u103 103),Z1943,Z1943⟩,⟨Z2785,Z6638,Z2785,Z2785⟩,⟨Z3818,(R Z7668 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4395 u106 106),(R (R (R Z7822 u64 64) u116 116) u128 128),(R u1 Z92 1)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5432,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨Z2240,Z6101,Z2240,Z2240⟩,⟨Z3043,Z6957,Z3043,Z3043⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z5098 u14 14) u56 56) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1530 93),Z5611,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6274,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,(R (R Z7242 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5162 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1789,Z5758,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6540 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3672,(R Z7515 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5270 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1981,(R Z5870 u56 56),Z1981,Z1981⟩,⟨(R Z2836 u103 103),(R (R (R Z6672 u64 64) u116 116) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3866,(R (R (R Z7706 u28 28) u104 104) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4623 u103 103) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1441,Z5479,Z1441,Z1441⟩,⟨(R u12 Z2261 12),Z6144,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7037,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5114 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1580 93),Z5650,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6382,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3437,(R (R Z7286 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5178 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1826,(R Z5784 u56 56),Z1826,Z1826⟩,⟨(R u113 Z2713 113),(R Z6570 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3715,Z3715⟩⟩,⟨⟨Z1206,(R Z5296 u106 106),Z1206,Z1206⟩,⟨(R (R Z2053 u8 8) u56 56),Z5994,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2933 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R (R Z4124 u14 14) u78 78),Z7734,(R (R Z4124 u14 14) u78 78),(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R Z7771 u104 104),(R u65 Z30 65)⟩,⟨(R Z1333 u28 28),(R Z5359 u56 56),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2160,Z6036,Z2160,Z2160⟩,⟨Z2994,(R Z6840 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5069 u14 14) u56 56) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1476 29),Z5531,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5134 u14 14) u56 56) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5701,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6476 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3568,(R Z7354 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u83 Z1017 83),Z5207,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5816,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2773,(R Z6616 u104 104),Z2773,Z2773⟩,⟨Z3767,(R (R Z7652 u88 88) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4220,(R Z7801 u104 104),(R u65 Z64 65)⟩,⟨Z1354,(R Z5400 u106 106),Z1354,Z1354⟩,⟨Z2223,(R Z6078 u116 116),Z2223,Z2223⟩,⟨Z3028,(R Z6906 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5086 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1497 93),(R Z5581 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3259 u128 128),(R Z7203 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z724,(R (R (R Z5150 u14 14) u78 78) u106 106),Z724,Z724⟩,⟨Z1757,(R Z5733 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2532 49),(R Z6514 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R (R Z7394 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z1107,Z5245,Z1107,Z1107⟩,⟨Z1957,(R Z5841 u106 106),Z1957,Z1957⟩,⟨Z2802,Z6648,Z2802,Z2802⟩,⟨Z3830,(R (R Z7674 u88 88) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4532,(R (R (R Z7836 u64 64) u116 116) u128 128),(R u65 Z115 65)⟩,⟨Z1393,Z5441,Z1393,Z1393⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨Z3047,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5102 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1552 u78 78),(R Z5618 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2396 45),(R (R Z6290 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3351,(R Z7251 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z894,(R (R (R Z5166 u14 14) u78 78) u103 103),Z894,Z894⟩,⟨(R Z1813 u103 103),(R (R Z5764 u56 56) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6546 u116 116),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3680,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨Z1158,(R Z5277 u103 103),Z1158,Z1158⟩,⟨Z1993,Z5958,Z1993,Z1993⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R Z6686 u64 64) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩,⟨Z3875,(R Z7715 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4651 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1448,(R Z5485 u103 103),Z1448,Z1448⟩,⟨Z2276,Z6152,Z2276,Z2276⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5118 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1590 93),(R Z5656 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2468 80),Z6394,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3463,(R Z7314 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z5182 u14 14) u78 78),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1830,(R Z5794 u103 103),Z1830,Z1830⟩,⟨Z2731,(R Z6578 u116 116),Z2731,Z2731⟩,⟨Z3722,(R (R Z7551 u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z5303 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2083,Z6001,Z2083,Z2083⟩,⟨Z2947,(R Z6756 u104 104),Z2947,Z2947⟩,⟨(R (R Z4135 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R (R Z4135 u14 14) u78 78),(R (R Z4135 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4143 u14 14) u78 78),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u1 Z10 1)⟩,⟨(R u93 Z1286 93),Z5312,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6012,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z6795 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5058 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1460 u76 76),(R Z5503 u56 56),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2293 u76 76),Z6162,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z3104 u116 116) u128 128),Z7090,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5123 u14 14) u56 56) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1595 93),Z5671,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),(R Z6454 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7336 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u83 Z981 83),(R (R (R Z5187 u14 14) u56 56) u78 78),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1835,(R Z5800 u106 106),Z1835,Z1835⟩,⟨Z2754,Z6592,Z2754,Z2754⟩,⟨Z3738,(R (R Z7563 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4172 u14 14) u78 78),(R Z7776 u116 116),(R u1 Z37 1)⟩,⟨Z1342,(R Z5378 u56 56),Z1342,Z1342⟩,⟨Z2199,(R Z6056 u88 88),Z2199,Z2199⟩,⟨Z2999,(R (R Z6855 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z292,(R (R Z5074 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1486 93),(R Z5555 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R Z6202 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5139 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6488 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3579,(R (R Z7369 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z1042,Z5225,Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R (R Z5822 u103 103) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,(R (R (R Z6625 u64 64) u104 104) u128 128),Z2778,Z2778⟩,⟨Z3795,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4256,(R (R Z7806 u104 104) u116 116),(R u65 Z69 65)⟩,⟨Z1359,(R Z5412 u56 56),Z1359,Z1359⟩,⟨Z2232,Z6088,Z2232,Z2232⟩,⟨Z3033,(R Z6947 u88 88),Z3033,Z3033⟩⟩,⟨⟨Z340,(R (R Z5091 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1502 29),(R Z5590 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6258,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,(R (R Z7214 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z750,(R (R Z5155 u14 14) u78 78),Z750,Z750⟩,⟨(R Z1763 u106 106),Z5742,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2557 113),(R Z6524 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,(R Z7503 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z1128,Z5252,Z1128,Z1128⟩,⟨(R Z1971 u104 104),(R (R Z5849 u56 56) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,(R Z6656 u116 116),Z2817,Z2817⟩,⟨Z3852,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4565,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1401 83),(R Z5456 u103 103),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u12 Z2251 12),Z6132,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3052,(R Z7011 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z455,(R (R (R Z5107 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨(R u29 Z1557 29),(R Z5629 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),(R Z6358 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3373,(R (R Z7264 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z923,(R (R (R Z5171 u14 14) u78 78) u103 103),Z923,Z923⟩,⟨Z1819,(R Z5771 u106 106),Z1819,Z1819⟩,⟨(R Z2650 u56 56),Z6556,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3694,Z7528,Z3694,Z3694⟩⟩,⟨⟨(R u83 Z1187 83),Z5284,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2001,(R Z5984 u88 88),Z2001,Z2001⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),Z6696,(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩,⟨Z3881,(R (R Z7721 u28 28) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4151 u14 14) u78 78),(R Z7757 u116 116),(R u65 Z20 65)⟩,⟨(R u93 Z1299 93),(R Z5319 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6020,Z2150,Z2150⟩,⟨Z2976,(R Z6829 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5062 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1465 u76 76),Z5512,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2300 45),Z6178,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7114 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z554,(R (R Z5127 u14 14) u78 78),Z554,Z554⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5679,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3540,(R Z7344 u28 28),Z3540,Z3540⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R (R Z5191 u14 14) u78 78),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1840,(R Z5807 u56 56),Z1840,Z1840⟩,⟨Z2763,(R (R Z6600 u64 64) u128 128),Z2763,Z2763⟩,⟨Z3758,(R (R Z7636 u28 28) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4180 u14 14) u78 78),(R Z7785 u116 116),(R u1 Z41 1)⟩,⟨Z1346,Z5389,Z1346,Z1346⟩,⟨Z2209,Z6064,Z2209,Z2209⟩,⟨Z3006,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z315,(R (R Z5079 u14 14) u78 78),Z315,Z315⟩,⟨(R u93 Z1490 93),(R Z5560 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z6212 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7178,Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5143 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z6498 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3614,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5231 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z5832 u56 56) u103 103),Z1936,Z1936⟩,⟨Z2782,(R Z6630 u116 116),Z2782,Z2782⟩,⟨Z3811,(R (R Z7663 u88 88) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z88,(R Z4297 u56 56),(R (R (R Z7816 u64 64) u104 104) u128 128),Z88⟩,⟨(R (R Z1382 u19 19) u28 28),Z5426,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨Z3038,Z6952,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),Z5603,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6267,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,(R Z7239 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5159 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1786,(R Z5754 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2577 49),Z6534,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R Z1142 u88 88),Z5262,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z5854,Z1975,Z1975⟩,⟨Z2828,(R Z6664 u116 116),Z2828,Z2828⟩,⟨Z3860,(R Z7703 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4593 u106 106),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1406 83),(R Z5474 u106 106),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u12 Z2257 12),(R Z6140 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3066,(R (R (R Z7026 u64 64) u116 116) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z5111 u14 14) u56 56) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1567 29),(R Z5637 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6368,Z2435,Z2435⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩,⟨⟨Z928,(R (R (R Z5175 u14 14) u78 78) u106 106),Z928,Z928⟩,⟨Z1823,Z5780,Z1823,Z1823⟩,⟨(R Z2654 u56 56),Z6564,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3708,Z7535,Z3708,Z3708⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5291 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2035,Z5990,Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3886,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z7768 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1328 u28 28),Z5346,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2157,(R (R Z6028 u64 64) u128 128),Z2157,Z2157⟩,⟨Z2987,(R (R Z6833 u28 28) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z5066 u14 14) u78 78) u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1472 29),Z5526,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z6189 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7136 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z558,(R (R (R Z5131 u14 14) u78 78) u106 106),Z558,Z558⟩,⟨(R u80 Z1644 80),(R Z5685 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R Z7351 u28 28),Z3559,Z3559⟩⟩,⟨⟨Z1002,(R Z5201 u106 106),Z1002,Z1002⟩,⟨Z1859,(R Z5813 u56 56),Z1859,Z1859⟩,⟨Z2770,(R Z6610 u104 104),Z2770,Z2770⟩,⟨Z3763,(R (R Z7644 u88 88) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4188 u14 14) u78 78),(R (R Z7795 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1350,(R Z5397 u106 106),Z1350,Z1350⟩,⟨Z2214,(R Z6072 u104 104),Z2214,Z2214⟩,⟨Z3018,(R (R Z6877 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5083 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1494 93),(R Z5569 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3237,(R Z7182 u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5147 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1750,(R Z5729 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R Z6508 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3618,(R Z7386 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z1091 u81 81),(R Z5239 u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1945,(R Z5838 u106 106),Z1945,Z1945⟩,⟨Z2786,Z6639,Z2786,Z2786⟩,⟨Z3820,(R Z7670 u88 88),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4472,(R (R Z7826 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u83 Z1388 83),Z5434,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨Z3044,(R Z6973 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z406,(R (R Z5099 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6278,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,Z7248,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5163 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z6541,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3674,(R (R Z7516 u28 28) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R Z1147 u88 88),Z5271,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,Z5899,Z1983,Z1983⟩,⟨(R Z2837 u103 103),Z6674,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3868,(R (R Z7710 u28 28) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4624 u103 103) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1443,Z5480,Z1443,Z1443⟩,⟨(R u12 Z2262 12),(R Z6146 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3082,(R Z7042 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5115 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1581 93),Z5652,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6384,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3439,(R Z7309 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z933 u81 81),(R (R (R Z5179 u14 14) u56 56) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1827,(R (R Z5789 u103 103) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R Z6572 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3716,(R Z7546 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z1212,(R Z5297 u106 106),Z1212,Z1212⟩,⟨(R (R Z2054 u8 8) u56 56),Z5996,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u113 Z2934 113),Z6748,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R Z4128 u14 14) u78 78),(R Z7735 u116 116),(R (R Z4128 u14 14) u78 78),(R (R Z4128 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4165 u14 14) u78 78),(R Z7772 u104 104),(R u65 Z32 65)⟩,⟨Z1335,(R Z5369 u56 56),Z1335,Z1335⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨(R Z2995 u106 106),Z6841,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z283,(R (R Z5070 u14 14) u78 78),Z283,Z283⟩,⟨(R u29 Z1477 29),Z5541,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),(R (R Z7146 u104 104) u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5135 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5704 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6480 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3569,(R Z7356 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u83 Z1018 83),Z5208,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5817 u103 103) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2774,(R Z6618 u104 104),Z2774,Z2774⟩,⟨Z3771,(R Z7653 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u103 103),(R (R (R Z7802 u64 64) u104 104) u128 128),(R u65 Z65 65)⟩,⟨Z1355,(R Z5402 u106 106),Z1355,Z1355⟩,⟨Z2224,(R Z6080 u116 116),Z2224,Z2224⟩,⟨Z3029,(R (R Z6916 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5087 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1498 93),(R Z5583 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6238,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3260 u128 128),(R Z7204 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5151 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1759 u106 106),(R Z5735 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2553 113),(R Z6516 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R (R Z7396 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z1108,Z5248,Z1108,Z1108⟩,⟨Z1960,(R Z5844 u106 106),Z1960,Z1960⟩,⟨Z2804,(R (R Z6649 u64 64) u128 128),Z2804,Z2804⟩,⟨Z3843,(R (R (R (R Z7677 u64 64) u88 88) u116 116) u128 128),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4555,(R (R (R Z7839 u64 64) u116 116) u128 128),(R u65 Z116 65)⟩,⟨(R u83 Z1394 83),(R Z5446 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2245,(R Z6122 u88 88),Z2245,Z2245⟩,⟨Z3048,(R (R Z7000 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5103 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z5619,Z1553,Z1553⟩,⟨(R u45 Z2397 45),(R (R Z6291 u64 64) u128 128),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3352,(R (R Z7256 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z906,(R (R (R Z5167 u14 14) u78 78) u103 103),Z906,Z906⟩,⟨(R Z1814 u103 103),(R Z5765 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6548 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3684,Z7522,Z3684,Z3684⟩⟩,⟨⟨(R Z1170 u19 19),(R Z5278 u106 106),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1995,Z5960,Z1995,Z1995⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R Z6688 u64 64) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩,⟨Z3876,(R Z7716 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4684,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1450,(R Z5487 u103 103),Z1450,Z1450⟩,⟨Z2285,Z6154,Z2285,Z2285⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7084 u28 28),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1591 93),Z5658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2474 80),(R (R Z6398 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3464,Z7316,Z3464,Z3464⟩⟩,⟨⟨(R u83 Z969 83),(R (R (R Z5183 u14 14) u56 56) u78 78),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1831,(R Z5795 u103 103),Z1831,Z1831⟩,⟨Z2734,(R Z6580 u116 116),Z2734,Z2734⟩,⟨Z3724,(R Z7553 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z1254,Z5306,Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6004,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,(R Z6758 u116 116),Z2952,Z2952⟩,⟨(R (R Z4136 u14 14) u78 78),(R Z7741 u104 104),(R (R Z4136 u14 14) u78 78),(R (R Z4136 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31065 ok31065)
