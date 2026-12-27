import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s27899 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 11543273516) (lf 155659) (lf 155659)) (node (lf 134702322573461) (lf 900814488709169196) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 1062934733740933134) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 7674584207470803320854) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3557007381) (lf 17046683715) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 139649654702126) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130531061630828592) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 9076590809066900946982) (lf 3383707) (lf 3383707))) (node (node (lf 352291) (lf 112155421147152) (lf 352291) (lf 352291)) (node (lf 1581241) (lf 9371900858127027437632) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 78074453098510) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 8707709976289488437388) (lf 117658213859356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15705145547) (lf 137998105640972) (lf 15705145547) (lf 15705145547)) (node (lf 68726792429645) (lf 6125057699778824273932) (lf 68726792429645) (lf 68726792429645)) (lf 3162487))) (node (node (node (lf 4764917767) (lf 918834384642531382) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407855638) (lf 9371900847131911159852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 1130504671606538262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023609) (lf 6494001601647080685604) (lf 2023609) (lf 2023609))) (node (node (lf 47832447049751) (lf 1144001175226662928) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 12080234548) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 1130517868833275972) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 891809489148756016) (lf 3375389) (lf 3375389))) (node (node (lf 15436464295) (lf 1144052852273938448) (lf 15436464295) (lf 15436464295)) (node (lf 14295834821) (lf 1144024264971239496) (lf 14295834821) (lf 14295834821)) (node (lf 6778560549) (lf 828752500516913188) (lf 6778560549) (lf 6778560549)) (lf 3539279)) (node (node (lf 96218744414351) (lf 7527082316872943042590) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 108862054137926) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 891789697939456012) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408255))) (node (node (node (lf 1171471) (lf 1144019866924638272) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 100067235512366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 137999715860516) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050138345532) (lf 9076590807967389319204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 253979) (lf 1008901980485435408) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 138002668650576) (lf 6510338127) (lf 6510338127)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407))) (node (node (lf 90068884478223274941366282) (lf 8264925057125391384604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1107982274484158512) (lf 7449927719) (lf 7449927719)) (lf 3473755)) (node (node (lf 35737416622097) (lf 10603839518) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465414) (lf 138005219180662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986913395) (lf 7674638246268285353998) (lf 7986913395) (lf 7986913395)) (lf 548880))) (node (node (node (lf 11678236815) (lf 138546787237955) (lf 11678236815) (lf 11678236815)) (node (lf 12953526453) (lf 9371864819434403758126) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 1130531060959739942) (lf 778333) (lf 778333)) (node (lf 17114603713) (lf 8707755005684329529380) (lf 17114603713) (lf 17114603713))) (node (node (lf 10551960982613777399822) (lf 12214255632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 9298167919530025418806) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1071984265065775208) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031)) (node (node (lf 90673421238059478307651620) (lf 9371810766343270563868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 1144052852273938510) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 114358336815184) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178857)) (node (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 1062934733606715404) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 8781442893991406600212) (lf 16980549861) (lf 16980549861)) (lf 810734798842003486)))) (node (node (node (node (lf 1220745) (lf 864790088998453300) (lf 1220745) (lf 1220745)) (node (lf 6936804533563976614036) (lf 9371846803936382615596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 747682760227078164) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 6789149499130388987926) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645553156114) (lf 864776894657298448) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564827) (lf 100067638165556) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1130538758212337712) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 7674728331454972461094) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927599370608674) (lf 1144026463994478608) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 828743704423890964) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 61026184060943) (lf 9298167905236374257692) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 85222218596374) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 7305649320498383061004) (lf 139104127639757) (lf 139104127639757)) (lf 3449251))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (node (lf 105015777091751) (lf 9298167914032467279916) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 747687708499165220) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 7674593222366639472676) (lf 16443580601) (lf 16443580601))) (node (node (lf 14362787991) (lf 864785690750451728) (lf 14362787991) (lf 14362787991)) (node (lf 4094009373) (lf 9371900851529957670964) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 138001863344196) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 8707800048277673082928) (lf 3490077) (lf 3490077))) (node (node (lf 3825524773) (lf 6715389547731715719196) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276964864197) (lf 123158724870216) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443613413) (lf 1062939681140604964) (lf 16443613413) (lf 16443613413)) (lf 3277139)) (node (node (lf 7010555477762724118670) (lf 100066161770526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 9127526427) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291535) (lf 6051207674188580175886) (lf 69826438291535) (lf 69826438291535)) (lf 3539327))) (node (node (node (lf 43431850270727) (lf 1144024264971190339) (lf 43431850270727) (lf 43431850270727)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 1071946881670430756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9335178535360133824700) (lf 828752497295687716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 864790088797028368) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 112162400469046) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1130533262801600592) (lf 8523604055) (lf 8523604055)) (node (lf 3326251) (lf 8560226106682844512324) (lf 3326251) (lf 3326251))) (node (node (lf 128654538801323) (lf 7896017197248293535772) (lf 128654538801323) (lf 128654538801323)) (node (lf 48933703852103) (lf 139651667968076) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 101164197281848) (lf 16040927463) (lf 16040927463)) (lf 3408225)) (node (node (lf 4362477585) (lf 9371900839435329765406) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644899552838074382) (lf 1130493675819008012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243)) (lf 810733699330375708))) (node (node (node (lf 44533509398543) (lf 14227767363) (lf 44533509398543) (lf 44533509398543)) (node (lf 499755) (lf 1135002771931119662) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1130534359494672422) (lf 761883) (lf 761883)) (node (lf 139654889996480) (lf 936838888352776228) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 8191210140077751713934) (lf 918839882200645648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 639588122027474956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 95119232770189) (lf 112160655638556) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 9298167936022699835476) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 127552476479576) (lf 1925227) (lf 1925227)) (lf 3342701)) (node (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 738675560569667598) (lf 14027423944) (lf 14027423944)) (node (lf 16443547829) (lf 882786896731209748) (lf 16443547829) (lf 16443547829)) (lf 918821190502998046)))) (node (node (node (node (lf 1351821) (lf 954862082686738484) (lf 1351821) (lf 1351821)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130517865612050452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 7305739397988488773654) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295670933) (lf 1144000075715018768) (lf 14295670933) (lf 14295670933)) (node (lf 2056371) (lf 7822284277342989189172) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 138001058037816) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 9002947947960004640806) (lf 3457297) (lf 3457297))) (node (node (lf 15369412773) (lf 139646433083408) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115943860034904130) (lf 9372081002112122585152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 792716006916489238) (lf 7852597349) (lf 7852597349)) (lf 3244363)) (node (node (lf 91276186993368266130636814) (lf 9372080982320913285148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 137999850471462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 9002749775282748817420) (lf 139104127590573) (lf 139104127590573)) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 918839882200670272) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 9372080991117006307372) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 828752501791981604) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 8781397866791225835556) (lf 1040507) (lf 1040507))) (node (node (lf 5973155863) (lf 11543085072) (lf 5973155863) (lf 5973155863)) (node (lf 12953559213) (lf 138550545711156) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1130533261996294212) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 882806687940509752) (lf 3440927) (lf 3440927))) (node (node (lf 7046897703) (lf 94568469331996) (lf 7046897703) (lf 7046897703)) (node (lf 98531217785703672605851654) (lf 954875276826361932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 91268592631846) (lf 16443547813) (lf 16443547813)) (lf 3408215)) (node (node (lf 8781505959783715618958) (lf 109961766567966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806795) (lf 138004279656552) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485231) (lf 7231862345302922264590) (lf 140203773485231) (lf 140203773485231)) (lf 100060054863888))) (node (node (node (lf 43433863667727) (lf 1008918473160097859) (lf 43433863667727) (lf 43433863667727)) (node (lf 466999) (lf 900815588220796974) (lf 466999) (lf 466999)) (node (lf 5973401685) (lf 1130504672680280102) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 7305793448880598712356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164998020038606860) (lf 954862082686615568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 1008906378532208694) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 138004279394392) (lf 8523603999) (lf 8523603999)) (node (lf 3506477) (lf 8560226107782356140102) (lf 3506477) (lf 3506477))) (node (node (lf 59926403964965) (lf 7822239228152575868956) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 1144030862041055310) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 891820487486259268) (lf 16577847527) (lf 16577847527)) (lf 3514795)) (node (node (lf 105564995961004) (lf 9371954882630858309662) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412361) (lf 1130500272888872972) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415221) (lf 8560027921910960783380) (lf 68727329415221) (lf 68727329415221)) (lf 85767142006812))) (node (node (node (lf 10035389090457605750796) (lf 14362001443) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 516139) (lf 9298113871936450363438) (lf 516139) (lf 516139)) (node (lf 778267) (lf 1130511270421233712) (lf 778267) (lf 778267)) (node (lf 3318163) (lf 8781695104366632828964) (lf 3318163) (lf 3318163))) (node (node (lf 15101075613) (lf 12885426192) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047702584) (lf 112163071557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843409) (lf 936825697434468364) (lf 1843409) (lf 1843409)) (lf 3473729)) (node (node (lf 130304007577765) (lf 10469621788) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 123159664394326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1099005861554978920) (lf 15906726091) (lf 15906726091)) (lf 3285391)) (node (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1130504671069667342) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9002947938064399990804) (lf 2023543) (lf 2023543)) (lf 1008893184392585246)))) (node (node (node (node (lf 1613989) (lf 1135006070465912884) (lf 1613989) (lf 1613989)) (node (lf 65424633258023) (lf 11543363628) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 1062934734143586324) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372058511608756486326) (lf 7674728322658879438870) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5838659603) (lf 918821190502694928) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150015983770) (lf 7822338320538517733428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 1130534360702631992) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 8560118009296671146032) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120685952352403462) (lf 14362001424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565911115702338) (lf 954873077803106376) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693637) (lf 82472499609622) (lf 7315693637) (lf 7315693637)) (lf 3457357)) (node (node (lf 97318524510375) (lf 6641611579735509680158) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 101165472743480) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 7674638245168773726220) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506557))) (node (node (node (lf 11611119757) (lf 1008911876090257472) (lf 11611119757) (lf 11611119757)) (node (lf 135801968320663) (lf 7379517380278345973806) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 891802890870751259) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 7305703376888051138596) (lf 2056427) (lf 2056427))) (node (node (lf 1261056277933637652) (lf 900815587817930768) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091061) (lf 7527136373262611120182) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1130531063107223622) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 936849883469054008) (lf 3227941) (lf 3227941))) (node (node (lf 7046897713) (lf 7084333436405832597532) (lf 7046897713) (lf 7046897713)) (node (lf 14362935495) (lf 8265096220299510841420) (lf 14362935495) (lf 14362935495)) (node (lf 7047274567) (lf 891809492369981488) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 35737416622125) (lf 7822338308443889827870) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232238784527) (lf 138004682309742) (lf 52232238784527) (lf 52232238784527)) (node (lf 131407344877742) (lf 8781388847497343172622) (lf 131407344877742) (lf 131407344877742)) (lf 116553870237712))) (node (node (node (lf 81605370723245044590043142) (lf 1144026463994478659) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 532537) (lf 7822338317239982850094) (lf 532537) (lf 532537)) (node (lf 6510288981) (lf 936839992360697894) (lf 6510288981) (lf 6510288981)) (node (lf 2089213) (lf 8781532974780047196196) (lf 2089213) (lf 2089213))) (node (node (lf 1302559) (lf 900819985864507408) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9371900852629469298742) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 138005084799064) (lf 17114587351) (lf 17114587351)) (node (lf 3522863) (lf 1071971067906162768) (lf 3522863) (lf 3522863))) (node (node (lf 33538393350157) (lf 864776895597117468) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614661) (lf 15033172046) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1062957273326649412) (lf 16577781927) (lf 16577781927)) (lf 3228003)) (node (node (lf 3691421747) (lf 7084333445201925619756) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 1130517865075179532) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724904574675183108148) (lf 747678907909849108) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10469531676))) (node (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558540946620442) (lf 9371909855430677545006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130517867491098672) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 792724799788285990) (lf 3449251) (lf 3449251))) (node (node (lf 15033958558) (lf 954873077803057168) (lf 15033958558) (lf 15033958558)) (node (lf 1581247) (lf 12885540928) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 675618018558132238) (lf 843843) (lf 843843)) (lf 3178821)) (node (node (lf 8707709976289488486564) (lf 8265096193911231774748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 6051198665889813790732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195253)) (node (node (lf 101716973740197) (lf 105564659515436) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 936833944174329870) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162423) (lf 6493992586751244533782) (lf 69826975162423) (lf 69826975162423)) (lf 1144001175226966046))))) (node (node (node (node (node (lf 548883) (lf 1135001672419401772) (lf 548883) (lf 548883)) (node (lf 101716973625493) (lf 7822320301741961707564) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1071941932995690510) (lf 48933972369477) (lf 48933972369477)) (node (lf 13798732086115580952630) (lf 738672808166719510) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 5704491029) (lf 1144052852273938499) (lf 5704491029) (lf 5704491029)) (node (lf 2056381) (lf 9372080992216517935150) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1062946279485440048) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 7674674288259443916838) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 954875276826345488) (lf 417827) (lf 417827)) (node (lf 1581233) (lf 117660629778496) (lf 1581233) (lf 1581233)) (node (lf 1990885) (lf 1098956383531728910) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 1433647) (lf 9298122869240100470812) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 85221681725454) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 6493992581253686394892) (lf 68726792429613) (lf 68726792429613)) (lf 3211639))) (node (node (node (lf 4765048839) (lf 954863182198259747) (lf 4765048839) (lf 4765048839)) (node (lf 93696104703966975552176150) (lf 117659287601196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 1130517865746268182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 6789149506826970382372) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782210711) (lf 783720896249823248) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7896161325630509187124) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 107758045659163) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 9076689893756261417008) (lf 3391773) (lf 3391773))) (node (node (lf 15436529831) (lf 86871887822876) (lf 15436529831) (lf 15436529831)) (node (lf 15369576645) (lf 7896161336625625464904) (lf 15369576645) (lf 15369576645)) (node (lf 15906709733) (lf 936838891574001700) (lf 15906709733) (lf 15906709733)) (lf 3178833)) (node (node (lf 131403384971431) (lf 98966650126366) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 138001997955142) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 936825694213242892) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 17043571204107) (lf 109956397858883) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653869361651826838) (lf 9297978763947629002798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1044925283906158628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549869) (lf 7231952429390097743908) (lf 16980549869) (lf 16980549869))) (node (node (lf 221203) (lf 11677319184) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1044949473161969744) (lf 8523620447) (lf 8523620447)) (node (lf 3227943) (lf 891820484265033796) (lf 3227943) (lf 3227943))) (node (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 123158993305676) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 882806691161735224) (lf 7986798663) (lf 7986798663)) (lf 3539291)) (node (node (lf 4362477613) (lf 1144001175227056158) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 698136016963354636) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 936826793724870670) (lf 7852679219) (lf 7852679219)) (lf 138546787147792))) (node (node (node (lf 11678236815) (lf 139646433083459) (lf 11678236815) (lf 11678236815)) (node (lf 105565532897460) (lf 954858784151945262) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 1062940781927301158) (lf 761939) (lf 761939)) (node (lf 2072801) (lf 8781541981979301953572) (lf 2072801) (lf 2072801))) (node (node (lf 10671546511) (lf 1135007169977434128) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1130534363923857512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424567)) (node (node (lf 90673421238059478307651596) (lf 109961632350236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 117661971955796) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1044949471886901328) (lf 15638257865) (lf 15638257865)) (lf 3211625)) (node (node (lf 16308936883) (lf 9297942734051098345516) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632368042000) (lf 1130533258238197772) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549845) (lf 9002803822876323872788) (lf 16980549845) (lf 16980549845)) (lf 819741998096760862)))) (node (node (node (node (lf 1351817) (lf 900818886352986164) (lf 1351817) (lf 1351817)) (node (lf 9002857885867424759972) (lf 918828887218683948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 792718756500865044) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 7305703369191469744150) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147990677) (lf 900805692213133328) (lf 12147990677) (lf 12147990677)) (node (lf 2056383) (lf 9371765743541136310324) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 8560172046994641551398) (lf 3211535) (lf 3211535))) (node (node (lf 12148121765) (lf 117653516173328) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 9371954901322555981888) (lf 680003) (lf 680003)) (node (lf 133056612319460) (lf 936830095480979476) (lf 133056612319460) (lf 133056612319460)) (lf 3260743)) (node (node (lf 25841409253391) (lf 9371954881531346681884) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 90170356465700) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 738667310608580620) (lf 139104127639725) (lf 139104127639725)) (lf 3187075))) (node (node (node (lf 1155085) (lf 1135007169977540662) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 9371954890327439704108) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (node (lf 1908921) (lf 747687704002871332) (lf 1908921) (lf 1908921))) (node (node (lf 117659959279767) (lf 900814488306286608) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1044942876092203076) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 8781587024572645507120) (lf 3522845) (lf 3522845))) (node (node (lf 7046750245) (lf 7084324429206577840156) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 138551887888456) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 792724803009511462) (lf 15906676933) (lf 15906676933)) (lf 3391829)) (node (node (lf 8781505959783715651750) (lf 7527136360068471586846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 10402988120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 6125057700878335901710) (lf 69826438291503) (lf 69826438291503)) (lf 85766403489808))) (node (node (node (lf 25840603766799) (lf 112155421147203) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 105564793733166) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 1130534359360454692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 8560118002699601379364) (lf 2089087) (lf 2089087))) (node (node (lf 10478020865789331144716) (lf 900818886352863248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 9298077847537477845046) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1130534362313244752) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 1044942872669519940) (lf 3375405) (lf 3375405))) (node (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9372081008709192351820) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1044936277747367992) (lf 16577798375) (lf 16577798375)) (lf 3440993)) (node (node (lf 106114751783085) (lf 117658348077086) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 747682759690207244) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 7305649324896429572116) (lf 16309182643) (lf 16309182643)) (lf 819740898585133084))) (node (node (node (lf 44533509398541) (lf 1135023662652096579) (lf 44533509398541) (lf 44533509398541)) (node (lf 499739) (lf 1144009971320078382) (lf 499739) (lf 499739)) (node (lf 778323) (lf 828759098861748272) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 8560226089090658467876) (lf 3162371) (lf 3162371))) (node (node (lf 12953313437) (lf 105558351282192) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 9371846814931498893376) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 675616919046504460) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375425)) (node (node (lf 130303739125925) (lf 9298077833243826683932) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 138552693194836) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 135249057988696) (lf 7449976939) (lf 7449976939)) (lf 3162479)) (node (node (lf 64324987412517) (lf 9297969755648862617644) (lf 64324987412517) (lf 64324987412517)) (node (lf 15034097868) (lf 1130493675953225742) (lf 15034097868) (lf 15034097868)) (node (lf 16443416757) (lf 891794095985967124) (lf 16443416757) (lf 16443416757)) (lf 86866653634590)))) (node (node (node (node (lf 1613965) (lf 1008905279020490804) (lf 1613965) (lf 1613965)) (node (lf 9002857885867424645268) (lf 9371864818334892130348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 85222083985428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 828744800714293270) (lf 16577781943) (lf 16577781943))) (node (node (lf 116560313417877) (lf 774706000279355408) (lf 116560313417877) (lf 116560313417877)) (node (lf 1400987) (lf 105565196386356) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130531062167699512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490065) (lf 9076734924254977064998) (lf 3490065) (lf 3490065))) (node (node (lf 125356406571173) (lf 14227767312) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953868503918762827842) (lf 918844280381472840) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 7047258181) (lf 828744803935518742) (lf 7047258181) (lf 7047258181)) (lf 3293515)) (node (node (lf 91277957943850287122169894) (lf 7379472335485979164702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 96766150443035) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 9076536751577721241612) (lf 130307497500845) (lf 130307497500845)) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 105558351306816) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 810743595673223214) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 1130504672546062372) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072827) (lf 9002758795676143108132) (lf 2072827) (lf 2072827))) (node (node (lf 5973155861) (lf 1135001672419213328) (lf 5973155861) (lf 5973155861)) (node (lf 12953559197) (lf 139650057355316) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 1130534361507938372) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 7674737348549831868472) (lf 3473695) (lf 3473695))) (node (node (lf 3825606693) (lf 9297933718055750565916) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821732469624815622) (lf 13690847308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1044926382142717990) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599)) (node (node (lf 8781505959233624260750) (lf 9298059819944828796958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 129752775065708) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203773452463) (lf 7305649321597894688782) (lf 140203773452463) (lf 140203773452463)) (lf 105557613084688))) (node (node (node (lf 81604190059559036492267526) (lf 13690830883) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362543157) (lf 109962840309806) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 882796796832153638) (lf 6510288983) (lf 6510288983)) (node (lf 17114783983) (lf 7674728330355460833316) (lf 17114783983) (lf 17114783983))) (node (node (lf 10537312397) (lf 12080021520) (lf 10537312397) (lf 10537312397)) (node (lf 8523341871) (lf 12214452278) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 129752774836312) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 1044943972181147718) (lf 3359023) (lf 3359023))) (node (node (lf 59926403964941) (lf 100066027552796) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 1008923970718318670) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 936856483760046148) (lf 16040911047) (lf 16040911047)) (lf 3539297)) (node (node (lf 12886352046) (lf 138549069316126) (lf 12886352046) (lf 12886352046)) (node (lf 44535523123217) (lf 882790748511567884) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329300533) (lf 8781388850795878055956) (lf 68727329300533) (lf 68727329300533)) (lf 963856087936163868))) (node (node (node (lf 1225023082331250702) (lf 14362001475) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 516123) (lf 9371900848231422787630) (lf 516123) (lf 516123)) (node (lf 680011) (lf 891809493645049904) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 6789194543922755797030) (lf 3326211) (lf 3326211))) (node (node (lf 12886196380) (lf 1135012667535654928) (lf 12886196380) (lf 12886196380)) (node (lf 1441187619047702576) (lf 9298077853035035983936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 76974941470732) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 130304812916909) (lf 1134992876326469660) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044945627757707400) (lf 138552827412566) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 1108013060809736296) (lf 15906726059) (lf 15906726059)) (lf 3309935)) (node (node (lf 93089501971846011145191444) (lf 9297978762848117375020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 882790748645785614) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260759) (lf 1044916484390453268) (lf 69826975260759) (lf 69826975260759)) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 1144013269854871604) (lf 1543626759) (lf 1543626759)) (node (lf 65424633258007) (lf 1135001672419491884) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364932) (lf 1130493676490096662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023669) (lf 936831191771381782) (lf 2023669) (lf 2023669))) (node (node (lf 3691241495) (lf 954849988058529808) (lf 3691241495) (lf 3691241495)) (node (lf 4362575925) (lf 112162266251316) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1130538758749208632) (lf 8389402717) (lf 8389402717)) (node (lf 3408153) (lf 7674728336952530599984) (lf 3408153) (lf 3408153))) (node (node (lf 127005875364007) (lf 15033171984) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 963880277192065096) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1044917586049695766) (lf 7315693605) (lf 7315693605)) (lf 3490125)) (node (node (lf 105015240155303) (lf 7527055295275178770462) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 138001058431032) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 792710506137124876) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539325))) (node (node (node (lf 13758603405) (lf 12885426211) (lf 13758603405) (lf 13758603405)) (node (lf 7010591510958326464662) (lf 819750794927980590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 891802896575283236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 792723700276658212) (lf 2072701) (lf 2072701))) (node (node (lf 153937533927446) (lf 918829986595848208) (lf 153937533927446) (lf 153937533927446)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1062958374113345606) (lf 16980353181) (lf 16980353181)) (node (lf 3260709) (lf 8560226100085774745656) (lf 3260709) (lf 3260709))) (node (node (lf 1333096279248781348) (lf 7379481341585722294300) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 15436677319) (lf 116561923440716) (lf 15436677319) (lf 15436677319)) (node (lf 7047274535) (lf 936845488643768368) (lf 7047274535) (lf 7047274535)) (lf 3359067)) (node (node (lf 26941189365777) (lf 112160789856286) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806735) (lf 134150821576820) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017663150) (lf 9002749776382260445198) (lf 139654017663150) (lf 139654017663150)) (lf 117653516083216))) (node (node (node (lf 11678236815) (lf 116553870327875) (lf 11678236815) (lf 11678236815)) (node (lf 106115288719541) (lf 7896125293534955274286) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385289) (lf 1130517866820010022) (lf 5973385289) (lf 5973385289)) (node (lf 17114833089) (lf 9076680879959936892964) (lf 17114833089) (lf 17114833089))) (node (node (lf 10551816850382935736334) (lf 918834384642424848) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 117659958689846) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 138005219033176) (lf 14967038111) (lf 14967038111)) (node (lf 3277107) (lf 1098992666073038928) (lf 3277107) (lf 3277107))) (node (node (lf 59926672416781) (lf 7822284264148849655836) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1135030259721961550) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 936857583271673926) (lf 15503777959) (lf 15503777959)) (lf 3260771)) (node (node (lf 3557187603) (lf 7527055302971760164908) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 137998105247756) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 8560036929110215540756) (lf 16980549875) (lf 16980549875)) (lf 1134992876326379548))) (node (node (node (lf 1220629) (lf 1135030259721961539) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 96767425839152) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023))) (node (node (lf 15033958556) (lf 13422362640) (lf 15033958556) (lf 15033958556)) (node (lf 12953559217) (lf 1144019866924728384) (lf 12953559217) (lf 12953559217)) (node (lf 942147) (lf 792711608869978126) (lf 942147) (lf 942147)) (lf 3195205)) (node (node (lf 8707655931444491223180) (lf 116558702215196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 9372081019704308629600) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613)) (lf 3228021)) (node (node (lf 101716973740181) (lf 9298023798844391161900) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1130517865209397262) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 6789140491931134230550) (lf 69826975031351) (lf 69826975031351)) (lf 864785690951942188))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1144008871808360492) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 134702591025317) (lf 109962706092076) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 1130534357884059662) (lf 64327403610195) (lf 64327403610195)) (node (lf 17114783987) (lf 8560027923010472411158) (lf 17114783987) (lf 17114783987))) (node (node (lf 5704687637) (lf 774704900767711248) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 7084369478396991160372) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130534360165761072) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 828753596807315494) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 13690830864) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9371909865326282195008) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 675621317093015572) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 26941189316623) (lf 9371909845535072895004) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 85222084378644) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 6789140486433576091660) (lf 68726792233005) (lf 68726792233005)) (lf 3252619))) (node (node (node (lf 1638537) (lf 954863182198366262) (lf 1638537) (lf 1638537)) (node (lf 93696104730989123407757334) (lf 9371909854331165917228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 137998776336406) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007273) (lf 7231871364596804927524) (lf 2007273) (lf 2007273))) (node (node (lf 12215107735) (lf 810742494416699408) (lf 12215107735) (lf 12215107735)) (node (lf 4094074909) (lf 116560312827956) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 107762542116932) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 936845485422542896) (lf 3440925) (lf 3440925))) (node (node (lf 126456052433063) (lf 9297870667660967264284) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377247941) (lf 116561655005256) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 90169081004068) (lf 15638241477) (lf 15638241477)) (lf 3211601)) (node (node (lf 131403384971407) (lf 9371756724247253647390) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 114359612276816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 1062926485121859596) (lf 69826438324303) (lf 69826438324303)) (lf 3473791))) (node (node (node (lf 43431850270731) (lf 13422362691) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076653868811560468630) (lf 9371765740242601426990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 1130531060825522212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980484317) (lf 7305739405685070168100) (lf 16980484317) (lf 16980484317))) (node (node (lf 1286299) (lf 1135002771930857488) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 9371846809433940754486) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1130531063778312272) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 8560181070686570725444) (lf 3326247) (lf 3326247))) (node (node (lf 15772000427) (lf 9297942725255005323292) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 9298167931624653324364) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 891813890416492600) (lf 7986798631) (lf 7986798631)) (lf 3318163)) (node (node (lf 3288702993) (lf 116558836432926) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 698139315498287116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 6493992585651732906004) (lf 16443662515) (lf 16443662515)) (lf 139646432993296))) (node (node (node (lf 26939175854093) (lf 1008922871206674499) (lf 26939175854093) (lf 26939175854093)) (node (lf 516157) (lf 963865983540903982) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130533259983028262) (lf 761931) (lf 761931)) (node (lf 2072769) (lf 9002902910864219226148) (lf 2072769) (lf 2072769))) (node (node (lf 12819095703) (lf 1144014369366392848) (lf 12819095703) (lf 12819095703)) (node (lf 12819226783) (lf 139650191573046) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 1071986464089030764) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035)) (node (node (lf 97318390292645) (lf 9371846795140289593372) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 9371909876321398472788) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 1098992667415445584) (lf 15638241481) (lf 15638241481)) (lf 3309929)) (node (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1098963530625744908) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549813) (lf 8560117993903508357140) (lf 16980549813) (lf 16980549813)) (lf 864777994370547742)))) (node (node (node (node (lf 1613961) (lf 918833285130903604) (lf 1613961) (lf 1613961)) (node (lf 9002857885867424759956) (lf 7822338316140471222316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1130504671472320532) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783959) (lf 792716003695263766) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295474325) (lf 10469212176) (lf 14295474325) (lf 14295474325)) (node (lf 1466539) (lf 7527136372163099492404) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 936839987864404006) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 638992) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 81372987981844) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 61026049810471) (lf 138548935098396) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 137999716253732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 8560027917512914272268) (lf 130307900154029) (lf 130307900154029)) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 1144014369366499382) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 138550008840236) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 792723704772952100) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306679992) (lf 8560036937906308562980) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825393685) (lf 918828887084204048) (lf 3825393685) (lf 3825393685)) (node (lf 8389107741) (lf 9371909858729212428340) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 1130531062973005892) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 1044931877553242160) (lf 3359007) (lf 3359007))) (node (node (lf 3825606695) (lf 7527046286976412385308) (lf 3825606695) (lf 3825606695)) (node (lf 47834058006599) (lf 139651399532616) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 828753600028540966) (lf 15906676901) (lf 15906676901)) (lf 3424597)) (node (node (lf 8781442908838841073806) (lf 105563719991326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 16845439064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 6493992582353198022670) (lf 69826438094895) (lf 69826438094895)) (lf 86865915133968))) (node (node (node (lf 43432789811215) (lf 954875276826345539) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543159) (lf 9371810776238875213870) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1130538757407031332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 8781478931584518651940) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164980977407000588) (lf 918833285130780688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 9371864823832450269238) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 1130537660848177232) (lf 8523604047) (lf 8523604047)) (node (lf 3391789) (lf 1062957271447437380) (lf 3391789) (lf 3391789))) (node (node (lf 59926672416811) (lf 9297969746852769595420) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745223) (lf 14227767374) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1071957875511640120) (lf 15638257863) (lf 15638257863)) (lf 3473761)) (node (node (lf 105564995961004) (lf 9371909846634584522782) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 1130494775330652172) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 7674584206371291693076) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864776894858919964))) (node (node (node (lf 1225005488064806924) (lf 1144030862041055267) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1007677) (lf 7896161322331974303790) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 1130504673351368752) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 1044925280483475492) (lf 3187075) (lf 3187075))) (node (node (lf 15100797085) (lf 954868679756480528) (lf 15100797085) (lf 15100797085)) (node (lf 11806208975238779568176) (lf 918839882334961728) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 792710509358350348) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 130303739125901) (lf 963856087936253980) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 139652204838996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960523) (lf 1062977064535949416) (lf 7449960523) (lf 7449960523)) (lf 3211631)) (node (node (lf 64325255864357) (lf 9371756731943835041836) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097864) (lf 747682759824424974) (lf 15034097864) (lf 15034097864)) (node (lf 139104664330421) (lf 936830092259754004) (lf 139104664330421) (lf 139104664330421)) (lf 954849988058832926)))) (node (node (node (node (lf 1351829) (lf 12080021539) (lf 1351829) (lf 1351829)) (node (lf 1499191) (lf 963864884029276204) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1044920335634071572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 8560117995003019984918) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 810734797835190288) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 9298023803242437673012) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1062950677531951160) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 1044926379995103270) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 1135023662652096528) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755778) (lf 7822338331533634011208) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258149) (lf 882787999464062998) (lf 7047258149) (lf 7047258149)) (lf 3375437)) (node (node (lf 91277957943850287122169870) (lf 7895981169550786134046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323595) (lf 96767426232368) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 6494001588452941152268) (lf 139104127393965) (lf 139104127393965)) (lf 3441021))) (node (node (node (lf 9887797112474236461066) (lf 954868679756505152) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 105015642742935) (lf 98967723868206) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 6789194542823244169252) (lf 2089211) (lf 2089211))) (node (node (lf 153935386165268) (lf 1144008871808172048) (lf 153935386165268) (lf 153935386165268)) (node (lf 12685058221) (lf 9372080995515052818484) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1130517868967493702) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 891813887195267128) (lf 3490079) (lf 3490079))) (node (node (lf 7046832165) (lf 9371720694350722990108) (lf 7046832165) (lf 7046832165)) (node (lf 127008023060679) (lf 1135019264605536332) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1062940780652232742) (lf 7449944167) (lf 7449944167)) (lf 3490135)) (node (node (lf 1450033) (lf 9371846796239801221150) (lf 1450033) (lf 1450033)) (node (lf 61028331806791) (lf 138004548092012) (lf 61028331806791) (lf 61028331806791)) (node (lf 139654017663206) (lf 738668410120208398) (lf 139654017663206) (lf 139654017663206)) (lf 109955994902544))) (node (node (node (lf 81605370651179753903570950) (lf 13690830915) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4362543157) (lf 9298059828740921819182) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 1130511269750145062) (lf 5973401673) (lf 5973401673)) (node (lf 17114718399) (lf 882795692824231972) (lf 17114718399) (lf 17114718399))) (node (node (lf 14832345229) (lf 1144013269854748688) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 116560447045686) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 138004547862616) (lf 17114603743) (lf 17114603743)) (node (lf 3457327) (lf 1044949469739286608) (lf 3457327) (lf 3457327))) (node (node (lf 26941055082509) (lf 9297978754052024352796) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 14362001486) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 107761267048516) (lf 16040911015) (lf 16040911015)) (lf 3162467)) (node (node (lf 12886352044) (lf 139648580960286) (lf 12886352044) (lf 12886352044)) (node (lf 53331750412305) (lf 891797947766325260) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 6494001592850987663380) (lf 68727329169461) (lf 68727329169461)) (lf 1008892084880957468))) (node (node (node (lf 1225023082331250700) (lf 1135024762163740739) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 1007679) (lf 117659421818926) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 1130512369932877872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 7231916401692590342182) (lf 3350935) (lf 3350935))) (node (node (lf 15033680028) (lf 1144019866924613648) (lf 15033680028) (lf 15033680028)) (node (lf 1441187619047669808) (lf 9371864829330008408128) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 1044912088491556876) (lf 876645) (lf 876645)) (lf 3522881)) (node (node (lf 130303739076749) (lf 1144000075715428380) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 139652339056726) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 6051171644292049518604) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 93091568025198314593337380) (lf 9371765739143089799212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151123) (lf 1130512367651176462) (lf 5839151123) (lf 5839151123)) (node (lf 69826975260727) (lf 9003056024455457079316) (lf 69826975260727) (lf 69826975260727)) (lf 10603749406)))) (node (node (node (node (lf 2617368583) (lf 864791188510081078) (lf 2617368583) (lf 2617368583)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 792718756635082774) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896633) (lf 8560226081394077073430) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838725143) (lf 10603446288) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 9298077846437966217268) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1130512371275055172) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 8560172052492199690288) (lf 3424537) (lf 3424537))) (node (node (lf 12215238823) (lf 16912449552) (lf 12215238823) (lf 12215238823)) (node (lf 125907840344261) (lf 13422411848) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 747687707224096804) (lf 7852564549) (lf 7852564549)) (lf 3359055)) (node (node (lf 97318524477583) (lf 95668115193886) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 107762542510148) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930401964) (lf 828739303156154380) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3359103))) (node (node (node (lf 13758734477) (lf 12885450816) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 7822239238048180518958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 891802894427799588) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 8560081973902582349860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 153937533927444) (lf 95662746484752) (lf 153937533927444) (lf 153937533927444)) (node (lf 16980091053) (lf 8265006136212335362102) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1044936275599753272) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 7527055294175667142684) (lf 1400875) (lf 1400875)) (node (lf 126458200129735) (lf 9298113888429124780108) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986864231) (lf 96766150770736) (lf 7986864231) (lf 7986864231)) (lf 3391835)) (node (node (lf 4362477615) (lf 9298077834343338311710) (lf 4362477615) (lf 4362477615)) (node (lf 61028197556239) (lf 138005084962932) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017630382) (lf 9076536752677232869390) (lf 139654017630382) (lf 139654017630382)) (lf 123151745310736))) (node (node (node (lf 1294479) (lf 117653516173379) (lf 1294479) (lf 1294479)) (node (lf 12416639157) (lf 112161863598126) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 137999850078246) (lf 6510288969) (lf 6510288969)) (node (lf 2089185) (lf 891802892078989348) (lf 2089185) (lf 2089185))) (node (node (lf 10551960965571011592206) (lf 100060793061392) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 9371909859828724056118) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1062977065811017832) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 1107999865461997648) (lf 3391797) (lf 3391797))) (node (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 16912449614) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 108860778676294) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309923)) (node (node (lf 3691405331) (lf 783720898397323308) (lf 3691405331) (lf 3691405331)) (node (lf 53331750363153) (lf 1044920335097200652) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662549) (lf 9002758786880050085908) (lf 16443662549) (lf 16443662549)) (lf 1144000075715338268))) (node (node (node (lf 1946329107) (lf 1144037459110920259) (lf 1946329107) (lf 1946329107)) (node (lf 1548467) (lf 9298167915131978907694) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 138000521166896) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 8707655927592038826022) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 1135017065582231568) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 116561118134336) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 828740405889007630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 8707709976289488486540) (lf 9298113862040845713436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 139654889193596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 6051207673089068548108) (lf 68726792478797) (lf 68726792478797)) (lf 3277173)) (node (node (lf 99517816152213) (lf 9371810775139363586092) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 137998239465486) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 7231862349700968775702) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 954857684640227372))))) (node (node (node (node (node (lf 1155209) (lf 11677319203) (lf 1155209) (lf 1155209)) (node (lf 134702322458773) (lf 9298059827641410191404) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076869) (lf 1130493676355878932) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 9002749780780306956310) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 783712100156669968) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 7527091336166825705524) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1107982275759226928) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301))) (node (node (lf 3557138469) (lf 1135019264605519888) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 792714907404861460) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 61026184060967) (lf 123155772080156) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 137998642511892) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 7231862344203410636812) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3277175))) (node (node (node (lf 1006739467) (lf 12214255651) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957927) (lf 123156845821996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1062934734277804054) (lf 1761367) (lf 1761367)) (node (lf 2007225) (lf 7305658340891777351716) (lf 2007225) (lf 2007225))) (node (node (lf 14362591383) (lf 819749693805658128) (lf 14362591383) (lf 14362591383)) (node (lf 8389107765) (lf 9298113875234985246772) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 107760394633284) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 8560226095687728234544) (lf 3473693) (lf 3473693))) (node (node (lf 3288653861) (lf 9371657643955939688476) (lf 3288653861) (lf 3288653861)) (node (lf 14295867589) (lf 117661166649416) (lf 14295867589) (lf 14295867589)) (node (lf 15638241445) (lf 1044925282631090212) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 131403384938639) (lf 8264961087021922041886) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 138002669043792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 6051198666989325418510) (lf 69826438324271) (lf 69826438324271)) (lf 3506559))) (node (node (node (lf 17043571204103) (lf 1135017065582231619) (lf 17043571204103) (lf 17043571204103)) (node (lf 1515577) (lf 864786791201767470) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 1062939682415673380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980484285) (lf 7674674287159932289060) (lf 16980484285) (lf 16980484285))) (node (node (lf 1302683) (lf 1144009971319816208) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 918834384776822838) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 1062963871671484496) (lf 6376054863) (lf 6376054863)) (node (lf 3457321) (lf 936856480538820676) (lf 3457321) (lf 3457321))) (node (node (lf 15772016811) (lf 9371729701549977747484) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 138552156323916) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 936849886690279480) (lf 6912794663) (lf 6912794663)) (lf 3375457)) (node (node (lf 35737416605713) (lf 9298113863140357341214) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 738675560435449868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 6789140490831622602772) (lf 16577880275) (lf 16577880275)) (lf 711654507528044572))) (node (node (node (lf 44531361898509) (lf 14227767331) (lf 44531361898509) (lf 44531361898509)) (node (lf 499763) (lf 11677581358) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 1071947981182058534) (lf 1007709) (lf 1007709)) (node (lf 1843393) (lf 9076689887159191650340) (lf 1843393) (lf 1843393))) (node (node (lf 12819095695) (lf 900825483422728208) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 1130534364192292972) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803)) (node (node (lf 130304007577771) (lf 7822338307344378200092) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1107999866670202960) (lf 128108541542600) (lf 128108541542600)) (lf 3244397)) (node (node (lf 133053122248883) (lf 7822230229749414133804) (lf 133053122248883) (lf 133053122248883)) (node (lf 123159329734856) (lf 698139315632504846) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547861) (lf 7674728321559367811092) (lf 16443547861) (lf 16443547861)) (lf 900806791725080606)))) (node (node (node (node (lf 1220749) (lf 98961281540148) (lf 1220749) (lf 1220749)) (node (lf 9002839869819446395028) (lf 112161729380396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 891797948303196180) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 9076590800270807924758) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136348821) (lf 1134992876326060048) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466523) (lf 864790089736650804) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130517868027969592) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 8560226090190170095654) (lf 3408145) (lf 3408145))) (node (node (lf 15369347237) (lf 138546787237904) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1044916486538067988) (lf 7315726437) (lf 7315726437)) (lf 3457353)) (node (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 91269868093478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 8781388846397831544844) (lf 139104127590605) (lf 139104127590605)) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 900825483422752832) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669463) (lf 139649520484396) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1130500274499485732) (lf 65426781003847) (lf 65426781003847)) (node (lf 1024123) (lf 8707610890496253411364) (lf 1024123) (lf 1024123))) (node (node (lf 5972877333) (lf 94563234840592) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 123157382692916) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1062957274601717828) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 1107982273275953200) (lf 3408159) (lf 3408159))) (node (node (lf 7046832167) (lf 8264916049926136627228) (lf 7046832167) (lf 7046832167)) (node (lf 98530627489893313900199942) (lf 9372081006510169096264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 936839991085629478) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 8781505959783715651726) (lf 900806792127774750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 127553751810152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 6789140487533087719438) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98960543219728))) (node (node (node (lf 43433863553039) (lf 963882476215304259) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362543159) (lf 7527172397661583638574) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 792724804284579878) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902398014) (lf 9076626836764408348708) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164998020038606868) (lf 98961281417232) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 963870381587415094) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1130538760359821392) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 936857580050448454) (lf 3457325) (lf 3457325))) (node (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 1135023662652096590) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1098979473275912248) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 11879694508) (lf 123155906297886) (lf 11879694508) (lf 11879694508)) (node (lf 44535523155985) (lf 792718755963994124) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 738671708655091732) (lf 2007157) (lf 2007157)) (lf 900805692213452828))) (node (node (node (lf 1225023080250851340) (lf 1144030862041055299) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516147) (lf 116559910174766) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 882802294390292528) (lf 1007711) (lf 1007711)) (node (lf 3293443) (lf 1071946878650351652) (lf 3293443) (lf 3293443))) (node (node (lf 15101075615) (lf 1008911876090232848) (lf 15101075615) (lf 15101075615)) (node (lf 11806208975238779568176) (lf 7822338327135587500096) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843421) (lf 828739306377379852) (lf 1843421) (lf 1843421)) (lf 3440961)) (node (node (lf 97318390243469) (lf 1008892084881047580) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 9372081013107238862932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 1071984263790706792) (lf 16040960235) (lf 16040960235)) (lf 3244399)) (node (node (lf 64325255864341) (lf 7527091331768779194412) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 1130500273023090702) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298262528114529304756) (lf 8560226080294565445652) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 963857187447791646)))) (node (node (node (node (lf 1613973) (lf 12080144436) (lf 1613973) (lf 1613973)) (node (lf 65424767508503) (lf 1008900880974069804) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130531059751780372) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 9076626829067826954262) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563219) (lf 900806791724777488) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 109963242962996) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130533261190987832) (lf 6510321749) (lf 6510321749)) (node (lf 3391763) (lf 828759094365454384) (lf 3391763) (lf 3391763))) (node (node (lf 3691372583) (lf 1144030862041055248) (lf 3691372583) (lf 3691372583)) (node (lf 11953940565910847266882) (lf 112163608428616) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7852630117) (lf 936831194992607254) (lf 7852630117) (lf 7852630117)) (lf 3391821)) (node (node (lf 91277957943850287122137102) (lf 94568603549726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871749) (lf 138000521560112) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 6789194529629104635916) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473789))) (node (node (node (lf 9887797121270329483274) (lf 963875879145463872) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135802505322663) (lf 9371756733043346669614) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 1130511269615927332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 7231916400593078714404) (lf 2056435) (lf 2056435))) (node (node (lf 153937533648916) (lf 864786790262095888) (lf 153937533648916) (lf 153937533648916)) (node (lf 12685058205) (lf 7379562420672666271798) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 108857557303323) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 9076689898154307928120) (lf 3522847) (lf 3522847))) (node (node (lf 7046897701) (lf 6715398554930970476572) (lf 7046897701) (lf 7046897701)) (node (lf 126458200129735) (lf 1144026463994495052) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986815079) (lf 828759097586679856) (lf 7986815079) (lf 7986815079)) (lf 3539287)) (node (node (lf 3288719405) (lf 918821190637289502) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 130852286693486) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983726) (lf 8560027918612425900046) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 5235040272))) (node (node (node (lf 81605370723237347941498886) (lf 1135019264605519939) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 466997) (lf 918829986730311726) (lf 466997) (lf 466997)) (node (lf 53332287332425) (lf 891803996086911014) (lf 53332287332425) (lf 53332287332425)) (node (lf 9408965512754617893054) (lf 8560172045895129923620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 864791188308672528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 9298113876334496874550) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 138004682096728) (lf 15101321375) (lf 15101321375)) (node (lf 3506479) (lf 1062963868517204048) (lf 3506479) (lf 3506479))) (node (node (lf 59926672416805) (lf 7527136358968959959068) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101460473106039095364) (lf 1144031961552699470) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 1044942874817134660) (lf 16577781959) (lf 16577781959)) (lf 3195235)) (node (node (lf 1466419) (lf 9372080983420424912926) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 936833944040112140) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936101522781798484) (lf 6789149498030877360148) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10469269532))) (node (node (node (lf 1543675923) (lf 1144031961552699459) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 9298122879135705120814) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 936845489918836784) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 7674638259462424887334) (lf 3416479) (lf 3416479))) (node (node (lf 123158188507292) (lf 109956397858832) (lf 123158188507292) (lf 123158188507292)) (node (lf 1441187618913452080) (lf 1008911876090347584) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942183) (lf 666610819303374862) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 6936768500368374268044) (lf 7896161312436369653788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 138553498501216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 6789041407241773760524) (lf 16040943787) (lf 16040943787)) (lf 3178869)) (node (node (lf 93091568025198314593337364) (lf 8265006130714777223212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102158438002440724053245970) (lf 936826793187565582) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975162455) (lf 6125057705276382412822) (lf 69826975162455) (lf 69826975162455)) (lf 1134993975838007326)))) (node (node (node (node (lf 4764852231) (lf 900819985864613942) (lf 4764852231) (lf 4764852231)) (node (lf 93694038668630720082395158) (lf 9298113870836938735660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1130500273559961622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023657) (lf 9002947939163911618582) (lf 2023657) (lf 2023657))) (node (node (lf 5838921751) (lf 1134993975837704208) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 9371864822732938641460) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 936856485035114564) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 7674737344151785357360) (lf 3490073) (lf 3490073))) (node (node (lf 126456052433063) (lf 17046683664) (lf 126456052433063) (lf 126456052433063)) (node (lf 13758963909) (lf 1135017065582280776) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 792723703497883684) (lf 7852564517) (lf 7852564517)) (lf 3457359)) (node (node (lf 131403519221927) (lf 9297942726354516951070) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 138001863737412) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 882782498684698636) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 1135012667535679552) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925142) (lf 8264961095818015064110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1130512369127571492) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675216444) (lf 8781442902787499622436) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 237595) (lf 954858784151683088) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 105565330604086) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 114355115524123) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 1107986671322464312) (lf 3326245) (lf 3326245))) (node (node (lf 3154485291) (lf 7895990175650529263644) (lf 3154485291) (lf 3154485291)) (node (lf 15436792007) (lf 9371900864724097204300) (lf 15436792007) (lf 15436792007)) (node (lf 7449927751) (lf 1044931879700856880) (lf 7449927751) (lf 7449927751)) (lf 3440987)) (node (node (lf 3288719377) (lf 9371864810638310735902) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 135250333204598) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 6494001589552452780046) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 286736))) (node (node (node (lf 1425551) (lf 639043) (lf 1425551) (lf 1425551)) (node (lf 12953526455) (lf 9298077843139431333934) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 1044926383417786406) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089153) (lf 8560181053094384680996) (lf 2089153) (lf 2089153))) (node (node (lf 10551960982613777399830) (lf 954863182198259728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130533264412213352) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 9003056057440805912656) (lf 3424565) (lf 3424565))) (node (node (lf 90671650296583557193433100) (lf 9298023790048298139676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035271) (lf 17046683726) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1044943974328762438) (lf 1908841) (lf 1908841)) (lf 3342691)) (node (node (lf 92487031301390908245950482) (lf 8264925065921484406828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 101553310987325458780586000) (lf 1130531059214909452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443662517) (lf 6789194534027151147028) (lf 16443662517) (lf 16443662517)) (lf 774706001822973982))) (node (node (node (lf 3556941843) (lf 16912449603) (lf 3556941843) (lf 3556941843)) (node (lf 1548459) (lf 138550143057966) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1044931880975925296) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 9002803832771928522790) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 1144024264971190288) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 9298113881832055013440) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 936826796946096142) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 8707709974640019669132) (lf 9371900838335818137628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 85221547507724) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 6789077436038792790028) (lf 68726792478765) (lf 68726792478765)) (lf 3309941)) (node (node (lf 134702322573477) (lf 7527172396562072010796) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055269994707) (lf 1044920335231418382) (lf 133055269994707) (lf 133055269994707)) (node (lf 13798732086116386258998) (lf 7305649325995941199894) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 11543085091))))))
set_option maxRecDepth 524288 in
private def p27899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31406b45798c7215e2074c0c701d1192631986488d830ab43604e01896e3c3a6e6c01f004636aa691c28d050e08f2212c425204d1d961fc8442884b348c7008765202210923b2ce291a46407c1ae8e531cd20d043b28dcc9c8f1a2437c47659c8e144c29d868d8d1a1c063b2870089eb13d42d750338bc619a20c0c19d024105ee0bd827f03013fde30a862c9c033fdc700503186a61a32817c02700ad40b62a9833aa05715bc2cb502981b203e2813cd231c8e157c812c025204700341b64ff79cd23fdc691502183a63c0c0ea4f0585be3c1280fc0251a451b1637486c4a03b0b9407c4227844e0a6280dc30101f1406626c8f7e9e9b08e47a64fc9845a3f2280bc09700a940563a4872b8f261caa346c3050a261a32809cf0b05d910661839012882f106420b4317860a0c5a809c42b066540461158f349fc715647f1476d8a9a40423abc5af09fa1db43c68756a0230d0419d4f8789863e1a807c5490acd403606482eb01e5402e28e840f0bb1402606c80a68d131e2c344476f8f0a1dba372c79f0dca09e2803c2ff03a9401615a8210a007148c7f250018a7e0efc1984fff8a1216e27fec6430b2d3fee2a68ff586c60cea735c6150481391e6918e6b0c5610967fa8e468843108423c84249ff318542244ff7815e37327face69016637360048dcc9fe70cc47f8c0571fdf084c3844fed8912120c2214eeb8ad6161a302c56b1dd50e8606980f287330e841cc8492846f18142854233846608dc14c4feb86b6159a7f4c2ff03a53f9e3c6875709f919c633887008f031e2c3c04fe58ade166a7f1c22d02453f862b785b89fbf15242dc46038d461aba2ffc147053113de30184f70bfd3f762a78f7a9fb70c1c2a1842906653f660cf8f769faf170430047658e8a1d942b04fd58e0a1d827e9c3050a3a102418b444b81c602aa224c4490902112a7e8c3f9088d1a3620583168b430bfc07942438a8610d4199424184820a1412142138f0a1a32107c21304fa083a2cec5a10a0216727e7c3e5095a0eba7e6c62f094a00c47cd858502c61e5c367c7750d9d3f2e09f8194882f105c2494efd832a18c477e4fc98ab204927c8c2d91f213f1e1108fc58f461b8e3c486e29f870fec2e647798f1a1de27e0c54706630c1c1984fbf860e008c199477d8ee21df27dec5550a153eee2aa8120917b061445e4fb986962e8a7dbc14303513ed61ea8b1c9f6710443ca872d8f121cb22e3c50b0c6e171c2494fb187aa2d527d7c2790dd61e7c3724fad81fa3cb40844791858a0bba33bc7910cee3eae3a484e4862b0c1418a47058f161c127d4c47f09220e9a31ec62f0c793e9e182851306a20c527d2c5b91f47050c14c4f959f2a13927d0c4b106360e9a7cfc0c1059a026c06f4f9d81820b4402880e09ed30b147b44f9b855616143204f998542126c25f8f9789ce3e561798f938e9e1d443794f918286072c0d74f8f8c6612cc2f186489f1b10ec7c5c6790d610006000838700693e262ba83809f0f139c3288f858f3a1d1a34ec7890d393e0e2208f818aae0cfa7bfc2e70cad3df629283289ef708ac0914f798a9e048a7bbc54f02413dd607180a69ee703e425780f29ee3079414c4f6f89620eaa7b6c5eb0c593dae0f0823c9ed30a8417946578c6a195a7b3c3f909253d961ad87348eff050c0bb476b8f161daa338c6710efd300e6028c0309253d8e3a2870080c3038c0304f6186be1cd62a6833a8d7f038c02e46758cea1afa0ccc19b03320a62356c7350d593d7e19f83729ebb154c7adc55b03553d267a486ac9eb3168c0d74f5787863d5633d86b28d031a0435647a58a5a166a38fc7a50e3d3d4e2b785b49ea318d409285550ab2195a7a7c55b06753d362ac81229e97032407d4f498f3e1d1a7a3c4b108393d1679784e69e87156c19f4f418ab6049279fc4ad07ca0e9a79ec0ed13753cee37e86878f0a1a1a38ec79f0e391d9e3c287669e732ddc2ca8a269e6f12b41d346fb8f1a1bea79ac55b02453cce3a3872f8f3e1cba798c6a30e9119ee33d871e8d9b1e4c36646818d021d1c2734f2f9dee1d2239ac79f0f1d1cce3a887348cf319e43994f2d8e021d1435e4f2b85623c5239cc6fb0f1a1ce2775c4fd1dd61be2794c0c700b93c9e2b785989e4b1b7c3c487949e47050c0d54f218a0e14242da4f1f89fe14042da4f1d8d521e6278dc02b0af63c52048c091064e109278cc2451e2f0a340d94f15828605f2789c8fb038e2812788c1c911f53c3e31982bd0b2a1922360c62f0d813c3677f82f09e171bb4351c7930d453c2677f82ee8d271bcc038867d8cfa1a4a503c2a1053a281a36ec7930db93c1e03d85cf083d3c160f08f0382860ad414c4f01817e12a40674eff9dee1bb2360c4a90c7d16f63c586c08b7716ec28285bc8deb1ea4177867f8cfe1bd236cc67f0db11d5631884cd0ca119b6336875509f93bf677d86508f4b1dd43d24efb8f4a1b563ba86d48da71e7c3694ef987f2107a77bc7930f213bd63758ef38f3e1ab2778c7a70d6b1d4435a479d8f3e1e72777c02b02f93bb615a81789dd71e2c3aa4ee985e63b9e3ce879f0dd53b96162829f017e06e4179802d0de60344354c67d0d511a3e05f802d01a201c417bc6a30f261a3a17ac4c109cd099617b826505e93b8e06084c5058e037a275c37f074913a6275846109d13b8612782c305e9) (ReplayFast.packedGroup 6 0x37fc05882fe866738e403480a701b21e14054401d86820d8c1ae80070f160ccc0978185003a39c472b8d8d004e0e1c02b86890e460f82199ce3d1c6e360c29d8e3d1cb61d7a0e7c0d90e820462029c2e101f100060128341084a00041b1836900a636ac6da8db31b6237342a381cf1b5210ac199870b0e7602c46d78dbd0c5236ea0e7c547000e35d400483870152369c10a840b06261be42de87050232394c0c187510a9216e47f081d3039e15dc17d817e80a70094000836906c60d0421280531c4e38ac3418df7016218ac7114683800e36040338055814e03643c94053804a00041a08425003a014c1db80230e0e1c2434282130e4e1a0c3b88055000e362a02ac06700a91dc621280250682008c3418369076e1c2439382130e0e1a1437d801d000e00247e98e4d00ce35e46c8840b062602cc31487709c9b3f4c02a86251b211a0e0128341084a008c3848213003a0da43418067000e361a341c02506d2395421283b70d0601dc6fe4683800e361c013903e80a7001c02942ff8c563912029c02500020d8c1b48e51060a397400e80ff068210946c48067004e0e1c0298dff1c9a0bfc0ea81d30296060c01b90010d0539366ff80b11c89014e1c3802700ce007400480a71b96036420583130df21bf4344868700a600dc0c1814b039d390e171829887bf0c0c0e94055804e0e1c02a803507be03640648e0589be03d26e8c30303a9000600090249b933c8430c46c38a1e158203bc42b121500060128341084a0d740008dab1c5a40d471280071b021dd403380270ebe01dc37e84df0d0e00d41818f4a80ef38946c087751e310006012835d068210940008db71b6214ec28980071aea1c043af40058aa60cfa000c0ff004a0d74212801d1c8600047368e55060a01dc0038d8b00ce009c3af8dc90df2380c3449017000901de1dd833f0aa639ba000c0250682109436180010012001c00e80ff1c9a38146e880771b19393629d8e4d1cb7144c3804e4da06240f2000c009000e0c1400e80ff1c9a0eec738833f0aa6374c6c7903100ce009c0004e4d800e0074726853b0a263fa40338e5a9fd3144c0038dc91cb71a346bc4e4da08636326e4c0270ebe410437c46c3804a0d742128e571b92409c0038d8700ce001c6c380270a76007405380a901b2085402a82130d8604640c18fe89c87007407f802506ba0d042128e4d1cb6390c82580071b1a410c8238e04a087410c2059044a087019c01383872082410a825c0090a2614ec098868d1b8d01de013838700ed412636486a09c87395c0988e42a08f009c1c38077208b00246e84077860a01dc205800520871be41894dc9801237246fe50418d1240fe8048054a07b1d7c6bc4e4d877639c419f85530262393281dc4ab083940e618080faa06f12b41d2503587760cfc2a98e309ce30eec19f85531ce1000637c86fd000a1a1c03e8000a04f0eec19f85531cb1391e02b8e4706253f5e6ff8dfd1afa0edc00f878d804e0e1c3c680569b9337240578e549b7b188c6de821d1fad407e28e8316a0031a24002809700a53f3671d842d1c813f0e13d82449c9737ec6fb812d1bf11d163a28e4b1c4604bc71a4fc189623e9e20e8489074d3e761db842b16353e6e215842d1ccd3c663af83df1cc71c9c37e4e5f9afa10ac6c54e5b9c9239b40988e2a9b730eec1db8e629b271374074479f987630fc249468b85be3c62279c3b7003e1e243c98f4d0a9e04840c180590d16084c37d8709066213cc2a18e5b1b260e1c18a4793803e0edc6c08e250eea009c02a878d8d16084c37d8709062a13cc19847859c7236cc6c48027042a389c3c6801d030a08bc0298e67042615143c2478d9c4e39140968e388f1701a40338d828f13007c01187090426015402c8027030a360a3c3ce5f1c4e04bc71c47858d8604623bacd81070e38923b8ce43070e36123afc3871f4d1d760598da68eb739740598dca8eb315242b3865d1e3d1d3e3a78e3a8ea30edc1da8db88e9f10a472047458e8a38f40968e2c8e8b04c409c8e208e87067c7dd4741842a02aa39fc55b06791a3e154868e8e7b0aac7e64243860e090a37bc62f1f3502462588090819f02fc06740db8182036a070c0c101c1042607e810881a302fc06840cb817e032a066c0bf01990c46182831086270c141894319860a0c6206fc0c101bd037606080dc823303fc08c4333860e0cca326c6310c99193e318864e8c7f18bc31f432f860e0cba320c62f0c81194631886508d6f1bdc35b46ab8dee1aaa34ac6f70d291c6e3a8874e8dd31d4438d469f8ea21a7a0a0c6e9028119ce37486728cd71d14335466f8e8a19ba38cc7750e311c3e3ba870e8d8f1dd436346918eea1a4236fc7890dbd1a5e3c9869684f31e4c13c40798f2601e238bc7930e2d1b263cf86c88dc31e7c37043f78ee20fda0efc77103bd1cee3b8878686fb1e141be47278f0a1c9a342c78d0d0900163c5800489fb1d7c27e47298eba13f2389c75b09f91c463ac84fc88eb1d0c23a46e78e7e11d236dc74108e91b2639d84748d2f1cf423a43f78e520fda1bec71106f919ae389837c84f31b9c13c41df8db6077a0a0c6c9028101e634b8078800b19ac002466f8cde0012339c6730009008e2a38023076e0cc219bc553066d3c3e00f90009cd318dc7e14e5380463f02714c4cf1f39173631b85cc81af)) (q (ReplayFast.packedGroup 6 0x2046044c67989204d40938c669807002c6018bb698cf319c7bb8ce0980711fc2488019075a002c140829302fa2dfc063815b173a0e2c4ed8a0b00c60622505c9db090e0a2409085590cae284c2d68a0a97db2fb47238be097db05540ad8c4683132fb40c4818518cd2fb6248848708fe12345f681871805396606380629cab0b1c1784e539ca60e241c28bd29ca72f5c1c58c9e9ca32e2c0938b8e9c9f393c09a812f1851393e621812718bd393609a8bdc9c9718943244e4782ae2f1a722c09d01b9044e10281129c6700cc0684e318a5614a420d4e2f89363c343204e2d89b6185405184469c4f0b0c10f82f10dc61bba2bac6390aea124a712c49d0edd388e2618631017e127434b4e0787f21072701c1c500e937fe09f804f1bfd2c1625f84c3160937fe0dd82d30b5a3bf26fec49d1b6937de24e8db51e6213926e9c3d50982372e24e8db51b933cc42734dbd809a0f540708f4909d11a5634a87529b7700ec06b44838912120c2234db981c236de7a484e49b6b0aa401680d09b670fb402a441587e6114420a41b19f12124a0d6c1b1050e06b237bc4990f161bda6d8c3f30d9136be3d1864e9b5b3b9c3274741827a1d026d5c6d30321361e09f81bb0e791e566c387949b530b5426886508db3065436c83c48f2701ec3c945c98b92079a6d3c0411eb1364636b81949b1f14b408946d78d6a1b5a6c6c6d30329362625286f687230dec1c844d589aa195a6c3c72d08293616164864e8e130a9c2ea863e88771c2421d4d818656110a6bec1e1041935e6784863e9aeb3bfc3204c3d89120eaa61dc2211f8a193a3aec2a70eba18fa61cc555023d242e3ce865091bb0ab4254857b0c81233e1fc84448f27173c106478d86f60f123c5c7990e3613823c4cf5507891e1e2a88dc88f0b0b5432787759de203823b8c5ad0ca11dbe04080ce8ebb3c940fb475b8ca21c7c1e247518bf6193a386c70d071d1d3e78f900e8e8304540d546d98db21c82399c68901691c3638c86a68e131ccc3d346e98dd21e62362c53102251a6e1c084928d1b1e5c38c83908d131a8c34d468582ee191e0a285968b8b02542f8823e8af3149c08945118d221aca27bc5251fd513ce207901e8833141c7ff44078b8a079a201c1211e0a048a1dcc731086d0ece1bf8578875f078411f43a98a9a159a197c55b02410bee0f082df047d084e23b8446839f102c18b41598a261a3203bc3410049015e0ce805e80ab0ea423d83ae8047069c7dd401d85c208fa00dc0210831000600d80011b5236d405780091b4d000600d80011b6a008c7ee801d1b5d00d62e08fd30c021cec37f401d80121d7200dc001004a0d04212802306c6153c1b481210306001c00d80670f1600246c48d871b1601546bc83b70a7e3c3c20587070e121bec3b784f5062d006e0008023000e153c0908183004a0da41b18341084a006c1db801f003a00d402b878d1b15015e2a781210306001c1db8035003e015c72f8d7d065e1c1c37d8fd31b2202c43148d8480af007c1db802700ae3f5c109842b0e120cba01ac01f0d8a073c7f7832e803b006c21280010046001c0128369068200747ec80a701b213ca00ec0010046153c7a68fdd0036007c21283b7000e04840c1802506d20d0401a800900ee39bc00e8d8a80ef01dc0ac8d85016635e20acc01f076e009c34485770816374a03bc3b7121610a43a782fb1c9d00d600f8e591b0e007678780271fe1006e0008023000e153c0918215024200941b483630abe0d04212801d187230f47288d89004e0e1c00d83b3077201dc7ec81a31c720bfc730856f0b6a192c3078e670a2237fc7cd80af09ee1e0c37d8685062600dc01a84070806056482480ce8a23148c0038d89187e30ec2a7812102460b7c11882990012191a00dc36906c639440038d89084a157c00e854f0242060c1a085111bfe006c34484090c4a3992288c3630a21191e1c38dcb08160c4c37e86870c8e00dc0a585988a233f742888e448d8b39542158dfc82db05b42b981488d13009c1c38e468d07139434b87488aef007c78781891fe10bee128825904ae237447588cf05f60784104451180121d6a198c1e51cd1073e6fe8d87003640ba08cc1470a1501de7a18db880470094011902280b314142cb40558e86001c6c740239e86000200ece5d06c639b2000c01d1b5600046d6812f1b6e04b43158dae803b008c71584250002008c7108069003a0edc012805500ee37da02ac0690682001c6c0802700aa0da47168069003e0edc29c83310e121c1410987270ec2015c1f086c30ac206241c18e2f0a1a1444718856f1ffa38ca011c01d003e10941db80250682151c01187090e1a084c362857700d2061402c8119039e1a0c04d8e028d07007400f802506821094011870d0d8a151c2bb818502320edc03487090426016404d801d003e00941a0842500461c3436285470aee06141db80690e12084c0e7868306d21c1c37d80011c9637f47e986291c0d15de21280010d1200740008425004a0d042bb8df91c7610ac1db890a8d13001c3c54683804a007419590228b7b137c07c4577876e001c3c590090f11073e0e78058803b00040128341084a00747108e2700d20d8c1ae90351c5a001c71287751b020f84199ce630ebd0bfe28c802702b600dc79d8314803b10940128001003a1e1c72e80070666) (ReplayFast.packedGroup 6 0x2ebc248847f16fe2f3c5c58019074e2e7403185490ade2e842dc84f5076e2e0c0d38b8f0a96282a27acba100322e741a189fe80c72e841a1806b018e2edc1da853f0aee1db45c187250e46018c37d876b030613d418a4bcf85020a4c082817716fe161c0aa806b09ee2e845e78bb7076a22ba5e7c281052604140bb803712ce044c5d785230a92400c7d4831f0acd27fe1b78b128edb0ed41f044f792ce2ebc4ff8113006e13dc3b64a6d8bb6173227bc5230ade3ef42ad849108fe0a3c2468f3509ee18241d385cd0bb6165a3b6c76d14d903de06280c701ed29b67b289ff176e2e745d5861f0c4a3cd47a18bbf17760854213853d006927fe5c78113174a2dfc5f2854d006e161c2488293051211fc246812d1ca22e6400c8015074e2e745c2841d17560e1c205854b03562edc0c38a588a97148c147848d0ade142c31486230b990d9662c8c5318520e1c0aa89fe8227259c5d78bcf0b0e00dc14982810a46044c0bb8b7f0a960d945d08bb70a7e00645ce82930512159c1a0857717562e0c72c81ab024608545f68567068210a401a8bbb0c5200545cc80b31709152e5db801905260a242a7854d0a962e3c0d58015030e2e145df8ba1173a121c23f848d1756110c20e840b085229b21b2c35f0acd044e01b83650225302646188f10d0f06e4458439b818a031c07a43658a4611fc246839b06ca005c19486870b39044e5e78b7f006e148c2c38c090b3214146078c13171e04b472881131731304e2c38bcf006e148c60485990a0a0a4c1448c12981f0a4c1448c0f18273ca40d78120981f2edc1498289171e06ac0c38e59170601947288bbb173a11fc2468015170a108c20788be98132e745db852305260a2423f848d17ce30245c781ab030e303c089801517762e14211840f14dd303e3218281051e15e4605c01504193026140828f0a9e15e409185e5002a300612e820c97cf2e2c0998be697db187c5df4be78c562e625e7c0370ade2f3c5f285230b32152432c85b497cb259c5d74bcf92ce0a041498177003211fc2468b9d175e3d845d5801502162e1420e840b0c3e2eac5d080c5090e12345df844308522a8c0408976941704b45cc4967806e0a4c140896717ca2f3c5f3801902ee282a5f3c341205a2e841a38b9c979f259c2c38bcf174a0d445ce4be597ca28342c34be592ce0d042c38293051200645ce834717422f940d7812f065e2e3a5f2c2930512031c0318f5b0675282e2958a0a92cf259c5d54577804e01941df857692cf161c4b38b9d179f0064506c1351715282e1cd8fe492cf161c09c8513173204d40978b8b171e259c81880151709259e7f18bbf0a6e1c02496c56f1f79161e5ca858718fe24b44b38c6a93cf13c407a4967801604dc616492d8b0e31fc0638967014a08ac4968c4e92cf259c63d492d825624b24b3cc1d172a00240578c0a8b0f2e544f3803718f631bc0058c2d0a4200246058281052605dc5e780c508fe1234205841d141631dc7d483870b0e259c01689029417148c243848d06d6159c2a6854b18e6321c221834508522c8a343c5e3083d00de01b868718de279e0068b948d0f00dc5e78c830d0e0574496c92d18591a1e01b8687125b002c5ca468788fe124418683ad006e2f3c641838b0a320a04149817d172a161e61680c5125a00246058081018a042435e8f630d0e0c6201bc281052605f4248847f006e2f8417f83ad195e2ecc0058bed188e161c4f388ad198e0dac09a8cdc915b01ac1c388ac93cf1ae465d806511560d146694587806e2ecc0058587188d1ae67948c008b0f049c09a8c6319ba153c7fa42ff801a2eca01bc281052605f4248847f091a161c4f3815b006e003400483ad083a0bfc35c8a0b18120dac09a8caa8d73056c1c58a0d115a1ae40328f2917cd0bfe246847f001a002420e8491075a279c0ad82ff0716283435c8c1317ca40b460746b9818a1a1e041892c85ff123423f800d001210740ad8ca507d2394c4ff845b141900de140829302fa279c17f80370716282c5ce8017193e0e0c23f848d1efa189420f40378b0e0a04149817d13ce0bfc8168ba11756056c5f28a0b173a005c5c28c670d721a1c01b8f29170500de0138065006d2f96248847f061a0d141d689fe85ff0a04149817d13ce2f94248847f19c20c341c583ad05fd33865058b9d06ca327e09a8bae85ff0d04140829302fa279c0ad8f291706019417f8c9e97cb056c140829302fa124423f8be4993f03144968b9d002e2e14190808314192f961d58ba507122f92633c51b02b60424099813503e22e645d78629177530267298c9f17cb01ac4564bc5801a002c0048bc5018a24b4040808313ca17ac5064bc5818a24b4140847f051e1234108842313ca021c50649e796fe0034005800917da2f1c09a8bdd0c4a2f145e38bd3050211fc147848d17ca084421189e685ff0e2c17f4c0380ba06ba4f3c40f03e2279a505ca0b003200345c54a0b973a002c61a458785260a242c38f29035d19d611580a48b0f300c2c3867517151da62628db88ceb161c6018e51026a04842a78bae8b0f300c2c38bc7026a049c5ee8f771795161e23f8491001a0eb4140829302fa300c6338bed001a161c61a838b13b6061c5058c288b0f003409a81270b0e0e2c6558f7718a5161e093851b001215ac062892d0b0e1da433a8a0b0212))) (q (q (ReplayFast.packedGroup 6 0x46c11e4b83851a05fa5bfc17b02fe2b3e0a181d2941b1824309850a941706544ffc6d30dd5279e0698208803b078400e49dd8062380a4b3c6311f0d1d4625a875092030a8471748bd898236f2391c5eb0e4522b629a86c28d0f07043434793899a37fa3c2c4cb1c891dbe26887848ed70a943b743f786160fda03cc0c300f1077e08181de828304040a0437d86120df2335c3090cd51c2e154876a8e13134438546f9859e1be217fc2ad05fd090e25087088043008412142018402101a3b6c2d51de61e74268870b01be17c404a84468ed7129c719475180221c9604680d68e4707840478c008e170b5432746ff855a12a43518ef7019e1e4c36046fd8942020c15680ce8df313243a846b9853a071c176464d894636d22d0c4d11de61e7406f82170c9d0a2625382888af3130c2724577897e127427245699f1a037a238c79d0ca2193423882190dc9152e070851100e51516265809d01bd14fe22984e888ff13947c2864e873f0dec24f847485ff12a40684289805e034211bc60b046d08961748d9284470e5c1cf8492843b089413782228243154c2da411f89be19a201ac597007a1662013cf450c81007e00f80350aee009c5ca8baf0022283201ac0350022009a01bc25d015500d62bb8be71729007e01b82ff0c5604842a78587068215dc23f8bab090e123408f8b891e9a3f640918bbf176e085429e801f084e110c1ad8b9d006a18945dd401f9706153c19f8ba108523f645db853d1742007c7ed870b0e76180431285c11775047e090854f023e0854091411f812a04842a7857708fe2e0c5d58487091a087479a811f174211140cf842b176e0efc567421d812a0a24147854a824315dc5d5853f171204842bb853f17122e3c5d5848705120a3c24680150dfa188c2238245177e08742168ada8a7f15dc5c785690a7e005437e453f8aee2eac0638623177e15142bc8215002e2e7429f80a7084e18a401a8bba8af3031c05245698aee15a400c862b0df915a62bb8b8517562e742b4862901662e622b4c53f0aee2eac5c2840b060a2e3c07f8523177614747e986f90dfe1df42bc8623177e15142e0900b0bae19b40f8863b0ad21ae45c545798aee0a0414786fd041a05c42bc453f8aee2eac1a083450a7e2e8217fc2ff0aee1c8c5cc85a1175d1c8e2bb801517322e140598baa8dfb2e2c5c78129173119d633a8bae8ce319c480546b982e2166233acb8f02562e2a2d0c1371715161e2a780628aef03140638007004e0c0c079454b8c3e08fa29fc52307510bfe06280c70b4100de0638037198e14fc1a082ff195e152c623852117660dac1b08cd319ba32ec29c812b026e318c64a8675184e006c38386fb039e002460c454b80162eca29fc025176500de01b8be1000e2eca23fc19d1cb100de35c8bb3006e318c23f83bb076e339465d855306760d8c66e800b0a7d11fe5d980670796124423f802b075600346578387120100de5d980670796124423f802b0756003401b8caf0e860e1c67283bb120114fe0958c4689ef134407044f5825610921f1c4a9055a19021b2cef505e10cce36786f083133f8c22341858d561e6c3204121815e2e12089c5531fc1018e2918566804f009c06280c713cd009e0318037092211fc013800d074e044c09081850666330a0c2c063001604840c485868243161c1b28037004e124423f8063001a0e9c0898333024201ac06280c7001613d40c283870ebe1bf43938e0507c50616005818489eb0d440c24365806e009c248847f00c600341d381130666161c0908293050232ac1c3800b001205dc6218c1502aa2f12199c5550ade0cca090c0270226155401b856f092211fc031800d074e04845ee83338a4613d2090c58700c6002c09a8bc68227048403185870226330c0058189826a1092089c0630016161c03180270242044c248847f001a0e9c149828102ee0d944568185995604d461a411380160624006818502260d445ee81551885044e243848d0666044c2ad836502aa310c09c8c3120223f8c223833e866700340c2833306cb39345e3433380d605541c38c4318920ccc3b64121804e0a4c14480c70a9e300c090418997ae055421241858a7e2f4a013cf29004d044e248848708fe12345ea81550f3d009e14984f70b0e00dc14481a9004e06240898365026a2ffc0c28c5e86cb30a40c28be8822715bc7ef40278226161c2a5806b05120a4c0d48027050213dc0bb8063001a0d941a085771146055461a8351188515de248848708fe123439a857686cb161c2a58293004e0a0427b817700c61244243847f091a0e9c727836506c615de2bb8c5686cb393c248848708fe123439a83650aef049c3cf454b89ee161c5e58127178d009e089858705260a2479481a9004e2f2c5e18069076e22f2013c28905263ca40d48491050213dc0bb811300c6161c23f8577001a0e9c2a5802702aa22b2013c06b185237345f48547076e009c0c28ff28aef0d0c006854b986a2fcc6298155076e06144ee453f82aa30d227bc00b00c5044e5eb8587022601947948bf882273ca462c8bd700c6161c1498281051206a45fc8185001605dc21281551145018e0898063174913d62da86590b2d018e03183830b0e259c27b8baf006e0a4c1408b7f17420e1c5ce801902ee2e2c8018155176e0ed450c4063806e161c4b3811309ee) (ReplayFast.packedGroup 6 0x397e30a80a3047d2ffe25a8bfe9cbb13447cf4e5b894a0e243204e59804a34da729c04f1ca30f4c0394197809e065a368c1e1021a3c1431b86d09c9f0b0c12782f09c9b0134267854a9b5736ac5704e47854218fa4b7c6170cad05a60628169053124be497879312dd2da6266864e8da3078478282df0c722e12365c019041d193601680bf0d96057c0828209041e075c2f586e516d21a8432646cb817e1b2c36886e50d52075c326820d0bd62da262bcc5702bd2e0e15a8b8304113916015803101ae12e45a24c19983238ce1e78b589c5f2f1c1444dff820a082a6e6c58f0c9116ce17385b3035615646004dbd85d213747a84db9853e0a226d5c11714f91dc626687709b4f0b1c6094d9397a61ea26c8c70919cb3bc406f45c58e12171406f4ce188f212241d64cbb8d46071c65d4cc38592330a66ecda91b4e13da669c6411e3a0bfa663c639028a0a62086c2b5021a17a41054c3589a230d2238c471032519f633e807299871e3c3cd85a117a531be01f8c6e99771bb41794caf856a32ae0858208994b04342f4820e93bf277c5ca8940993f0f4c19683c2992b00ac7b74c8783ae1b9263fc2d101c131ee0278af68dd312a41568c15019d0c766c486e9063931ce0458dba98af04141044c159e3a1b02605c6cf0d4d2f9618d8e0693cf17043384169856a05a44f341b181aa00fc0d84bcb858a3da409f8dab0dd52f1e78582f293ff12c460a46559dea0bca25ec57b0c790c76252858517c9087615a828d03fa05da07bc0f70cd212f4639860f0be2183432982a1188e0bcc37586e116e229ec56f831d013e045c10e4653838229ea25ec669155e069407b86550ca6168c25e89ff181e0a8462382f30dd61b4c5138a7b027e06540278b5893ff303c2d181e1047a04545138a7b058a04fc7b489ff032512f632a86530c6a0ad42d18a7b03820b147b486eb0dda1b4c25e81d318720932305c5cf0bd618fc2508b66897b078411e86ff022a261c0c980c5027a0a62126ca7b15be045c1268e7281ef12f43348aaf034a31cc307860b0c3603dc0ea8bc684ff0a3413f820a978f0b9c631828d04fe1a7a5e2c1e30b99269e6418598897b19a455781a50ca612f439ec56518fd19c633884f2897b19a455781a509791a7e605820a897b194c2d885b30a16078c2ef8e690b9a2d9c24683fd16e203dc5138c0f03aa12f456f824d08a23a5a25ec65305ce18d411e81a305320adc5e28986890f02e434f86f2863b093c56f4237981e2d0c39e8a2681ef03dc4d3831d1796164c2c682a10c6a08dc30581c91efe121c25e8f0518ae0bcc3758ef3178d2f2e2c9858d18cd0c7618e82a1192a050c5e5863505ce321c0e482370ac6182c7bf84871e0a315c17986ed1dee25e43164bc796b22f1c4e749798b9e17ac31f86c1094225e211bc2e70c6a31ec11b8f7e98f7121c63d4c9582862f2c633c23718012d4e3069018934f03dc07d863503920a840628f0518ce3dfc60084bd09b2315c17986eb1de6273c07080df134e01340508b5298cf187c305860d07d6319a18ec10d0aca17a418e4c8782860ad406284b9007e3c0c0bf81fd01ad03de2d885b305ce18d432980f6990714a4291862c81ef03dc312856518f6123414785cd0a1503de07b8c7b18ff17a43164c7b9e06078c2854bb389620c6c5d9841a98ef38a41688d90830b0aac2548185172931ce60080f898df12e406b4c6b80220842633cc1d001a0cfc1ba467d8cfa1bca631c123035505261bf814898bf0ba407c4c5980260dda568c1190531269e568804d134d315e16382c3134d314e0e081c713bd311e1628c46834b19a40d28aae989f3c2c1324c49838e1cf2623c2c3147d310e0f18298986b012c0704c3186ca3e7a616c7610e0a3c3a614cef505d913d674884f51dbd06960d28b06983b0cfc1b641a5834a15ec1508247039209943768ef70c7a19042e784a50952128460e4b39856a15ec32084a10952129424a8b39011e306406b4c27856a031406b81fb1e0530765a1898717322d9a60ccb43007e261a60ac31b0749304e02684cf01c1303e0e38a2697d3042c0bd41a584ba2fa40d28bcf8392091c13286eb0da63bcc5138adf14f60b0c09f8117179e064c4e786211807168c600c4dd05d2195a5ffc08f01ad069617381c9048e099437686ef0d3a1a8c31a8a270e7a2e545a18987018a0adc25c86210076035c07c807b03f6137405a82991efe02540d280e897d3072412e82a1048e099437686f10d461a445f481d317f203ec15a84b9007e035c101817a97f32d0c0e482650de21b1c3768ef70d460ad415084a5051218fc56f8a7b130e173c08b813b020a05ec0bc828d01a608425f9c5b30a152fa631a82e716b22fb45a18be9130e12a437e80cf16ce01ec2f58b8a97d3050c15a80c5007e2fa25f6c143056a0a241e7898700ea03140158be99e0607e60fc817e97cf07047b44be580620e461e7839097c300c40384bdd828a0eca5ebc07b0b9e2e2a5eac2c31e192f4e33f82f0979f012c04d80da979716c41d94bc7809a03825e2cb950d461bb45c4473d8542362439e879b04e22f0e33f82f2977f0b8414c4bbb848e2ede0e48264976712241d24ba18cfe2e760e48b889733023c5c54b95895236d25c7c79b0cfe2e22299c5a303250c7618e853297170c6c2104b8984b209925c2c50b141a)) (q (ReplayFast.packedGroup 6 0x6460298669144e29ec5bb819105ae2de40c8813f13a206ec11d89ce83232b7c4e88b79055618bc09f81bb139e03040258c350ede1abc35982790daa08640c8423b809608ea2e2c4d105aa3bcc3ce85c497f30adc01580d318ad2efe0f08bbe9493314c5fc8a4897c30f3c5f04c2784160a64082813d02c130660478ef898171ac434e80b48293052414c45118a2201b25fcc1c1037627da326c0fb0cca193251fcc0b02c51936326898688e30b4c369847093130bac07d492f85920bca326c0fb14f60abc49780530dae19340f0820b041a041403d8bf9145226241548a3e97f31b5c1568f010d4e1b3c513802d027e057a326c05314f61b5c157892f182a04fc60c8ae1059619343188bf88c9b00b415480bf0c9a01ec06586a10d4e1b9436781d71bfe057a60cc13f005a0aa402986d7017e18bc5ca86a10d4e1b3c0af810515be082c1658c86982b014c5134a3f827e28fc0654b7b89b603a250bc60f047d24be49780fa93173bfc17949419dfe1b02497c5e50cbe250450b898b00a624ba515c4db014603a250bc941142e173c53e8b7b0f262d6a50bc053145228ac16980530b9e1b043c7879d0ee2285a57bc6a90f4d1b5e0dd8a26847708ec61a81150dad29f660a8b94947f302c0af49418b9e014c4a049df826e39ea4a0ca7d128230544ef49d185a20b4c4e846d78dae06424c4ca29005a26223adcd2d1a3a04dc6994689891611f420e45699e160bc2103c4cb0ad1065e34480bc82d3128c0b4405380a62bdc0cb863301f603e425d820705ca00e46134207832e2bdc07d84bb056a081c126c08b01ad081e57b8c7b040e03ec029824704ca1bc434880c90056306403a420795ee2c1a0ffc4cd0eb505ae251829f02d3020c0674053832e2bdc07d8053056a179425d864902e2022c107405395ee065c319816900a62bdc80e405380a62bdc0cb863302d30e6c07d84bb02d6190c15a820702d20a340ff8178840f0ad40bd820701ad05ae25d8633056a19240b5828d049a28fc107424d856a07f462f416b856a0a640b5820a80a72bdc0298af714f6047463d824d1e1e2af263dc1c9037e292262fc17501ad30e615a810b1cc12ce615a810b188d16de2aa85b695ef19940cb423b89a20b540f0823d047617c404a8d9087bf00bc066419787be065c16c901c88070ab414442dd8b4636a20cbc3df032e0b7462f419787be065c20182290239100e0cb840319ca0f7c197828501f22ce417080e7157a30e41288d4d19fa35141df8af696170ab4780419799ca100c1ef80f905c22af463d81b514920b0408b8197161531ee2018ce507be399417080e7157a29240df811718f636fa732cce501f1353e1fe86070bbe2f12672c2f907bd25e616a84d119ca36a2305c36b00490f7e2018b07060225e41ef80f5018a1b441ef860b12f2048c2aa8bed80ba3e4251fc0d302ed25e61ef81cb01d6031c0a18b770cbe28fc0d786d10b4625e251fc3df03963bec06380e3147e078411f8f050c3e2e4a51fc3df0c16072c0a181230a0a13fc15a8bec8c170c041ef8a3f0396197c6a78b7915be182c4e74d4f83c208f472c823a8c170b343054a3f86020f7c0a181cb0352038c51f823b83c208ea51fc3df16ee072c0758f230b46197c4bccadf16f20b3c4c38b5912f2133448543df947e0c0407c8403147e0f7c1808a491f9204741158d4f161639c46004d4f837e045474843df880639941ef8a3f1492052c0f4825d157a042c6a74f19861e3b1a732c301147d37560158e649a9f06fc08b8d411c4200240128dd50682003473a852102121af47b181cf1cf1334e15684a919a535060df81171a5533ee0f08d4e97272e5c5cd8139176128fe53d8a3f1eee2e4a676ccfb19da019c69d4b9387be28fc77d811d037e34fc5c9810b026e347a51fca3f03c208ec11e8d411cb318540534d4183c20ad40638cc703c2396411e4a3f87be3c647928d41147d25e625482ad056a1a843c78f0105fe25e4320807b005608342bd828d02f935066a08ade9e4b06fc53d4a3f947e094469b4f1987be3bea787c1171dfb09447394efb856a0024003810b04123b7e14681769d230b4c0cb4e5983c23962738c023044939be3d086f88143132c16a86f901423392733c5ad16b11cce15687331e01065e57b81971df61dc2732c6a905fd39660868a0c9a9f0ad4085808b0411350608b82511a5932be0f0860f0479311e003817697f3197c5bd4bed821605e401a81768c17050c0d48f230082168c30584f6972734dc0f08b38971f06bc0d4855502452ce60048cae8c173bc46d4440385d62ddc59c860b080603ec12381c904ca1bc434886ed1dee1a8c15080c5056a2de431a82e71e0607ec6378b43094a19045ac857b17d9182e0e48b8f04b203ec0f480f70392100c15082650dde1a7401280c516f2182c594863505ce353c69b90211726083c03d808f017a116c5b34b939a6e0ad40b781fd17fe342400c8b67081e350a59cc64b0cd1194e2bd83aa880709640e9865301f6031459c825d03c231b433480f905c6183c26e8657047a15542014b398ca6099437681e901ee00940e982a10c5e311c72c8b39027a2e4c07c82790cd218846de8d411a56086456f4b398ca6074c13286ed1dee0a8407d8e6516722fe2732c2b518de00fc10181769cc70b947814e61807205da0cbc5ad032d) (ReplayFast.packedGroup 6 0x3e4c1325045824e34ba821c2b5021605e2820c4bb0c9140fe1648966a07b0a340f08c6297ff0adc5ff4bbf818e2efa805c49d0d1d3ffe8058ffea0730a7c0685035868e3572817c2a1125d409e296859ea04b116447650218932125c481501f9a9204e46b4501d88b225fa80cc2c91315405e797863ea01f33bc69b806b1a8d11fe261847ea017402c09781391a59402e699812d1a9534c669881271a490e9625c83a49ffb131434080dc8407080c7fe500989361264483497d8936127424b897c979706e45e550039e92037a6dbc4c51b6e037a721c63503c2390a3add00320123484095875aa013400c098875aa007349c6a581290eb540066b48d25025634c27ffcd2b1a7e04c469b4fdf89be03ea0dbcfdf036d3ff600c820508413fd624d849915e53fce7798f9e9fe31c6c27349d980d235820dbc1b713b2071445b4fdf83923f7a4c5c2a11316391a7f7cef71b11366e6cd815d1c753fae26282c71fd3139c7a480e09d0b3a1475e812b1c92002c6a44fe585a21da259ec49b0932125c59e4fdf837a070c4514fdb88b223e27ecc45d07ba0d5a33ec67d04c93f5e25f8436836f06fc0db88a881b70b4406080da988717746214fd38e163c2c0c84193836e04fc0c94d8f8032363c008805483170fc422640db9de61b8437280db0316087a6f2c3f90ed9375e0ec8f549b8f375c6f2812b1b8d3d46266804f1ea13f2629485ee8deb1bd437c4c6f857631ba7e3c0a31ff13f1625a82bb00721c927cdc12b1ac530d61698c349f1b136c7e84d4d85be3532584c107144d1b163628d8f0022006400a8b089f0f3bcc2a24f85859e134404d8c0b9816037a7bfc29b03ed3dbe17580f89ecf00540bb4f5b854219027acc60707fa110a2e3c5570b8d105604284149eab04fc15182789ea316b47334f4b849607da0f5c03901ad0586366827903d6058279dcf1f20553ca612a8c4f0ed53c3e15e8298875712c41d68f0f07553c9629685969e37183c32b4f0f86360fb2110c24b0441172e2e581e68f270b543c94f0183b207d2629c2c918a5389e0ec82491c4d3ace1968eb299bb3bcc3ce8cdc9d23175425080850eb939c60e08e2f853e38ba6ffcf010d8201ec6ff4087810e3c741214e6984aa15a43b54e6786f60f3c1e24e6596f2399c53d4dab813e36aa349c69304c938ce7798e329cbf088c20d4785809a1e12729c4a7072125be171896e9c8b15342854a2b85c228aa719c6eb0d7137fe2e78ef89b7f045410f4dab859e17ec7e386f89b2f002c0bb4d95846206a26c8c1e50bba39a26a6cef30f3a17141468cdc8e67020439945e78bce177407b4d4189521daa043c2a50946021c0674c8787f2321a672c2c305e131ce15684a90d463bdc6394cdd85aa3372643c5f1088d31ce17f8f1b0c81317e2d18c629887179c2854c1582fa303e008817897e704d46a5424d8022003c1044237853a058207bc5b117e5014e07b8c150572303c25d8053046e09325fcc5550b6908de0ea82370dae0fac5fc80071a75058e14e8162982b03ec607c66501ed2fe67198b4296b7134416a80de8b430b542d044f785aa13da584c4b1075a12242114ae1801608223c9c2f11dea397207bc0f70f26014c0ea4a29866a0dd20a8c1510c791e4e18180f6834b13346d640f796ee03dc31580530f2608dc0f481a5004a0fb469e8d3f1a760d545944793860203da299c3f903bb0c6c7a340f78a66077407b81e1056e0b7c0628c14846f07240e289f683bb1e4c29980f700a6310c11b8a2915c22c241618c0f01f2093c35c86eb0de21b843488bf903ae0a343348b5b03ba06a41128115012a087a5fcc793046e2c2457082c300a628a412786b90dda1b346078c6d053a310c29982b7018a0a6409e8bf91b2e022c72242378f2614cc58380530dae08da2ccc5290b3107760298a2900821b5c0ee4111811604441074c539b261942621c793203a03da3c9c0f70a660adc16c80c50f26078460ac5ff0bbe022c10647938f262dda3bacda905aa13443ba47938a66305407b82d90cbe03ac15587930f1e362436b8b4297c314b42cc479395be2de416e89ce8a6703ec07b82af05b214cc0f080f5018e17a62ff869f0bbf07842f485df170917fe31c85fe8a6730542998793130e2b7c01689d104a2365a3c9c5cf0f252f3e1fc8b4589620c6c20d4abd8a0a166216ec79d05ba18c416680c11de61e7427b821b00821b9409e81ae8a67014c299421b859e1344384821b01bd292631b8c4293a3003c008820e8f272ddc53e89868a67071451341cd89623d9a07bc53301ee09740e641dd97c22d12061c0c303ba1b9236bc4b9056e31ca0e6c79313a236f402986d701d6292415b81cd157a28a46d58d2b0012001c7228d94957b014c36b879301d603dc0e689d11b7a07a40d2802514f62f3c6a08abc93a31b5c4e887929833002400380d68f27406c07b46d7a07203de07b85338cb229ec60a8b790f262d6210bc217016d064614e82f281ef014c0c88a7b0dae314c0e880f714522c2409f82c5053a0bcc37586d3183213741748c5f0c1e32bc32b81150a65317e6de8ae1049e36ac73940f794f6314c02986d703d22c1c07b8f6916521bc43488e5316b1315e358869d0171314e32f819098330644326c65f01f10646326819113a303ac33446d585c2397a11dc5eb096a306210cc0110411)))) (q (q (q (ReplayFast.packedGroup 6 0x18e414a8637051611f42458cdf195a0044296817117be18642858c81070e31842a98ce30356061c5278335025a334452d8c9308a2152420d8a58840b002c10243118c3214c479a855b067e3fdc0c4c485091640440c44205840a048403b86390c6e2ec45dc8b9f0aa6142c2988bbd06e21b0c3b186fb06222eb21b8cbb10a7614dc5c88bc10e863f8c5c94205824201dc0058bb1173e14d40088b810ebe1bec3b186c282430084090908502df413c18a412182de18e431a8205001604845dc420580420c520b7c16f001614d4102850f00ee13cc3b186fb173e42041b845498c6e18cc2ae44f3840a143c2db437180222e02102c021040a0c560058ba2840b413c84282050c3214b47a7836117690816102800b06290816097859e82df008483f8cb5209e33140b78cc90a5a05c430c8c79025e316a0b7c3711942008465a904f198a144c03b8205191e13cc66588ad0ec61bec8408bd902de04e463c44f3804232d48278cc5040a182c6474205804232d48278cc5040a3334650851300ee13cc62d8f35202208541168c23199e170429b85610ec21e04300842d198113ce0108cb5040a33341b88ca1021e413c662853b01fe144c18280770c72123c31b8297090a11f42e380150a16333c60885530b8213cc3028cca840b008465a904f198a18dc3198531002a18641028c5b0262323a1b8c021196a413c662907f00ee00445ec85491992328428990810df61d8c1b88c8f115a332c305c139026231e43a18c5a8a9318e4319902686e3328428990810df61d8c3108ccf0a6e1582010c3710042002c5d343718c7218d41b885490c161a241c28387004241fc382801117c51a26010832b00ee41fc1b68b168b3f002c5c843718b3e0084305907f00ee18e431b870519ce0e141b88ce30a4e422c58b43718c16167c010907f0e0a339c1c2832b00ee157c58b800b06e1167e010907f076a2ccc010907f0c160cac34483b500ee167c3828b1d06e20e1c0c047058c7218cc79246898c7218dc293850b0a4e0ed403b86390c66165c2cf801117c60e1c2b18b128b3f0e1459945498a9216d20b8c6390c6614b40b8859e8c17002c5cf4181800e2f8a010c60b00162ec40058b9f0302002c31b8633173600842aec531002a081610286890bdd0086010800b0a7201dc5de84090ab9060630580210656002c1b98077091e11f4123813917262e7c18a8be1002a00443448b87075a2e04205838b1629008603b80210e0a420c6488cdb026204e462e8c7d0ab22f843a1818119aa335c6168bfc8e0b00843108cda8b6f01dc2b0455d8a2615843b186fb062d008601085438c6618d418084f10cd10086841855d004200942a18bb88abb182c195800b06e5150e31c8635192204c45fc8c5c833f18e431a819f0b6d0c565da8be1172d008684185f10b46182c1958cd90aba150c03b8485091632a42218513062a15843b08705004230945edc22b01510c568418c91062a2f8484343158be2182c31680772106335445687630df632a42898cd909fe18dc14186330522005434485ef062a0e2c10c8bdaa10f04e463e50838c1633427f3c3030cd133662a185f10c160c1c03b8cd11952144c591852d0a62335466c856b0b8215843b187611fce1c1407f802118ba18b47bd8c24964718e431b850a8c17182c8439083177a2e7c293832b00ee18e431b848508fa122c2f8841b175a110c20484291646422e2b1850aa10f00545c38bad0c5202cc5cd507f891e11f400883a680ef01dc843801920fd3ee67dc8ba6997332e465683431989421e005908700322e7a843d08706a6002c5d65089972204bc5cb5087a09e42160058bb0a09f149c72241ef8b8207ba30cc6390c6e413a11cc6370c6a156411c8618a107187c5e04e458c7218dc722508187160c525f0c6390c6605c45f0507f975a2e7c1a28ba29b1732441a68c8c993b362c1a583511939362e65a834719410c4628b8409070a0c420abc1571b1519c648e858512091476204851d0bb107be0f7867081b70b1c14d81d905da036c3754d95851a36527f5c04d07aa3faa83ec09b1f3e092c62b43198a420c627dfc2b51e06331c2dc45478a8e3efa6d6c2c9099236b4817507b8d462c2a6c9cd931b092c265848aaea0f304a4697447b891211ec20d43d7a0f223ec1eb8904a0f30f741ed8b169f5b095c55743199f5a0c6283bc73f0c2a3cd283ac09b059a36da839c4af01ad41c62558ef883f30ad414681f88c072c2c30180dea0df1dac3018544a0db07646d5504d8bca4132835c49d111941a61758fde876716241d94795848617543ca4e2585a611fa657c25d195d0f7e25383de973317ac5cc477185a61dc2391c2b70e450a4e1528e2485030a4c00f857b050205f2013c49b004d417614f905ca0cf04d40938e8e9217130c48584e4a0cb0b2416282c31489418e6aa83511ad14186155863ea0bf0aa4068505d8ad2034282dc6a30df93f960258fe4a0b313147d550579e3a362282ac2c70a893bbe37f82ff051a3bba63fc04b18fd33c6676806500d233c2829c74909cd33a60358ce8a007400c273504f8ab6142a504c45d1411340669e904f1a013f6e22e8fdaa0a33d3422149d993b23402616cc2d1159407e80f8d3ca06b355481a8d68a09f0194679504d85721922485c90b0e8d412e2618d84a093130c1648f96a08f) (ReplayFast.packedGroup 6 0x1e4e0468ef88ecb08ec17582628c730fe4150863b05d6192c164866905e2134c375876d01da26a21c6c45908ba2b5456183f908362b4c186831b159212641e6837b09ce308c1c64619859215a614d84a91cd1158662b80de8a871a8c77b8b0b1e0e18fa29cc56902d114be25581551eca336a289c5390a260d1c2b0447d8a0a09740f0850709fe2e12145c1c7189e36d211cc56f051508a624b84e482b30a443198283004208242f7415589a61d92098c33b0a0a0e0203bc49b0986324a02bc4a10f29006e11481590a8604c40aa855f00ee18e431b84850916015c31685591e9a41dc285844508fa14ac29c852f0472308464c8c9700363f54456452f8c6a3c7a02bc6390c6e1214245852f0c3618647de844300ae11f601087931919015e01082391866326c64c8135085231b458d8057077e2fc211cc021026e04e46258239185e2c6c02b83bf17d508e60108427085210ac6268239183508a60aa8077045105660aa807702b208a60108c41026e32420acc54302aa01dc5018159045204dc64542298a2a04dc6468539173615843b186fb2062002460641598042123c242847d091630dc3cf853902b210945c685130042001c1148bc882b300843198635172205646174b91804204e46194a039e9e04c22a1c07702aa04c45c880210a86280c5c8cf4f1b15280e1a680211e9e1e4e09b8c3e8a8704dc620413182aa01dc09841ed8f321aa41494131804204c40f68c328263008409b8131185507b609b812b18a10556012815500ee0084141847d0522122c5cd8b8d175a18941058bbd03da150c2a785670a4a106c5cf84091549150e0108b8d173604a45c8419f81c603ca0c4c6390c66148c2cb4171849e1e4a0acc4f11fcd01de2a1807682433ebc1774077804a056403b8021024105663158155804a2ec2090cb8d02562e4203bc1550c5601dc0cf8c810aaa056463c8c7d06aa12142458bef03123dec63a8c1f088a3e7203bc62b02aa05c47a78a0300ee32d4665805717f62c7203bc62b02aa05c47a78a03163a015c03b812119791cfe7f786ec82e3062463a8fe302e106260c4873e9407280c7a78c9d1971280e7a7800d1f722ec22dfc4a920b905560aa800d0c56338c5d841598c7218d42aa81a70b7d0556315815902aa2ec414a81b50506008462341558c5605646568cc5190a18ac0ac8021188a2ec40048c17195a11f42458cd1083a102c5018155000e2f7a0acccdf19c6008409a812f185600247f18c07189a05646204ce3804204d45c64cdf804204d461b4c85869e33421dacb5514ea16b45ba4171891612142218c7d02e231e46428349076a2c6a17ac3d505e9315612a8c5499b70fe420d40cd81060332496cbe71dea30d21c5c1e11e0a093414043898a5a24b21c2ccdb0712368c1c28d9e87130e241c58ec699b73b5c6d283871d99336622c8a2099af1dc47788e2899ab0b24667c1c7032133360f085c4999309641784cc1893a15e47c98cb097a70a6c5e94cb38a2608a2658c29f0a6132a616b8ca8995f0b640e58f2294b7130c52d4ca984b60eba650c2d50a89322624d90608a9701340e2854a93bf0c0c69f47458e8a277c0998135024e3a1a4efcc890252277a154c2a902d107fe16985ad009e07fa649c6770c8105e614a817897f70efc5fd4c8f884a411469d4c899ce604ac74c4c77859e259a5cbcb97052531c60e281071b0531a626084e298cb0b141794179804205e2630c08307bd31766e4870a98b70aa40ad80d098b3008414a8283039605e23a1c1cb0e852f8e24e8be298ab415477a8e548c9b137c3264c2d89be3dba0cbc1690106065a612c4e318471c643a64c1188a602746db4c059f260bc25fec3cd09cd2fe60278e6697eb021483e4be389c62f867988292884712c42114bd9817a1a7437782f097a70954178475d8eba1e6c1378bd297a304fc0288c76979b0afc06b4ba7855e2e9a50bc1e105c6285a5e0c2a11af12ee61538f0904852ed678580ce974f078412d820c97470a847274b979e6213a25c3c2d312152e06164847e962f1d2458acef704852c4e1718cae94b70f6c2734a5983963caa527c4d308851d8609a81271d290c5618a8ea08ebf134c222474385b23eda386d01508251c161a2834d1aad1c061a98d5e8d871314166900289e713cc5854689a0ae1c2a305c55d08051816080810304f1171e02684f68b6f0abc2cfc1e104b61bfa2aec02f0e19152682d87488a771a9439684128a630b241784519855a143e3518ef71cb60bfa279cf1d07c50ede2e7807b0dd10dc60158cd286d3001c62c43159d5e10d470642298ebe0d4438041598a6e0d4c0ac42278452089a188c56f0ae606ba102c4ff0a0a166a0d5cd691a4a04d469e41878a3242020c0c2ad1e1a0f8a0b8cc75191210a463e416f86d2009203bc3b7076a3012010c019004205bc0108077062904861dd8bf480ef04841e5907f040a061c03b8bb50a5a05c430c908880ef06ac279818103560dc4279851302421d7c37d876300ee158429d831118c913ce09083cb20fe18e431b852d02e218642858553190a04bc63443718c7218dc6588cb30a5a0a2e2a9850a835704841e5907f035632c429681710c3231c40978c54835701dc29a81210a2615843b186fb0ebe0f2c83f8181002214b40b8861917a204bc5e64187840a04841e5907f00ee)) (q (ReplayFast.packedGroup 6 0xc0401a4ddb853a4122347c4a70d1d372621684291c2136ee0a181b2850b0a1478b4db79c22385c2148e1293cf07c44f34d1d8a5215c42854bd18b5a2f4209ac1351bb504ce09681331a39369614d90489b2b134c19f4d358c1a3002694cd291ada04ac69a4d8b849e0a0a6bcc5e3179d35d61ea8f969a7f126c17a478b89361e2c1214d2d856a390a643c4d3190d34961728c989887310c6784cff854205c2678c4b50f2533b679a90508c9312dc3244235846a08c414c4ce98a12166a673c60903ca08fa671c4a506f611d266fc2bf2081315e62b829299b70a7c7ca4cd381b230b22efc25d0bbd31f61ea8c7c82b318dc0ac4c5585363152066c4a3019933460638e6299970a146ca4cc5849641b265ec04119e1300e2598c02997712ac66d4a1784ba285a4a9c52102110a0e0f6895282f30a0c0bc4bdd8b1a2f7265cc361205905861518160996b0ab46ff44718c6211c20d8c0c503612e1616f8b848bbf0b7c2ef4cad850a40f264fc29b1c4d32762638c9e8da309743684c9b857e165401f8c6f178700545bf4721858e333a36cc66501f10f16162846108ca0f1436c872104d22f0a602cc0509c932663198f0e992f00bc6694c9385ce0a62645c2c90301321669081271a59320612481d91efd31fe16184c11f2d31f60dd804f201531e63a682f498eb0a941444c6d89362e7a634c5d30ba213f262bc6a30e922ed2623c5cf188d2f561508bd50c7d190e321826f1d2131462628f9e989b126c723494192820bc229cc29f0a71312e24d84e4988f01ec8384c458f3a31062618650987f11641144c3b856e41ca61bc49b13152f361ea8c688f2f12ec5e6412f9bba378c0978df48d9f38ac0978e6c82c71e5c3cd86cf0cfe058c13882ee97730b0c5dc461d89560fe477c861d088d30ce1248264985f03640794c2b895241ba611c5cf03ed307e0ec8e9098370b24321c6430485305e33280f2981b38cc6094c038bc63be25f9c2a51cd119c622184450be2025461d46438f3619fc5e9422183b208820d7c2df028606bc06282bb05320794282c03907110a3e47d83dd07a22432140cced19e233a467f421d87aa286210cc031005e24d2105c671116100d601a8281055e0a3c10e8218806b050c5f9803500223bb20bacd171a1602b46a3403597e60b641058f03043a05d41078035007a14a416c86430b2e141481e403582ea083c29486430ade00d25f9c2af02862fbe085817697270f544e04ad580e61a54273421d8286082c15782d9001e0874140829894071c146a849df92360f3448641398272277c68f81371a6d04e65018ad50272349a56acd21140704cc5f9420b85220abc010820b041218940048b9286cb0d9406f465589560c6c79f8489083918e6253802f20b914be31784a10d2d0f1e16381c10caa31fa1d9c4c707a60cb41e3438d828e0eca0f6c1ed181a26a20f6cad314062b7c47083d517de2afc2608c03071a290417281ed0e8e1d4c60b879d0cfe2b9416486510b462f4c54482b717fe2b5424b863915c618cc25d80d70a5e333c4f8463994062b7c60181ed0ea619fc5f78abf182e2b941648bd315122ffc56a84970e923bdc1c68a411eb640bc2bd863883db2b4c5018adf11c20f5426081ec982f1d4c33f87491dee0e345208bef157e280c56f865915c6126c7ad857b171218e64708c0317de2afc0da81c713e20aec78a438d95a6280c56f88e107aa2fbc55f84c1058a070431c8ae303da1d1c3ce8771071918e65018adf17de2afc15082f31f321bcc56d871b09d2280c56f8bef157e116431c8ad4981b2fbc5019028980f0f742744c0395a623845f78abf039200ac4708a0315be0f5426081ed0e9a1a4403a4a039406198c5714bfb8eda1baa501cbef157e03b44d482c711c2280c5f8c2a11de61bac12c8e548f2306e43c84bef97de197c5724bef91c203c456f80eb13521994571849b15a62fae2e38f4905e92f7e34a80729793114c2724bbd897e08a20f6c4e909ce11640f68ad4976b114c2bb4bad898a31fa5cfc2a11aea0bca5cdc29f005a32ec82f4b91857e12ec5c6c08d1b7507b624d8ae308a62b6c33281ed157d280e6098ad28a5f050c26084e70ea619fc062829911c23fac4d4852f043a22b60da8b888a5f2a242e48c0115ca11de1648bd2871b19645724389828606a478a838902ed07b61fc825903da2b8c33186590966178c56f8ae5083e106c22e84c300f62b0c18d8ac9093207ec4a982bf0c9215ec1c641fb853e2ed465841ed84b218e44a981fb03d90b063518ef71bfd07ee31d82eb0c3618345728669196241c4376807b20f507b60fd863b05d607b457286690c322a242f5852f1ed907b631d84a908ee0fe432e84d915be110c22e81ed158618941ad841a83f712a4150863b04b20bac1fc86270c42098c23b841f00f607ec58586a30dda32c472a82f104ca2b944d482c1058a070c31a80c714823c0c4f8447785d60fe423b84b10956111c2218ac915be19a404a832b15a613041e6837b09ce1d1c779871d1dc60f0460189a88f2b107c00b841a83db126c3168f6d0b9e2a240f68e468c7312d431c4765838e40ba31cc76504762a2412a83f90c722b9426c865d0c1a1e5456f844708861e3c3cd80951de619fc7718bd313520b146008a410aa6179c19d841b0f3f0d6c31647958cba2b7c24d8e470b9e) (ReplayFast.packedGroup 6 0x1754182830b01c2104c3958749177a000c36d881281c312842ea862f00060c2c1838309097a202440982a1097e08a434187470ea609cc397867f01c112f636d84bf097a08a236dc00300a61ef225ec30b060e0c243a387530e5e1b2433f843904e609ac04a809f015a0bc450b881c886f000c1858307061221ec44187f7097e08a43a3871d0e5e10e421b80950be2089460080410b460f244304393860a0c2c183830909760afc25e84bf092e19643fc86db0826104403d85cf01ae337c075802b0af621043e282290e8e1d243a9872f0e2e19fc21c8393015a21641328e01038e201236dc72b1f5512f6001865910f90226001830b061203042ae84cb013a385c25e87370cf21adc04480df04ea1b9c24b887d1072196c43d43b986160c1c1dc46b59b520eec27b40038006199c41e460b860a0c24305469986160c1c35a453b9dee1a8c5858c470d810d5e2698fd081c310e405682f080071f04001884501c20f4c42f40e18f82197444082c906ae1fd4070885e86af198c43f865d110218c4001884506160c2407687d90a7602fc254869910e6132422a86db0e1e0d5a34cc4a907f21a64716824f105114ee434845b0a7520c600b801320e51f4e2538bf28f771fdc07088608f03155c19d45d5860a0c2c12185d51f65038602680e08e2b17c421b43b99c1a0ee21abc305060e0d5a29dc7d90a7621a22aec4cb1c2e3e2c82a44fb853e0954809876a8007000c38a855d07961f041f2885509f603b43ec400380061fd2398c3211c0d1c5638a866310fd14ee182830b0946020c29d816a8e2b1cc43c087bb0aba000c43487f50592021c40b87150a72093c439824710521b560f086d48f031f0439887810f77197444047818aba0b241b88855039238ba398c7d9000603b43fa471588a218721b8c31b1baa173c5d9847b0af60dc47d0469985920a840fd8c471281157634c80ef0ab91ad67068731087115762ae80030f591a663d9855d8cba157232ac5cf0c8218f62bd8bb28c3b12a4182830b010614ec37e455d8cce198c001883f10821f94419855d099a18bc182830b061202fc25486c90e2a18f441883cf0c3918f6254830b061218bc05f86c90d420e0c15684a905fe033c015807b010639ca30ec02f071d157607687cc89f70c141848db9094e1572070c3070612133c7ab80e08113134416a854508a2022227cc30706120f3c1e140038cc6000a25ec4cb01820c2c18484510a5e396a0b4c24f0a71000e001887e81131ac433c8e168007197472186670cba000c61780c1107a05a4184830b0a5e0b1c1508089097a0d92044c4ed018218bc0b48e0d094a0c24185852f1dee0b1c04a809d09f239a43758ef30112304c3e287bb1bca1ee2044c79d10b60a84427808910b913e6060816906120c2c29784bd84aa1256434808f102d05a616382a10d5e1bb47cf80e101be15141798e69012a02c406984f1060a12540b48ec71b3e019c3e04495860e3b3c6d080670f763fe43d84169836a0d7465e87c081130c6c65d85cf01a618f42bd8fce800719740b4862f01820c2c184800310820b5404486970d5e20cc2e387b281131f3425784a5094220c441a84bd17ca1e3c7c388368007197400180d9092a02240794495858e18bc060830b06121b2434b86eb0d5e39a424a80de8113128443484a5095e0b1c32e800301121ad406f8545012a125473486eb0f3a213c5f287bb1826217224ac305060e02c46f58de906ba3432044c2c70de62e8c5e988170e462e64410400382d218bc06084fb00060c2c27c830900f6125430e8e6d0d5e1ac477986b51dee14bc70686790dd61e9c25284bd05420b1c5d1836517a602cc0448e170d321e043008d850fba21bc40d823b10ed12f63e688351ce620c41f2831b03ba00fc21084890ff6173c4ff82ab097918760b480f10fb112560b480af015a398c18080af015a398c04e809b012a01ec32a8495103a20dc30e8835010a0974404461d89a6187224ac62f01820c2c18482a11caa1bac376879d0d9214bc24a84a51876213c5f2803b0fa530ee7798c868cab02b404e809500f618bc060830b061230ec2978e0d094a39cc1508e550dd63bcc3ce8655190f21bc42d85c70f71195632a884f90b2213c6438d849ce720d432a8830987702b404e809500f61e843768e69108220dc61d870909a602142f88fd1106939a61508e5498771f3461d880882d318bc060830b061212a415686c90d2e1a84375878f0d5e2c2c0b4876b0c7e3e7c03d85cf1cd239b404e80ad1caa20d483888369cdb2d6c06f82c7108139a603d8e6916b6206c5d3882c9cd302bc05683011cc70c141838eb51d620d746a44e5b8e62385a721c4cf09a2218a719c5cf179d38ae43788351c4f07248174e1786160c1c04e84389b1b136c467476184ae02f2025c761009e012c4e0476194ce01344ce43c581a63d9a134c04f058a0f5426083c51f2e0bd41348d8d0e8d1b3e3b086ce8d2b13a434a8e0298d717b46354121859218c409f829d024108b6115822d090507fe6ff846503fd384e6f18f3118e938462528a5a9c1b0c241858696804f0ab40134dd589621ba4360807b0f3237547d3446b8b12142a02bc4590486015c3cc846b0e3630fa5e3c4c3098a27220a6c27102a605345e380d09bff0b4c1ea85ad12cd37d616281c11f2d378e24c8a5a9bbb))) (q (q (ReplayFast.packedGroup 6 0x224139845308ba09d415f8f8f0bc6199431984b5018a21cc1fc823b08360374111831b09b61f9a06ec4c30c62037213ac66501b21a5206ec85510be205c41e849901ba2ff2139c45d08a6211c43a826d896a0234398422988b2197c43740dd86160c2413640b98172126c317808906160c2406e841108b2114c11487f90fda1fbc11d865f0fc21f943f584c109ce09b63a387530d9219fc1398bd2845308a43e0426b8542126c3ae8c4c845303ac044845308b2126c4348873107a0fe4716885f10520bd47c98ba281bb1314317849b01820c2418586c90e8e036400180f901ba34fc32f886281bb000c07c865f0f8902e605c808908a621ca05cc08908b2130c24d862f06160c2420884e70e8e1d243648ef704d618fc2e780b9096a0fe420f84c30936139c3a38309061618bc364827301821d4c33f87f5092a03ac5e9883c8173126c184830b0c5e130c27387470d9203043a9867f0c961fb40758e2b0f7102263ec869901c2022424d84c30c620c2c184867901721a0c24d84e50e9a1c3c1828307079203ac7ec87e7097a328a05cc6310936130c182830b060e0c2434184e50e9a1c3c05c87b31fb220bc6518cb706b21b9c65f40b989360e8a044c08910e602e433287d901721a6407080eb0fee0b5413a40b98d32038426186310fb20e4c41f80b910ae126406e873704da1fdc40c8247049e1b5441540b98592130c318822910d60ee403d808f10320a6c5e982550dd61bbc3798c531de61e7434e871b209602e427485f1012a0eec7c687f6877713dc1dd8860877312e4182830717ca211c43083d109d21d343878fd90f8508a61858309092e30fc11486830ea601ec135867f18de0bcc40181c70f850e4e34c80e10fb20e4c41e83b90823104421c87b688230f543e043b98772100427487530cfe11dc24a43b989d201ec3a4872b10d20c14185849708250e8e261825904d90e4e41e87d901c21a64325800307260e8c81987ae87471e5c2618631060a0c2c18483b909ca1a0c3a4872b0746337c2e7841110d10e8e18283a319450e4e34c80e10fb2130c318830506160c2460183930db61ef21dcc497077109d613a87c287731ee41dc8c6f0ffa0a7416481c705e61bcc38d84e907aa216a114c3050616125c38682288f5f12ec77c45ed89760fe42f6808f083d1eb626087b68f57212c42d8bcf10851a6604488810d32197c41e479f8cbe20fa34cc7c101c21a644394269838209a234cc60d0f3e30042d1843909d21d1c38e86988f3f0bac34a469990be0c1c18484c1078119e618583090182131434145d58c660fe42f18e5f1f1d13e632c8880893f000c07d43b980060e4c432849f10a10e4e24b8499109909d643083d50f750376185830901821a0a044c0e1097e037404a809d013e02243e387cb05c209d43e686650fb618bc24d865f04be1f741dc85f1075e0e4c15387c8877312fc18583071fae0ee433c82731b5d0e4e3e6825f0936139424d862f060a0c2c18383090e8e1d243a686c91dee1c3c31f85cf07261f3c7ec87aa87270c141838cb70f3e328a13ac08900062622136c30b0612139413a874704da09ac36440898112038406e85d50d3220f404a809f072613e424d886910fe0afc7c786590f8221542ca888110020b240e381910de61c6c21c84e889f312fc27c8305060e139439b874d0e1e1eb47ec87b10e461eba3d6c7ad0e4620845cc881e8f5b1cdc182830b06122034405831b0f5a1ef665186828f5b0c1465344f9897e1ee441282e10e6e204425f830b060e13943a387530e5e19fc7eb85f109f10e4e25f830b060e126427287470ea61cbc33f8fd70be20e4c41a87b9104a1cdc170881109f32eec1d74393893213943a5869d072600ac5ff87ad0e6e1ebc24c873700562ffc27287530cfe1d1c38e880f09f201945c447ad80562ffc25a87b3101200c43fd82bb01ae1e8e03d8760872712641c987b30f621c8c3d787378536095413a46998112038406e85d50d2b000c07c465b8b9e380213ac30b0612301413982750d05175604e80eb07921fb425a82b30cb6035c03d8bff0fc217542ae84e88cb712fc01583930fd200fc3ef86950bab0f543f5455d8e9610de34e876087270c14184849907b60e4a06ec0e10fb2037421b87f501d620f221cc3d510bd10de0708307061612fc21c86790e9613a4272849b086e19643e183d510c110de044886901c212fc183830b087219e43ec87a30e6e19fc44082c90df22f4c1418723102d0376183830b097e10e439b86b70182157406f82750d32126c5ad80dd086e39b43328882886f175421b804d0cb621822eac659107d10de33287c281c3000c43c40898006022407084370faa17543f846db8026005c3cb45d5800603ac36d883910260b2414d808504aa2f6221bc0e1060a10dc65180e1086e00345d444bd996e0d745d44437892e1324318830b06121a0a1e4c0eb0f590e4e612838e81c30224001830b060e0c2407087d50fba1f1c25f84bd177a17c43a38c010e3a1cbc2d18439012a089402083c90fa103861c9843701c21fe4001887d097e128418583070baa12f45de881b0be21d1c3978439012a027c41682e104ba0eba070c4a100060c2c18380e10fe212fc2ea8bbd0fc21d1c3978439012a027c50b87e28dcf20cc1ea87b2897b0c2c1838fd71e662ef2070c0eb0942) (ReplayFast.packedGroup 6 0x148c32347cd91b623343e5c24b183d1f2610081e719be140c67447c782860f123e2c45916c91f0e10887bb8cca19e2032cda31d4a01946e147b99f622dc23dbcc4f02d519e610886630cf11ebe22c8f948cf32dc407d89191f62246410887b716061ee433c87af14462dd46ed849717222d8a33cc7af0cf2288c5ba8b410932376a3dbc9190f6e03ec5b882110f76326c48c87b916063ec40628b751682130c1648de309323e5c3a9829b0cfe2aac77086d115b51f0612b80ba8f7b16442c5850a8f772dc43dc891914ea2dd40ff8b548f73196410847af8f5e288a3dbc1c916051ece28b871e8f63100c7988e108f5f071c58147ab8af6338238fc71f1dd51d5e0a182e5018e0ad45248ca501ee319a398c49b09ce3cbc6c446ad975a1ab412147298d463bba35cc3dd1b951a062628681175908465b982110d3224640c287570cba1ae448c81c70e6206443758ef30e511ae65128e270dd63bcc35c4757830a084434c89190cba288c07687570dda1a8c5ca89808eaf071c8178b748e2712847ad46b98d722652108c919030a1a64389865d0eae0bac3d580f3018e1d5c4c081c909523ca410882c90da22ab2108c4a91e520a84179898b0dda173c3518b0b00f62aac15a8f0503c208423d6c4cd18a51eae34c89190392061434c865d0f560b241618adc8f57061448c86990cba1d5c15082f30dda3bdc35186eb0f3a21c45ba8adb16aa26042668d850ca216a42548bf302d61b041f185f50b4a1e7e28b87898bb21df4361475d8c6e3dc23abc0ed0e620a840e482f30dd63bcc39887288e77050c637803f05761cde00a817e8e630b2416389cc8c03180439d86c28e532d5460989ca8e3f1d9c38647138d32061453a865d12322f9c375879d16ea1dc45aa471183a605f20fcc1f91f7d000e0018c688ce7000c339470d80061c42373c0030e5113f600184fc8d87000c389466d800619b2337c0030cdd1a6634c8b028d7328942e38a148d33199c0c2463d8102020c55142f785ee01ba16ec557183906165b889191f622dcc0c289190c7a0b740e38c4916822d5469f87530cfe099412a86d715550b765b981850542246424d863d05ba1a645aa8a231a7e0aec3a487531dee19fc7ad8ba30af607b435c8b75059241241788bd3036a091c555817907151ae65d181ed0286031c6968aab04aa2eda34cc2a11232126c5aa8a75098237d20c2c1851605084601082108d2b0b2c110465583820b1409f8a0b0d71190e0e38dda8c7b03ec0c2c18516e118767a8871f0ee1061632f861d16e60b7448c80eb030a08a432a818503960ac44c08c730e9218f230ec65f16e60b7448c861d01d6190a33cc3db1681190e321865587960f6c1ee8aab13022d04593808706e22d8a321c49b0c8626145568be10c79190e26184e70e921a8c5558293130118767d880eb04c20abc30e81850c7a1d243a686a31dee1bfc36382ff16160f8c14681e1005601ec2bd8b8302fa04140da8a7515b6094408b813a8c7b126c69f84e709862d5a0c2ca23030a130c5ba461d893624fc4c28dff12d907fe1ea81fe85bb0b7407c460b849e30c22d0c6550c7d13e600182ab05aa126c27389670e8e1d24779879d1dee171c38490610c82170429e85170afe1d5a0c2c9811b9629f40c286891bee0f2c1ee85cf0af62d0422c8b2717662d8a25ecc730e91127e0f086fe892b00fc52c42dd85ba197c5ba42dd96e20b7448c849f0396050c16c8b73139633743a38494893f2dcc4e584950e8e3bcc61a85c714c9125669f8b5485bb2dc4181891901ea2dcc4e5849b093e288c16e849515b6168412590750e8e2aac22c845d1bc62d8c5938b991681125612384c31a9a1d1c12b8c3f15561c8c5b142dd8556246424d82d9092a2b6c04d82dd20ea1b0c3c7845908ba0f6c6448b63164e2d045eb8f84892b0aac48c84c30936097c6a681c50e8e1e3c69b8c3f1bc6139c6448641004a2d8c24a8b40893f272c53a8cd716a912561e5830688eb029c654443989860f34208c37b1c5201442d6878887a340cc70043a385920a743b881b91dd10c2e0e58ccb01510c261e685ad207d0c1e2e7863c84370b5431880c11de61e7410d86e4860b12a4350878f18b60f8a114c1cb1bb9077635787a10e122d6c2f880951951038614f8e4e8007000c07080c9093d03861d180e1000619941e883050452197c229845d10ee21241fc830710b22f3c1db81dc860f197c1d1866507a210443e243058cbe0c14001866507a20e8c30e886e860b19941e884bd01c2000c24e830b061218bc05f8683098211d42008305060e10e427487490e9a3bdc38786c11fb2173c24a44bd81c2000c24e830b061218bc05f87ad0d05125607084c1097e1eac42e44758f6e104600180e1093a0f6c30543d18746220c175879e84530e8c11480e08777185465443a381c2000c24e830b061218c405f84c30d06117442283bb06160c2407080031c46130c24e8631017e1a0c22c83a30d561dac3a48bb510e6205c42a8869079317ac5e743bb81c2130c001849d06160c24711874909ce0f3442f43b98bd62e9a1d1c00301c2127405f830b061218c4261847487271844303850a86b30a7c13ac2c9199109ce1628e7081bb01ec3cb40b984aa190a044c255058e3032001c00310f21f6404480b908b221a205cc0b901ba13e443f40dd8172)) (q (ReplayFast.packedGroup 6 0x1ce31a8143192501567e284df01f2015403984df0c1a176c0fc408b802a05ea02ac4df01f201cc3068c01014600e41748659012a022c26c82bb018a137c089807b03de1c441ca843d0aa6005c39d87ef00aa0d8c25c857519da05143fd85b91a9e050c0d481b510120964243826480ab022c81280730cb220443068c0109b20ba408981ef0e22154c21e84df072a028c01c82bb018a1fbc25c857500aa33b43fd85b90af6050c0d481b518da0b0c47041ef8116137c7ed828f07da00246b04113811601cc32c87fd0c1a3004051803905d2025426c86350576031426f8c6f03d60fac23c8443205a154c28081ef1f7e042c1468c3902fe06d42b781130eae091c05d869d0dde1d2c13284e5098223aa0f7c5530c1a18d415d80c5047207bc1ad8363028a14242cb8385120e1f34481450181160c6622c89128473140c28081e71f4907be15d80c503de08e4316408b9f8a022a0f5c2bb03d5073e2628fe8811701cc32c84df01f201cc30684d9057630040e781f90072028c8168f59088611e406b80e309be0fb417486350576031400482810116079c567829883f31b6c22441cf80e6183460082e909b218d415d80c509be176c01c80a3072a1c4418c8c6f0fd2073c00c832306b607bc31681f9047317bc2038fa3083107e66a78239170507be06282630aa6353c11c81f8839f18346008553087a028c1a082e909b218d40e7862b0c4a0d8c0f78d46839f0d040a58377001610946768b7f0ade3f842cb81430a1a140c294829903ce07a408486bd1ec6205c18b88011be2073c76d48018812200240bce8902563b22400cedd1d8e279c6f6431980e6183426c82e909be176c388839500720aec18c80170fdf1834600873b0aca0d8c0a285090b2e2f0a39dc00906ed0c6626f80730bb60e5405180390192052c1c186d7063e038c004801506ee0a043158625036a0c641ea828316ba2be45508b4d04aa2ee218ccd61084a35946a984090632095c6a34711814600e415d80c5088611e406b808b0e210e56051860d18020ba426c8635057603141f584b918de1b5c388843d0aa615d424985b9072a1cea388cf590f9e079c40045db8c1a300426c82bb0426111c22483fd0aa600e406b85db07d6002400b814586ee15943e3823901ee051438845db8576084c06b844707fa200c2ed47e787ba3ed20f7cd651aa6359c0f78d0a8db740b460045ed898a26da039c073123e01cc3f7811f102e1b6c2f6881b0932241236dc0730fde047c40b88190db61f9c810881b8986137c482881b0de61c6c4ef84e68fcf12ec8268d4f1fb61ef42b183350fce0dca40ec1e70a0e048a40cc819102e01cc3f790210af21d4c33f881b85922f4c4694819902e01cc3f790210af21d4c33f8905103222b40a18c389033243418488c2902f01cc478480f8af2203c3a946d584ba1b52409c89b04862252408c4591229203e33f880d85920a84664480b89822442109c4790425202647688f308ae232202bc91711aa0214490891700ae2352402c1e10489200e2c9858d0a15200666387c68ffb126c24b89148fdf137c3f747fb81c603e23fcc5e51c011fde00b83a68feb2bec0278a4c8fdb2f7c27447e987aa0f6c59942018c361884106407389be01cc01c866901161e5a039c4df01f201cc01f8c6f04021fb4334420180e6137c10086688fa30f741ea8b208f9f005c00483728f8f158c2b2850a8b23093c12a8a8a88af021402b407380e6047a073c3d516bd01ce03982bb097607aa039c7f501a601cc26f80f909b60aec06287e90db61fe400a82e502861f1c3fb817f01d206d47fc875d0b22162c0ce850b1cd60cd412383d70f9e0f5c3e8826501ce1bcc260871b16a22c8422b84e88ff3137c07c84db0fea0aec02f80e9050e074c1e247cf8f9e2c023f4cf8d0fd23e3a3fac0d309be03e426d80a301ca00543fb81430fe91fde25d86330576031464c817f03ce162c1fe869a8feb137c07c87e701c60fac0e98280826304c424947ef8fde047a039c4df00e61fbc33447f1872a059c14045758aea2f723f7cc6f007e03e410087ec8bb7136c2ed47ed9c02165426d861b0bb7111c00b8ce0840331bc07c8e010b2a00fc25c82bb018a028c0728201002e331c3f38db31c96176c2f083730fd70cd428547e98b22162c1c940739f8a01cc3efc49709322cea3ecc48b08851f561fe844680e701cc08f462989860bd43ef43819e9e40b47914073897618cc26f80f909b60aec06283eb00e628ac1c080e500721f9c3cb8281002a074c5bf81430b161fa21c0c07309be03e426d82bb01d20a1c17281d300720f143cb407389be130c07c82bb0082039c3ec87d50e9a1a4401c805f0f2e1f1c0da807281cf038c07384df07d61b6c25d863309b60aec062862919be162c01c87e70702017c3cb849302861f1c1fe8c99036a06740f38e6b048e18ac3f5462981c6039c26f83eb0db60aec06285db00721f9c02f879702861f1c64c81b5033a079c73582470c521fae13283770de60f5c7f847e98702326424983fd03cd1f9e01c87e580121e5a3f1c7bd19bd17361fe85cc8fc3072477047cf95ea137c3e78aea8fa3125c3e847df9bc630fc59847dd836a40ba3edc2a120911f662618de309ca116457747d587aa0f6c57647d189322cfa3e7c3ef08ae3c623c5c4c1079a1e2a323c17702f6) (ReplayFast.packedGroup 6 0x370473b8eab031e230a18cc01500221e5a0fcc0070fc906a63108448823b1674604820b1d51016e310844680af13644b786170d09015602b83f900aa047416c81430562137c02d8e2d07361d7402e838880b7016c02b84df0701016e02a81a90239015e02a811d0396377402a811d05b2072c0a1805b0cbe19943fe8057098607e41d4831909c907e602d80550cca03ac0fc43a98e8e1d2466e8ef707510a5677b82948753204c44f432f8c8a109214ac8dd0e51047614a83f909be0cbc08e8e2d07033f1407a432f865e0154180830300b6199414a82b10702001c004800b0a66191c3a2438189be3ffc3128bcf07d6044c096432f89be01541808303052a016c012828f07da04b41d4811d00c23f141c0429589be10e407a8295065e3f1c08e42958eae137c21c80f509b6015418083030cca0ac43c6800700161d14323861f05291e3602a865f0b76137c7ff878d025a0fac1af8bdd1eb21f1a3c6c05b00aa197c7ff85bb02262f743e38d4f03f11d5e02a83010606016c26f80251fb60a3c1f6812d1eee407a21cc05506020c0c02d865f056203ac21c84b918de00fc3ab878d0f9a0cbc3e747cd98323ffa3c6c61f002a0a523abc8c31fb60a3c274889d0e8e3bcc714890c8e8719948044439913a230c48f890d08722412367cc6f007e3d9a34dc4c10f19191683386448a8f39dc2a38e9e8c8b39dc0958ea6888b0b5c3ae438985b2072c1588f91088a0e220d7c1cb035d0eee0e5814305620eea2c5c6450b161a6a342c1a7048117360598d0a8b930024107c00b041d14b626c896e8a530fe420e448d969631d455a441d801a002420e43dd87ba2cfa222ca2b007203d21eeca9f08ae2d2a1ddcc0f14b106a6158814304520b64063881909b6072c32f81a90d7e111c3088c631e3e17221c2c6cf1c7639e40958eac825b351c0968d3a846b109483c8d46826f109411a813702523a3a11acebb02563a0a0f7c735088506a60e58a2b070905f61f1864102170a9c4a5405b80b6137c07a8055021608d426d817d0352038c01e81cb02860ac452c808b0b1a0e4c2248447066a07ba0d4c10b00aa072c0a182b10352001c6cb41a982fa042c02a84df07d61fa418080e30352003c0ba41a98fd2072c0a182b102ee00540ba417d818e015408582d90452197c1588f910e8628ac2aa8f21077616d2085c05f09be0154158805b02fa0e0408e865f0b7606a45ee810b046a0c04003800b02f6164c1c98745052b18942b185cc8353042c0be823500aa016c26f83eb01ea199415884db05b60c04074800700160034222817b0aca14a41b684410c59043e3c5899c821701541ee817d046a016c26f83810a5a03d408e865f0b762f7415880c709b60b6c18080e9063e00f424681a90216043c7ff85c90ff506a60bb817b052a1fc40d4448d87fa10f43e3837287bb05f426f83eb0502016c1c0811d00220f721f7cd4f0f8d0f763f48c8e80b313fc02c4381945603d217cc48d103108d602a83dd05b2072c114801b00b60ac426f83810396050c158874307360be411a838487bb137c1f6817d004a0fbc02d84df0d0a1d5c1d483dd14a606fc69b8d3d016234423abc0e301e90ea61d4811d065e3fe21d4cfff191e187c29383a908911a16180805487df137c01283ef02fa1a121f7c02500b6137c1f783d702fa0a0407a8a2b023a004464746ad851a09321ddc1e70bfd0e060a1839b01ea136c0718381077517360bd817710060a342e642f981ea0be45bd468587da14b601e8280888b1a140bd43bb888a3fe440c405b80aa199402d412d825a34ba1c2c2d902862e3a02dc05b0dae1fa402d823b167a0154114865f01d61f344ce8811100202541dd417d86060152045c17d0a5a05da02dc05505620e1401f8c6f0606016c0a18f6680b701541c28301060603ac15884df011631bc00a8009002e1fbc02d83ed1eee0cbc1b9408b870a01540758301060631bc25c803f0115141622b8b4c8117141430886071006022a282c0a509be120c2248f410fee0fb41af83611ffd0e1635687571f8a01541c2805d0a090e1659e87e900aa197c5f685a3070a131427387471de63e7c0f64385967a205c1c245058286031415882d90eba072c2828f909033122c2e58298902f31dc0f646ad9f8a1ab2408c4c509ce1d1c7798ffd16b6013453548098936126452f4801898a139c3a38ef31f3e29145f58a3a8f9b1fa43c58681093612645a3478b938207fc4ea46ad80aa197c3ab86ad14de2cf43e684590f162fac534845714651e2e5308a6b15061e2c51b47fb86be110a3e6c99f08ae26622e4c3930b92331a356c7570f9a0f6c5a389bb16761ab454d47cd967a1d5c02a865f0d022cf43e689bb070a296c3a489a3162a274a02dc03900b60a023f7c6151a463982092c54f02491f365e384e70e8e3bcc5d689c48eaf03ac02a473b83b202047a54711810a11642ae84e28d7b0d4c6a945ef858e07046148bac8bb7116457e45498a9230fa2dccabb15720c3c55b457587aa2be22b7c5e50d3d14361b6800d06e914267738be68a0313041bd83cd0785121e0e08c64876f2f3c1db8532873b0fe471643958286349211cc239122d0e164e489a508ae275a11cc89111aa021c49041f991a6244c4468087123907be1fe880283530e74249405580aa3f7a0a2c4591389044e48683cd1209))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4941ee862905922d22314c7e116910f760468c02824b0494013868f00aa01941e681110db62cf41ee84c305920964305c2f1180a1bcc22c871b0c52240a092c12509be0fe471680f88bdb17b432c8111083e182c16389bd137202e44d0460b967a1b3c54d82550c1517b626085ec883f2d4c1fc84b50bce023420f47e983da05c44dd47e189861b6c54d82550fbe182e60285ff88b22cea23ec47d137e2b34262860a86470954191447d85920b1c4df411185be031415b825d08fa07846a785ff0a16177c088478b91b6071c4f746db853a0a6c4f24693858e182a347c125004e2bc2298c1c50fd90f5e0e38a0e879b04947ef43a98ed62a32191c24f150d09d612880ba824b049401380eb00aa283c48289691ba62cca092c1250cbe009c5a4412580ca009c0c180551376283c42989050986044c27c8665168d01c64828db5141d009e089802700ca0f3432c865f09be0fac0388125064601040d382750d1e00c40e38d8b0d250c8e038829d0932137c51580fb019209d40e38c49050631fc5ae4275921a130440c412596a6168c32c865f00aa04940208a1909821e2c34241a796a6069c306865f09b60b940518057048a03ec02d81a90c5609f40f284790db603dc60c832306ed049602a84df145603ec50c84c10d0a1d4c33f87ee80e301544fc807100620f5c586407191d6130409240278226009c1e6849904ea01c43f4829d123e071c57282c31f2e13045af4071893228ac02087e9123e071c018807116be1a4463c4275804e126426184e70ea619fc13a83a9053a190c298824f11c10ea613a80270932130c27387530cfe1d2435183a91b721f8414147ef83da2e8c51643a980aa22c213ac027079a12641d4829d04e90ea624c84c309ce1d4c33f847700aa1b544f442758986139c3a9867f04e9009e08983cd004e03ac58783cd004e0ea43f788131bc51fbe07588f0875303ac02a89f8804f009c26f866501f5009e01384df0cd203ac1e6402780aa009c1d4803107ae26346e584c316f90ea602a80270fde0ea449587b113f91fbe3f78055145a1ec449840278416009c40c84c304320f5c49048198e622472013c885116622d4261802690271d3401886911c05096e201825a84e322143b588a480670a747e98271006520461fe8a6c879b193440883cd1022275402a84990986139c3a9867f113a204c4d68cd5132d204e02a84990986139c3a48ef70cca1e32408c1131026015448f8499098a204427348178cca23d2409c81309321314273874d0d22277424c84c509ce01543a38ef30b8e2862409c4df01f20154262849909ce1d2477b86650fb520461ed874d0d222d7c517804d006201ba404ca2f0e622df2400c00915c11ff6344889e879b0f344e047e58e6227e21c5c25d07150b2e26287e484b71dac38589ea806b096c01a41938596045c0c947038ce61c0a3fdc58516f91fc607589d68fcf0bfc3858a3080671c2c0198a3e8fcb11645fa474384a2302a1c0c2d30c62375a032c0650e860e04332880887030e043a180650fca197c53047e587021d0c3f388bb0fca01923f3c38100aa1d0c4ed88bb127a374c52b47e581d6266c5f58a568e871f9424d838100ca1f9c24d874303fe199459a47e58702019408987e50cbe2d223f2c2d30fca259a3f3c65f0cca2d2a3f2c5ad16650e0608983808e5303ac44e43818e521f943f38381006229fc1ebc49907ad0e063f280550e52019432f83808fcf1f9402a89e08fcb1ca403287e50fce197c3f78d8716f91fbe32f87e980aa28ba3f3c7e50cbe247a3f2c0550932130c27387491dee1f6c340878d0fca361c6e580eb13191f9651687b101d624c23edc91d1b1222c21c0c38111891f6627487490d461f6237bc8a70dee238a3ecc70b0dee223a3e7c9211b1222d23e6c4c10986270a3c8c5ad13811e364e98d89132d1e2e3a3871d0ce11d5e22e8b208e771bfc493410b855a042a394c66500c9086610c8891006622d2383cc350f151b3e14e82a114211a6e15d86ce86131264184468f838e1a3a34cc2b918d51a363178ce28d0b12645fe4139860204e2338c3cd0d35191e3f3828e8c8b0a9439d41138fd2044a242c4850fb1113e2278bbc8bb718ec34c4231846202922ddc0550f8500d60e5803488fb0b7c23e459d859e19c2160c2ad0581036e12480da82c70a740b14547853e250209cc30302710d96163836487170ad41c5450f89360a84602446d85420a7c4b54439855a143c3a4412580aa0494474406580ca16f21c0c8a311760e0446343d78e6236242c2846d0d190ea67fa8af31622257c4fd84c318b90e261278cb08703130c3984295856a0a520e8c1bd1711061e16281b903210496479873111510196032805f1455047614e879081ab126c3ed406580be3f7c2de84df00ca19a41d481f909be0fac02a80d502260e047a0812506e9035626f83eb00aa07443f4838880cb0ea426f83eb00aa074431a86590c1a36f41128d350b3a047406a800700aa074426f83eb01aa1fa426d8341084e019421c844307f2061c1eb85da830f36642a38ea90e0e1bec0c3800d1d3510e61b1800b065d035606a8280823b137c1f581d10226047206ac4db018e03547c48493087a004c1b743a9804a0ea21ebc687038e27821d4c05509be0fac0e883d7071306dc69d43818b76137c1f581d11812) (ReplayFast.packedGroup 6 0x3e0465f8ecf15f20dec1df86831b8609d40718e1a84ff12642dd845307b612fc27187470e3a1d2c34e80c70c6a183c60085a304fe292c7828af906f6399c1e08041044a025476e83050c5e1f0454a4305897e10bc65f868284ff2fe457c4277813e1a5213ac095086208940208500811f0784047869917fd09c60fa85bc84b718f44a4808512ed08de0fa8fde843323c40fac65f003905662c881f504ca33940e389f4803b00740ac802705d619e41ed817d0a7d08362298c0483eb0a7414d89ec835f1d4c33f81d082b3056448f416583c20ad41914159803a06bc0b2801d093205640fa8453170217ec10681ed0932114c2bc87530cfe0b240c881e1056e031424c82971126097417082190bd2228a10cc309115d083624c84530af21d4c33f82c9041a06460e18190841b126422985790ea619fc1ac8884831f17940c7904c83eb009c48c4159803a126401381591232114c5c085fb03da41a20acc1590c66059400e8499004e246422985790ea619fc0fa80c51e0a074446141f58932246422985790ea619fc31981d104b2099466081b50716250a0acc165003a0b242618499004e24642298b810bf607d40ac88e283eb246424c8453052e12642bc87530cfe07440fa889f118a031c36841f58932203a0b2c01d02ca06be6f1817d97421d4a0b2c01d004e234c16484c30932095414d8477180a1bcc229871b0d0a2d520acc2a104b2301206ec29b0386041c11b827703e5007600e8b0f004e007433c80dd02fa05944788de30e8e1e7437c8159157e179466f82b90c6616f40c7cbbf04ba15cc3d2827e82fb0374013801d160a05f47ef89f9004e19e44788de300621d24395871709322a4c15f8af9072215ec66f8f8f0b9e105457e417d91e20f6c3f28b0c81bb009c00e867902b223c46f187470f3a1be406e8abf04ba33ea06ec01d004e19e4229815911e2378c3a5869d02ca2a4c3b0803901b9059600e811e82b300747ef407585c209740f0810d056a031c6638a0d075e025405b807b19550076013801d0f8601d40ac8665097e0f6c404415980ea009c3e18453097e126433286770f9d01d601380750f8612640ac8229004e1f0c075830482b303ac24c84bf08a613943a5869d13aa027405d82571565042e04f827480eb009c48f83db00ea08640858985126a12fc398815882171f0c5da87490d4619943f34075923e0f6c24c85bb097e114c271874d0d22042c4c78229005e01d40df8a8082171d2435186650216263a0acc6651321042e201848c806b1994490401d803a199401a40cd8bf610ea01ac0eb006a009c3e184990986114c27287491dee0a5c3c6403581d600d401387c30932130c22984e50e8e1e7437c80cd03da08a424c80270f860a5c4e983db0932130c01387c308a613943a686910e923bdc14b89a3054e19042bd8a5918b200ac0d7804100dd033601387c3006a126414b899d0986009c3e1845309ca1d1c7798706806b009c3e18499052e1ca200ec665003a0f3422984c3093213943a48ef7006a0f6c06688851b12223a066c6a30a321c2c4594035879a1264261845309ca1d1c3ce86f9003a00d4066898d0e6224c2066c4990986114c27287470f3a1be43a486a3005e096c1ef87b11b96033403d89f30772287a01ac49909ca1d2435186f70fb209c444285b71165007633283cd003a0f6c48e81f5111900761e684c308a6126427087470f3a1be400e88e105061ec4571401d89860f34229849909c21d241ee801d006a042c1dd857b131a3bdc24c817c82171ec47098ab0803b0f341ee84c308a612642708e05082e0074085898c803b097c3a5869d05620b6c06381e1021a331c5068597003a02540c7815900f602da0acc1e104be0434158820d077208240ac8165177d063e0bc8bbf0d5a2fa2085c4991286130c22984e10e923bdc3a3879d05a619444a5810b0c7e13843a5869d0e9a1b1c0df876104ae2b540f8818f0275105e261849909c21d24351802f07be1ec470980cd00f62ac41dc8b6a87bb0ac42618453093213843a4888d17c6097c48e849f11a50f3601387c2864709742b7430593aa069c540429785aa304210dc5f70f1107d621c8bb4834f0b44608414d859204941508cc3043605341f141258dd60c140c840658da20a5c1c54027879a009c032868f00aa049426c865916a6183436785a30226069c0f6824f05863394379871b03ea119459e832307f23602191c6cf05e21bac379871d0e3607d4230849b07822cd20fac4e709822cca0d3c065024a137c1f580550d1e0f3401385ed034e28aa092c0550d1e0f340138125064607d420b847d053a0f745a4447d80aa283a1eec4c300aa1f7c1ee4417857e12ec31980c507f208ec2f18c031f1e1b6c20d8e310b3615c420b84db0fd211f21eec5ff07b907d601380550d1e1b3c09281f5167a182a1eec3dd1f29182e191860b1212284c59b8b3f038e13043d7460b8c16093c46d89ef158e0f54321460b8986182a0fac0270d1e04940fa832385920b0c56641f5804e1a3c09283cd04760c8c02a86cf05e21bcc38d81f51696242469f8b3683eb1a3c01383cd04760c8c02a86cf05e21bcc38d86f10d221bb477b86dd0c6233c42e78c4d1596241c5088a9d166a07640e383d505ea07d42348279029e01d21eecc05049e1e2a092c0550d1e0f3401380650222)) (q (ReplayFast.packedGroup 6 0x2e9c0858ae488df1174272446d95021be4520446785d228ac29686170146008c4024465893a16b41da8359011e1d240fa8ad288c30f54533443b928a278c6e98a6888730f5455044318986202a199c3d512e109fe1ea8b4c84d3264469f8974835f24d437c8928830f18246c8416587aa2d72045c08b05d6031c13482e1035e247446988c30c66196412e81e1057217940b280710c9206dc458857b053a061c1998c26835f09a40d7865904fe28d420bc417156506be045826909be2ac453f86d5058a07040c284bf08a610c44c6872316d606bc61f4431893a336a217c101089e2ed452a8a7117322512134c08b04d2247446988c3031e1fe432c88b1123e0e8c4864269811609a45588a35082e1964559441783fe2a82134c26905720bac063818f096e1fe432c81b7082e29045408ee10986023c37986790e36136c61f85d514dd105e21786f30e360bac20b8679176a14fc14183d5011e2d7a20bc4b7018e136c2ea8416885f3b840c389f0882f105c5b6849705ea2d7a20bc4c303fe105661f8b4c84d3063c5718a7f03823b84379871b02022cac1dd8b7d04d22ed4227898d17322daa134c2eb0cf234d42d1826916b90eee0ff8b5c823f0f5429f408b823e022c4618415146903fe30783ba81170a8424d863b09be0b1407f88d30daa061425f835908a61d247ca8ef70d0e022c62640ff858a063c1c1849b0c76137c0e08be7186e31b437586ed0de61e7436986cd0e360d6407f81850b761b5451584db13d22acc02082e30b463f2a20ac49b0c76137c36a818502fa0d620c9c56b0e3d047e24d811f11c20a0c5208be71dca1bcc4f8871b06b216ea08fc49b0c76137c5d1820d0de6061438d811f1a6a168c0c988c305ea299a1f0c0950175064e5d186eb0da608342dd83e1032622c21f0cba30de61c6c37586d3041a16ec24d82f50326286208fc2eb0c76047a0afca3d079228e2080c45d180d03fe28b82a10936130c3b88651209615e42738c3f0b56169c2e0845d0bb21ddc3bd866d0ece1c9c08080ff01fa3bac1f08bcb0372019c0af420d849e12fc16182a109360832208c4a909f505460ec82a30dda054436e8f0082a318bc37586ed0dca3bdc0a843df9fc213fc79343dd8d4635021ebc57b192905861eb816087b709f47e143d787ae1af46b143d7869e0d546ab41f79ac635841a68d5a82c3418c6b0414f89a21042067c4db0ba9032e161829d05da1bb405f808103b21b7435180cf019607cc0fb846702ba053c0b043cd8eee175a1dfc24f077d0f06375846f1fe50efe16486f485c70b8c78d43bb85c63dac7dd86568207040408186e48753131c6d84391855a150a124c07b01b904860dc824903b204821c5c1b917a10c8e25381fa860b280c81a423786ee15341b7420b866a0dca039c0c5057601ca0c7c0710cb200745a3801d031e137c0138185019a08dc0f6849b06b21d4c33f8ba315e1068e26f865f01f5063e0388659004e03340388237060a082c33c8453097e0adc31a8bbf0e46007459e83230c1e2c4c0c78c01034606dc367838b1f290c8e066832284e306fc3f6420b80e219640668237003a009c10882710e921d4c77b867f15e2082c5a3849b1eb5082e1c882590af609940da83a907ae082a1d4c2bb00723c521c8ca9b17a60e2e1628a5c8613071c8234305819a16f2138c30506b108de0668fde831f183c6008b130aaa078406382e30c6a3efa066c65f00e300745a4827100e2007401386791592023e22984c3059e17ec066846308fd01c613880710c6608dc25d82bf0612023c1c58165031d0e2e138801d06120c8c54d84770de61c6c089853e86470074578408f803a2bc4191808f13761f7c14b4323803a26ec62a8a9a861309c40138678846f0f341388071046e09fe15c81e1064508de00e8237093a25a211bc3590e921d4c351867f046e11dc54d42718cca01c600e830509be19a403880eb04fd01c6013801d04220d643a3879d0df21d242298071168e2b2477b8af112d211b430c8271189a2a6c507808b8b9e022a038c027003a08441ac87470f3a1be4564801d004e08445a3801d06b21d24351896900e21dac158859f153509fe00e827f060b126c5a3427f803a0f3414b89ba819b1be404f80cc816f114c1ac874b0d3a38942f883af012a02da138c2c909863e542bc80770e921a8c62d42378752255a0fac25d093d022e15a825d03c21a7a00ec499004e07d4175801d0de61c6c1ac8678803b009c00e81f5011609fc32c849906b21d2477b8b9d0fb5022e0fa8499004e022c379871b06b209fa045c027003a07d411b82710cb20ba424c827f097e114c27287470e921c7477b830902860e2c0458b89036a16cc182804116ba317c338408b857603140a182e90c1e1d74600803901ee22b4045438b857612647ad857b007222b478a4309893212fc22984e506121d4a1acc4bf17910c2633f81d1173a230a13fc2eb0cf109d615a8bbe84330b145e941f5803a1264013821907b609d40fa8679097e114c27187491dee19644fc8d89161909d600e865909be007410c82710b7612fc229849907b6138c3a5869d03ea0fac13f827502162b0213ac027003a086413884990b76114c1ed84bf09c607d426f87470e3a0fac13f862f04ea168c2dd84bf004e2be47338041060b02a4112427588a612fc24c8c011db2) (ReplayFast.packedGroup 6 0x4b67f683a6823313ac2da405180a23812048d035060a1c143804051831e01442f58090819f12cc06380ce80a301440c7410d9eba0cfa085cd6b1a3210d46ae40f593b234f2045c479187901460f4805109be022c36b825d03c2031c17280fb055e17a2045c4df01160c0c07a408b89be022c32f80f58dae03ea045c6d7011502de3a5869d0179022e08584df011603ec33284df01f607a40288229097e114c05b802b021a010407a410d804a34041ef410b8dae07a4028810d0082022c26f80fb0452199407ac0f508a612fc213846507bd03d622980f50e961a7425f83df08a614c408589f0821b1b5c045845303d2014426f80fb021a187c13082af05ca407c0048b8f051a0802086c1e900a2022c26f8453021902de4be83590e9202dc0968283011e263a086c0fb04c20abc21382e5015203a439e810d203e00245c7828d15c1043624086250ac62f1408c8b8e81171b5c0a381390c3e04340a3808a82731f0c36b808b01c6112439a810d83d2014432384df07da038c00d80fb04c20abc0128175021a07f409c408b89be07a402886d701f6199413082af0b760b945c781a1051a022c1268db30032005c10441a1971e0a3434f41478f86137c0f480510dae03ec3328261055e16ec0a386110c36187c2e481231ffd051e6a784db05ca031c39e814701c6111c2248213063e122c19a8f3515a232b42858f2709d63d8465c8ffe828f1cf46a782e5171e0a340a38119063e20043e3820a830b0f2c7d08646816f1a8c83580b7111904b63a486a30e8e1e7424e8db505fe27cc37c8a30821b0b9406382991002068409640f5889e15dc4bd40b785fe417c459408b86221662028c05108a6022c06680750cca02dc0d3849b092e043416b80f50cbe0ee424c410d834e126c332865f15c6023c5be40b7811601d40668051030a197c0f0866504c2114c1578427016e1c8c23a848d0be20d644e98e250e761d2205bc65f03c20b5c3328261055e109c0ee835913a61d2437f80b712460784130810d05ae0abc0628cc7141a11d205bc9d506b21d2477b8997016e41820c2c08b00ea014432f89a9011e275207ac07b05a212fc21381a7013a118c2b08207048e17c405383ae803b0e0c00e40518f86127c04580cd00ea199426f80f50cbe08ec0c2805108b20f22028c2d11fca1da4028890c893f022c06680750cca197c24f84df01ea08ec4ea81450f222e1a24fc1dd0476123224cc499169d061624d8497030a126666b8b6e891b126c24e892488db126c24b8b6a885f11645b543c9969a335c5b641dd8936125c4e341858936125c5a7415f88a6057a066c0cd1469057e1e48784819b01d404586650cbe2674217846d08b2117422980cd0cca10bc53f82af09be0614540848d02be07740fa8942891b116422e8c510d5e29bc2f584b105822f3c49d446d94fe126c26284e508da1d243a38261055e0b5c0f081f50b8a251a217c0cd0cca137c217848d08a611640c2823b14dd123624d9075098a126c27287471de62a0416a847f16b617c404a8ca9148110be262866504c22a0c462848d0e8e30fc2178a71047629da246cef318a2290c16b8ccc88db126c83a8a4087933d245e640ff8936125c538408b8b7a01d607f8a35011603fc24c8071118603ac33282af079201542dd848d0e8e1d243a5879d0d3a127c03a81f508d901d62298a83011e01d4521449f88a6251c0478075126d0f2626f84b708a6117422c81851286127424f82f514de0f2452844b79286127424f84e509862a0224fc7490d4637f44f044998cbe022a246c943176a29d2045c0ff0116292a20bc01d153503fe07f808b082e11f632f8a9288e7168c69a4467865a3f6220bc0ff082e234a232c4df08ca12fc3dc43b3865a0ecc64e85a308e61c54600427185fe0f8c01587aa81ff09c432f80fe88cb08746fb833287bf24744468549122503fe13884dd01fe022c32c84df01f60f7c2328af911ae0f5402781bf08a61fb207fc25d01fd119626f818508ce07b21efc08b04e2074c1ef847d08a6119223ec1bf11e1119608b82151b7a39e21efc271042a36f426f81d30cb2192c0c285bb1a6a18340db83df022e39f47408e7908ca189c3158e7f1cf6170428b85370bfa1e0c3bc84590bb1119608b82151b7a3bf21fbc5ad15f10ae62fd8abe851f1dc44b84271851e022c15c866504e10ae6587846511e109c615c827107ee1b5c0c740b78936173c6be807b016d11960ff8af887ef22240ff895884e30ae426f88f512c20fdc0c2823b1602116413843f791ea114c138cafb0fea0f5413842b981d60ae44b881ff11190ae6075898e8293123c0a4428f81160ae403883f7093a119440b82d30b5a1dc43d3871b0982259c1ac8c3f051e2462232c3f718fa07fc3fc866513f90fde03883f7123e0b4c2d687710f4e1c6c260849d09be0d6461f8967030a0a3e48983c9051d0fde24e82f50e961a743a48ef70d4607fc63e8a2f0b76114c23e42b980e2022c15c437d8d861c341fb837d0d050ae65af8465091a11642298b4d096e0ae406380cf0f85123624687f9143111965af84df08ca123422c845308ba06145a68b5d076e2c72246c4c31bee2432232cb5f09be119422c845308ba16ec0c28a1d14360edc500446585a612744858af916ba2864157805508c911f65878b7d055a2c2c31f807b0b9e))) (q (q (ReplayFast.packedGroup 6 0x3fc17a8a62824306ec09080f700e2047c04484df0b7619e40db88c30432047c230808900ea29bc24b8da5149504860dd8453023e022403a88c308c2048427441bb81ee047c5404149823e022403a88c508ae22fa090c7530cfe11dc525411f8242047c0dd81ff0986022403a8149051e30fc5a686650776126c273811312e10a3e3a387490f3a1a8c149828e829302240758121823e06ec0ff808900ea0b4c4b8808900ea047c26181bb03fe0e9461f8b4d01ee01c426f812108a60c9a090c08900ea047c26181bb03fe0e9461f8b4d01ee01c431880c709ca13a4234849b0aea2d7423b8633057e0bb43768a19029204841708ad2874b1d4c33f847715f106ee0dd808901d60e92169c2d3093a0a4c5f986a107ee31120ddc11f05a6022403a888d03760a4c57b8c40874b047c169808900ea06ec62087a90cfe11dc47842ed81ee137c1e841bb8b5a243208fc08900ea03dc03882ed0c76115c153816d023e0e942dd8211076606ec14983b70d461d240808d3f164106ee24d863b01ee01c41348975126a1d243a6804f03763bdc3488e510c7e38cc4b243b381ee0c144bf411f811203ac08f43af81ee2db21d5c49b01ee01c4218889118ae0a4c2ed86a3076e1d2423788fe86b316ec1ac42ed85da047a1d2c0f718ae263a073c0f701cd0d665188dd316c10b461ea8b60823f137c07d82d101ee01c404484df023e0c9e33c82198cd20afc067411f82da022403a80f7062208643798b5f0e36047a188c0f7161d0b460b6808900ea03dc5b68497161e2d7c14d82d085db03dc3328b7c85a3130416281c11ae909ae1db8a50839b0ebc7f8410f81ee22844d280710526115c62b86a3139227343a483b7020226d2066c0cd01ee315c4a3408981ee022408781cc839f0a6c24341cd913a022602881cd039e09ac40382ed0b7627840448a7f08c21202044c0cd14ce022416842ed85da29fc24d8beb14cd0bb60668c5505a31994525426b839e03dc54041cf839a073c135849b03fe08345ae426b839a2eb40e781ff0d5e3bdc0c78fe50d020f2c135845305a20c445ae8647054e1682168c7bb1af2191a135cbad03fe3bcc3a384c50829073e0e680f71566073c24d8b7d05da199458741cf85a203dc0e78b5e841b137c36c41cd918605b40d1ccd7121905b648f80f780a205b407b86591562126c4698aa102fa0bd20b6c47d01ef03dc0d141138226191a07bc3b30c9a05b414d865f039a0eac0c7825508ae0c9c135818f0936197c26f8359041a1d243a981ed1dee19fc30784910c7e190413285cf0af606dc19880f707490c9e19382650de61c6c1efcd3f16990eae0e6864d02da197c0c7825508ae244c1d5826b8cf20fe413543ab82da0ecc0e6864d04aa115c489818f09360a6c32f84df08a60d643a487531dee19fc31f864104ca173c2bd81b7011a0e945c5821700320fb41c68424839b0ecc326865909ba05b4062865f0c6a0eac0c7825507be073451681c704ca1bcc38d81650a7d0f7e32c846d145a10bc5ae81c7208e2f32137c2f516b9073633c860d039a34d41bf8fed0aa6310a082c49b097e0a6c0c7825508a60d64637803f0a1e1d243a9807b04de1b7477b867f03e6190413281050af606d40bd43b38766063c0468c6e876716ec1d9849b031e31bc03d84530aba0d621d9c6590b7612fc1d58b6b16ba0f5423a43ab8cb224720c2c1c7132d05b606286350c9a13740c2860d1a6a009c0b681cd1fda09b4816416d8cb2197c0b641858c9a196432f84df0cf206140c783ab11e22be4586849b054e34fc3a4874d1dee1c3c320857b074a0c3418d846715d10eae32686590cbe19e425f818f030a137c4788af9161a292c24d82a71a7e114c3a387490e3a1cbc77b83b30c7e190457485cf0af60c6c5c5800f07550e9619283ab01a6108c5c5848907da0e920c2c65f0cf219641ef416d95fa115c5864149843a191c18d83cb08c20b147aa81d7053205240c2816d07490c9e48981c7143909ae06384d90c6a0734193847b1e8e01ec2e7826a8767013c1d944e180a22a844a58dd313d112de45e8b5c805b00b463844b39366171c58f449f8022005406b4437886e1a921d5c47b07550bb614d82550bdd094e14d825303920bb224cc933020e2532248c4dd05c50a361468c14872b031c1ca448d8c0e2042240c4d109f111e6319858a878b0f140494475892e1c42185c0e3061509c61e584e70e921a8c77b82708773131448783b9124109c6138839082270f2c1b881128793227c1db83c882b7041c55441579b36056c0ab446583ce2b42231c107038a075471d43df87be2bf206ec25301b90f7e1ef8b0c889f15b42d7866b0ee50f7e58b844e87931ff444c43b98d421a8c1d79052840f081c6d343af9de61e7435a41fd83fa21b2124c25304910e366f681f11db50c9630d85e7180103de19280f6862310e446943059442374c5a842d792c21be44a742af92e60f54447422984522552130cce7048208fc011811b04fa0e3428585e11b99093614789428453260c37c8990829312440a4421782262e2c32342138d460a0c6fe88e084171e344dd42079dea1c82100c7c70c5907f6318860483bb22f44b941cf87aa01340e741a7898a1f320d0c05d036505d622987c4817b085c05e405180a2063a0a3c37f0f8d014636b805082733cd409185590891) (ReplayFast.packedGroup 6 0x3bdc038825f0c7e173c3a5869d0d8a095c3b0807b03e22e2c0128d2081ab000c44640bd8af601d405e818e80ab02dc01a801d01ce000c07b807104be015424c86c504ae392202ac25f01ee01c403a84df00aa050c15880bd01aa0e6c2c9858d01fe11145068b850616090207fc1430562111408d88030179039e00180f7131d0356001888f124a0b540ee40cd8b2a02f205bc003006a25f405b84c309ca1d243518293000625ec01a800312fa02dc26184e50e961a740428760817b00f452c40b7806a02dc07b80030472315c2dd809709822d8422b8304816f000c07b897f08ae264204bc49d00772f8427240358cca00767ef800381ee01c40018051003a00d4229845d0f86025c54b4035807600d40018051087205f42744097811a14ca023c4591549007604b84c3006a00ec0be801c806b00d4075805100062a4a01ac0350006014401d80971346126c0018051008d025e0018051011303dc559404797d62a8201dc00300a2234a01ac00300a20834558401d8006014461f8aa480070074001803500aa022423b86f30e3600ec023810104da191c5958f1301a9011e23b86f30e361bb477b84c304aa0b2407b8071123a126c4808e47008e139a044c03500aa03dc0018255007605b45be8a2f16be071c8238d3e807700d400e80f700e20afc067803a806b000c12a87c3097e114c01a82c908ee143c379871b0a7e02240b2891c8113000c3e1803508ee1bcc38d853f0dda1b743668453003a0bac07b807105da0c6404484630439022617582ed057e22c42f18f8f042e15ec124403b985a000a01ac453097e000c12a80f7006a247c5be810518960c2451740358006095400e82eb01ee01c417680350a7e1d4c33f8265123e071c517401d8006007426184770de61c6c61f803b12260f7c5b5403b803a130c00184770de61c6c61f808904aa0a6c62986eb0f3a361429e86ed0dba03dc03884df0c763dbc07f886703da2d340ec85f50b4a00ec3cb807b190207cc28f866d0799022600e84c3000611dc379871b187e1f0c29f827f1225007600e80f7075e115c5be401d812e000c12a801d016e015414d80f700e2014407f803501121bb437986dd0e3613a422c8cd915b2076401d879700f6056c0f940899c9e022205bc0f713a9025e001825501ee1f0c0ba84bf075e021405b8c3e8113014407b815911c900d607b80e7123d00766698003819a00d426180f700e2022408f849b054e000c229845d0f8603ac00e81451726139c3a48ef70c7e173c5e789b0803b033407b8071023e02241598035020e0072023c3cb060e191a00ec49b17d61412001c11f054e115c24d8089019a00d426180f700e212e427280770e921d2c77b869d0c7e173c2e985d10006011c3e180eb003a27144d482cf08fe02f403d8ef8803b130c27287470f3a3bcc318801d01820b5445e84f716b636a438481030086025c29e856b06f9011e00180cd023e00d4261849b09ca1d1c7798cc5194203ac4d44003823e0a9c24d8035098613943a48ef70c7e173c06681490f86000c67881208007033407b8071006a022408f8457054e01dc24d84c309ca1d2477b863f0e8e1e7477982b301820b5427b8b5b1b521c2408381fd008e010c04b853d0ad619cc0014149819a00d408f80f700e20a9c03b857b0936130c27287491dee18fc2e787471de63284090814909720c6c5c5847b001e0eb20a4c0f700e2033408f80350986126c27287491dee0a9c12f863f0e961a7415984b9093e009412b876103e23482090c45701d6271208fc089019a00d408f84530b7603ac261866513a628b45ae82d507aa152a08fc089019a00d4075866513a60b5425b410789722e32044c0cd01d6227407b8071023e114c3e1803508b2041c48982a709361174261890d11f62f3c2e780890c7d047e0668035098603dc0388075020e126c15384e500ee1d242bd8ef7092a18fc2e985d101d6130c24d84e50e8e1e74458857f0f7e2274486829720ea36a438485a90c01041e06686651239033626f80f7019a18ec33440cd819a2c3407b8b9100e103fe05184b909be18547168ff909060ff401d8797002e33841d3858f0b121fac1f640cd91e200d4261857508ea2bf201ac311006a0a9c22b849b01ee05b406685db01d60ebc07381a709ce1d2477b863f0b9e03dc03884b90f25033624d80f701d627540af8b5e806b00d418880e701ee03343328ae70fe2076412580f700e212e462882cb0d5e3bcc5b786dd0e8e04042748b2f08a60c6c2dd87c31c0e28c45e7807b0546308a066c2b301ee01c425c866504be03342dd8a31093e306412b81071a41033607b845309d21d1c77980eb13ae1e145b0403581ee00d447a403f807e326c2ca8a5881131e3c0e6879880eb03dc0448075023e01c409080cd029206ec62b82930b760844351843b0e92115c0808d3f04d603fa0ddc11f0242250a0a4c1ff093a06ec261808900ea0a4c351874909ca117462b80cd01ee01c408f8149118a24641db88b883ff048408f8886837703dc08f88c6819b19940664121811203ac066c08900ea03340dd84770dda1a8c14981210dd61e7412641bb8242047c0448075148e24e424e82930d461d2417a88b6819b048408f808900ea03dc0668a4d14f2251c535849d05262fcc26086a320ca1d240518c3f0c2a3e3453940ff823e)) (q (ReplayFast.packedGroup 6 0x274331891c83470b246c9409d813a22740a2820d03461bb40e583dd00e1072e0d186ed1dee1a8c375879d03fe23c4150862f0f7e07a40e588b103ba223405f82ff16161b041f181530a2e15fc48681cd123e0b2426682790c9e19442e1853d0cda1ddc04185d88397068c376809d113a051415a81cb11c203b40fa888c8397027444e814503960836076888c839707fc47881a30dda3bdc35186eb0f3a05140b58913095632d448c86f90395077604e889d01da05120d1c145039607fc40688f0813b02740ee89190346315447841a3828a08340ee89190346247404e82d5042630ac446421381e20512106c661123d07760ee81ff11e107760a284d30346247404e82c717a602e4375891307f21db40e541a38cc6051204ec071028a083432e825d03ba247c04a809d1232185417d81a311850836470814503960514331891d03fe33fc47841dd83fe077447841ff8cce05120f8c5eb20e107760e6891f16b63bcc37581450cc6247412c8e68839b19740a241cb8cba247a0ddc087035f06bc0828665024106be33381a78cc62c320c7c2950dd9036651180d9132e04040d389f9031e03b4498865d145e198c51681e90ffe22c4047c2a10592132412c81c90a7206046298547011e36b20c7c10101da04040d389f900e2197451789310c32063a0d3c0ef0201036651181010996069c49881af13f20a7c163809d20aa036435780710d46198c0b58a2d143a180c2f5807b084206ec34989f08377097436541af8cce04020d3c101034e03c44fc41a794460b1c458817d8112151206cc93101b22874331808714590366498808101b2288c32e8a2f05aa13440be8603031f198c516417d812a026c1ab861513e1036606c865d145d036604e84cb01b224c404082d50c06305c5164175810210dc58540db813630cc1e080da82db13fc55e41659a2634640598d0482333d4c08c4163945e1fec5a4410381fe0f3c07340bb84fa3b7a03bc4cf01bd01c608180710cc62ac2038c07111a501d622a80ba80e301c40818075134603b44a580ef152601dc3d084f102c901c6081865d156601d44d180ef15260b24076894b09522e6c0388aab099220546c286510bee17cc12c81810a8e18e42b587b280ef01d44d18103154a01dc55980ef01da2a4c4a582c902c5059608184ab09521a8c77b8391207236e41f184890056194c54d4071820619740818075134601c4076894a80e32acc03a89a3020603bc54982c900e22a2471683f9154a058e12c853880e3040c12780e10a7201c4376408f8ad6170428b821a80eb023c03a8c2e8007000c732415f80063eb20adc003161105660018c7a82a3000c79c4149800623020a2c003123504860018b76823f000c47741138006117a087c00316e1041e00189ce820b000c583410380062aba080c003144d03fe0018b5881ef000c53d40e780062d0a06ac003130d03360018b66817b000c56f40b780062de204bc0031651023e0018667155d01d600188d3155e03c4549807511a6022677986eb173901de001865d155d01d66d38aa080e314ec55240559be637640958dce80a70b242df40518a4640aa014c4c9059218c405f84a9024a1a24779879d16b613dc3848da90bee10cc3648029077a113a023c00313ee0714477403b9a8e01a467e4035854e0bbc5e0846902a100c60e385850062058c6c4402780a6000e0288002803b050c15a8bee8007009c02380350076130c0018071003a105c4f486b9012e2a5a00ec003006a015400e4071804e234a02ac5bb08a6040201ac027006a2ac2023c003008e00ec26180270a922a92001c0270006252a023c027008e0154013807501ee01c400e8ab1019a127401d84c309ca1d2435180270006138445282a911a101560138003006a253201dc089004f00d4013803b031e015403b808f08a6084424e84c3016e12c416087490226139a05bc08705261a8c3a483de812f12c424e831b04e20dc2047c055004e00d401d818f00ee130c043849d05261a8c3a484e70226244a03bc077093a0a4c351874904dd01de24e80f708a6116422e82930b76084448a88fd0d4a22cc1fc8bcf0dbe173c1dc8645079238b44714055831e00ec2618035004e015415380d508a60844001845900ee023c22e8962811f126c0018bcf0b9e0ccc7a2863e80ef000c4bd40558006263201dc035004e000c07b818f00760154043807708a616ec10883b3076e28246e9875680ef009c01a818f0076015400180f70472114c22e8211076e23fa02ac0f71242114c1ac403b831e000c07b901d11222644229845d09360a9c1088965179e173c80b8268804f009c2618097004e130c05b80350076015424d82a709ca1d243a58ef70d3a18fc2e780770422063c25887a31df101de05b80350076009c02a849b054e130c27287490e8e1e7403b801d000603dc37c80bd042606ba02ac00312aa023c1088055055e13a202ac00304960b3c26187470e963bcc3ce869d18a2193c49285f107c23e32013c0b7006a000c07b801d05d6039c24e80ff18ae084401383f9076e12c41c8874909d21f441d5403b80aa127401d80b7006a015424e80ff18ae084401383f9096238b41c89059021d040603a85bb03960ac425e85768077130c01d40ff81ee24841688b9680ab03dc00e80b701ce130c02a82a700ee02f424d84e50e92) (ReplayFast.packedGroup 6 0x1abc72e8034807f18bc013803102020a8c01180bd005a041c04d82cd0182000c12581d901ee0c0c16c865f016e25e45ad85a30d5e1ac4371821f0e8209e2018c003006200d632f80b68063008c05e802d020e026c16680c100060bac013824b03b218c44bc8b5b0b461abc35881af0dc60a9c10f8279022a063465780f6805b00b432f8002805b008c05e80b7004e000c07580d5017e03fc01680f70ee21e8435186dd0702191408085cf004e35043b58121094e00c2016c02d016d00c670080e6805b000c0138023017a3314087830301fe133426d82cf0c6203ac06a82a5017e0b6c175824b03b206bc0dd8d41019a1a841fc879d0dca1674328813d1eba317a001c09d004e041401180bd05862f4c3758ef3000608640834003804602f40138105005a04040e3824b0196035401882c317a61bb436e800301ee0a6c0ec81e90cb202dc662810f006a0334042803e806b0afc25d863305ca031c7c78c03019e0fe41028e310f9212342324031804602f40138105005a04040e3824b019603541618bd30dde1a7400180f7024219a401880350f96039c2e780cd083e043c04f806d171601d404b406d804602f40138105005a092c1618bd30dda1b7414d81d903d201ec01fc15b03e500b600180f7020a009c01180bd05862f4c377869d0dd61b8412581e9005a043c04f8cc5044202dc2f8863509ba196460081210ad21f2c06a80cd057612d403985cb0362035c03d80b4805b000c07b8023017a04141618027005a00fc09085690f96035420f80cc807f1964016c105004e008c05e82c317a61bb436e800301ee07a43348395005a035401f806d080e337a036c14305ca0af417c84db018e11e2016c2c3049618e4322865b01cd000e01381050536008c05e824b030601b4083802d016e03fc00187ac80db009c01180bd009e036a016c105005a013e0e0809c805b0274082802d01ba03fc17480c70c6a009c02781cf0dd61b4c69a8183004602f4161802703d2168c20c819503ce04f464c829902420aec03640dd804e008c05e810f013e045c64f406d88220352016c105004602f401381010372036c083802d05d21374161824b023a1bac36986e100da043c13b85f11802168c7e58041015203a2036c6eb0da6041401180bd004e04040dc80db020e00b416180ff08e63f2c027809c805b041401180bd004e06e409f81830536092c05b811d0dd6000c238402783ee01c2011c02d01f20274013865f016e00b4083806d0566037404e865f016e0484016810703ee01c401180f7060635343c7815f0486033425a8c1901fe34dc02681c50eea04042d18bec81bb0bac31d81ae805b00b432f802d0cb2041402b80f703ee01c4162802d0242124405c85690b46033406a8057013a03dc0fb807104aa03fc02786551f8a040202bc023005a015c06e809c80af028c02b8a2a81bb07dc038802d01ba041412a84dd0046043c32c860f05c604842d880b901fe033419283310402025c1f6833707a63aca06ec0eb01b900b601680dd804e0272016c0b703ee01c4075810505922f4c375879d005a03ac08281f700e2027412a866909760b8401180dd0cf2028c515861504c207e408183eb1a8d037601181f7016e03ac082809d0cd201c414d825505922f4c375879d0dde1a7437886c7057e18cc06384c918a636142d185f101ba045408d81f90392083409d8d37019a056c0cc903303ca1f8a06ec2e1048208f4071828480db335c07f402d81ee1dc407f402781aa009c038808104ae008c013807101aa2624082830305fa037400480070016377c01681bf00d9037669b8d09037e071400a800f00db03dc3bf810080470c0407d8301020a027401180b70592097403882530dda1b7436681c90c4e19a431d901b048e337c2bd806d14560e7402080cd0cfa021408180dd02a101b61808023013a19a415f8105016e0b2412e807104a61bbc34e8679041a03343a88fc5020a02740e481d502b607e468f40238046097c082402385d603e404e802700e2085c17584dd044a03ec02086590c1e0b8c0908023017207245ce83db019a1bc425a869100da00ac3924219858e304c07f4217813a009c0388095048e1964313812101722e7406687330dde035434e84b50f8202d403d8ef90842084422a8321012d07de013809c83e30dec1e7838e839b07dc0e681f11ab9084e7ae833a841b02142288760828b01c40408144837b346c0578d0e82b30a7439f82f082932bbc017895a823f056408f81bd029107fe2c7846a83e307341a58d6883bb10947cd8d2e839b07dc1aa83491abd072e6e48eb681cf072c578866701cd072e07381cb12d23cf40e68b41013a022482a41cd81ce07340e5896901ce3cf40ee83f901ce134c0e589690476198c0388b4704aa2fec73441dd9676039c0e5896903ba2d1c150865d01722d2403881f1159205c479e41f1839625a404e86d5022226ec4968a5c83bb198c07341cb81ce072c3318b468397039c0e580710c32073632e8b488397032417580f3039a1a8c37681cb0daa038456441cd8396039c585816b00f607c459d41cb96820274073865d0cc62d245a382c90c3212a40e58071173606d40e08a0f14ba0ad40328c731cde2b220e5c61900e2027416484a91736283c15a8b41053e0bcc6d686ed0bf607d4564414580e202144bd409d828a)))) (q (q (q (ReplayFast.packedGroup 6 0x403c00e826281eb1d3c7bc8f22816f07241288abe8157072404b4069836a0a0407581c3028602dc07980d301ee01a4131803b016603d2034c1b50502070c0758143016e03cc06980f7039601a4055823b13b206fc059840d007607143138d02839703ac0e181b50502050c05b80f301a603dc05780f4816f06d417280b701d2135c001406980d2345a0e2c1c915f201344d641c3839207144fc41bf83922bf20ddcd3b02a634e20dcc0051a3d06c61f28002800b003400280071b05001671b8005038610940dd8e3b070e060420581be8303044c39c8180800b06c40e181cb1c6a07346fc806d1c42109c0dc81cf1c7215040028e3e836307346fc81bb039638d40e1842700020d7471c81b10895073e0e18425037638dc0038d83037238e41b18cb31c7907360dd8e3b085638e41b1835d1f9a070c21382dc8397070c2138425037638ec0dc8e3906c60d740028e3d1c6e38fc0598535196637140078d828373070c2138001037238ea0e1c1bb06ce38dc1b08e3906d638f428981bb06d638f41b38e371c761d8c37d9031037f00246e241b19c7610a421581b11c8106ee71d81bf1c7205340dd41bf867638ec2a68e3d005206ee0068e36837310ac7ba8df8836308bc6fc41a5957e026c4d641979b6e065c75a84351d7d065e21581ca8217057c0854195823a065a0c8c2871b2d063e15a8b7e831b0af43de8b7e81d703ac04e41279d163a740938e5683170d0418b418186820c4a089c341022500a61a9802882fb0f64014416587a600a20b0c3510051057e22a802882b70d340144159869600a20a9c349005105461a38028829b0d14014413f868600a209ec355005104ee13e828c826b0d3c014412595fa021e0388b0d010e2572068c0d11a8d04861fc81ee823b116c01441178c0e1f5208ac315085610a4707410f9c160c542168ea2820f0024278801706ed040e27880988203396405240ff805200941ec845b1ac1037621e843f044502b605680dc81f3156c6ca403b807634da034c06919f102b6056816480cf351c0338cfc81ef341c685806919ed03ae0e481bf149503760b28d49015e342206dcd611a1602bc68b40d782c20ddc01440d5824e04d2056c0ad01623432068cd610162345a065c32d005102f61728212816f0b9435f8b8e80cf019c677409f80d201ac6bb4031899a00c204cc375039a00a2048c09100510226187802880fb063c7b44075896212a415686a31dee0e4406883e309120f5a014c05300522ba2039c0a31b1a1e047c640538cce000a021c02f1ca500a60238b2d008601cc45582c9005223dc266864f0f5219fc0c84043805201cc02187090ede1ea4026867f0e422802021c075005201cc1648993135e0694667402980a626c401480030be203540668073140e0b2406084d1125a01f46248765040e1bac3768a511de61e74065817109ee2d6c32884d31586010402180950b4614f4345844f06ae3d3c58c844d07e214ba03ec02900e6280404485c68053014c2f880d500e60b24318800305d622ac47b8897099a0e2c06088b900fa258c254812500520534779879d0cf22b0c27b8b5b0ca2134c02083bd012a168c34586c91e9e062a03ec003112e01cc0668a070c9601f446581711586044404c407d80e603540668a070006306c04f88f880a7000c03a88f701da01cc45580d5074622e426687b5019a281c164863112c602fc25481250f3a194401886190a7a169446581c3016e09645cf90190dda014c0fd85830b82054c03e86c303be09e203ac073140a000c06a82c9199e1bb43518b9500e901ce0668b2b0006036c4b180ed13620a8406d8963018a006c05e8073029613441e3869301ae2b0a06dc0db15860e24376800305d6036c56186eb0f3a1be433c853b0d461bf459240db817a01c415a82a1059207d43768f1105e502f605e8073019a0b245e986eb1de612cc05e80b913620b245e986eb1de60a6c0398003013e171c58c40bd817a03560668b2a817b000c16480ed0ad2258a039c0cd000623f415080730c3202e44b188f901aa027e1648bd30dd61e7412a82eb09a2315438480bd06c901ce46580cd11fa0a840a582eb01b601cc44b84d10d262b0c04f88b919ae23da039c0cf0daa258c06688fd0c96000c5618ba3049e1bb429d807281b7232c00182eb0cf2132406d889700ea031c15a80cd11fa006c3da803115863c140fa88b90dda074206dc64b0132000a06bca0500e23c1452940d581da225a067c0ed0005033633180028063093c16482a10ad214e40c08547034600c462940cb8b8e328458d409f842a22ac465809f11cd02f604a85f106ae19e205bc09f1e260bca04fcac300363c140628963028609d4806409985d62cb433c825905aa151477986eb1cd2026416a817c8133198c47e409784ae09445424085884a049c741407f8a121dc2036c22b00da048a03cc2c902b101d6076896280db01b40238bdb1fba08ac1238a290ab615640e680a509b6110c1fc8301000603b4574896300ea14e4592407585860b24562407391fe236447c888b059e14e2036c02520223f7481140478cba000a01fc2e709a900d604c81db00fe0fd403c40318b8215ac2fc879e805b0724023402787e20e7a011c5fb1b56099c0d1400380060bac0d7862f004e00c40808023017a00b408382cd0182000c0ec803f1eaa) (ReplayFast.packedGroup 6 0x5461e7809c829b0ae458740a78126033c05341499a8e17346b0413f80b6154c08c413b83aa36ec0e94135826a1cd46b641359ab2157c7a780191a5104ce6b3813d1ae504c614f8c52825b04f40de40299bce00a46f7412984f60642044c73502460ce400d83f9015a0222091cf7d0652003427f833b0131048604885288237057c0658ece80af046c02b4097804a01ae035809700d6355409f8d5c8097012c04e411f80823ae208dc11f027a046a08fc11f02a604d4762411f9d920534768411b80ae056c0148ec0811302440448130822b059404e410f81ce0274086c3cf15f1042e1fc810a80af015c7638ec302b23b2a02bc0571d9e054476a4057827e0584769400380ae000a085d03b000503e607c8002820f041c00141059e6e000a081d0370005040629d800281ff0d5c00140f782aa000a07ac759000503be7e7800281db3cfc00140ad89a6000a048c4ab00050236077800280cf13bc001405f89da000a02dc4ad000500fe01f800280a3000c269805e8073293c001402180060aec010803920e5008600184af0576306402880ab00b6098c00182bb02860314113811b01da0e845918021018a050c16f82bb0eba05fc40181890a5601a202dc00301da016405384af0576306402880ab02860314033806f05be1d7408d805b046600e439b8003095e0314641850b0ae202341ff80f680b70a440108b23047e187c02d82bb0a5602440bf4067800603b402c80a7057602ac33c8051028603147a181970ab2048c1198c8d192210ac6104059800612bc0f58003018a03b415d80ab00a212bc60c803901ea066c26980ad0286023400a817f00ce066464c848b0c6e015c22384431f9208ac02c862c80cf050c0bf80ad033a0a4440e81e50462089c08d8ff9031a3f24316858706be019c12b807081eb0aec0a1808d078902b62ac8615024502461d080ac80b73d0c04840518006014407680a50006040407f80f500a202ac03784f100b5040600180ed00b903fe02880ab04c503de276849281eb002407a800280b7016c033c0670139014600186630006014407ac4af03d502461b9809080a3000c062814305be0aec3ae80ed095e023401c80150012005c0bf8fc900a218ac034c069000501662918e4480a3000c00b800905be03d405381010c5a13c402880590a9a04b2028c1431006014207ac2df02860904735861301ea03dc028c051034103ee796818a81ef3d7c19e809081eb050c401805d0aa206ca078c103000503a631580ac81a718ac07481b901a634da074c1331909034e0948d2a81a31d140058ffe817b06ec69e40b780ea1bb2058c3fb168902ae0788002813f144427b409782a604d46a8408997562e9409e8bae810f13241648ee91b09021608a810e80df096404b406b9aa6356c0a68d6080bf187c090405789a63cd4676875e808709640ca402d84b209444a7401d8386072402b80ed12ba072407581b500860074586813b072900762bd8043039203ac063801d161a18cc2ca8f0501ce01c463a86a7005a2be2021c0eb0086031c00e81b50dfa1aac3cd806b00be3c12035c05701da010c31d81c9010d017e46e817880af03ac02b801c8087072408281bf01d6070c0a1806b09ae00740da8043017a017c05188ce80bf0074075805f004a03b40e4867902be02144ac8175151d017e063801b1e09010e00e839d036a0074075806b0386050c0e482e10cf20434044883b00be12a405f84c70c5e027c1e583e501ce00bc201837b0d421a9c36486910e320fd4037804303e2012402285810e06062a04fc3210a1a0dbc0048625084102260e48af8810b032c19c8d5c80d707240d3406989e2035a02fc0ed12b9007600e804189e2000a016c71900850076001802d036a197403480410cf202a4003806b00be017417281c3028600740868263015614340cb8f790f0e3c8a035c04100d2001c004800b015201ac0798f7303d6070a035c1b509ae03a413d828705ca05dc0db4041836a00b432e8069038603ac044806b005a06d40058efb0a1a02ac7bc8041010902260a18f35066a001c005817702f609ec7a98f2280d701a40da8263038603ac0a18b3880d306d403481c301d6091c31580d7002603da034c06900821afc068405b81a602b2020c1b5008202ac02d8efb0385016e020806b079601a404f8cf30162016c6754041879606d4020808900d2403c04fc00f01f502260358007013e00246bd80af1afe016e07180a4808301ac6a480071b3900b60da8025016e03d4016900f1a8e004c6a18161027e352c39a8d44805b00b40be8040805b0224066805b005a02dc0e48aef15e6255c156819480830224066805b004a03d40348041005a072407f8aff12b6052415682f7051102260e48025005a03d4034800304c603b415b88310112354c35f817d1a2a2ae404d89aa8113009401680f500d2000c076805b0b72042c35f8d17013626ac04489c4821705f40b28aec80b7016c00140fb8d7e02b202dc02501ea00b405b805b04c6351c0be80e680b7009407a80b7036a17ac02d89d1201d016e01280f500d2080c07d867909a60fe411d819f00b503ee01280fa81eb13c407a40fb82be06d469881ab1e6a3f74311810a81eb0f9c016c1b501ea047c01681430d3603ea07ac4f1038603ac0a18025036a1a6c07982e5017a197407a809881ef)) (q (ReplayFast.packedGroup 6 0x1adc06c8a2f0cf618c43b783c30be20cac07b8039004e287202cc0cd01590086175802101e500f63d087a9052a19fc3ee4021813a00f44e08021133a011c4ea807f019a274a010c03d0296060c04c8021005a07b406689d317461bb477b86eb0e3a1e7433f82a10c5e0b0c4e087f305d62da43aa84cd0df217c429e85f50b4a19e411d89c509421c4c7238517032613f41bd815100960f0c195803908920fc435f839f00822fda025c09d008a0504061809d008a0124339403d813a0b1c02986eb1de6369c023803d16be026c27b81ed0132012a029cb9d013900ae02980f3015e02ac0238b0f135a00ac0f680a10cf2017c00080a5022d00ae04e80ab00f627e40668b0d055626b40238b0f09a20b5431880c103aa070c0008af9030e01346098e4d15fa1dd404f86af07960ec4250802b1dee016434b864120c210140ab407b815626b40238b0f09a20b54637807b016602640f681a50e8502ce0558a4b19ae2be2057c09d0156039c08680ae8133031404c40af835e027407380ab135a011c58784d105aa18c406080c5094a2be4026814f06f6304c18e876f14961abc35989f90be2008434b867b0da20fc41e1814d065600e433c40ad813a2d746248a188153299c56986d11431029e0ad809c81331b440104091824200fa047c0e1008202da045c1150082046a03ac04100e902260d88370810b02443ca405786da015a03cc2eb038501de048841a80d3016c08c4067812a17c421680ff0cf1018e04e8827157e2b8c0478ae480b31b5c6c74043853e010a002c0cd000a0164030c0ad00bb045c0004005803606a402e835d0c42019c2418005000e0e9a002c0ad003601740d486211fa2189c029835d019a011c21382470012002c0028061084a097428a806300d2379c0898df080d302bc70f8e19081a0442031cedb1d8e37b41c6840f15522a9c54880fb00f22a62002c01b00ba06a4313862100a60d7413181390012002c0f48425065e13d4803851f0296042435d877d000a04ac030cdef1daa02bc70e40059d263a340028e8880bb035c00b80da803718ac00d8041004a026202ac16104c5006e020801b0c560094044403f87d2022201ecb5b00ee2d7a016c04713a9007e1f984510825003e5698169169900162e0851c8003003c000800503620c7c035401383aa070c0424005813a007c029800f0002001433c815f1aba032c3158d4904b22be2002c02d003e03d40028053001e0004031854f0082187c224806b002603cc07180e502760a02016c00f003e187c0008041005a01aa002c041019e014c007800100d6005c63781d5001e000404c806b0a4a159c2a780f500a602f400280ea805b022c01c401f801e000407840118c3e001c7f68104801f0034008802500020db4008816f001d00460d88024801f001c082837f0f8e0092002c05d0359000600d831f0036003c00f8011036203b4077837f0af600142a98557066a156c06b80010e8a06d418181d31ba2002401f859502e631bc7e0862d0b9e3f242ef820903ae02a401e805500c2371c01682590dd22bfa030c0b3021e02bc704812b1bf50156742825915f900f633c8069005a11440418054800303b40d880d701de123c2448fa90602034c1c28047007a1004066862702da02ec06e812904c63c8c1228061014e0004637840108a2096c1da80d51bc1037605d8009200900f60768489007a03343138b4516d500f607681b101ae0c047d480ef0912123c069857b0c7605b405d81b101ae0c043138b450c76002433c8c6f200a00f2069c2470af6016c0da81d503a6002433c841d02ce16540b9803f18de03cc172829903ae00f40f481e100d2034c5b68dab11be254455d8823011d034e5b78dab15ad01a633c806901a6099437586ed0f3a1a8c0b5822881a72c446d58ac080d301a406983e312b9034e3c787990f3a1aa437e82d680d3099477f8712807b051402a845112f613cc5b540058036003c07680ef003e00440ff88031a3a03b41bf80ef036230740028f35045a18544d3400580a6075421381b101ae0e0c1c28009000a06042058409025d00160ea8127013a070c002812b1ce9007e1ad814701d9003e00d81b106d2014c00d835b0a9a3fec01e80110362016c2b28e450a160dfc275857b003e075403480f91e86124c21e800f01d101a67fd80d28023006c18f801b002206c400580d6802306c42a6835b0a4e142c1bf80110209006e06e801b004a01a206ec04102aa006e7b2902d0082006406e800d1e9e077400d9001027a35bc19c800d061a04d47a781dd200204f469985411a4e1d6c33a80fd0f0202b4223808b8026022a07ec0ad0a3603f409e800d0706110421e8133073233d40ae81930b82189c6b840dd801a3d3c00c81dd0af6007c800800d027a2ec406e8013072e04b206ec0dd067104b602d87f70259059600380d680d70dbc0354161831e07520adc1c11501022606b808901310566079826301c628aa0aac735012d054e5b6898f0a722c3a089c4090223044c39c818a81f7148407d8952821f3af40578e148193033402cc05300b2054c079405982a6039c0a8809d16ba2704055810f02aa08446248a19008e2d7415080c916be24b40b88a670506044402c415581ce05440a989c10156043c5ae8bf120a9054e067809d011a043c073815112e236e435186ed1739) (ReplayFast.packedGroup 5 0x2c2016c383011200ae12c804f00e212a414f80bf00be00ac16484cd0262322c65881a30a8e14e42d485170dda17040fe8192805728bc5b681530f6e0b0c0da80a700ca2b9200ec013001e0334067801d01ce00ac01b893101b21ffc02380750daa28bc01889f08057039c516898d005e00cc7e982c9008e058a00ec0470026033c073801d131e013435186ed00a500760738013011a003c06680c9009619e406780c70592026402e8063131a1f5c4a182a1094a1b4400e8071125e40645cf808704b21bb42e885d30afa17dc02480350dce00b4015866e80c7007403c405d8026003c04680cd0192012c33c84c700462b8c141861900c5008e12780228097004c067804700ea1b54073807b0592012c4c680ab15c5012e00980cf008e1b54073807b059201fc02582831482026c03c81430af606d4821404b8026033c02386d500f601fc25282a10c5e1334164837b0296093c727805d03461eb437586ed0fae250c2f8853d0bea168c2d2871d0dc23bdc320858109fa012c1e1832b090a1124668809501c6075c6df828480f7263c0568ae480eb011c03a839d00ea039c038807b094a01f44c78ae505861f4a03ec07104aa0fe430c828317aa173c042407b84aa26345be84a7010207ea03ac14501ce01c412a804f131a0c8c5be404f817225ec30c8b6c801f004c06789710026029403d80cd009e2d7403e86ed00ea003a03ec0e115a5003e164800e809f023405080cd014a031c10a814b16ba186403880a904ba1b4402781d300f901ee00980a5059202840a580c7015e0854073807b0fa602a403840af8592039c0558ad2815b0b0c055c24f00b9028605080a5808e2d7a050c2c9019a286402c84a916b9027e1868102811719e419c808a813b318404e401d803a027204dcc97013901fe03f809c807700ec04e40998c3a027203dc273013901e6717809c80bf0a2c04e405d8c72027202ccb9b013901366dc809c809319f404e40458806027201bcc49013900be0e3809c805b011404e402b80920272013c02f0139008602f8492802700ac04e8021004e265c0168ccf0dda3bdc00980cd0415004e04e8021004e265c0168ccf0dda3bdc375879d030a2704175900d1246033402389d313aa13346c285f1009a271405c84a100e2418415b85cf0002141c6a781e30cf20cfc34f80370025013602389d5053a0bac01c81ed077e19e405280fe8073061c000402d859200b2013c09d00be009c16382eb019a011c01c8a1916be1c8426886eb1de6415406f8679012a017201cc09d1b4e081c7798a2f145a1bac03c902e804f027406080e70192011c02c804d099e369c103837b0d66))) (q (q (ReplayFast.packedGroup 4 0x35c00a862b1ef208d2011c0cf011a257200fc00d027d0076009808d0cf2131c00780cf12ba02fc045801d15fa020c251802301ce011c0d88b0f035e18c437e84f30d421a942bd83a90e5a0de404f801e80470fcc00980cf011a257405f84c7013a1aac34681ae803b003c00980cf011a257400e80c901ce0dec01180cd1619008e2538027017e18bc02286a10d4e1aac36487190f360fc41c786c1061a173c03b401d8026033c046895d011206ba007c013019e0234063800f019a0074023802b131a263c266807f128600b40118283006619e401c897b009e1144038825d0da224c401781d504b23a5a019c39d0daa013c0384023931e008c33c8033009e01c46a7800080672f3c29980318c4a041a016c0cf005603344c6804700360454016803100e604841418041049e351a018c01b019e25ec027811d00e21b54141824f023d00b6046808a8057033c0238383019a023401680330056033c023808d019a00b40198031006a0e740454035811e2b92018c4a900360b2426686190062016403885f11b0a1e8401e810101b100ce14f80cd011a2df4266804316d600c42f88259034500c6266829f006217ac038808104aa068c164829f19621bbc34e8bd900ce02d2018c01b0c5a0144045402d808e00b45be82c904b214e45b580010bba) (ReplayFast.packedGroup 3 0xdfc01d83ef00dd002602081150036002401281488013002400b806b0e6a035a002c023011a0324002801b008200340058123012e00540048735007d00560a48ded1ff600a2006c05101210016067808d000a003404983f900620212006c0cd024a0c84085400b81062bf2002c041019200540058019004e00140068148800b0014036800d03b9009e31280268017032402080150056002c013c62b041e0522005c0410056032436a804701ae015c0058005004d002e02b80d7019a032404680e301ca3e0c316806d02ca002c197813b1e760152015c0c90daa189c31280d700ae009e79a800b026d005600b86d50012)) (q (ReplayFast.packedGroup 2 0x14004831f0026003c00e8005001206c4023800b001a015c00f80030a060002001c1b100ae0cd4067808d000e03b4244837f1c5a000c1c9850b0906353c07180e502b204ec068400d83623fec008400b8362011c11b806b01ae01a42b28b2300c218ac0d8805b011a031c07180e5014610f479a80210276) (ReplayFast.packedGroup 0 0x78013011a2be40078013003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27899 : (runProg 6 (evenMask 217) (s27899,get4 s27899 0) p27899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h4 h12 h20 h56 h64 h66 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27899 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4355 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1343,(R Z5465 u103 103),Z1343,Z1343⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨(R Z3023 u60 60),Z7312,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4719 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,Z7576,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4868 u72 72) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5737,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2507 113),(R (R Z6741 u4 4) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨Z1147,(R (R Z5179 u56 56) u120 120),Z1147,Z1147⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z5956 u4 4),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨Z2751,Z6946,Z2751,Z2751⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4479,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1383,Z5493,Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z6252,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7489,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z531,(R Z4783 u72 72),Z531,Z531⟩,⟨(R u29 Z1504 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z6540,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3451,(R Z7653 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),(R Z4903 u72 72),(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨(R u66 Z1753 66),(R Z5767 u103 103),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u49 Z2532 49),(R Z6795 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3688⟩,⟨⟨Z1186,Z5238,Z1186,Z1186⟩,⟨Z1968,(R Z5994 u4 4),Z1968,Z1968⟩,⟨(R Z2786 u120 120),(R Z7002 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3882⟩⟩,⟨⟨⟨Z300,Z4551,Z300,Z300⟩,⟨Z1410,(R (R Z5528 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2235,(R Z6376 u108 108),Z2235,Z2235⟩,⟨(R Z3182 u64 64),Z7510,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4821 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R Z6604 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3498,Z7733,Z3498,Z3498⟩⟩,⟨⟨Z1065,Z5110,Z1065,Z1065⟩,⟨Z1818,(R (R Z5803 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6827 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩,⟨⟨Z1209,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1209,Z1209⟩,⟨Z1998,(R Z6024 u4 4),Z1998,Z1998⟩,⟨(R u49 Z2895 49),Z7110,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z4643 u103 103),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u124 Z1452 124),Z5558,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),Z6428,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3300 128),Z7534,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5700,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2456 u64 64),Z6658,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3572⟩,⟨⟨Z1117,Z5147,Z1117,Z1117⟩,⟨Z1851,(R Z5837 u103 103),Z1851,Z1851⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6856 u4 4) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3793⟩,⟨⟨(R u93 Z1281 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u56 56),Z6082,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 Z2983 124),Z7234,(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4427,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1354,Z5472,Z1354,Z1354⟩,⟨Z2150,Z6182,Z2150,Z2150⟩,⟨(R u124 Z3029 124),Z7321,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z484 u2 2),(R Z4757 u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u93 Z1491 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6488,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,Z7589,Z3382,Z3382⟩⟩,⟨⟨(R Z908 u2 2),(R Z4875 u72 72),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5745,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6753 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨Z1158,Z5185,Z1158,Z1158⟩,⟨Z1940,(R Z5966 u4 4),Z1940,Z1940⟩,⟨Z2768,Z6950,Z2768,Z2768⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4499 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1391,Z5501,Z1391,Z1391⟩,⟨Z2197,Z6350,Z2197,Z2197⟩,⟨(R u124 Z3093 124),Z7493,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R Z4802 u72 72),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1508 29),Z5637,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R Z6544 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3456,Z7662,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z991 20),Z5090,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1759 u97 97),(R (R Z5779 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2553 113),(R Z6801 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3703⟩,⟨⟨Z1195,(R (R Z5254 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1973,(R (R Z6001 u4 4) u108 108),Z1973,Z1973⟩,⟨Z2804,Z7054,Z2804,Z2804⟩,Z3886⟩⟩,⟨⟨⟨Z307,Z4587,Z307,Z307⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨(R Z2239 u108 108),Z6386,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3209,(R Z7515 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z671,(R Z4827 u72 72),Z671,Z671⟩,⟨(R u29 Z1557 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6612,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3525,Z7742,Z3525,Z3525⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5121,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1823,(R (R Z5813 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R (R Z6832 u4 4) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3759⟩,⟨⟨(R u20 Z1218 20),Z5297,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2003,Z6048,Z2003,Z2003⟩,⟨(R u113 Z2934 113),Z7205,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4139⟩⟩,⟨⟨⟨Z363,(R (R Z4659 u56 56) u120 120),Z363,Z363⟩,⟨(R u29 Z1470 29),(R Z5564 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6436,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7539 u108 108),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z776,(R Z4850 u72 72),Z776,Z776⟩,⟨(R u93 Z1595 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6713 u4 4),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3613⟩,⟨⟨Z1127,(R (R Z5161 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1860,Z5845,Z1860,Z1860⟩,⟨Z2681,(R (R Z6863 u4 4) u108 108),Z2681,Z2681⟩,Z3817⟩,⟨⟨Z1307,(R (R Z5439 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6114,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R Z7250 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4443,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨Z2157,Z6204,Z2157,Z2157⟩,⟨(R u124 Z3033 124),Z7344,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u66 Z505 66),(R Z4767 u72 72),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u93 Z1495 93),Z5601,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R Z6508 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z7609,Z3395,Z3395⟩⟩,⟨⟨(R u66 Z929 66),(R (R Z4882 u72 72) u103 103),(R u66 Z929 66),(R u66 Z929 66)⟩,⟨Z1733,Z5752,Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R Z6767 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3665⟩,⟨⟨Z1169,Z5192,Z1169,Z1169⟩,⟨Z1948,(R Z5980 u4 4),Z1948,Z1948⟩,⟨Z2778,Z6956,Z2778,Z2778⟩,Z3874⟩⟩,⟨⟨⟨Z263,Z4519,Z263,Z263⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7497,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1528 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6552,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R Z7690 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z5098 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1788,(R Z5789 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2557 113),(R (R Z6811 u4 4) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩,⟨⟨Z1199,(R (R Z5273 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1980,(R Z6008 u4 4),Z1980,Z1980⟩,⟨Z2828,Z7085,Z2828,Z2828⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨Z320,Z4603,Z320,Z320⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5543 u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u12 Z2246 12),Z6408,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3235 u64 64),Z7522,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4831 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5682 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z6632 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3533,Z7770,Z3533,Z3533⟩⟩,⟨⟨Z1102,Z5131,Z1102,Z1102⟩,⟨Z1830,(R Z5822 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6839 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩,⟨⟨(R (R Z1251 u72 72) u120 120),Z5306,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2035,Z6056,Z2035,Z2035⟩,⟨Z2953,Z7209,Z2953,Z2953⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R Z377 u16 16),(R (R Z4677 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1474 29),Z5570,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z6456,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3326,Z7553,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5721 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6723 u4 4),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3617⟩,⟨⟨Z1134,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1134,Z1134⟩,⟨Z1867,(R (R Z5853 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R Z6871 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩,⟨⟨Z1327,(R (R Z5450 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨Z2999,Z7269,Z2999,Z2999⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4463,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1375,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1375,Z1375⟩,⟨Z2180,Z6214,Z2180,Z2180⟩,⟨Z3051,Z7354,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z516 12),(R Z4775 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1499 93),Z5618,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6520,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,Z7637,Z3412,Z3412⟩⟩,⟨⟨Z962,(R (R (R Z4890 u56 56) u72 72) u120 120),Z962,Z962⟩,⟨(R Z1737 u2 2),(R Z5761 u103 103),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u49 Z2528 49),(R (R Z6772 u4 4) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩,⟨⟨Z1175,Z5222,Z1175,Z1175⟩,⟨Z1957,(R Z5986 u4 4),Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z6974,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4535,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1406,Z5522,Z1406,Z1406⟩,⟨Z2211,Z6365,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7503,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4816 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5654,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6580,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3491,(R Z7705 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u20 Z1007 20),Z5104,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5797,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2578 49),(R Z6820 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3726⟩,⟨⟨Z1203,Z5278,Z1203,Z1203⟩,⟨Z1986,(R Z6016 u4 4),Z1986,Z1986⟩,⟨(R (R Z2836 u103 103) u120 120),Z7091,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨Z325,Z4619,Z325,Z325⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5552,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u12 Z2255 12),Z6418,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7527,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z724,(R Z4839 u72 72),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5692,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),(R Z6644 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3543,(R Z7799 u108 108),Z3543,Z3543⟩⟩,⟨⟨Z1109,(R Z5140 u103 103),Z1109,Z1109⟩,⟨Z1845,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6843 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3769⟩,⟨⟨(R u29 Z1255 29),Z5420,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,Z6072,Z2043,Z2043⟩,⟨(R Z2970 u60 60),(R Z7220 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨Z429,(R (R Z4695 u56 56) u120 120),Z429,Z429⟩,⟨(R u29 Z1483 29),Z5576,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6464,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7571 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4861 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2497 49),(R Z6732 u4 4),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3632⟩,⟨⟨Z1143,Z5173,Z1143,Z1143⟩,⟨Z1871,(R (R Z5865 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2731,Z6903,Z2731,Z2731⟩,Z3843⟩,⟨⟨Z1335,(R (R Z5460 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6138,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3017,Z7308,Z3017,Z3017⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4363,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1347,Z5466,Z1347,Z1347⟩,⟨Z2138,Z6154,Z2138,Z2138⟩,⟨(R Z3024 u60 60),(R Z7313 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4731,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1488 93),Z5586,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6474,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z7580,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4869 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5739 u56 56) u120 120),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2508 113),(R Z6745 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩,⟨⟨Z1148,Z5181,Z1148,Z1148⟩,⟨Z1924,(R Z5958 u4 4),Z1924,Z1924⟩,⟨Z2752,Z6947,Z2752,Z2752⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4485,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1384,(R (R Z5495 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨(R u124 Z3087 124),Z7490,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z557,(R Z4799 u72 72),Z557,Z557⟩,⟨(R u29 Z1505 29),Z5632,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R Z6541 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z7658,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u84 84),(R (R Z5069 u56 56) u120 120),(R (R (R Z986 u67 67) u81 81) u84 84),(R (R (R Z986 u67 67) u81 81) u84 84)⟩,⟨(R u66 Z1754 66),Z5768,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u113 Z2549 113),(R Z6798 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3689⟩,⟨⟨Z1187,(R (R Z5243 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1969,(R Z5996 u4 4),Z1969,Z1969⟩,⟨Z2787,(R Z7009 u108 108),Z2787,Z2787⟩,Z3883⟩⟩,⟨⟨⟨Z302,(R Z4559 u103 103),Z302,Z302⟩,⟨Z1411,Z5530,Z1411,Z1411⟩,⟨(R Z2236 u108 108),Z6378,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 Z3195 128),Z7512,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6606,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3501,(R Z7734 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z5807 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6829 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩,⟨⟨(R u20 Z1212 20),(R Z5291 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1999,Z6030,Z1999,Z1999⟩,⟨(R u49 Z2902 49),(R Z7145 u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R Z4647 u103 103),(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5559 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),Z6430,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7535,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4847 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),Z6660,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3575⟩,⟨⟨Z1119,(R (R Z5153 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1854,(R (R Z5839 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u124 Z2662 124),(R Z6857 u4 4),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3794⟩,⟨⟨(R u93 Z1287 93),Z5429,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2056 u56 56),Z6084,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z2984 124),Z7235,(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4431,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1355,(R Z5473 u103 103),Z1355,Z1355⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R u124 Z3030 124),Z7334,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u66 Z502 66),(R Z4758 u72 72),(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u93 Z1492 93),Z5597,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,Z7591,Z3384,Z3384⟩⟩,⟨⟨(R u66 Z926 66),(R (R Z4877 u72 72) u103 103),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6756 u4 4),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3647⟩,⟨⟨Z1160,Z5186,Z1160,Z1160⟩,⟨Z1943,(R Z5974 u4 4),Z1943,Z1943⟩,⟨Z2769,(R Z6952 u108 108),Z2769,Z2769⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z4507,Z247,Z247⟩,⟨Z1394,Z5502,Z1394,Z1394⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7494 u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R Z4803 u72 72),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z6546,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,Z7663,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z993 20),Z5091,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,(R (R Z5784 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z6806 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3708⟩,⟨⟨Z1196,Z5259,Z1196,Z1196⟩,⟨Z1974,(R (R Z6002 u4 4) u108 108),Z1974,Z1974⟩,⟨Z2805,Z7082,Z2805,Z2805⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨Z308,(R Z4591 u103 103),Z308,Z308⟩,⟨(R u12 Z1416 12),(R (R Z5538 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2240 u108 108),Z6388,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z7516,Z3211,Z3211⟩⟩,⟨⟨(R Z692 u16 16),(R Z4828 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5678,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6616,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3527,(R Z7748 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z1095,(R (R Z5123 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1824,Z5816,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6833 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3760⟩,⟨⟨Z1229,(R (R Z5299 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7206,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4143⟩⟩,⟨⟨⟨Z369,Z4667,Z369,Z369⟩,⟨(R u29 Z1471 29),(R Z5565 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z6450,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,Z7540,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4851 u72 72) u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6715 u4 4),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3614⟩,⟨⟨Z1128,Z5163,Z1128,Z1128⟩,⟨Z1863,(R (R Z5848 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R (R Z6867 u4 4) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩,⟨⟨Z1316,Z5441,Z1316,Z1316⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6116,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R Z7258 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4451,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1359,Z5480,Z1359,Z1359⟩,⟨Z2158,(R Z6206 u108 108),Z2158,Z2158⟩,⟨(R u124 Z3034 124),(R Z7346 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R Z4769 u72 72),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6512,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3397,Z7610,Z3397,Z3397⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R Z4885 u56 56) u72 72) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1734 u2 2),(R Z5753 u103 103),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 Z2525 49),(R Z6768 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3668⟩,⟨⟨Z1170,Z5212,Z1170,Z1170⟩,⟨Z1949,(R Z5981 u4 4),Z1949,Z1949⟩,⟨Z2779,Z6957,Z2779,Z2779⟩,Z3875⟩⟩,⟨⟨⟨Z267,(R Z4523 u103 103),Z267,Z267⟩,⟨Z1401,(R Z5513 u103 103),Z1401,Z1401⟩,⟨Z2205,Z6360,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7498,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4811 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1529 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),Z6556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,Z7697,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1000 20),Z5100,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1789,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1789,Z1789⟩,⟨Z2574,(R Z6812 u4 4),Z2574,Z2574⟩,Z3719⟩,⟨⟨Z1200,Z5275,Z1200,Z1200⟩,⟨Z1981,(R Z6010 u4 4),Z1981,Z1981⟩,⟨Z2831,Z7086,Z2831,Z2831⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨Z321,(R (R Z4605 u56 56) u120 120),Z321,Z321⟩,⟨(R u20 Z1424 20),(R (R Z5547 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u12 Z2249 12),Z6410,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u128 Z3242 128),Z7523,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z6634 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,(R Z7776 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z1105,(R (R Z5134 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1832,(R Z5823 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R Z6840 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5308 u56 56) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2037,Z6062,Z2037,Z2037⟩,⟨Z2964,Z7211,Z2964,Z2964⟩,Z4167⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u16 16),(R (R Z4679 u56 56) u120 120),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R u29 Z1475 29),Z5571,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6458,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4857 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5723,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6724 u4 4) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨Z1136,(R Z5170 u103 103),Z1136,Z1136⟩,⟨(R Z1868 u108 108),(R (R Z5858 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R Z6872 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3824⟩,⟨⟨Z1328,Z5452,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6130,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3011,(R Z7272 u108 108),Z3011,Z3011⟩,(R (R Z4237 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4467,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1376,(R Z5486 u103 103),Z1376,Z1376⟩,⟨(R Z2183 u108 108),Z6240,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7370 u108 108),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4777 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1501 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6528,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩,⟨⟨Z980,(R (R (R Z4894 u56 56) u72 72) u120 120),Z980,Z980⟩,⟨Z1749,(R Z5762 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z6773 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩,⟨⟨Z1179,Z5226,Z1179,Z1179⟩,⟨Z1962,(R Z5988 u4 4),Z1962,Z1962⟩,⟨(R Z2783 u120 120),(R Z6975 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z4537 u56 56) u120 120),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1407,(R Z5524 u103 103),Z1407,Z1407⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,⟨Z3158,(R Z7505 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4817 u72 72),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6582,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3493,Z7706,Z3493,Z3493⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z5105,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z5798 u56 56) u120 120),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R Z6821 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩,⟨⟨Z1204,(R (R Z5281 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1987,(R Z6018 u4 4),Z1987,Z1987⟩,⟨(R (R Z2837 u103 103) u120 120),Z7092,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z4623 u103 103),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1440,Z5553,Z1440,Z1440⟩,⟨(R u12 Z2257 12),Z6420,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u128 Z3294 128),Z7529,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4840 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),(R Z6648 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3559,(R Z7800 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z1111,Z5141,Z1111,Z1111⟩,⟨Z1847,(R Z5830 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6848 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3771⟩,⟨⟨(R u29 Z1260 29),Z5422,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2045,(R Z6076 u108 108),Z2045,Z2045⟩,⟨(R u124 Z2973 124),Z7221,(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4183⟩⟩,⟨⟨⟨Z459,Z4703,Z459,Z459⟩,⟨(R u93 Z1484 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6466 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7572,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1646 80),(R Z5731 u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2502 49),(R Z6736 u4 4),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3633⟩,⟨⟨Z1144,(R (R Z5174 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u45 Z1873 45),Z5868,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z6906,Z2734,Z2734⟩,Z3845⟩,⟨⟨Z1336,Z5462,Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6140,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z7309,Z3018,Z3018⟩,Z4327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4367,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1348,(R (R Z5469 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2139,Z6156,Z2139,Z2139⟩,⟨(R u124 Z3026 124),Z7314,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4753 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5587,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6480,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7581 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z883,(R (R (R Z4872 u56 56) u72 72) u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5742,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6748 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩,⟨⟨Z1154,Z5182,Z1154,Z1154⟩,⟨Z1936,(R Z5962 u4 4),Z1936,Z1936⟩,⟨Z2754,Z6948,Z2754,Z2754⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4487,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1385,Z5498,Z1385,Z1385⟩,⟨(R Z2188 u108 108),(R Z6268 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7491,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z4800 u72 72),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),(R Z6542 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3454,(R Z7660 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5071,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1755,(R (R Z5770 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z6799 u4 4) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩,⟨⟨Z1190,Z5246,Z1190,Z1190⟩,⟨Z1971,(R Z5998 u4 4),Z1971,Z1971⟩,⟨Z2801,(R Z7017 u108 108),Z2801,Z2801⟩,Z3884⟩⟩,⟨⟨⟨Z304,(R (R Z4575 u56 56) u120 120),Z304,Z304⟩,⟨Z1412,Z5531,Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z6380,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 Z3198 128),Z7513,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4824 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z5671,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z6608,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1077 93),Z5113,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,Z5809,Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6830 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3756⟩,⟨⟨(R u20 Z1213 20),(R (R Z5294 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2001,Z6034,Z2001,Z2001⟩,⟨(R u113 Z2928 113),Z7203,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨Z356,Z4655,Z356,Z356⟩,⟨(R u29 Z1468 29),(R Z5560 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7536,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4848 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1593 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6674,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3589⟩,⟨⟨Z1122,Z5156,Z1122,Z1122⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R Z6860 u4 4),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3799⟩,⟨⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6090,Z2067,Z2067⟩,⟨(R u124 Z2985 124),Z7242,(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4435,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1356,Z5474,Z1356,Z1356⟩,⟨Z2152,Z6192,Z2152,Z2152⟩,⟨(R u124 Z3031 124),(R Z7336 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u66 Z503 66),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u93 Z1493 93),Z5599,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z7605 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z927,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z927,Z927⟩,⟨Z1712,(R (R Z5748 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2522,(R (R Z6757 u4 4) u108 108),Z2522,Z2522⟩,Z3651⟩,⟨⟨Z1161,(R (R Z5188 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1945,(R Z5976 u4 4),Z1945,Z1945⟩,⟨Z2770,Z6953,Z2770,Z2770⟩,Z3868⟩⟩,⟨⟨⟨Z261,Z4511,Z261,Z261⟩,⟨Z1395,(R (R Z5504 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2199,Z6354,Z2199,Z2199⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7495,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4804 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1510 29),Z5642,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6548,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R Z7667 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z994 20),Z5093,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1770,(R (R Z5785 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z6807 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩,⟨⟨Z1197,(R (R Z5264 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1975,(R (R Z6004 u4 4) u108 108),Z1975,Z1975⟩,⟨Z2807,Z7083,Z2807,Z2807⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨Z309,Z4595,Z309,Z309⟩,⟨(R u20 Z1418 20),Z5541,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2241,Z6396,Z2241,Z2241⟩,⟨(R Z3233 u64 64),Z7518,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4829 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),Z5679,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2396 45),Z6620,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3528,(R Z7749 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z1099,Z5125,Z1099,Z1099⟩,⟨Z1826,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6835 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3761⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z5302,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2032,Z6052,Z2032,Z2032⟩,⟨Z2942,Z7207,Z2942,Z2942⟩,Z4147⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u16 16),Z4669,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨(R u29 Z1472 29),Z5566,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6452,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,(R Z7546 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z807 80),(R Z4852 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1627 u16 16),(R Z5717 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6719 u4 4),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3615⟩,⟨⟨Z1131,(R Z5166 u103 103),Z1131,Z1131⟩,⟨(R Z1865 u108 108),(R (R Z5849 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2693 49),(R Z6869 u4 4),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3820⟩,⟨⟨Z1322,Z5442,Z1322,Z1322⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6118,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2991,(R Z7265 u108 108),Z2991,Z2991⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4453 u56 56) u120 120),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1360,(R Z5482 u103 103),Z1360,Z1360⟩,⟨Z2159,Z6210,Z2159,Z2159⟩,⟨(R u124 Z3035 124),Z7347,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z512,(R Z4771 u72 72),Z512,Z512⟩,⟨(R u93 Z1497 93),Z5606,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6514,Z2329,Z2329⟩,⟨Z3399,(R Z7612 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z936,(R Z4887 u72 72),Z936,Z936⟩,⟨(R Z1735 u2 2),Z5754,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2526 49),(R Z6769 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3671⟩,⟨⟨Z1172,Z5216,Z1172,Z1172⟩,⟨Z1953,(R Z5982 u4 4),Z1953,Z1953⟩,⟨Z2780,Z6959,Z2780,Z2780⟩,Z3876⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4527,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1403,(R (R Z5517 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7501,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4812 u72 72),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5652,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6572,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R Z7698 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1002 20),Z5101,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1799,(R Z5794 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z6813 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3722⟩,⟨⟨Z1201,Z5276,Z1201,Z1201⟩,⟨Z1983,(R Z6012 u4 4),Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7088 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4009 u72 72)⟩⟩,⟨⟨⟨Z322,(R (R Z4607 u56 56) u120 120),Z322,Z322⟩,⟨(R u12 Z1425 12),Z5549,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2251 12),Z6412,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u128 Z3246 128),(R Z7524 u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4837 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z6636 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3540,(R Z7797 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z1107,Z5136,Z1107,Z1107⟩,⟨Z1835,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R (R Z6841 u4 4) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5309 u56 56) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2039,Z6066,Z2039,Z2039⟩,⟨Z2965,Z7215,Z2965,Z2965⟩,Z4171⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u16 16),Z4687,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z6460,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z7568,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4858 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5724,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6725 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3619⟩,⟨⟨Z1140,(R Z5171 u103 103),Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R (R Z5859 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),Z6887,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨Z1329,Z5453,Z1329,Z1329⟩,⟨(R u45 Z2096 45),Z6136,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3012,Z7280,Z3012,Z3012⟩,(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4471,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1380,(R (R Z5490 u56 56) u120 120),Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z6246,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3082 124),Z7371,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1502 29),Z5623,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6536,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u84 84),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R (R Z983 u67 67) u81 81) u84 84),(R (R (R Z983 u67 67) u81 81) u84 84)⟩,⟨Z1750,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R Z6793 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3680⟩,⟨⟨Z1180,(R (R Z5231 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1964,(R Z5990 u4 4),Z1964,Z1964⟩,⟨(R Z2784 u120 120),(R Z6985 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z4539 u56 56) u120 120),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1408,Z5525,Z1408,Z1408⟩,⟨Z2230,Z6367,Z2230,Z2230⟩,⟨(R Z3180 u64 64),Z7506,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z4818 u72 72) u103 103),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5658,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z6588,Z2382,Z2382⟩,⟨Z3495,(R Z7712 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1042,Z5106,Z1042,Z1042⟩,⟨(R (R Z1815 u67 67) u97 97),Z5800,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2586 49),(R (R Z6822 u4 4) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3735⟩,⟨⟨(R u20 Z1206 20),Z5283,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1993,(R Z6020 u4 4),Z1993,Z1993⟩,⟨(R (R Z2838 u103 103) u120 120),Z7093,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4031 u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R Z4627 u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,⟨(R u124 Z1443 124),(R (R Z5555 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u12 Z2260 12),(R Z6424 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7532 u108 108),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4841 u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),Z5697,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6654,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3564,(R Z7801 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1114,(R (R Z5144 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1848,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1848,Z1848⟩,⟨Z2626,(R (R Z6849 u4 4) u108 108),Z2626,Z2626⟩,Z3773⟩,⟨⟨(R u29 Z1266 29),(R Z5423 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2048,Z6078,Z2048,Z2048⟩,⟨(R u124 Z2975 124),Z7224,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4187⟩⟩,⟨⟨⟨(R u12 Z460 12),Z4707,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1485 93),Z5579,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z6468 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7573,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4866 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5734 u56 56) u120 120),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2505 49),(R Z6737 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨Z1145,Z5176,Z1145,Z1145⟩,⟨Z1894,(R (R Z5871 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2742,Z6918,Z2742,Z2742⟩,Z3847⟩,⟨⟨Z1341,Z5463,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R Z6144 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u60 60),Z7310,(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4405 u56 56) u120 120),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1353,Z5471,Z1353,Z1353⟩,⟨Z2147,Z6180,Z2147,Z2147⟩,⟨(R u124 Z3028 124),Z7317,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z478,(R Z4754 u72 72),Z478,Z478⟩,⟨(R u93 Z1490 93),Z5589,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6486,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z894 20),(R Z4874 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5743 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6752 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩,⟨⟨Z1155,(R (R Z5183 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1937,(R Z5964 u4 4),Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z6949,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4497 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1388,(R (R Z5499 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7492,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R Z4801 u72 72),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1507 29),Z5636,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R Z6543 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z990 20),Z5072,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u66 Z1756 66),(R (R Z5775 u56 56) u120 120),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2552 113),(R Z6800 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨Z1193,Z5253,Z1193,Z1193⟩,⟨Z1972,(R Z6000 u4 4),Z1972,Z1972⟩,⟨Z2802,Z7039,Z2802,Z2802⟩,Z3885⟩⟩,⟨⟨⟨Z305,Z4583,Z305,Z305⟩,⟨Z1413,(R Z5534 u103 103),Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z6382,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 Z3199 128),Z7514,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4825 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5672 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z6610,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3512,(R Z7741 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u93 Z1083 93),Z5114,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R (R Z5812 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6831 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3758⟩,⟨⟨Z1215,Z5296,Z1215,Z1215⟩,⟨Z2002,Z6046,Z2002,Z2002⟩,⟨(R u113 Z2933 113),Z7204,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4123⟩⟩,⟨⟨⟨Z357,(R (R Z4657 u56 56) u120 120),Z357,Z357⟩,⟨(R u29 Z1469 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7537,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4849 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),Z5707,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3591⟩,⟨⟨Z1125,Z5158,Z1125,Z1125⟩,⟨Z1857,(R (R Z5843 u56 56) u120 120),Z1857,Z1857⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6861 u4 4),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3813⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5436,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6102,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z2986 124),Z7249,(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4439 u103 103),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1357,(R (R Z5477 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2156,Z6198,Z2156,Z2156⟩,⟨(R u124 Z3032 124),Z7341,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z504,(R Z4766 u72 72),Z504,Z504⟩,⟨(R u93 Z1494 93),(R Z5600 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6504,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,Z7606,Z3393,Z3393⟩⟩,⟨⟨(R u66 Z928 66),(R (R Z4881 u72 72) u103 103),(R u66 Z928 66),(R u66 Z928 66)⟩,⟨Z1723,(R (R Z5749 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R Z6758 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3656⟩,⟨⟨Z1167,(R (R Z5189 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1946,(R Z5978 u4 4),Z1946,Z1946⟩,⟨Z2777,Z6955,Z2777,Z2777⟩,Z3873⟩⟩,⟨⟨⟨Z262,Z4515,Z262,Z262⟩,⟨Z1396,(R (R Z5505 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2203,Z6356,Z2203,Z2203⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7496,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4805 u72 72) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6550,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R Z7671 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z996 20),Z5097,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1787,Z5788,Z1787,Z1787⟩,⟨(R u113 Z2556 113),(R Z6810 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨Z1198,(R Z5269 u103 103),Z1198,Z1198⟩,⟨Z1976,(R Z6006 u4 4),Z1976,Z1976⟩,⟨(R Z2810 u56 56),Z7084,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨Z310,Z4599,Z310,Z310⟩,⟨(R u12 Z1419 12),Z5542,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2243,Z6402,Z2243,Z2243⟩,⟨(R Z3234 u64 64),Z7520,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4830 u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5681 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2397 45),Z6624,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3531,(R Z7769 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z1101,Z5127,Z1101,Z1101⟩,⟨Z1829,(R Z5821 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6836 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5303 u56 56) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2034,Z6054,Z2034,Z2034⟩,⟨Z2946,(R Z7208 u108 108),Z2946,Z2946⟩,Z4151⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u16 16),Z4671,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z6454,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3325,(R Z7548 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z813 80),(R Z4854 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1628 u64 64),Z5718,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6720 u4 4),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3616⟩,⟨⟨Z1133,(R Z5167 u103 103),Z1133,Z1133⟩,⟨(R Z1866 u108 108),Z5852,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),(R Z6870 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3821⟩,⟨⟨Z1323,Z5445,Z1323,Z1323⟩,⟨(R (R Z2082 u72 72) u120 120),Z6124,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2997,Z7266,Z2997,Z2997⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z4455 u56 56) u120 120),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1370,(R Z5483 u103 103),Z1370,Z1370⟩,⟨Z2171,Z6212,Z2171,Z2171⟩,⟨Z3044,Z7351,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z513 12),(R Z4774 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6516,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3403,(R Z7636 u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u20 Z941 20),(R Z4888 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1736 u2 2),(R (R Z5757 u56 56) u120 120),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2527 49),(R Z6771 u4 4),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3672⟩,⟨⟨Z1173,(R (R Z5218 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1956,(R Z5984 u4 4),Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z6971,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4531,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1404,Z5520,Z1404,Z1404⟩,⟨Z2210,Z6364,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7502,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4815 u72 72),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5653,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),(R Z6573 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,Z7703,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z1004 20),Z5103,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5795 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),(R Z6818 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3724⟩,⟨⟨(R u20 Z1202 20),(R Z5277 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1984,(R Z6014 u4 4),Z1984,Z1984⟩,⟨(R Z2835 u120 120),Z7089,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4019 u72 72) u103 103)⟩⟩,⟨⟨⟨Z323,Z4615,Z323,Z323⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5551 u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2253,Z6414,Z2253,Z2253⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩,⟨⟨Z722,(R Z4838 u72 72),Z722,Z722⟩,⟨(R u93 Z1580 93),Z5691,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R Z6640 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3542,(R Z7798 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z1108,Z5139,Z1108,Z1108⟩,⟨(R Z1840 u4 4),(R Z5827 u103 103),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2615 113),(R Z6842 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩,⟨⟨Z1254,Z5312,Z1254,Z1254⟩,⟨Z2041,Z6070,Z2041,Z2041⟩,⟨(R Z2967 u60 60),Z7216,(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R (R Z4173 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4691,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z5575,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6462,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,Z7570,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4860 u72 72) u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5727 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6731 u4 4),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩,⟨⟨Z1142,Z5172,Z1142,Z1142⟩,⟨(R Z1870 u108 108),(R (R Z5864 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z6890,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3842⟩,⟨⟨Z1330,Z5459,Z1330,Z1330⟩,⟨Z2107,Z6137,Z2107,Z2107⟩,⟨Z3016,Z7307,Z3016,Z3016⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4475,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6248,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7374,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4782 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),Z5624,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6538,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R (R Z4900 u56 56) u72 72) u120 120),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u66 Z1751 66),(R Z5766 u103 103),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u49 Z2531 49),(R Z6794 u4 4),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3684⟩,⟨⟨Z1181,Z5233,Z1181,Z1181⟩,⟨Z1967,(R Z5992 u4 4),Z1967,Z1967⟩,⟨Z2785,(R Z6994 u108 108),Z2785,Z2785⟩,Z3881⟩⟩,⟨⟨⟨Z293,Z4547,Z293,Z293⟩,⟨Z1409,Z5527,Z1409,Z1409⟩,⟨Z2233,Z6368,Z2233,Z2233⟩,⟨(R Z3181 u64 64),Z7508,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4819 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R Z6601 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R Z7716 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1044 29),Z5109,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5801,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2587 49),(R Z6823 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3737⟩,⟨⟨(R u20 Z1207 20),Z5284,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1996,(R Z6022 u4 4),Z1996,Z1996⟩,⟨(R Z2839 u103 103),Z7095,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R (R Z4033 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R Z4635 u56 56) u103 103) u120 120),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,⟨(R u124 Z1446 124),Z5557,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2263 u60 60),Z6426,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7533,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4842 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6656,Z2435,Z2435⟩,⟨Z3566,Z7805,Z3566,Z3566⟩⟩,⟨⟨Z1116,Z5146,Z1116,Z1116⟩,⟨Z1850,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1850,Z1850⟩,⟨Z2628,(R Z6850 u4 4),Z2628,Z2628⟩,Z3774⟩,⟨⟨Z1278,Z5426,Z1278,Z1278⟩,⟨Z2052,Z6080,Z2052,Z2052⟩,⟨(R u124 Z2976 124),Z7227,(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4195⟩⟩,⟨⟨⟨(R u12 Z462 12),(R (R Z4715 u56 56) u120 120),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1486 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7575,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4867 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1649 80),Z5736,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2506 113),(R Z6740 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨Z1146,Z5177,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z5954 u4 4),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z6921,Z2743,Z2743⟩,Z3848⟩,⟨⟨Z1342,Z5464,Z1342,Z1342⟩,⟨(R (R Z2133 u73 73) u97 97),Z6146,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3022 u60 60),Z7311,(R Z3022 u60 60),(R Z3022 u60 60)⟩,(R (R Z4353 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27899 ok27899)
