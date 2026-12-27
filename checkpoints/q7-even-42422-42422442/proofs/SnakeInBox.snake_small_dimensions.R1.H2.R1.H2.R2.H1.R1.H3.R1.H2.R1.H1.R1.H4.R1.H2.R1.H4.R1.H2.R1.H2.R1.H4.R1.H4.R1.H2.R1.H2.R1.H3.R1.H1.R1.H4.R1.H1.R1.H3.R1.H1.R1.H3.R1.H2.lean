import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s35819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 1153052360450097232) (lf 57349)) (node (lf 130304812884133) (lf 9371846801737359360040) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 1062934733338279944) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 140746615717896) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 13087604776) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 9150593961442522431532) (lf 65424633258007) (lf 65424633258007)) (node (lf 1558312547588390986) (lf 1130517865612050452) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 206716307144808) (lf 9076536752677232869390) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 434197) (lf 1135017070347386952) (lf 434197) (lf 434197)) (node (lf 16980123837) (lf 1144013269854961716) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 17181138992) (lf 942183) (lf 942183)) (node (lf 141303956119745) (lf 101166076002340) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125905692598437) (lf 7896017198347805163550) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 123158724870216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108474212521) (lf 1130538760359821392) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309873) (lf 1071971067906097200) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3195253) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 9150593959243499175976) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990867) (lf 738675560435449868) (lf 1990867) (lf 1990867)) (node (lf 139104933028021) (lf 1153052355618258952) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13758472331) (lf 819750793317302307) (lf 13758472331) (lf 13758472331)) (node (lf 101717107974313) (lf 8264961095818015064110) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843421) (lf 138003206029334) (lf 1843421) (lf 1843421)) (node (lf 141303956185305) (lf 738671705970737172) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100615985488007) (lf 139651063988302) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 7896107283534492270646) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 138005085356148) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 936838887815807012) (lf 3350935) (lf 3350935))) (node (node (lf 15503646889) (lf 7896125284738862252062) (lf 15503646889) (lf 15503646889)) (node (lf 128107668906183) (lf 136353133035596) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 140750777417798) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 92487031301390908245950482) (lf 98967589650476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 936825693676109836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 81605370723245044522893318) (lf 1135014320561684532) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 516147) (lf 117659421818926) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 891802896575283236) (lf 8523603999) (lf 8523603999)) (node (lf 1711436586065756268) (lf 9076861015148939018260) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269907) (lf 17046683715) (lf 1269907) (lf 1269907)) (node (lf 12953559225) (lf 138550679928886) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 138004682096708) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 8560226089090658467876) (lf 3244303) (lf 3244303))) (node (node (lf 1333122667058069512) (lf 139648580960286) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 13758980235) (lf 9371954913417183887446) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 1130538762373087342) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3457353) (lf 1062958370958917700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 918828887218683948) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 936833944174329870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 140751985016844) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14026907785) (lf 1135012667535679552) (lf 14026907785) (lf 14026907785)) (node (lf 1400987) (lf 100067638165556) (lf 1400987) (lf 1400987)) (node (lf 17248821471) (lf 12349300784) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953199) (lf 1062950677196406806) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 9297933719155262193694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512599404548) (lf 1116998268757852224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 1071965573368102982) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 14497022000) (lf 3522847) (lf 3522847))) (node (node (lf 11611234443) (lf 7379517376979811090472) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697804) (lf 698140414741495816) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203773452463) (lf 936823494652854280) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490135) (lf 8707800060372300988486) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 90119) (lf 3342697) (lf 140753327816812) (lf 90119)) (node (lf 1062944631225090188) (lf 9150503887250951602216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513254010252525640) (lf 1098963530357309448) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 13724936103172250681444) (lf 8707754990291166740488) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 864785690750451747) (lf 13624254603) (lf 13624254603)) (node (lf 1396180759362289686) (lf 138550008840236) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2056413) (lf 1071941933398343700) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 140749837549582) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 108864000450630) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 118758262046756) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125906229502117) (lf 7379517371482252951582) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 138004280311912) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424565) (lf 1108015258624950320) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3162487) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 138549740404776) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309182611) (lf 101165472776204) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 6051207673089068548108) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758734477) (lf 13087653934) (lf 13758734477) (lf 13758734477)) (node (lf 106115288703145) (lf 9371765740242601426990) (lf 106115288703145) (lf 106115288703145)) (node (lf 2072797) (lf 1071941933532561430) (lf 2072797) (lf 2072797)) (node (lf 9445854497302812360920) (lf 7674584206371291693076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 819742003734659206) (lf 1135024762163740739) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 17181925560) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1098968476817063972) (lf 3514795) (lf 3514795))) (node (node (lf 15503581319) (lf 963857187447881758) (lf 15503581319) (lf 15503581319)) (node (lf 119311039013001) (lf 14362001486) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429613) (lf 1108013062084804712) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178821) (lf 140751448506448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 738671712145571973) (lf 3383707) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 1098963530625744908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 113039213253971786519593014) (lf 140749837533196) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 11745222791) (lf 13087719478) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 118758262923300) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 7305649325995941199894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 19059408916) (lf 6346436652957855711262) (lf 19059408916) (lf 19059408916)) (node (lf 1597507) (lf 900825483825446976) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 138005219033156) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 9076734923155465437220) (lf 3490073) (lf 3490073))) (node (node (lf 12416524425) (lf 7527046293573482151976) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710733) (lf 136354475212896) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 7674476113383164837896) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408207) (lf 1062963868517138500) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 1135014319085289502) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 9150503889449974857772) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1062934733740933134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 1153052355886694412) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1204243) (lf 1144021520621748288) (lf 1204243) (lf 1204243)) (node (lf 4362575925) (lf 7896071253637961613364) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 108862053597232) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099733975230) (lf 1044917583901917206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15033958558) (lf 7379481342685233922078) (lf 15033958558) (lf 15033958558)) (node (lf 47834057990151) (lf 9150548936441364922432) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500754985) (lf 140750777180230) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 134152767569968) (lf 3260709) (lf 3260709))) (node (node (lf 1053937981860438154) (lf 100066832859176) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 61028331806791) (lf 101165472743432) (lf 61028331806791) (lf 61028331806791)) (node (lf 139654017663150) (lf 101164197117960) (lf 139654017663150) (lf 139654017663150)) (node (lf 3318163) (lf 140751985492038) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1153051262549065832) (lf 1106053)) (node (lf 1433647) (lf 11274928168) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 140747891343368) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 8781587002582412951560) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639127) (lf 7527082325669036064814) (lf 12416639127) (lf 12416639127)) (node (lf 2056415) (lf 137998776008726) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 8560181040999756775438) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838725143) (lf 1135019269370642508) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 136351522422836) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 14497022107) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 101166076166180) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631073957) (lf 9371765731446508404766) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874309) (lf 9372062992111659581512) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 138004682965102) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 114361557975108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681343016) (lf 95669054717996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832836757) (lf 891797947766325260) (lf 14832836757) (lf 14832836757)) (node (lf 9298276040563618513076) (lf 828752500785184780) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43432789794827) (lf 900827139937992756) (lf 43432789794827) (lf 43432789794827)) (node (lf 864792845495992488) (lf 918829986730311726) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338127) (lf 140747891458070) (lf 6510338127) (lf 6510338127)) (node (lf 9445854496202495295672) (lf 936849887495585812) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 963870386419851398) (lf 15033172035) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 1135007169977630774) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 138002668585028) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 972886382169604132) (lf 3227913) (lf 3227913))) (node (node (lf 126455515512966) (lf 8265105202209998159902) (lf 126455515512966) (lf 126455515512966)) (node (lf 972891882211819656) (lf 15033172046) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429720636300764741676) (lf 1071986464089030764) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293509) (lf 140753059119208) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 7896071249239915102252) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 738675560569667598) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538391) (lf 140746884153356) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 783713206178758790) (lf 1144014369366499382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 193520556818512) (lf 1062939682415673380) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345131196) (lf 101165136478230) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1288081172555022350) (lf 8264898036627138740254) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 680003) (lf 918839882334961728) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 936857584546742342) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 140751985213476) (lf 3473693) (lf 3473693))) (node (node (lf 128105521160357) (lf 94569274638376) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 138555109113976) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 7674512142180183867400) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244369) (lf 129756868476996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4899282953) (lf 819747494782369827) (lf 4899282953) (lf 4899282953)) (node (lf 134702322458773) (lf 11543363628) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 1130537656418992142) (lf 123709622509769) (lf 123709622509769)) (node (lf 9372063017957968232630) (lf 828752500919402510) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12013707411) (lf 109956397858883) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 7896107282434980642868) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 14496784432) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002337) (lf 1153030366324899862) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 139650862661696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 1044949473161969744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309867) (lf 114354578554928) (lf 3309867) (lf 3309867))) (node (node (lf 26941055082509) (lf 9371810772940340330536) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 891797947497889800) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913395) (lf 1044936277747367944) (lf 7986913395) (lf 7986913395)) (node (lf 3473761) (lf 1044953874765250640) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 9076897092324469669996) (lf 1138823)) (node (lf 11142112670088899674126) (lf 117659019165736) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1728595) (lf 698139315498287116) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 140751984984072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167489029) (lf 11543085091) (lf 5167489029) (lf 5167489029)) (node (lf 12819292311) (lf 9371756733043346669614) (lf 12819292311) (lf 12819292311)) (node (lf 1728667) (lf 891797948437413910) (lf 1728667) (lf 1728667)) (node (lf 141303956283577) (lf 140751985033230) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 47832447049751) (lf 639043) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 7527136373262611120182) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 129754721378412) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 1044936279626416164) (lf 3260675) (lf 3260675))) (node (node (lf 12282355881) (lf 8265042151815214858270) (lf 12282355881) (lf 12282355881)) (node (lf 12101532530700077006856) (lf 1135019264605536332) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943819) (lf 17181638811) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 17181376580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691476) (lf 118757658820620) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69827109511255) (lf 972867688861040652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961448981879698046982) (lf 12080021539) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1116998273120764072) (lf 963865983540903982) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8523604055) (lf 101166076878884) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 891794094777991188) (lf 2089211) (lf 2089211))) (node (node (lf 18790662164) (lf 16643981379) (lf 18790662164) (lf 18790662164)) (node (lf 1441187619047702576) (lf 9371909859828724056118) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 138004279394372) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 9002902910864219226148) (lf 3195149) (lf 3195149))) (node (node (lf 26940786647049) (lf 9150593953745941037086) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874766045320) (lf 1135043453861691470) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139104127590605) (lf 1108015261108060268) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227975) (lf 140753998643318) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 900827138461597726) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764670996) (lf 9371810775139363586092) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415255) (lf 85221681168398) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672183) (lf 972891878117212172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171593) (lf 107215269249088) (lf 1171593) (lf 1171593)) (node (lf 2056383) (lf 7084369478396991160372) (lf 2056383) (lf 2056383)) (node (lf 23623114832) (lf 1107975678689460260) (lf 23623114832) (lf 23623114832)) (node (lf 2089087) (lf 891813891356016662) (lf 2089087) (lf 2089087))) (node (node (lf 10671546511) (lf 7527046288075924013086) (lf 10671546511) (lf 10671546511)) (node (lf 11953940561512800755778) (lf 9298077853035035983936) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908967) (lf 1044943975603830854) (lf 1908967) (lf 1908967)) (node (lf 3408159) (lf 9076861023945032040484) (lf 3408159) (lf 3408159))) (node (node (lf 1400875) (lf 8264925063722461151272) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 1130480481410842632) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503584176538450182222) (lf 1153011673687425032) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3293523) (lf 140753326932036) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11342520453) (lf 92364211552291) (lf 11342520453) (lf 11342520453)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 85222083821588) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 972867688995258382) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1008916280780783688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 112162266251316) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 138004547862576) (lf 942181) (lf 942181)) (node (lf 141304358772929) (lf 1153049058022850582) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274414891845003001860) (lf 7084360459103108497438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789314) (lf 112163608428616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 1071971070926241872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 1044943972181000240) (lf 3506479) (lf 3506479))) (node (node (lf 90673421238059478307651620) (lf 8265042157312772997160) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100948774286038799349235726) (lf 118757658787848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 936823494653018120) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 8707908152260916215888) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 1071984269159415912) (lf 90117)) (node (lf 130303739076749) (lf 7896125290236420390952) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 1130533257969762312) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867123) (lf 7674737322161552801800) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1006739467) (lf 783720896249823267) (lf 1006739467) (lf 1006739467)) (node (lf 1396149973036711958) (lf 9298167914032467279916) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1827037) (lf 138003206012948) (lf 1827037) (lf 1827037)) (node (lf 141303956300021) (lf 101164599607310) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12147925139) (lf 1144024269602144328) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 17181925424) (lf 843811) (lf 843811)) (node (lf 1157564759124410592) (lf 90164517273636) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 99517145063557) (lf 8264952079822667284510) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 140751448268880) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309875) (lf 140751447654448) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3228021) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 9298167911833444024360) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1130493675819008012) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 6051171644292049518604) (lf 16712114405) (lf 16712114405))) (node (node (lf 112711552835723) (lf 878307492130979886) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614297269) (lf 100067235512366) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 1044920335768289302) (lf 15101305037) (lf 15101305037)) (node (lf 141303956185273) (lf 828752501322055700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 118208171532423) (lf 14362001475) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114341567) (lf 109963377180726) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 135252279517302) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 118758262210596) (lf 3416479) (lf 3416479))) (node (node (lf 15503532167) (lf 112160789856286) (lf 15503532167) (lf 15503532167)) (node (lf 119310502125705) (lf 138552156323916) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 1130534363923857512) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506497) (lf 118761215950928) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003847) (lf 1130533258238197772) (lf 65426781003847) (lf 65426781003847)) (node (lf 65428660084791) (lf 101164465553420) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10671480971) (lf 1144013269854871604) (lf 10671480971) (lf 10671480971)) (node (lf 1007679) (lf 9150548926545760272430) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 1130512369127571492) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 1153051256911921172) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 17047249022) (lf 1269899) (lf 1269899)) (node (lf 17248559293) (lf 139650191573046) (lf 17248559293) (lf 17248559293)) (node (lf 1099008067021611172) (lf 134150821412932) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375385) (lf 8707800041680603316260) (lf 3375385) (lf 3375385))) (node (node (lf 12416524453) (lf 9372080983420424912926) (lf 12416524453) (lf 12416524453)) (node (lf 15772246155) (lf 136353804124246) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 140754334629998) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391821) (lf 140750776483908) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1171591) (lf 10603749406) (lf 1171591) (lf 1171591)) (node (lf 103916265447589) (lf 7896125292435443646508) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 1130517865209397262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 1153049057351761932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1712269) (lf 1135014321366990912) (lf 1712269) (lf 1712269)) (node (lf 2056363) (lf 9150404814656219037748) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 16845832240) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358887647) (lf 140749837615126) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1581215) (lf 9371720695450234617886) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 1135012667535769664) (lf 1630279) (lf 1630279)) (node (lf 2023655) (lf 1130534361642156102) (lf 2023655) (lf 2023655)) (node (lf 3178789) (lf 127555697705008) (lf 3178789) (lf 3178789))) (node (node (lf 15772000427) (lf 7527091329569755938856) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 738675560167014408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663206) (lf 118756382998536) (lf 139654017663206) (lf 139654017663206)) (node (lf 3359067) (lf 1153035867104346182) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3178861) (lf 140753462034542) (lf 286727)) (node (lf 1062952877763674252) (lf 9371864816135868874792) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791076936) (lf 1130537656016338952) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13724936103172250681396) (lf 1153030365385375752) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476787339) (lf 878307491996762156) (lf 11476787339) (lf 11476787339)) (node (lf 1396180759832092694) (lf 139649520484396) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1810587) (lf 140754333892628) (lf 1810587) (lf 1810587)) (node (lf 141303956299993) (lf 936826793187901454) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2080563219) (lf 13690830883) (lf 2080563219) (lf 2080563219)) (node (lf 4362592311) (lf 9150593965840568942644) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 138001998348358) (lf 1892581) (lf 1892581)) (node (lf 1157564758855778496) (lf 1044925280483147812) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125905692565637) (lf 7527091324072197799966) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 138551887888456) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 129756868862060) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506485) (lf 140753461166128) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 6715398563727063498796) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443449555) (lf 138001058463756) (lf 16443449555) (lf 16443449555)) (node (lf 139104664461493) (lf 8707538819708075819020) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552835717) (lf 1135014320159031342) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184565) (lf 7527136368864564609070) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353229) (lf 1130534358420930582) (lf 16980353229) (lf 16980353229)) (node (lf 9445854497302812360888) (lf 118757188304916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963857191810515078) (lf 1144031961552699459) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 9298077847537477845046) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 108862053597252) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1107975676206022692) (lf 3547567) (lf 3547567))) (node (node (lf 15503646855) (lf 10603839518) (lf 15503646855) (lf 15503646855)) (node (lf 128107132035209) (lf 1117010363385823310) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1130538761970434152) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195205) (lf 127557845844072) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 1130537656284774412) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 113038991888536552793096246) (lf 891789696731480076) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745353871) (lf 1116999922186387510) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 9150593962542034059310) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 138003206144036) (lf 17114587295) (lf 17114587295)) (node (lf 141304224653533) (lf 7674584207470803320854) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 19059408908) (lf 7379454321087469649950) (lf 19059408908) (lf 19059408908)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 17181139012) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 1153035864822644772) (lf 3375389) (lf 3375389))) (node (node (lf 15637881001) (lf 774711500119310376) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162629) (lf 138553498501216) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 7674485120582419595272) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3457359) (lf 1071971067906097220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 1144001175226966046) (lf 1630343) (lf 1630343)) (node (lf 134702591025317) (lf 9298077842039919706156) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272279) (lf 1130533258372415502) (lf 15101272279) (lf 15101272279)) (node (lf 140204310192311) (lf 6051207674188580175886) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675923) (lf 918844280247222307) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 141302345441489) (lf 138001997414448) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099197104318) (lf 140747555242006) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 783713201815928862) (lf 303139) (lf 303139)) (node (lf 98531217821735768226848834) (lf 123158187999296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 140754334302278) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 135252279214128) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 9297978760649094119464) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 138001058430984) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017630382) (lf 891813890416492552) (lf 139654017630382) (lf 139654017630382)) (node (lf 3375457) (lf 1153049061244076102) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1153052362060709992) (lf 1138821)) (node (lf 26941189349391) (lf 1116985074618318888) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206733) (lf 140754333794312) (lf 15101206733) (lf 15101206733)) (node (lf 16712114419) (lf 1153035862943596552) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 107213927071788) (lf 1155085) (lf 1155085)) (node (lf 16577405111) (lf 7896017207143898185774) (lf 16577405111) (lf 16577405111)) (node (lf 1826971) (lf 138001058545686) (lf 1826971) (lf 1826971)) (node (lf 136905775325369) (lf 972891878251429902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838659591) (lf 1144026468625399884) (lf 5838659591) (lf 5838659591)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 16846094520) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 891813892295540772) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102788) (lf 7527136360068471586846) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120437257) (lf 963882476215320652) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 138005085618292) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 14497022020) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879528) (lf 9297942734051098345516) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443449493) (lf 1130512367516958732) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 738667309266403340) (lf 2023543) (lf 2023543))) (node (node (lf 43432789794823) (lf 918841538447507508) (lf 43432789794823) (lf 43432789794823)) (node (lf 1116998273120780468) (lf 112161863598126) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523620447) (lf 140754333909014) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 118759605043220) (lf 1024123) (lf 1024123))) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 1144014369366589494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 14496784452) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 8560181053094384680996) (lf 3293449) (lf 3293449))) (node (node (lf 126456052383878) (lf 117658348077086) (lf 126456052383878) (lf 126456052383878)) (node (lf 1044949476249747592) (lf 16643981390) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639757) (lf 1130534364192292972) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342661) (lf 1099008063799459948) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 112163272884259) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 105564659515436) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1130493675953225742) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775538359) (lf 7674737324360576057356) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9597722761) (lf 1144021519950659638) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 1130533259848810532) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445872513900345000124) (lf 936831191234248726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288081174635470870) (lf 92369580261406) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630403) (lf 7896125303430559924288) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1130517868967493702) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 8781695104366632828964) (lf 3490077) (lf 3490077))) (node (node (lf 128104447385737) (lf 9297933724652820332584) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124497688531386380) (lf 139654620758136) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826438291503) (lf 1153003977105915912) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342673) (lf 17181638724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152082650513412) (lf 900812289282998307) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936804533563976614036) (lf 1116987273641574444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 1107970730014720014) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150697582724241866934) (lf 738668408778031118) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 109964249645128) (lf 14161191059) (lf 14161191059)) (node (lf 499765) (lf 109963242962996) (lf 499765) (lf 499765)) (node (lf 9445746397716005191888) (lf 16846094384) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304359002305) (lf 8560226081394077073430) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078370853) (lf 9150368773764572102686) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 9372062987713613070400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 1130531063778312272) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391789) (lf 127550328700976) (lf 3391789) (lf 3391789))) (node (node (lf 59926672416805) (lf 7527172394363048755240) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556239) (lf 1130512367248523272) (lf 61028197556239) (lf 61028197556239)) (node (lf 7852679251) (lf 1062950676256882696) (lf 7852679251) (lf 7852679251)) (node (lf 3490145) (lf 1062968273274765392) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002218) (lf 9298122875837170237480) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 7718232147) (lf 1130484879725854732) (lf 7718232147) (lf 7718232147)) (node (lf 16443662517) (lf 1153049057083326472) (lf 16443662517) (lf 16443662517))) (node (node (lf 5167751181) (lf 13087637548) (lf 5167751181) (lf 5167751181)) (node (lf 16577388695) (lf 7527091332868290822190) (lf 16577388695) (lf 16577388695)) (node (lf 2056395) (lf 936833944711200790) (lf 2056395) (lf 2056395)) (node (lf 136905641238745) (lf 1153049057485979662) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615985488019) (lf 1597518) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 864791189248278582) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 138004548485228) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1062950678135930916) (lf 3293443) (lf 3293443))) (node (node (lf 11745435783) (lf 109961766567966) (lf 11745435783) (lf 11745435783)) (node (lf 119311039013063) (lf 1144026463994495052) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943787) (lf 17181925592) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 936857586492899398) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 134154915823764) (lf 138003205947404) (lf 134154915823764) (lf 134154915823764)) (node (lf 69827109511223) (lf 8560027917512914272268) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9961593105863866925062) (lf 12080144436) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516157) (lf 11677581358) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 138001058660388) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 936830091722784788) (lf 2056435) (lf 2056435))) (node (node (lf 18790662152) (lf 16644595832) (lf 18790662152) (lf 18790662152)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 129752774836292) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 9076689887159191650340) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128485) (lf 9371954882630858309662) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 1144052852273938510) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1130538762238869612) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260743) (lf 936857579513495620) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 918841536971112478) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 7527172396562072010796) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 137998239301646) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 8560226075896518934540) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14026924169) (lf 1008913531800387648) (lf 14026924169) (lf 14026924169)) (node (lf 1466539) (lf 819754093462863924) (lf 1466539) (lf 1466539)) (node (lf 15101321433) (lf 1130538757407031332) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902529118) (lf 936849887629803542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966579351) (lf 7895981169550786134046) (lf 14966579351) (lf 14966579351)) (node (lf 11953832472922519257092) (lf 9371864829330008408128) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577847527) (lf 1130531063107223622) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 1153056755543883812) (lf 3440927) (lf 3440927))) (node (node (lf 3154485291) (lf 95668786282536) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 698136016694919176) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538450182190) (lf 101164196954120) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3342675) (lf 140753461166148) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13490004101) (lf 107213658636328) (lf 13490004101) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 9150548925446248644652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 137998641954836) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 8560027918612425900046) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (node (lf 1024061) (lf 9371864822732938641460) (lf 1024061) (lf 1024061)) (node (lf 827459) (lf 130852286480432) (lf 827459) (lf 827459)) (node (lf 141304224751841) (lf 9076861016248450646038) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414894044026257412) (lf 7379508364282998194206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 13422411848) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608430249) (lf 1130534362313244752) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178801) (lf 140750776483888) (lf 3178801) (lf 3178801))) (node (node (lf 90673421238059478307651596) (lf 109962437656616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 138003205914632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 118756383162376) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 1153049061915164752) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 140753059381352) (lf 155653)) (node (lf 846771849111306380) (lf 8265060171711282511912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 1071941932593037320) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867109) (lf 972886380290555912) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033271307) (lf 878297596391964716) (lf 5033271307) (lf 5033271307)) (node (lf 1396180759832092722) (lf 9371954890327439704108) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 936826793187737614) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925125) (lf 112163272900684) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 12349300804) (lf 876579) (lf 876579)) (node (lf 1157564759124410560) (lf 891802890870849572) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125906229469349) (lf 98966650126366) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9298167929425630068808) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 140754334384208) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375413) (lf 17181638704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 873778601320824964) (lf 3277173) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16040452239) (lf 9371954888128416448552) (lf 16040452239) (lf 16040452239)) (node (lf 16309215443) (lf 85221546786828) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 1152999579327774732) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11610988677) (lf 918841538044854318) (lf 11610988677) (lf 11610988677)) (node (lf 106115288719529) (lf 9150404811357684154414) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (node (lf 141303956054201) (lf 738671707312914452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 918834384776822838) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 138005219573878) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 1044925280483311652) (lf 3449251) (lf 3449251))) (node (node (lf 12282355847) (lf 9150503881753393463326) (lf 12282355847) (lf 12282355847)) (node (lf 128106595147913) (lf 139651667968076) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 1099005862830047336) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 1044949475108126800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 7527091331768779194412) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 1071941932861472780) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 936849886958714892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222795) (lf 1144021519816441908) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 9298122879135705120814) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 936838892849070116) (lf 17114603743) (lf 17114603743)) (node (lf 1711436586065756220) (lf 828752501456273430) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 156134677839884) (lf 1144050657881211000) (lf 156134677839884) (lf 156134677839884)) (node (lf 17248559289) (lf 9372062982216054931510) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 138005084799044) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 8781587017975575740452) (lf 3408153) (lf 3408153))) (node (node (lf 11342749833) (lf 6420241649148895789096) (lf 11342749833) (lf 11342749833)) (node (lf 1053954476615417994) (lf 138552827412566) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 140754334679156) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3457357) (lf 118761215098948) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 8265060173910305767468) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 118757658837006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 9076861010750892507148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1712265) (lf 1144019866924613667) (lf 1712265) (lf 1712265)) (node (lf 9224227824150015983770) (lf 9371765743541136310324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 10402431024) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099734106334) (lf 891795194289618966) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1843359) (lf 6641611579735509680158) (lf 1843359) (lf 1843359)) (node (lf 47834058006599) (lf 1144019866924728384) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892551) (lf 1098987171132375110) (lf 1892551) (lf 1892551)) (node (lf 3195173) (lf 129754720993328) (lf 3195173) (lf 3195173))) (node (node (lf 11745452171) (lf 819747496393097256) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464460) (lf 1130493675550572552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712696983726) (lf 1044909887320358920) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391835) (lf 1044953874094161990) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3195245) (lf 140753998905462) (lf 548871)) (node (lf 8707709974640019669132) (lf 963862685006020648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791060552) (lf 1107970729612066824) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13724918087124272316468) (lf 972891877848776712) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624270987) (lf 900827139401121836) (lf 13624270987) (lf 13624270987)) (node (lf 12416639155) (lf 9298276000423524368428) (lf 12416639155) (lf 12416639155)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 141303956299961) (lf 1044913185855406094) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5838659603) (lf 13691805772) (lf 5838659603) (lf 5838659603)) (node (lf 4362592303) (lf 9298167918430513791028) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 114361558589520) (lf 1925349) (lf 1925349)) (node (lf 1157563659344150720) (lf 1098968476816900132) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125906229436549) (lf 8264961087021922041886) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 139651399532616) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129196200) (lf 138004548747372) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359031) (lf 140753998102576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3277175) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 7527055302971760164908) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564352149) (lf 85221546950668) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 1153003977374351372) (lf 16980549813) (lf 16980549813))) (node (node (lf 918828891447050372) (lf 1144009971319816227) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614280873) (lf 105564793733166) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826911) (lf 1130537656955863062) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812229816) (lf 1062930883168043028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419851410) (lf 1144031966183538774) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 12214452278) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 138001997414468) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 140748494766116) (lf 3178761) (lf 3178761))) (node (node (lf 100067236446342) (lf 1116979577060179998) (lf 100067236446342) (lf 100067236446342)) (node (lf 128107668906121) (lf 1135024762163740750) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788191944845590604) (lf 140753058881640) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227973) (lf 17181638840) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 9297978762848117375020) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 1107970729880502284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113039213249465437307715638) (lf 936825693676273676) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 96217938911371) (lf 1135007169977540662) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 9371954891426951331886) (lf 1548459) (lf 1548459)) (node (lf 1144037465621446814) (lf 1044925283906158628) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527037) (lf 8560027923010472411158) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 7527028273677414498334) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9150485886046581620800) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 17180876868) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 1044953871812460580) (lf 3391773) (lf 3391773))) (node (node (lf 15637749897) (lf 7895981175048344272936) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 139653010145376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 666607516205088776) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 140751447654468) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 878296496611885096) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384969) (lf 1071941932995690510) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363734) (lf 828744804337893390) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3422740499) (lf 918844288233209928) (lf 3422740499) (lf 3422740499)) (node (lf 532541) (lf 9371810779537410097204) (lf 532541) (lf 532541)) (node (lf 15101272273) (lf 114359611818032) (lf 15101272273) (lf 15101272273)) (node (lf 9408965512754617893054) (lf 7674737329858134196246) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 7895990176750040891422) (lf 352291) (lf 352291)) (node (lf 98530627489893313900199942) (lf 136352327729216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 118761215713360) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326245) (lf 17181376560) (lf 3326245) (lf 3326245))) (node (node (lf 26941055131661) (lf 7896071247040891846696) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784527) (lf 85221278515208) (lf 52232238784527) (lf 52232238784527)) (node (lf 1144045712696983726) (lf 936849886690279432) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408225) (lf 9076861042636729712710) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1153056760107286632) (lf 1204357)) (node (lf 61026184060943) (lf 1144006672785195048) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 698136016963354636) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320629) (lf 1044953869933412360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3020005387) (lf 963877534184423468) (lf 3020005387) (lf 3020005387)) (node (lf 135802102669463) (lf 8264952088618760306734) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 85222218039318) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 1153035863346249742) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 117660831105102) (lf 5838921751) (lf 5838921751)) (node (lf 4228309023) (lf 139650057355316) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 127555698122856) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 936849888569327652) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682362613892) (lf 105563719991326) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259970569) (lf 13690847308) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 135254427000950) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 127555697705028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381430824) (lf 9371729710346070769708) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134155184308434) (lf 936833944040112140) (lf 134155184308434) (lf 134155184308434)) (node (lf 69827109511283) (lf 7305649320498383061004) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 43433863536647) (lf 107214463942708) (lf 43433863536647) (lf 43433863536647)) (node (lf 1116994424628740264) (lf 9298077843139431333934) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510338079) (lf 90170355744804) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 1062950677062189076) (lf 1040507) (lf 1040507))) (node (node (lf 1543675913) (lf 1117015865977405536) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047702576) (lf 8265105215404137693238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 16846094404) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 8707755005684329529380) (lf 3326217) (lf 3326217))) (node (node (lf 126456052433030) (lf 9371909846634584522782) (lf 126456052433030) (lf 126456052433030)) (node (lf 1044953874296258696) (lf 16912449614) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127639725) (lf 1099008061853302892) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162439) (lf 1108015263054217324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 1597475) (lf 4764852231) (lf 4764852231)) (node (lf 11363464594523139899412) (lf 9150449846254446313516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 85221681004558) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672231) (lf 8560181039900245147660) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171597) (lf 900827140743299136) (lf 1171597) (lf 1171597)) (node (lf 1564843) (lf 9372062977818008420398) (lf 1564843) (lf 1564843)) (node (lf 23623114846) (lf 1071946881670430756) (lf 23623114846) (lf 23623114846)) (node (lf 9445872513899808129212) (lf 118757322522646) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1288081174635470862) (lf 9297915704756752678942) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 118760544624710) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 9076843009546522525732) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160329) (lf 7379481348182792060968) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 139654889193596) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029808201775) (lf 828752500516749320) (lf 61029808201775) (lf 61029808201775)) (node (lf 3162451) (lf 140753058463812) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11342520455) (lf 900827139132686376) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424759972) (lf 1135001672419491884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 85222083657748) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372063017957162926262) (lf 7305649321597894688782) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013723795) (lf 963880277192015907) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 918833285265195060) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 127553751547952) (lf 843877) (lf 843877)) (node (lf 141304358969569) (lf 1153035863883120662) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274414894044227608610) (lf 9371729702649489375262) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 9372081002112122585152) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757367775272) (lf 1062963871671484496) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457325) (lf 17180426288) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416781) (lf 900812289685913640) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197523471) (lf 936833943771676680) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896979) (lf 140749837500424) (lf 7986896979) (lf 7986896979)) (node (lf 3514795) (lf 1071975472529522768) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 9371909852132142661672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470512451469747699730) (lf 698140415009931276) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 9076861008551869251592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887797121270128132100) (lf 1135014320024813612) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 819750794927980590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1130517865746268182) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 9076861011850404134926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118208171532435) (lf 136352529055822) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 8265006136212335362102) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 130854233006190) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 140749837729828) (lf 3318163) (lf 3318163))) (node (node (lf 15503581353) (lf 9371846796239801221150) (lf 15503581353) (lf 15503581353)) (node (lf 128107132035271) (lf 117661435084876) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 1062977065811017832) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 118760544862278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 7717953587) (lf 7896017206044386557996) (lf 7717953587) (lf 7717953587)) (node (lf 134155184259220) (lf 1044920335097200652) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440279127) (lf 8781388846397831544844) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 9961593105864873598986) (lf 13087703092) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 499763) (lf 1135002771931119662) (lf 499763) (lf 499763)) (node (lf 8523604047) (lf 90170355908644) (lf 8523604047) (lf 8523604047)) (node (lf 2056427) (lf 7674737328758622568468) (lf 2056427) (lf 2056427))) (node (node (lf 18790645768) (lf 16912449603) (lf 18790645768) (lf 18790645768)) (node (lf 175926223011888) (lf 9371954895824997842998) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 138004547862596) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 1153030367264423972) (lf 3162383) (lf 3162383))) (node (node (lf 57727112224777) (lf 136350046027806) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 123159664394326) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 1099009161364930670) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293511) (lf 118760543928388) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 86866653634590) (lf 1122439) (lf 1122439)) (node (lf 101716973740181) (lf 900814488709169196) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 1153035863212032012) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1712271) (lf 12885450816) (lf 1712271) (lf 1712271)) (node (lf 1466523) (lf 7896026217641687826484) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 140748495478820) (lf 141302345490641) (lf 141302345490641)) (node (lf 14093884496544902398014) (lf 118759605059606) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966579343) (lf 8264916051025648255006) (lf 14966579343) (lf 14966579343)) (node (lf 97926681079912863791333380) (lf 963875879145553984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1062958374113345606) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 12348588080) (lf 3473695) (lf 3473695))) (node (node (lf 90068884478223274941366282) (lf 9371729708147047514152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472298815690) (lf 698139315229851656) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503516619794991923246) (lf 74771354484744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359063) (lf 972891882009526342) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490266249) (lf 1008913530189774888) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424645268) (lf 9298122878036193493036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930377) (lf 891797948303196180) (lf 136904298930377) (lf 136904298930377)) (node (lf 206716307161204) (lf 8781388847497343172622) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 172051) (lf 13423370312) (lf 172051) (lf 172051)) (node (lf 12953559221) (lf 963869282075787316) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 138004682096688) (lf 827427) (lf 827427)) (node (lf 141304224751809) (lf 1153051257046138902) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413531813) (lf 7527082316872943042590) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 117661166649416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 1130537660848177232) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 118761215098928) (lf 3211569) (lf 3211569))) (node (node (lf 90673421238057828838834188) (lf 9150485872852442087464) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1044920334828765192) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1044909887320522760) (lf 16309182643) (lf 16309182643)) (node (lf 3260771) (lf 9076861048134287851600) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 1108015265201700972) (lf 286725)) (node (lf 1062952877763674276) (lf 112161460944936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632502292552) (lf 1130534357481406472) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727597867061) (lf 8560181037701221892104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9597722763) (lf 878300894926897196) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503578646) (lf 136350985551916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 1062934734143586324) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 1071957875914293262) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966046916740) (lf 963882483530252364) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091053) (lf 9371909858729212428340) (lf 16980091053) (lf 16980091053)) (node (lf 942115) (lf 16845832260) (lf 942115) (lf 942115)) (node (lf 9482770506747171569856) (lf 936838887815643172) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517413499013) (lf 9150395795362336374814) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 9371954905720602493000) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425576) (lf 127557845606504) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391797) (lf 140753058463792) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 136350717116456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 137998104920076) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 666609713886167052) (lf 16712114357) (lf 16712114357))) (node (node (lf 13758472325) (lf 11677491246) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184567) (lf 9297978763947629002798) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810637) (lf 1062934734277804054) (lf 1810637) (lf 1810637)) (node (lf 136904835801273) (lf 7305649324896429572116) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782145159) (lf 1117010368419266646) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 17181376667) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 1071946878650187812) (lf 3482023) (lf 3482023))) (node (node (lf 15503646895) (lf 9298077834343338311710) (lf 15503646895) (lf 15503646895)) (node (lf 128107668971721) (lf 9372081008709192351820) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429645) (lf 1130537662458789992) (lf 68726792429645) (lf 68726792429645)) (node (lf 3547567) (lf 1062963873617641552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 819749695416352812) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 65427854778423) (lf 1062950676525318156) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10671480967) (lf 963877534855512118) (lf 10671480967) (lf 10671480967)) (node (lf 11585104751533025017898) (lf 9371909855430677545006) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587351) (lf 1130517866685792292) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065690684) (lf 738672806824542230) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 19059081228) (lf 1144052852273938499) (lf 19059081228) (lf 19059081228)) (node (lf 1153027620231151800) (lf 9372080996614564446262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 135250333057092) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 9002947946860493013028) (lf 3424537) (lf 3424537))) (node (node (lf 15637749925) (lf 7379472340983537303592) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 140754334695542) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359055) (lf 1044949469739221060) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 1134993975838007326) (lf 1237127) (lf 1237127)) (node (lf 134702859493557) (lf 112161729380396) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 1044920335231418382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 1153051256375050252) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114358739894408) (lf 1144019866924638272) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548349) (lf 7527136372163099492404) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 16844881968) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099734106302) (lf 936831191234412566) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843393) (lf 6715398556030482104350) (lf 1843393) (lf 1843393)) (node (lf 56630687948871) (lf 117660629778496) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1107994370387132486) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 130854232637488) (lf 3227941) (lf 3227941))) (node (node (lf 15772016811) (lf 8264961092519480180776) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472298815628) (lf 85221278351368) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 131407344877742) (lf 140746615554056) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539291) (lf 1071975471858434118) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 9076861061328427384936) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 1008898681950814248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556937) (lf 1130538755527983112) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936103172250566708) (lf 8560226073697495678984) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624500363) (lf 918828887084204067) (lf 13624500363) (lf 13624500363)) (node (lf 12819308727) (lf 9372080991117006307372) (lf 12819308727) (lf 12819308727)) (node (lf 1827019) (lf 85222217875478) (lf 1827019) (lf 1827019)) (node (lf 136905775456473) (lf 140747018371086) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691241495) (lf 1117004870861127756) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 9371954894725486215220) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 138002669437008) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 140748494602276) (lf 3162371) (lf 3162371))) (node (node (lf 810742502202318980) (lf 100066161770526) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 9298276015816687157320) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020815994978472) (lf 130856380489838) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408183) (lf 108863999754308) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3309943) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 783720898397323308) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482329) (lf 137998105083916) (lf 16443482329) (lf 16443482329)) (node (lf 16443547829) (lf 738667307924226060) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171471) (lf 1144021519413788718) (lf 1171471) (lf 1171471)) (node (lf 136902151184553) (lf 109962840309806) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510338135) (lf 1130538756467507222) (lf 6510338135) (lf 6510338135)) (node (lf 9187586568371679461560) (lf 140747420860436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 963870385950048390) (lf 15033172003) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 1116992771199713334) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 114359611818052) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 126456052433064) (lf 1144001175227056158) (lf 126456052433064) (lf 126456052433064)) (node (lf 1044953874766045382) (lf 1144031961552699470) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13429788191944845590572) (lf 140754334580840) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260741) (lf 1062977067757174888) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 1089971177462849682) (lf 9371765739143089799212) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12618104422856248573974) (lf 698140415144149006) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204444672243) (lf 118756651597836) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 96217938911367) (lf 1135014320695902262) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548443) (lf 136351119769646) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130531060825522212) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 1153011674626949142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1288063580368977934) (lf 756691604051656734) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 614467) (lf 9371846814931498893376) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 17181925444) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 1071975469576732708) (lf 3440925) (lf 3440925))) (node (node (lf 101716168319113) (lf 8264916056523206393896) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 9372063005305799114848) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 7305577260705321746440) (lf 69826438324303) (lf 69826438324303)) (node (lf 3211601) (lf 127557845188676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2751537159) (lf 783718697226534947) (lf 2751537159) (lf 2751537159)) (node (lf 103915996881045) (lf 963864884029276204) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885015) (lf 1130534357884059662) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968363702) (lf 1153003977508569102) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10134659219) (lf 109956397858851) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 7527172400960118521908) (lf 8389140541) (lf 8389140541)) (node (lf 17248821465) (lf 138002668585008) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002361) (lf 8560181045397803286550) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 417827) (lf 8264925058224903012382) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 138551351017536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004648) (lf 138003206504528) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457321) (lf 108856349327408) (lf 3457321) (lf 3457321))) (node (node (lf 59926403964941) (lf 105564391079976) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 137997836648456) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 118759604944904) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 1153052359779008582) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 9076870070726705397868) (lf 1597573)) (node (lf 61026049810447) (lf 8265105207707556298792) (lf 61026049810447) (lf 61026049810447)) (node (lf 123159329734856) (lf 1130481581190922252) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549875) (lf 1062968268442927112) (lf 16980549875) (lf 16980549875))) (node (node (lf 5167489035) (lf 1008913530458210348) (lf 5167489035) (lf 5167489035)) (node (lf 12282388631) (lf 98967723868206) (lf 12282388631) (lf 12282388631)) (node (lf 2056403) (lf 137998776172566) (lf 2056403) (lf 2056403)) (node (lf 141303956283609) (lf 1071975468100337678) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 47830836371475) (lf 123158389325902) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341879) (lf 9372080995515052818484) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 138004280049768) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 118759605174308) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682631049348) (lf 7896107270340352737310) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874249) (lf 1117004865827618892) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 138005219836022) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 129754720993348) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381414440) (lf 7084360466799689891884) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 120960776290452) (lf 1130517865075179532) (lf 120960776290452) (lf 120960776290452)) (node (lf 69827109511271) (lf 7674584201973245181964) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 43433863667727) (lf 1008913530995081268) (lf 43433863667727) (lf 43433863667727)) (node (lf 1116998273120780456) (lf 9371864819434403758126) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6376054863) (lf 137999715532836) (lf 6376054863) (lf 6376054863)) (node (lf 2072827) (lf 140749837598740) (lf 2072827) (lf 2072827))) (node (node (lf 153933104447496) (lf 16643981347) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028284) (lf 117659958689846) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 127553751547972) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 8781541981979301953572) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 17046683726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307900154029) (lf 1130537662727225452) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211591) (lf 140753327554668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 878296495940796446) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950764785684) (lf 9298023798844391161900) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 101165472792590) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672215) (lf 1153030365653811212) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14026924173) (lf 918841539252813888) (lf 14026924173) (lf 14026924173)) (node (lf 1564827) (lf 9372080992216517935150) (lf 1564827) (lf 1564827)) (node (lf 193520556818512) (lf 1130534359360454692) (lf 193520556818512) (lf 193520556818512)) (node (lf 9335178535360133824700) (lf 140747555078166) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 9371702681051725103134) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1728707) (lf 9150503900445091135552) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 138003206422598) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 1153049058962374692) (lf 3359007) (lf 3359007))) (node (node (lf 1044936279962452104) (lf 7527055300772736909352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 698134917183275016) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 7674584199774221926408) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277139) (lf 1108015258624950340) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13490004103) (lf 918841537642201128) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272265) (lf 138001058529300) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 7674584203072756809742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 963880284506996808) (lf 14161207443) (lf 14161207443)) (node (lf 499757) (lf 8265060178308352278580) (lf 499757) (lf 499757)) (node (lf 876645) (lf 129752774836272) (lf 876645) (lf 876645)) (node (lf 141304358969537) (lf 140751985098774) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274378863047984037892) (lf 6715425577628246376478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 918844280381472840) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757233557544) (lf 1130533262801600592) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3359023) (lf 936857579513495600) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 7896107275837910876200) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 1130517864806744072) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 891787497708224520) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 140751985573968) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (node (lf 1761491) (lf 1130485979237498892) (lf 1761491) (lf 1761491)) (node (lf 16980582645) (lf 1153051256106614792) (lf 16980582645) (lf 16980582645))) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 11610988683) (lf 11610988683)) (node (lf 106115288719541) (lf 7896026214343152943150) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 118757658902550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641107641) (lf 1153052356020912142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118209782145171) (lf 138551552344142) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 1089999768121016514) (lf 138004682702958) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326211) (lf 891802890871013412) (lf 3326211) (lf 3326211))) (node (node (lf 12282306695) (lf 918821190637289502) (lf 12282306695) (lf 12282306695)) (node (lf 114912455614601) (lf 123158993305676) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 1044943977549987910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 7717969971) (lf 8264952087519248678956) (lf 7717969971) (lf 7717969971)) (node (lf 134155184308372) (lf 1130531059214909452) (lf 134155184308372) (lf 134155184308372)) (node (lf 66528440148023) (lf 9076536751577721241612) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961593105864873598982) (lf 1135006070465912884) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1007677) (lf 1144009971320078382) (lf 1007677) (lf 1007677)) (node (lf 6375989279) (lf 137999715696676) (lf 6375989279) (lf 6375989279)) (node (lf 2072701) (lf 140751985082388) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 16913031292) (lf 1302683) (lf 1302683)) (node (lf 17248559295) (lf 136351656640566) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 130852286480452) (lf 15906676901) (lf 15906676901)) (node (lf 3211535) (lf 972891879727824932) (lf 3211535) (lf 3211535))) (node (node (lf 57727649128457) (lf 138549069316126) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 9150593984532266614870) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1108016360619688046) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342663) (lf 1044943972181000260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 107212987547678) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 109962706092076) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130512367651176462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 1062968268711362572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1155209) (lf 13087801408) (lf 1155209) (lf 1155209)) (node (lf 2056371) (lf 8264961099116549947444) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 140754334023716) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544365527102) (lf 1044936278686892054) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841503) (lf 94568603549726) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 12885540928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958119) (lf 1130533262130511942) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 108863999754288) (lf 3490079) (lf 3490079))) (node (node (lf 11745468587) (lf 98967321215016) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769868) (lf 1130484879457419272) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773485231) (lf 891787497708060680) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424599) (lf 8560226107782356140102) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900812293645844612) (lf 11274616867) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 936833944576983060) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 206716307161192) (lf 9002749776382260445198) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 172037) (lf 1117002671837872200) (lf 172037) (lf 172037)) (node (lf 12953559213) (lf 12080234548) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 135250333057072) (lf 876647) (lf 876647)) (node (lf 141304224555201) (lf 1153052356557783062) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 95119098552453) (lf 810734799580200990) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 9371909869724328706120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 1107999867945271376) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 1044949469739221040) (lf 3244337) (lf 3244337))) (node (node (lf 130303739125925) (lf 9298059825442386935848) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 1130531058946473992) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 1062924286098440200) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309923) (lf 1153051260938453072) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p35819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ec8aa80730e6a1e643df913722b63b2a7a1cf470a623c82417cf430a5a3c8240dcf412176206a3fdc8390ff614223d8c551069a44dc22387bd0c9a1fa4417471d8e3a1ec28bbc81f105320dc41450bb9e7e457c79781b71e2a01441a68559217606cc76582931e9244dc3db88390f560d348aa9112a2eb007c056516b8aae45aa8b9c5930b8945c678a81cb22df0a4c0d9516d8b26179a40dcf41103645968b28f1490373d042ac881b22d714dc78a81cb0b0d459e22c90a890373d048b3881aa2d30d2c017835ea2cf457c79f51658d463d2a8b1c74d0eb145860f382e4a207440c3d5515f8aae0d4c1d0837c90373d0c7a08f2f10363cfa8aec5592175206e028915500e61cd43cc87bf069a206c7a491371d9615648add0bb1e29444e1af8f20903701448aa80730e6a1e6440d87bf0d1e444c1498f14a22715640da82111e96444c8ad854f1e8a1b8482c515b869a0dc422086710db21b847a285db8b22176a8acc1990bd1444e1a68673222611047a2854f06e1455e10880d0a2ab00bc790515389de11fa8a4d14908fd45461af914fa0da1eda8a6c6a51e95452e24783dca29313bc7a5445188a6114424f51478ae645168788800a2870d2c298835e88cf19bc2ef851e88cb11942468466a28301ac845513f883e118a89ec3830ae644ee2938f20a27300b40148e36a26f15442238370a26b1fa4399513380b601fa898c5390d36162a897c5390d3a162a896c0530106003a3a0c82b0e8144ae22b837ea25300540088128a24f004409551258bee1a1c339437986a60de2835c06506f909f60c1810504f309f41658278826301ac835412d8262006c09651238cb242da890c045031d172e07781068b8f172c28685c68eeb20743ba511f8a9615ca88ec0ef0255446e5c98111133d44663cc880882ef05ac01981f702ed1c1e2fb91128ceb1ae435b87068ce319c428a8674a22f158c0da51158642420a426c287109a1e464198790a227156c370866ea22310842ff482190722082887c1e1004943f602890fc86df0d341b74825902e2092886c24305c9442e16782e1040944262af851ea20f07242af805d0361441603987658eca440e41c872ea20320143bfc82b0efd43fe87887cca1fb0d341b780730f6a20dc39650fb872e0e2c5f950f98aa6161a41ec30d06691b063608723907a1c8c87bc7ed09a943d6186833690830bb419b4831908219f4392c72510610d761a5835ca1e70d341b550f1906e1ed2877c48b093a0f7a876c16b02ed1b0e35986c2a1d7154c2c250e98696149c1c8835ca1cf1cec3b350e58c5a1b4a871c4cb065e1baa869d0d309a9438625383dea1bf1ae4263866b0dd1437618a810f02a5436e18c80b702a942be18690aea1b318a430b851ea1af0be42d586c6a1ab135c869c33921a31fcc3fa87a28dab1ae419184c50df21ba42ad8301094a1b542c990c6a19f131435c86f9219b0c8c37550cb8fbe1d6a864c4ab0da9431e35b86d30daa17dc29e851e839f01042a0826b039e065238ac00f0e2a1c4a1c0c0690701431635c864f0dd212342ff50c389ae1b7c860c8470fd51d1e419874687030d4c22e8561070142fe19686eca17b14ec0e38588a1770a440e581b2a17314a40bb476d86a61db285bc3290dcd42d629c8586a167092c17250b18c4e1aba857c2ef067142b622b8380a157007c09550a981de04ba376c6b90dd9429e20f849e904f077c1024813906e204a38ec71d104d42966378c6d093d428e3f487b0a14320e43b2509f84a20aca84ec39d2137155c84c476d88ae0e6c1bf40f181e20b92390c7210ed902460a1809086f70d4c1bd509986a60df2845c353211542160d985590aca0ed23abd0850ead425e2e6822687f30fe484ac7270eb9424e29f85c48d831acc36050918b26178a847ced7068a3b42846c6b9036a157c2b186eca11715941be50898ac606ca843c0ef0251421642487eaa107077c1135081894e10da83fc353070141f683384d6a0f70d4c2b28380a0f315940da50778946103c1ef5075883e10f2839c7ad0e7720ac39d5071973e1bc45d147c790921f1a407c82b101d41be35b86d4a0db20e43d5506b8aca06ca006c00d000214b42d8835d20d3203c41587ac8fbb21243ee47cb8e9a1fb2393c7270f951dce41f8772a0cf40bc3f647e18fea1f823efc7250fbd41963d887e90ed5418e25583e4a0c30bfc82546e78d721b9a82fc7ab1072200a82ec5930b85416e3c488331081163e2aa85848b1b1634285858ea0b3145428c85e2a0af142c28685e2a0ab0cf442150538126168482550518ab619ba827c105087d4136423883aa08f0bcc823504b83be082a824c6b7060e16fc36b46c58d661b12823c6b30c0e1b12822c30b0bd5410e3d28336a0831e743a6c83f0e9940fe3d28334a07b05f41818204a0771e743c3c83f0f0d40e61aa8357093d40de12d87f8a06b03ec3008438a067090c3fcc1df06060b923d2d02f0f3917ae11d82868bd317a428985ea8e571cac3d247118e221fe4284477790921dda818c41f087140be41f883ca05b1e6c815c8490ead40a6427875f8fea1d7a423c849108d409e049820aa04b0c0c10349ad86721d4e42388490f351ca625884b513590cf6394875286770cf415d833aa0470bb40a45021877e0f7280fcba108022eca80ec30b0675406e2cf82e1093d) (ReplayFast.packedGroup 6 0xb1a3e1c83f0f851f5642487d48f1b21243c64719902e1c623ecc81710591f4641587d08e7320e439c4783906e1e0a387c8370e1d14263ff85088faf1ff428444818fce12023eac7e309011e5e3f28480883b1f6c20e47838faa10723b8c7d908391c663eb841c858f1e5c16342418f0609020eec77103b9003e38c800e8e2f1c5c007470f8e1e003a38dc71b001d1c7e38f800ea19314642e150bd80aa4602835c35320d5422635d911082ef14bc0bb50798d6e4322824c4bf21b53d2e35c90cc8edb01a43b64f498ab242f207cc14101f117fe35d85fe8dcb1ae437246e98d721ba2375c6b90dd50f161aa83c48b3f1af42cf46d38d6e1b4a368c6b70da11b3e35b86ce86ff0d4c1bf4161827e058236bc6b70dad3d1e17d86c49e8b019c8444f3f80ce4572797c32921bd3c8635c90e29cef01ac83c425d89564122107c20f1e5e097402a8e769e2b009428b81b09e0f04b406581ac9d9708942f4436b8a960d348a3836a998f107c22f420f88a2331c1078f149d531cf43d44e77a34639da71bc0c3004913de27b85dc841f07247a1420984120b341074cc788a2017479f8cc7198a0972663c4511e7e017476580571e5e33162b283a32131206629385708e27020c05d42678aba426212ec25d1e5e46941338f3e852b164c2e0426784ce46a478a82951d523c8401c913b1e5e0d348a891a084cf097479791a504ce3c1a282d14f06dd099e76591991d523c5407591a90cf20974797854b069a11446638cc52342459c0e487b70f7a3d2441c87e90cf61c4c40c8f4b1e8e0d1415c8f2104ce00e41118f4501b2037c73b8e37225a0fd410a85050bb946668d48f150cf211440e4916723323d22819c325206546a612e8f2f235246961c38f208447072402e91070abe087c11191a4a34f03bc8d351a984ba3cbc2a58f1523421ef43f4880704ba44ec2b651a188a2459c7a481c900ba0974797854b069a0dc489b84411d960a440d981ad0abe46847a2513ba27609728b3c05d03921ed214ac45104ba016c2198f470cf63d2414a9166a34f0a6c09751a583660a3614682e4a347036422850ad8ab642b28d0c211025a05340658e7723020fd43dc8741017d422614d9088a32b45142b85187877242628b8c211025a053405f516f8526454e2b181aea29b1a948a9435f8696149c1af5149a0820cca892c56305264492228c4511e0d44f61a5835ea15b1b843364dd780ce0a6c88b4453894213ca228cf3f08a2453478a44519bae097422883951e4111462298f3f1bae44f4754845108ae461a228cdd71e7e1144229913d1d523c54856802b04ba06fc09a8ecb229245c47a4807322de1cd28b8c0690ac245c414a8341056a04bc89280f504f545be3cc880922dd45561498130a27b114c79f84511bae09740df8f15232a115422b8f491d961524027919913fa455489e519984ba19ec7a38f4b04da0d1415c5195a336114a8b7c25d037e46528aad1a11e4142b60278ecb1e870a4409847338a4e151c2b844539e7e375c12e81bf1e5e0e3c8568f150d261a7c7a48f472272201c3f4873308a619e4028825d071e06fc7a18f212342447a89cc5250cf6447a856cf2f1bae01448aa47b58ac645ba3d5c5930dc2178a228c25d0ace075c8a6845088a746947544451a3323b2c033845106a61594856445184ba159c0eb91991d96375c79783b300a209741c7854b069a0a4403391a308820dc43da88370e5a469475480ef08a601446638cc50862114481c87ab004e44e40448024a34b014412e838f037e00ac03951a388fe0594096519984ba375c0df804f233201ac2b2909907063c84293919b08aa3d242a48571234300bc12e81bf233f201c8cec7e90e6601ca8cdc06b20f546666eb804f22ab09742b383b32292455412e8f2f0a960d341c7844106e21ed441b872d232f06fc03947ab84ba152c1a6838f229211043d58370a32b09747908527070615242b8518b8d92170288cc735223215c28b2d1190e6944ae034912a885b10b424f4f418aae0df61a9837c84bb3d048b2855706a609741c1918aa327129c21c437d87060df28c5c06b06f9430e25990c2901b20e440651659e8245948c55191839a01fa8c6c5310c19462e797918b1e291cf641b873c902b20ac40a518b9e82462c0ea918ca31f07d429683d122b5463612e83830b1a3d028c5cdd704ba0e247905189842208ca8c3c1351d95444e01f807e8f2b0564095443f90921e54163425d887e01ac21f805d1e82097421f42658bee19b212ecdd71e7e018c73b80671d963c540e585591e5e012c8aa86a7026a3aa412e834d05263d243d5913684bb0d346638cc5056a0adc0d7825d04ca0c84172821f1e8a46043d5c7b710721eac88951858bce146433951838a6e45ca889cf43222546062a783f506dd13ee28c85e6887f13ec6eb8f41087e45fe1a98557074a0df221fcf4122ca45fa21dc43b090a10fa8bfcf2f09f6375c7a08f1522fe4574765517fa2fe0eb479f517f80ae07541a6807f004e3c842ac81b30b160a4c2908f4922a244da8bec36f22f702ec3a087b8a2f31254247845e9e8710cc7a15171852a0ada8b5c26504ba0b928adc5910b6144ae2ab8353074244aa40dc517004913ee7a0881b22ca13ec0db8521217715642c344fba2ca13ea417c64f0a3d13ee417916b0ab23cbc8b88f4900a2)) (q (ReplayFast.packedGroup 6 0x3c961f580550a960dbc3db906d010621243668f269cff037c27e85250a4e3ca42198e7e9e13083c1f580550706152c1b787b90e82037c7848e3901061b3405d8f4f0422441a71ac20f0a0a0e0c1118e351e4a01541f58f1301be38ea79ac31f068d3c4e01a83cd1d913c1626a87970fd93b2620487cf0f9a41b4878901a9c6b01541f5854b06de1ee43e8840901be4392366c055217a08548bd46c1848609ca1f6c5630361088e02e85050706083c8d183a31d923cc46608cc30a4e3c4c8b380df1e7638d42a48083109200d41e687ad20da1cec3e88803013a3c1478f8409081a15b42b88f3507da3cdc33d822f04463ce436083410d9a2dba789c50523460e8c78951a38a0a3d341d74ec784964222389cec71c66014c38940bf83ce147a05ec0bf001202f279bd07b1e6d4686401856ca2e30a448b881aca333144c2e04f4d80ba41ea798cf4d1e660eb47984f4d87460e947a6518181be388a8a7c627086945360858714a1af1024866c817109141ce83683589e3f14b4041803503ea0274839835c96431cf45904f17899e05a2788d05721f13c362a98ea58a6e161a73fd06d00aa0d347528e3301d6020c73f87149e070f2c8744ec99e460e8c78f4ec58a72155434285869d530ca41724e7f909200c47524e7da0b219da717c5230ad938a602d911c9693157483f48ef80fa1412439c4a1086d15de25183dc8a0b083c477857700ba0dec2828e6b1cea015c439807f004e00f401f8e731c460f345a48e7b0ab238bc8988e711cfe459c2988e8106c2453c3f34b4980ae451c2238e810f6a39c2439c1c91ce1141602e837b041e141443983eb1cfa3cc2439c20f11de15dc02e837b0a0a073403f8027007a15640d8821110e600fc4fa8e291c5e3aa4353858b08fe14dc0b3820914ba08bc5a44ea980a608441078f111c62439404180bb1d520d6a717c559039a3c5c897843a9c53014c7818e2f1e12020c1e6913101763c3439f853120da0d82439cec91d8e38a41f5805501060f3441cd0d70175141602e837b0aee23bc1078ec500a620e403f8027007a00fc43983eb0a0a43348a68f570a960dbc3dc90f10fa2200420584cf08fe19e434f856d0a4a149c79450cd9e463d342a5836f0f6e3a9e836835e8a0b3c6471885051e2123d67858f030a0a38ba439c0531e663c7c71a8ea7069621241e6808301d61ea43d6873d0e1e1cec47a8873013a044405c82291e0920e610788ef0aee3b14029805d06f606dc0e48f1307d6037c78b8f190a9620e41b786792199457608180f8909300d44244ec580ba0dec762807f007a3b32762c1c91d892c8608580b8932f26244cb810f1641262608a81111311433623f87b9099e43328a8c9f70222252a2bbc577041e01741bd915d039a4544353858ca2bb01741bd883e8e2f1c5c05d483f907e083a2bbc577041d0dce0888372a2a33c4c1c28f1084cb155434282648e2f1d0438b5147806a152c424914f06e144ee21b912d892a0f7a282c0351092152c2824ecd9c523b347648ec70a960fac02a80350a0a212240bc7d10f5915de40b805f0ffe3c8c1c88f4c8aeb15dc27a8574a17320042b64f3787de0fac79b4f2b80be0dea751c4cb02c138fe1e0809091e33304661849e91df083c02d90b9002a009c01e88ef11e204ac0a6912d1d4638fc7955137a0da0d6a795cf3f1ce138fe1f580551e8a15640d88211017e1cfc3a0906d0f720dbc27a85511e5638fc888c3cd06b9435e39f874120da1ee480dc35d09ea0dba751d12d2172016c47888ef0ffe00f4013820f1cea38d478f8083079a3c142ac835b0f5a1cec04e81f51e6a14dc2c448f180b623bc3ff820f102e406c1078f3d070a3cb2477d0b9002a016c1079111025e23bc1488e7107d63c4a477c20f217200f486b802711de39ec7118e73079a21243d687d1081123be02d90b9002a04bc888820f007a435c01f802711de23c41488f131c623c447518f1900aa020c42480fd0e1e1ea286bc05b21ad44b603c90b8a223016c1bd505fa0be2062872cf11079a38c286bc37b107f20fc86b50b980b6464402d807f00b60dec10781b72172037c0e48e711e323c4c02a854b07d620e41b786790f721f4478b840b099e11fa871c8190a4e00e486fc80321b741b489e50b980b60dec10781c92171435e79983911e3d433e2a5836ea19b1f44205437f8aba0dfa85ccf1907163c4a827c54b06de43fc205501b89de3c1e350847e9cfb39f423f86a11e7939f62778f3c90930f34874483f87160e1479248398a9615d4400880521e21f441b7840900aa388c1e68e72906f15fc347869b0bfe147a419d059215920b62a9909090570fac1f48e7c903b157c0d848179e620e1479147ff8aae0dfa233c55b08cd1ff60338f068feb016484c47b180ae1ec23f9c6bd20351fa603391a68fcf0d3489b47e582d642e23f1c6b321ad1f6e35b90e48dab1b5486747a7894e413a0bac16b02e905ee0b5817a82f305ac0bc435986960d621adc34b06b50d861a5836086e30d341b846dd8d6a1b7236dc6b50db50db61a6836c86e70d341b946c78d661b1a36fc6b50dbd1d863d387608eab1e9c3aa47998fea1fca3a4c7f50e911c7e3cc871e8e6b1e6439a47718fd21dc238dc7e90e351ef63f487bc8f8b20743e247c1903a1f023b7c81d0edd1e2641987888f2f20fc3cb42c7907e) (ReplayFast.packedGroup 6 0x38ee29d8e398082064a6ddc53922fd0206040872f20da3cc48df8f2681033cc46dd808122e138768828f248103020471d8e391c393ca603188388f2b01843ca408181023c9e7ac8f271f693bee07981069ccb00b488291b2810338ec70e80811fda01448078f292351020674e808101aa39921bec04f00e5020680780810aba3a74032837d1c76387401681711f6a3ca47c491b303ae1dac41c9135052201cc0278efaa30314a42b8517f8aa61a542c35019898a1ba2798ce9d01020e0c7eb8f311fd93f5e03282669f6b020474e881d80c6207227dc51509f53b2622b907e9d3b38ec70e91b1201e3ed479f8efb1d9246c48078fb51f1238ec70e90071eb206e474e8fd6a00f011c8bf4e9da362403c7da81cb230238ec70e8e9d009a40643b5913500e60e0c2c686a7200d406604091b1201e3ed48dd90190a66460471d8e1d1d3a3e240268f251cca465486b51bf9fae14d41f351bd808a039a8ddc53903961a7487c51b9838e06528dbc067052206ca8dac0470a8209c40ca51b19c7638747eb802f0102157c8d88fed00d60df42938e9d009a3e240df90d6a3633f5c71d8e1d071e3e240df8e9d009a46c28d9c5291e4946c601791af8a4e435a86dd0db0e5d46b63ce8336a3571dfc11951a98a960e3c01685292349468e2cd81e8a03714a42a38e731e49405e0148f4d809a01ca040cf4d01013ff60e18f428103468c80d8e65202e020480785471e5238ec70e91a9009a3a7406e8ffd10563f5a8d4d1a31c76387480d8e6500523ca403951a784d606527a6d135100e468c80b8081201e151c7948f4ca34b446403951a38102403c71d91a31c39406e040900f1c76387480d91a3872a3f5a8b8cf291c7601cc70e501b9b763ca471d8e1d01aa3a740268073202e020480785471e5244d44038f4d90323f5a793c1c31f6936ee71d8dbb1c393b0613481068ec7151c1f48f268103020471d8e1d0ec63fb47a6838d1d813d367eb90170ec63fb42a78e3b1c3a0204794802f21fa0fa4760c0dd1ff91d8e71d8e1d0ec638e60278e391df51d8e7a68081073a3ff471d8e1d20361d8c6ddc02f1fad1d8e040839d1ffa01947948e3b1c3a01cc397906d1b761d8c7324dbb9b76011c7ac91011fad36ee6dd8db91fae44047ac8e35838e38d23b1c0d501033e2479490171c76387474e804d042a3ed48c0876321e21cf42ac81cb234602ec04080831cca45c47f6806b026206c4147822703be3b0402180ad078e038c7fe901b00e610243e887309d833ed471d8ec11c39468e1f783f51ffa3fb4035909c8ec73ed48c08e3b1c3a3e240268f290e5a1d8c03991a31d833b0409a8f3f1df5468e8ca8e65070638ec70e8fd707123fb48038433203214c4792909b1eb200448bf51959fae38ec70e839301c63ff28c0ce3b1c3a009c016802b1eb23b048bfc1d10a7645ee1348194a2e33cc485e51478a721a542c2511180d2426a883c53506b90e762ab839ca20314d48884f398a9e00a479c459f877e167a872c2430539435e89e905f8f661cd4039501b9c7638741c98fd69e9b3d347604f558a9e3ce61f490fc9e533ca479c900f1c7638747c481b91f6a3d6479f80471d923bea7a9c6a7074e16321cec39d20d53d3e2ab86a70742162a7a6ce3b1c3a04d477d912b200d3cee35385869e7338ec70e81bf1f113cde2b281b09e5338ec70e8f291eb206e47c44f319c7638741c48fd69e533ed40db8e3b1c3a3e240df900f0a763cfc0ca8efb04d23b2609a8ec09c77037c7948e3a9c7b0e2c2b84e3b9c7a399471d8efb1fae0d2c01a83cd1d92036474e808300a6017471d8efb1cca3e24889807f1d8201040758f5902d607c4387873701393b26803838307463fb402b8ec907d20fac02e9017103a3a7271dce651f6a401c02d8fd71c760e0c1d183a9075a3fb47fe900f079a21243d687d108120fa41f58291202e20e474e4e3b9cca3ca47eb8f89226601047ac82091c7607c471e83fd079a0f844e44f2983923ed2793d19506dd3c9601981f121d93c8e1d6804103a644ca785c54103293c2611991010ae93b36020807e9d030c0c8254e7f81520f8273dc05d00fd39e62a985889ceb14ec0c94e73a142200c2b84e7187d6413a735c7b30e4205e271ec0e51ff938ee0dd900f1c733cfc7da4e378a6a43b4832913c9c6b156429d8e33836606c40ca90330325388e02f917e91eb01040c743e7807644f21f0c3e1090e0f9a419c6e1106523be01c835a907308942af81b481df03bc71b911c903b089440e482ba0be2122218c327053910b6218842c8447184428f40038006088c73c4505829a05a2111c20f0a0a000c7a68e75044639ac02b8383075a39ec7398e7122ce3a0422391472301088e00188ef1e9a39d410785051cf201741c183ad1cf639cc111882b0abe06cc1488e708e271fac26a422381be388c1e690d68007000c0e6805d01be15640d882110a0a0eb41c1820f04460fac02a8f231c72020c1e680351071088e00185050ace3cc2001c5050706083c11183eb00aa38d48b380df00063d5471d855101060dbc3dc8741017608448838f53042a3c2a001c20f04460fac02a85050706152c1b787b90e821edc8368e3500ba072406f836322e23c2476688f51cfe38cc88382110e2602ec001913c9c670fac02a854b06de1edc8368f251c6638f489e80030d99))) (q (q (ReplayFast.packedGroup 6 0xcc435f849305ae3ed480786ed211a1bac32c84f10e194a0e51682cf05c2082c1d5888524fe49946108bd703724a0c610852f004e06e487690a110064a3c61e81cb18514a3e2a38571072a30b2945cc19026a3072941c2cf05c2082c0a1813f25062712516c2cf05c2082c1d5888524fe49945168c21251606dc0dd926118794a2e2978591004e43b43b3880f0efe16c493b80db251a3052516c48b093a0eac1f282cf05c2082c442927f0b224994516928b0a5e05dc3b3880f0efe463c2d89277251a036c62c528d842a08ca945ccbd250b0f4403c89c8945b06dc5169285197928b60db81bb145a0f449308d36945b06dc516527fa4ca12742458c4519aa4a2c1f28d3f07a227240dd927ea51714bc62281b702ee1dac8518c45004e34fc943c3d106c122161d582cf05c2082c24e848b0082011c1f288851a7e31146028c8907a207d494381832513040451d5287939206fc93fcda124c315640d84885891612741f283ab00820b3c170820b110a49fc5eb81b10a8a156461e81bf24c149fe0fa927f250b0f44516ca2d09260b5c0d885630dda29b42eb8a60a4ff07d45f681b10ab234dc0df89d0910b009c442927924fb070c682527987a249c6296918f1022499e8518360910b06dc0e38c3d0a8e49821d5c2cf05c2082c0a08143075622140b8926324e200949338353188236c469d8d5d0a9e00d40db81c5038e30046ce838924e70144935c07322ca2062449c0dd044d22161d582cf05c2082c0a082d7028649fc942926524f22214113802524fa49946208cd11a7602641e692731aea367406d926b03723002442d2650282050c943888519a200cc012851724e606c46ce81b724d522164428143027e03440a0814311260092943c885028604fc6229283842a034460a5265a50649946205285893a122c1f2528383e207d46685281828604fc068527f859e0b84105849d091633dc93f8c2487570b3c170820b093a122c1d58cf7184a49c493fc3e5196a07dc93c83d119c949c66128cf7059e0b84105849d0282122c0a19263004a0f9467281b706a60f44296803519d249fc476835d00fa1ecc5f3873524e149fe1c3838919ea074c5f352638282050c931527d81ba49da93dc30f066d49e60a081431122009293bd277079e0f2c6165277986a0f446974893827e224c4488857016e31641e88c14a4df11bc22f43ab859e0b84105849d0282122c0a180250a220f949378c41075633440c99275838634621d5cd3b006a14442af81f111220f346ba92731b3a49ac0db81b90b120eac600526b9a7614d40f8803506a6357443681cd18020e24935527386a6357469d838703761f94446886d0ed601f489a8c0124e30144039526fa4d2499a936c1bb1ce61f92935c0511c3949a60f9889aa4cf144493381f51135499e6108193038630a2442c14102862214012526583e630828cec141028646740db81bf17ae0104931c0250a22064a8cec143028230b42a39261004a0d4c2888c3103260e1c0e2857117ae201c0178051233949866168041008e2f5c60c839521c5054608881508fb712a418287daa4bf09ac0c8525d8136052a3e2c40101361f140a5525b8a7a10d292cc30b05060cdc92bc7910f3d495635e8599093d494e08e81230049494625986b50f2d493e20f8468a49b107c2368436a47309c491c524b83ca089a924c35507b9491e30c862b0a3d491625991c521821352921c3b90762155c83f51c5862e4712920c7cb09ad48fe0aa923d8eae13527efcfc71c1e0e247ef523b8b2a0f120fdc2eb045607ea91cc541032d48de19692358cae48ce26386e8a0fb41f43f141fb83b607ea3e2c3bd0f8948c626286f5245f0cb437543d381360f4a90fc4a5243d48b62a08192a457109c07c5229860241ba913c48508c5489603181aca4470c7426086de85e30bc40b98258a44314fc0c951e181f6478290fc6ff20dd425e1488067210d20c64188f468ef302bc84b421d8ef2087290ec53f0321486e32c86e8a4330b1c3c782828ef31d7c3bc52178322150429f86d6a38b12cc8e25215877a0f4a909c6fb24231884369520f8a7a45ca906c5a10dad482e38d8508a4130c448f6c4b923d9481e18886dca3e3129418384c50de20ca483786e90dd616d48f851ff814a47fa902c1df065a089a901c17d04e548062ac8584a3ff027c01251fd848609da8fcc61f23f140fe81f86c4a38f13048e351fb866a1e9436351f9860e1bec25286d28b3b0bd42ce86c4a3ef1e443ad51f58abe06ba8f9c063044d47c62ad90c6a3df211c36f48358e5620d28f6c6390db9055e25f80b702ad47ae10291e98a7e06528f3c2fb0b421b1a8f2c17d04e9478e20f8460a3c3180413b51df877a0fea8eec0630049476e3cc84d0a3b302a41055095a12a0fea73ec55b1cf9475e2eb86dea0b704040a4459da0b6095a047c20b011e16741e251d585b6081a8e9c4bd238d474607d8436a39f10643cb442b8856127a8e6c365089d472e32286dca393045414351c7862e471631d86dca387032c1134e79a0ae39e28e0d1b1026d1f161e987c50ea11f863f0884ea37f15040c851bb878a127a8d8c74d0e89465610281e30b813bee0238efaa2ff011c0c75171821218cc14e500f9462175c5454fed8a7606427daca7101362e527c4ca111eb302dc4ed4f3180d20dea793c5351e49) (ReplayFast.packedGroup 6 0x34621cec13500e6362c653805122563572006c1b91e4e1dac89a839d1b3a00346ae8051071201ca1cec1b91e4e1dac89a8395202e406c6348f1f1b6100360dc8f270ed6428c89a8f41202e4404634839d1ae900261d5800d001212642458781807e10da004c009001a2fe2297c0830139003616782e104160eac00680090a5e07d424e848b0f0241ac1f18bf5233b0f3c533506b80120b3c170820b075600343c0852f03ea009c835852d07a203745ed8083013a1cec3d68360a0d70b3c170820b07560034004878117d9223e0db81bb17d23d4c5fe47818a5e127424583e5111e4674072803f18f207d493b8079139206ec03d87811a6d223e245849d07ca07d44474c4980f201ec3c08a5b008200fc82f80271392040451d83610c4e1ecc53487210ad605ec6664781807e417c2a99131007e010416782dd03aa09cc944452f804e2f5c020803f185a4994610852f187a154c82f8781075a44c40ea8c288f03122c24c84368d3714e434d85848a5f14b40dd87e50ed6428485188031e0630d461c83a904ce30c41c3854b0ae1002600683ab00123124618852f187a06fc2ae80270f02157484c839b18711e0661683950a4630d4781906d100615c42a4907f18721154626452f801a00246248c310aba0eac245909d0a5e011c84c924d20fd14be004806d0756009c9328c210a5e06e494a87809893002400683ab004e469461e855324fa31241c48c2c9893009c8d28c3d00a201cc397906d214241ac0e38c48a0d7308429787809893009c616852d06ba450c93b8c3920d6312293ecc3d059e0b8410581b70372308461481b30a7606443f9c2a30b0d1e0693290ed1841002600683ab004e0b3c170820b00121fcc3c0927d234a4a6678f8c66a52f0e2469b51a580a2148c0df838f0a96469293ed1191a6e0e2440551198a4606fc1c7854b2232405a3c0c0270f0207d424e848b07ca223c6954781893a122c2ae909907060f943c080dd252d1e060fa880b24fa34dc10881bf0466405c89a8780a52f07d44478c58a4fb202c0268d370a4606fc0d88e1d24fa32f23f9d2770fe54a563b3877f250b08cc108928101cd1fce24e848b07c60b3c170820b03ea299a004c00d0756009c3f9852f03724a1400480511c3a0e24949c38d1a5d49c607e870e801301b401380090706039c7eb9270801306e42978f250ece1cec0fa8e1d001249dc04e52858fe606e42978f250ed644d400683ab004e050c09f909d250a387480b8051101a3172942c38324e20e249428d32a50f1a8c6885285891612741f28d4b09d6105a938c1b90a5e3c943b590a3004e49c293cc6a11ad149c69438d2aa0bf122c24c843ca01f417c1ae4f1f828604fc406c22501a11fce3f981c725251fce0068553059e0b84105881d03661fcc29d8fed0b0e3d24151838318ae3414405c3d11e3d1fce40e806d1972039c7a98cc88b5f0b7424c87b524f100361d58017059e0b84105849d0926122c16e84990fe600340db880d037206fc80785af19aa36844058d1ca01f0b7424c8c21187a30a4405c53b0ab21ed494245af891612741d5849309321fcc17082d70b5e00340db880d037206fc1f28227004e005c167820b03ea202c807927107a249dc1ce8d2aa4e3124c24c9271197a3414695853b1ffa1ed483d8f4f08c5403e69b888f87a2299a405c80b1a6e14b48c783d10712204640890a306b9202e2a7834d03ea16442ac900f1972341429d852d231e0f4428f880b111e17bc388500f8ab20b7424c8f3f0f6a403c29d92858a3e49e692f85fea01f124c1b1849908d232f46468cd907a2111c531480da01e2f5c17083ab05ae16bc113880d004e49e45f6500f85c20b5c2d7888581b2089a406c0d91809003617085af04220eac167820b001a009c442880d17ae01046169265184214b480751aba1421df2406c1f504661df440690a1231e05dc8cecbed008232f2442c49d0916311460281f507ca4a1469f400d8b5e08441d58027001a4994442852f201f43b47dad1ab0ecd003617082d70b5e089c1d582cf0416127424583e5008e0844013813f001a3ed48ce900f03ea08cc3be880d231e4a3e63c8135192a341493fc2912251403e6168389201d4676039872f0e6241b43bf823303ea30b4296914306ba30e46249277233a30f40e3855920d70e9c8984fb5988a34fc0fa83d11392070c68e400d9f6a013c0288141027e41ac006812924fe4a0e1488d08a4ff013c0068ffd24fd00362c88c1d001a325293fc59118523414006c1f507a20032835c04f00a235846548ffd1a393ed60288383201e3ed45168d60a01f0e0c5168c309f6b07d4119877d101a463c6958a2d8aca41aa442d26518423354119877d101a463c65e45af910a28b42d78fb517c60b3c170820b075649fc9328027201e4a0c0da928f2527072c65c5291896a48fa947c02717c64a0c0eb8ccd05223234027928f00e60e5465e528f8a8e148c24e84930916126439891350efe201c946857118a20e0c1c7906b11e14a0e2a285650ab2330466680510a460e3c8d2500f828604fc4e2821501a231427dacbe3036e06fc0d88559199916be51685af036e06e40dd81b10ab22ff22d7d283059e0b8410583ab110a49fc2c892650a5e05dc3b3880f0b620f3c3bf928d0b5e08dc1e39265028604fc7da80d118c13ed616782e10416)) (q (ReplayFast.packedGroup 6 0x203462c527d805249f46a892738a9649ca93ec14102860f3441588ed13e6152c0128183008e2bbc0808c7ca4ef06fc732901b009a363c78f8c64a4e30d4c0a08143004a011c89b926b98f2417c933c135192944de1a981bf226e200c8369267109204d482f8c9aa26f1ccc40c85450a9244dc6df52678282050c012804718fe212463c52658052405c039804f20be3c7c62751a9837e07c48d98e650ece0134027877f0466084482f9281189d44e689c91a7184200b460e872f20da30b4610802d0a5244f260ec073009e30728d3c1bf22720d4c0a08143004a011c60c8135183b417c60e51399862152c0288c2d005e49aa3eccc2118621eee02891a88c9b1f643268c050a8e04cc5f68bf917ae124c16b913917ea20ac60881b709de1eec5f451398736037460282e105ae2f6c1138215155d1f66099864d180a2f5c2b38bf10d9a2f6c06e8bf1180a2fb45eb849d09162fd41ef83b3079a0fa45bb47bb8f6a1a9437683450e151b3604183f50d9919365fc8133073a124c24c8593227206dc0dd8be317d214fc2af81b3103a1ed48db827f17b630345f0854900a6039c3f98bf108d2111c3f387bb0bc61f6436c864d0bde249428f5139873a30445f68bf917ae04cc89c8bf5234e20aa89cc593028604fc3f98bf10a964934606913924ce03445ed805524c9499e9328055044a2f6a932c141027e1f9c1b88be1231711040955139806a149c3db87bd20da4284403835d225644e41e38be3181214fc8c5524d8ab61eaa8d3c5450a92152c6068bf1226f115483f512b837646ca892c4552249349e0a0848b0932050c1be8025008e10da67fc55f0ac636fa678c05106e133b668e8d230f56349a612cc0d0f56304241bc59322110eae07283ae86fb0d4c1da413386fa33d4612813f106e04cc6788ce90a960eac5f38ce5070e03946708ced22ce212493f8cff0f52323c8788057088e0dc21d5c1bd196a33840238c75027e49fc1d54cf1826620dc1be8cf519e22f9c0de912b196a011c63a4cf1998a33c2895c1bd196a33847fe83aa82670df467a813322562f9c1ca8ce4a263144c2e2512b99ca0e440728ceca0bf050409f8457025504ce1be8cf5106e425c0138c250266010401f80e519ca32d463a8ced10921ecc390810102f104ce1be8cf5106e425c0138cf117ce04cc82f8072a12f149c672505f8e5e41b4013913d19c93d060c382048267050409f8051009e33a4647845702660a4467048378282050c012851102860504012835319d220dc1be8cf519ca0e1c0728be700a2149c61280350916126489e87b30e6a01cc0db81bd1b6a338465a91a7087936d60db81bd19c245ec65a48378282050c0128ced06fa33d4612849d09160d4c67283df19d20e441e688ed076621243d687d1079a0e4406c840907d631521bec49d0282122c0a1837d004a20dc67683df184a33944acc3cd121920de1be881b073a36d4678469b8d36256240dc1410286206a1bec83706fa06dc1ce85590a6e122c24c85871a0223ae34a8434906f0df40db839d0ab214dc47585868feb144c2e4437d99e215646728027073a309417082cf0fea00fc0238be7040a32d441b8cfb06fa33b46dac8eb1b610df61c98f39220233a43d9912b0e6a0df464748378a6e12742458593106e17141d383de8feb3394013839d184a1fd441b838307420e9c1d68ce919da2f9c02883cd14bb01cc89b872e8feb31d4672839d184a33ec52e804117ce23ac6d88ced07263ce43fa8ce89b6314dc1d3858494bb0e7429b8049075a23ac2c24837802e14dc16e84990b26161441b858892b31a84369439d80120e7467248eb8d4234023fad12b075704d4647439d8012309467b83ab059e0b84105849d091614b41e883e5073a07dc65a8cf1008e122c24c87f511d606442a0843c91d7070c67047f580822f9c02382cf05ba060c0c687f5072a0e2467a8ce90aae3d3c4ac82768feb060c0238c7500822f9c1a5802706ba1ea43fa88eb13e601bc04a92708feb011c63a804117ce050409f8135191e3384894812b053e11c40b4439d891612741f28009184a33dc1e883ab059e0b84105839d008e1fd46704959870644c467847f5a0be31d41359288873b122c24e83e50012309467b83d10a5a0eac01382cf05c2082c65a839d17ce012467083d1027e256429683610f661c840bb807114b6425c647811114c611b4678439d996a009c01f8c75020200360bd92670ed500261d582cf05c2082c24e848b001231041f28d3b001a30040209265073a01ec6ae87f518d2036c6ba83cd070a296a3fac0e51aba35d41c283eb14b90e7600483ab001a30041ce807b04cd0e7600483ab001a30040208cd124ca34ec62080271b621fd4793839d0ece1dfc6da8d9d072235d494680db18d136d600483ab001a30040208cd11a7631043fa80271e820e723fac2e105ae06dc0dd8d9d0ab206c41d287f5044d0e76793876b214644040728d74801b002416782e104160eac69d8c41004e00346688047190e0e746ce81bf072a36d478f8db120d7151c8714db580120b3c170820b075634ec0138c41001a3344023839d1b3a0e540df852718d2436c80b47f38736099a1cecd3b001a33443f9839d07060e2484d8d5c8fe714ec0db81911a3215643f981b2873b34ec0068cd10a76321c1ce872f20da450c6da81c724be) (q (ReplayFast.packedGroup 6 0xf7c2b28d05079a122c24c910111d62e82880c39d0a6e04cc17082cf0cf2161c0e3820514ce07c465c509d840a171a845c53705ba12642c98f0d0a3e1a7434885fe9127419488045078ae6224c283908b0736361a283c5731126141c6ac4da5a4fe328a283c57311262ff42838da1187a04cc69b83890d9a037463348938ab20374170850705ae089c0d882e1059e224c0e38204999300a40178c2c9127141c17082d71126462c6d2839d082214dc84e8141059e124c16b82dd093204fc2ac81b1039606d42c283470d121a84664518b9b4a04fc20981689b4b122c6d2849923160e9c21a518b9b4a0e7429b85c50b8e122c28984990b0a1a6c21a4da581ba36928b2ccd51982153c87e5137a1ce30a46848d051972014429a8e1ca1cf06e465c4da585c2141c16b8227073a14dc2e2851303620b5c6d2839d0b8e1b24167813f082a072c1a381689b4b0e742e385370b8a144c30f85849b2b439c04e468583962fa22d7c2cf05ba15640e385871fda498c0d98621008e0a8c13b4507873a164c28386850b5d327e6aa83891a651a6e167848b0d3528b60168029184123be2f186ef24351a1629b91730b86154c167849305ae122c2f184110b0a1bbc36986850dd119360dc8f268b5f0e742838573026630f45fe8d37005216bc3268ccd1e4e1dac89a88ef202e4a62477c3830712099c6ac464d97fa14fc32688ef009a4a62477c53f22e60f1c2d78d3700e61cbc836835d0a62369451688ef190928b602392388b5f164c0db81b9199a34542af853f24c616bc00b851e8a0f0e742b9813305c20b3c0f582050a7e19345168c9f187a361c69b855f0fe63564028834b0052164c6ca8da9226e06dc68a881d036206cc8db8c67042209fc65180830fce1edc3dc87410bc602e436c810b0f62141c38a51378aa201440a0813f00e61cb487887e719e2462c6514d958fe635646ca9165226e0cc46d686e109d61c2a8b2c1b70f6a345289bc051005201cc8b6873104221dfc1184d958d26345264fca2d0ae60e7416782e1040a14fc3268553193e44dc3478db0993f42742a9839d0a7e164c24982d722ae1ba464f86a11b61327e2a98c391aaa3654014805122ca01cc39690f10fce327c79f8d10a2cb06dc9438586a2af154c2f151378aa60e7416782e1040a14fc89b9139838e161a89bc48b09321a1421a4d278c9e178a516c573073a28b45fe4cc988be3076095829c945b2fe42a988391b6119361c182670c9a2ff42a9858517f220e63508c108c9b0e0c32683891ab235542a992790b0919361c18d370aa6161469986a11a9515ce2b9864d10720e0c1338809072a0e3c66448398c9a15cc1c1883917ea0e2c94a8bf0907315cc3268383072e0e3c94a8d508ecf1d9c5fa839117d91d9e1ca83971a5d19362b98383026619343b38395071e30b46958d3f145a06fc65e8c5903e246cc8d5928c8ecf19342b9838302662f5c6028be303e206ec8d987670efe4a345ed8a2d10132fc41c38bec8c9b15cc1c1813305c20b5c4048c0517da0e1c5f88a2d17b6089c10a864d036e3cda326c14302820d4c01280470c9a2f72404c14302820e0c09981bf072a0e3c6958353004a28b40238c791a7e0b8416b822718b20854326c9db0306040454b4573826619340df91371072307401485731012349c02880730e5e1cb489a906d21e2201c06e8d6520bf0d7c69f4d658e6642f462c48098ae619340999137107230740df91651ace202439a80dd1ac9359e6c787331a653596014901700e63194027905f189d349e0148141037e04fc6b08d2b0e66201c89a8073192b013c64c9283025115ce89b8839192a33243268133183a0e7429f81bf2272349c3f9855f0a4e164c01485e70f56359c2a491570e5e44d4836880706ba15cc1e3867b0b821b246b25157a02e089462e4d27907232542b38d551a4e099a89cc5930a7e124c16b91391aaa0d4c2ae851f20fe178c33086e8a2731fcc6b44cc99a661fcc6954c95873a164c3268133226e20e460e80290a7e06fc2a5805100e61cbc3968731226a1ce4878877f100e33c42208cc91a6632542928d431a96050c09f84eb0d2e1b242e185c10e1a07ac1e383310a5e08c48ab8c58992b152c0a0813f0ae619e46a588331a8e1f9c0958c94999319340998839183a06fc0149272983b30e48d38132907344dc099864d037e307401491391072459493b8cc8a2cb0e6c84551398a9601443dd8073226a201c40c8cbc983b04cc0df8c39184214a401687d9026606fc3f98c450a8e15c48b28c1ca26f04cc32681bf226e44e461c5137826619348d4927d093a122c0a1814123520f7c1ce853f0c9a04cc0df8353004a44dc2c985c503d605fc93892650e621dfc9428132a4e3159c1dc89faa26f127424591a907be04cc3268567226e49c469983b9079a2de2938c1330c9a49c48d451379ada44dc69751a9826619349448839253646a493b529b826619340df820f253633542a3882b19794a6e099820f199219349448839037e4994397906d109232f294acfd701cd4a2601481bf028604fc2a5805121fa39941078f3907d633544068c50907306fc2b3849d0926122c24c88f11cca406c026804f1ac2317464c881d10720a440eb52819a561eec65e527d805206fc2b3849d0916050c09f83df076649f46958d2f0a9643f479c83eb1a7e) (ReplayFast.packedGroup 6 0x164c24982d711dd1f362b9855f073a164c24e848b07be124c16b87cd0366273461e88ef8a6e3c3447785c0939b04cc2b987cd103a30542af81b309ee30b41ce8141028604fc1c889cd0a7e01040ca802506a630c41f58055209e133c0b4829f185127366168391182a05040a18c2103762734012835318620fac43d49cd984206ec616803f183230a43da8c4d0a92438a3e6c4f7039230a22b9c49d09ee122c1ef8573059e0b840e28205073a01e464d457394de13dc0998141028630743e68c351ae215cc1a98f37004a0844020820f0376206e7da912a8ae729bc3e68d711af213dc6978c35026635441c386cd0ae51f3627b82e105ae1f34020881b13991f3609984f714de307424e848b07be0e7417082cf040a326c3e6856514c301ec84c47cd893a122c1ef87cd14c2272c65c83cd184206ec61e4cb99a6e06ec65e47cd8f9a32e41e6807b14b60e141c88d58997334ac1f48d3e993705040a1802518ff144428d85c4983b07ac63f8c1d133d31fe0209262983b1ffc60e8391187a07c46664c1d8ffe050424984990286307448583530aca009401f8c7f03e232e47a187b520fe42641d1846298ff308461e8c45183206ec8354c1d8ffe05040a18363183a308461e87cd037621ec4fa8c7d80f6009260ec1f1079a333466a90cd234d29be27b82e105ae07342ac89cd910a06c24cfcc3503e2083a3ffc7ff1859242e24e84930916126461881f111e1225637786d290db01e4012480d870a34da3ffc1f119791ede1f58c588d0b0104012457381b23182283c141028621b401244f78a0e13dc5fa87ff026630d42b9880d05c20b3c34282050f6e072c68647b7841e07c46a887b7092612646868f3f0f6a11a464d8d7f088e2732342c1330a0e15cc3ff880d09ee2fd46a88cc90f6e15643428d790a9e01441ce8537038e34bc0d9838900e61cb48788cf1088222544858d6d0d1e161a485c14105ae0b7409f8c1c912b3cfc3da8c9b0fce35fa3dbc1b9041e34348038f3f18fe04d464d4685873a164c09985730a0e1ffc40685530bce089407344f78d0a332427b81330ae6141c3ff880d073a1edc3e783cd1862242c3e647cf9a560fa41f58d3f18b2164c2a982250bcd1f3663e8c308f6f1a143ff87b718620e3409985070ae620343e6854f188a3c7c07347cda1fa06e46108c29200e3cfc94547b78d0a13dc1e381330ae6141c3ff880d073a0f34695838d0f6e460c69f8f3903721f3465e47b789ee0f343db47cd9a0a401c79f91aa8f6f0b3c17082050282050c48d8025008e061c63c810115fd1a1627b8bd7079a2fb227bc39d026615cc28387ff101a127424587b717ae1a145f183df17da13dc8c185530282050c486802502fe422c5f444f797e20e1401a8143027e30141f4854f0d9a469c5ed87cf0f9a03448368813042213dc1ae468582661edc5eb87ff17e215cc283880d073a0b841678493093205c40f882050d0a06dc5f485591e7e1ed45f08469181a111c44a908b14de0fa460246858f6e0b3c1708171040a2f5c09981f10ffe2fc42b98507101a267c60283e90d0a272a4cfc2cf05c205c41028133073a15cc28387ff133e20323dbc7ff0f6e0e341c98d2a94c71a6c2c247b78266141c1ce85730ffe203429b87b71862298c0db81b91842462c6144c7d87d23112531c051199230b4039872f0e6241b43e8835d234e13d462290fd12170fac78f8c148f6f04cc2b985070ffe20341ce849d05c20b3c24580290f6e05c40dc8893040a0f7c69591831e7234fa3dbc90b0266141c2b987ff101a0e7424e82e1059e124c24584990f6e08144788c7d036e439c79f87b5191a11a466c844721de298a63ecf3919aa267e87791828f6f04cc28385730ffe203463e849d0a0e122c1ef890b0052014488087b70f721efc83687390fa21cd42978073036e267c1f4835b236734fc40e8c58933f050c0a0813f080e29844cf8905096a009426a8187247e1fb457a82bb23531d3482d51018a0e242c09985730ffe20341ce81c7235244028d5d26718f146a629b918b8ab23d242c386a70761440602880291a0a44043e7918b0f5a1cec2978c57103a34748d3c3e90811462e1ad8d04a20341b439c835d0a5e13d462b836f103a0fa468e490b8266141c2b987ff101a242c028804f19323cfc684490b826607c428385730ffe20344858cc118fb342479f9007193204d463e490b869a440420487cd21e20dbc2a7890aa2030d341f4890b826607c40f585730a0e1ffc406839d093a122c1ef91831a7e242c644ccd51a3a401c644490b8052025407e835b0f52242c387480d893a05042458143027e30f45fe8d711ab20e34880880d03e233341ef83b311da00940238c85026a369468a480d987a2ff46b88d5922020e3424e81410916050c4068ccd07be0ecc52d88ed004a011c0c38c8502022bba406d10100a20e340148143027e06e479c80731b421cbc39c852f101a319a880c3cd1a6d1ffe09985730a0e1ffc6b88bfd187a050c0a08353004a009c69b8893199a011c6428f4f028605041a98025004e30f46b88893199a3ff468a4f4f826a328a449c39311261932475c1cb21151ffe1ce85370a0e124c24c88eb03963d0c7a787b508c6490c3ff48eb8a0e426c1d082cf05ae23ac1a3848b092613cc09f816891d730a42838d0d0a0e426c1d0849d0916))))) (q (q (q (ReplayFast.packedGroup 6 0x13f21b9c373036e3044653806708113366151812c86e7156460881b7194e10240088537032a33641b9858705460b8416b8063044e06ba66cc1b70a6e304465384090022065400e82e105ae0b7424c829d19b2018c0d782270b26147c30a85fe99b306dc7524ca7808a329a608cc41036e156466c8be919ee304266cc1b719b232d4873855919ba33de29b8cd099b3156429b81b7037233846808cd18d46161a65cc2e105ae45bc8f987b48e3b1c748c6480d901a35c2653c53f0406064a64dc077026520364068d5898d305040a1851b0049310602e813381ca037c0994c018ab6179a1cecc69073a35d46208c010752362a63ec3832279310669d8c7d19a214d401d8c690706436c6208d5d00a234ec63e8cd1007631a41c18073037233da63ecc6918fa36741ce8d75074e362a63ecc69073a35d4245849918fa30041d4843518fa30040e78d1898fb31a41ce8d7518fa35741cd8d8a98fb31f463480511a7600bc1c191ae990f014401790d698fb06fc67b4c69873a35d424e848b1b1613b420b8c4981c60f92620cc41003a00443424c41873a35d4612c0e308111a160a0814300d600921cecc4918d21a14668839d18820ff424e82e1059e122c0a18d3b07ba00ec6128d5d07d60e141038cf7015a31f40088c010372346487e854b0aa236746dc81cb0f6930963428cd11a7614d401d83fd091612741ee8c4918d20e746208c7d18020e4c0268c2521ad31f617082cf028600f410380ac984b06dc3428cd1037a36746128d18989b14d401d8c1da20a43b2342cc4d183a300402e868506a634ec1c28d5c983b3074626cc4d00c60174035806718d2329c93a8cf718fa300468c9007026a321a63ecc011b3a06fc6ae83eb07fa0ecc4fa4c4d873a310402283fd0282050c01283531aba312463483eb11e631340e281c7076531360a18141073a3104022802506a60ff46ae8c6907d6037c68c87b51d3a313479f83b2989b0d4c6ae8493093211a46538447122931261ce80d518810e76049839d18d230d603184088d0b05040a18684873b30d4600809300ba0e7261ac0af07fa024c03680e6984b3cfc2ac8493093201ac3da909920fe0e842314c1d872634ea5f0c4c102a92f5e40b835c96ef011c9314b2185f61b1a537d04914c340b419b4a3199ea0e3c67449cd872a34ca4cfc8ef07de0fac6b0496b8d3e11fa4acc06b1e6d23be24e84930916126463090a507d23172447c38b1ce11ffe26091c7205243723ecc7d918791ec627681688e6f0e3479c45ef8f56431a27ec5550d22161a1b9c01d0aa6422a002c409000a018c5ed40bb83ea4672002c409000a01ac5f8400581762f9c0028215180a157c108836317ae0dcc0e38bfd06c62fb440487fe86e72f5c5f38be303e200cc5f481b703962ff44048e3717d902ee5f3800517f22f5c17082cf027e02ec1028be303e20dcc4478433929202dc4e540bb97ce001410a8c05042247d405d8bfd04fe157c204806717c20d8c5eb801d17da20244058c010b2614fc2f291090db217bc33187b1181902ee20480670022007417082cf1cea2564105400597ae2fb401a840917ce2f5c5fc806717c202ec17080af05ae089c1b9804b035210cc208800488672fb4276841707060e9c4058bfd1802149c21987a9133d10ce87887e7184900165f6840917ce2f5c1b18bf900ce2f8405d819b06e6012c002834d0106004424e848b078e0f9421988ef0a5e1cdc38784fd02d60d744b58be291df07ac47744338f521eb4387873b02d602745f181eb244100162768083009600140758bdd08662fb46048531133e2c843d4496b9e9220245fe4373815e039a05dc40900ce2f845eb8083009604fc4e680bb0e821ee45188c050a9e0dcc4b54a318abe45b45f38bd705c20b3c1058c0103ea28ba4e6c3f5180a157c5eb8be705c20b3c8b6820b180207d4518499f97da44f41b08383078e105a4acc5930abe0b5c16e853711d63c348848653053923be0f8922117c521b632b845e8fff45b44058c008f9b05040158a2d1d8230622b9c03b0a6a2564793450789e21b4a27bc51b0a2210442e244098266039427b413389ee0e7424e848b07be15cc2af8409026635c40e688ef036504ce27b8409073a122c24c87cd026614fc02081951a1a073c134843c8267102409985730f9a13dc1ce8593093a122c1ef82e1059e1264102899f041e06ec283803f0b8a14f421e47cd89ee10240e48d0c881313dc099814102861f3420481b7039a07143ff835310d91ffe3ff8d37199a35641e6803503e214d4876838512b341941ae47ff893a124c24584990fa21ffc424882b0f66152c390912b11e11ffe6958cbd0a9644ac2948e728813273453084090fa30e2c1c88d2a881329844e685730abe06c410887cd0b9a102469591b30a96015404183eb22f910260a18141081200943e6849d09160f7c4ac440994c204cc4e6839d093a122c27b83df0ae6157c0d988ef103a1f3417082cf008208143ff83cd10921eb43d987d10e4210248958c5107d63302530c4f70ae6157c0a0814306a6298401247ff80821ffc65c807b138d27361ce849d091613dc1ef85730abe06cc477881d02661f341708141059e050c69b83cd139a0d4c0128041007e08146668c8503e214d46248d86939b319c69b8141028635641c283eb120a31f45bb48ef8abe) (ReplayFast.packedGroup 6 0x72c67b8d0081570044013811706e60e7417082d702f21564055869b11d6089c0d881cb1a12347462b854f1969242e397872d214243c41b784f50a9e43b466a48eb80221f6606a84088d37156400884090706327c3d58db107b61a6c05285c68157045c2ac80110812005c1ce85370b2602ac88447cd89260b5c37886ea815702ac2c980170bdf0b3c24585e30bde1f323d5c7ab07120e4c6a847aba52634aa055c5c10156170a0bcc11702f2344424c80110aae005c1ce849303963cfc4758cb908c641ea1afc011213505e6008915e822f045c0bc835f071e0e544e68d2b0f6e0044021926a86bf05e408b8d370726038c6b84235808a00920bcc179022e04fc1af83530d0a08d468a804f1b4908d60bc81171a6e0d7c1a98685008a333429a823486bf34dc0178373073a050c6ac805106be33341018045015a0f1c1ed80731ae21cbc836835d01aa13d4633876587d643f21afcd370a6a014411ac02f06e6435a0bcc765022e0dcc3d587d90022010c022890b06be3c7c4eb852721be1ccc40c857519aa152433c8dbf1a3a0a4c88b821113b21eb43d9877f0e4208d40bc8331213d276639991431b7a44946b349d7827e4a3a1afc04500860d4c1b9839d06be32f463c8c590a520134039872f226a428440381790ae2094c2a485471a86351c4eb8d3e86bf0dcc1af813f0f6641b439a880300e62064026804f0a92313c639829b2251275e2c985f70a7a4422485c1170f560dcc672909701aa315402690d68fb31d943dbc3530d091eae3b28353004e1a123b2c11706e60e743d58765004e00bc015928118f214fc101819704d234123b2c7b712160dcc1ce876500a201cc397906d13ae0f1c43887d893af0dcc02880730e5e4284836839d028602b40f582030fca0d7c65e476586e60e740a18d5107b6035c0568c5d03d6080c0268cc100e61d943f247b786e61edc397807300a2272e02680d518b91ede836835f06e634ac2a590fd01aa1eda485c39d0b260294053804500860dcc09f890b0e5e01cc028804f193249fc684490b86e60e748508ea718f232f429481790b8a094c29e8d428f57045c1b98141027e1eac4858d611a561ccc403913500e6012c64a490b86e601442a590fd00e61cbc89a906d100e242c82f49c583d602b2485c373073a0fd41f487330f76242c022928092171f640a18c59015a035c101820e8fb30f6c69747ab86e60e740a18001004e00bc0158d3f1a564a0463c8203247202b46a183db0a4a1d8c697416b840602b208bc40900c631d408b816b0f5635623e6c49305ae0b7424c85ff0d921ba23d5cc5d19d20dcc618839d0fb2405c39787390052020c29f84090022007416e84990f56164c2af91090bce178c0cd8195032607ac04e83c70b82242c6b447ab986231746b087d9042a0e7429f8373202e1cc43bf823303d6064c0e18d0882d7045c204804b00220dcc0b5838f0a961f34014807321fa1cbc396913520da1ce48788807138a1eac6b28c6c8f57019c62785cd0f5527162048067073a14fc008801d05ba126404183f50f5632a42c9855f2212179c2f1819b032a064c0f5809d078e1704658890ba48e1b842ff47ab8a96012c1b884410fce242c67f839d1a7e351c3d58d4a921733fc1ce853f002200741b982dd0932149c1ae911f078e19e467681c3032a09ac48585ff106e36fa485c01d059e122c65c88330b26431c2e047cd871e0dcc60a87cd0e5e41b4664835f18591f363e68c2890e3149c1ae416b881205ac0338ca282d733d46338c3d0812045c1ce801113961b346d0855f0b26012c29f801d02d607ac0c984338336179a0b5c39d0b26020c0148373059e122c039872f0e5a1ce4878809d0fce0f1c6d485ef0b81045e63a840900960dcc09f910b145a2714039872f0e5a4284878890b069a10cc10881a500ce066c4388cf5199a30f46338ca302d638740f880830e2a13d44a4811706e121c61a6840900960dcc51680730e5a1cf4878854b06e2275c6288c21191a020c05c8117023221c438749d786e61eea485cd5919d2242c3f28cc08867102421981a300960dcc5168c75138a01cc39690f113ae27643dd8cdc93b345b41ce49d78812012c1b98a2d18ea2714039872f214233d46668c3d1e4e34da4e2c9cb1ab21f661ca8d2a886728b48858c7506e604fc6428a310fb2272c4858c5d086627124e5c38f252d1f661b98c75145a3214518849d092601b4073910b0812012c245849900e61cb487889cb13ae1f6466e88f093af27144ea841508220bdc4ec87c513ad1f665168a3122161024025813f0fb239940f8843318cd337662890bd19a9272e51689cb22ca07c43ec4a31946233a462a8cf519f6151c65ac3f521f9321663a8a2d221610240258373073a164c6428a3119ea339403985270e5e41b41ae85e7078e142c8b94c8598ea0dcc885813f0fb227444a981f11f12314263ac06b08111f3603990170f992f9e2ae85e686e70e740db837317ce32d429f8ca708120044608819504d2019c63a81bf1e9e321263ac37317ce06dc65a8ca70812019c63a4cb599ba33d40de8cb499bb06fc0dc8ccc97cf0dcc62081b7000a2f9c5fe8ca703762f8a63ac373036e323c67a81bd196a14fc6538409002236d409a8c74982334540df8ce086e706dc60883730aaa14dc2c3868f1a2130461b981b70a6e)) (q (ReplayFast.packedGroup 6 0x1c7638e89ca99d309d413b8ce5808e064a44bc8970a3d3386499851e99bb09140124cd58c4a1aaa666c7f9048e147a60ac4a7182a10d210ed04906320872664c2e5196a127a660cca704f532f6300827a99731d1c09d4c418cd2310264dcc9b044d32d61df83c103d102fe05f82e499530c3c185898c9937018c0d94c99a0820cea64ac24705c93236287850b0ce5322632e827a990b0b940f1851e98ab0c0c62a4c7980ce423263aca6121b931ce816833298db007c0974c698bf6147a633cc010ecd31961dc83af00be41fa630c05d035931760ef8303000a40dc1024c59811607a262bc187041131561038c5184b60b92627c81f0c193136265832f0dd931162f0851e841b096c1064c418cc6147a61ec421086930e60f1859e986b11ec21d4c318e560cda616cf4701f6180421d4c298bbe167a610c32705c9306608c84bb02a5305624a83dc981b06140eb4c09834e147a32ec2db0419194e329865d0a3d10c61218430980b05f40eb4bfd83be081a5f8c1b91c392fb61c28f1297c71ad486147c585ee1f123b1c38b0ec52f762a58e3c90570e44415480d8a8e38ba219c4331019224e016889297b7100490a415189760542531c2f320b5297618191e4946306ec80d47bb837a1eea3b8c3510ee11e0e1a887828e330d4438c441d86a21072120c16f048107760b681dc945b0bdc92e46dd89821b72417c317105d1d96182876493b30bec0a549d78076441a4e6c54124bd272e01c91428fcf015c3f345dd87ea153c10a85910bb92716180921e933f074c71d490b80d60dea477c31d2056211c26086dd02a618cc084846291d7452492e487b866e410492e486f85e613543e5905a8dbb0c7436e483985f61d34817814923c23d1a417c4b92395202626283290dd11f4625984d48873189c21c47cf895e13523dbcc3b1872127a3d8c4bb0222054a3d5c4d521821b723b3c4cb065e1ba23b2c6210da11cc616d82cb02fa081a043c227010e477234dc30323aa09d2342c303055a05f48ea91e48c9b018c88b45af8b7e41e224ec4bf0dd21b9418485cd212a0552228c655105d0f6e1978ea2851714f441b428985160b04144435f8aaa1a3c2c5423580b642a20bcc141028608d20b5c55d0bc504ce275870281d719043fd40ab8c3e1b4a002cc41015600145fc40279aaa34cc1c28d6c800b0014075805f02650016055837302d60e0c0758bed07422ff41a98685000a010c5ee802720d63012013c0ab000a03ac1a9837302d61a14053814100d647fc1ce838317da0e845fe8527004e010c5ee804517c605e49078c0882d702ac075835f015600140b580e30ecd05ae05580eb02d60d7e5fe835f0f6d05ae0558bed01d60d4c1b986850a4e004422888030e6615c4602854906fe115460640eb8156310400280e3188202ac1ed80eb10122fb42938bf10a960dcc5fa8e3d10062004878816b08a341b42938027227905ae055800508a2012c0b5836e88a311440b5c3eb02d511460a0814311e60092219c7d11aa20e1c69740eb81d602ac6208bfc87b7326c07583b30156038c0024179a286094c735416b81aa2f6a075c0ab01d60eb41ce853717d2045e2ac81cb1e7503ae1ce8537015615642c48585039a20e2055c39d015603ac4758117193e15641c1853700da0b3c16b85890b0a298c0e586a1068e05e403183db02d6039a1edc3830f560f6c4e24179881231a42e083db0f5505ae09f87b081d702ac3db80ab08a203ac69585af0812018c24980eb0916127424c839d022e02ac2288d2b0b5e30c40bc816b06e6102402580730e5e428432688f10e5a1cf41a582e105ae317421980831ac2089c10a80b9038e019c437914d193116be1b9839d02860f6c06b80ad18ba080c026869b1981114647580eb073a045c22885af198202ac1b98d2b13961a6e01680730e5e41b40a18c4d0d36441a2f7c02f14b91146204806d13ad03ae08b80eb005200ac2288a2d1832401c614445181d600b40178cbd073a16bc08b416b805a00bc0a18cc9197a0f6c0b540eb80a202ac1b9839d028603ac22885ef07b6035c05681eb040601cc39690f119ba313462c90bd1a7d17be22880eb00a20d8c055811706e60e742d780d500e61cb48788cdd0bde23bc4cf90bd1af117be028837300e61cbc836814321fa242c2a781eb015a0f1c8838d3e8b5f071c653445181d60e7408b85370b2611442e080a90b85114608b8553073a164c0758051015614dc0368373028617bc38a80730e5e41b42f3821101aa442439880ad0b5e0f1c1ed87cf220e0d74628845109ea1d923e7c05106e601cc39690f1073a0d8c69787cf21fa0db4479887b0aa211042c18d47215a352a398c05106e601cc398877f02f207ac1194715803a147a2f7c5530b2614742f740eb873a045c05580eb0867102429b8553003a164c28f82dd093210cc78687150bfe185430891b92216170a38ac5370aa600742c98d270a3d10ce2a9859308661022075c9cd00a20dcc039872f08120d340bc8117093a124c2458499186a019c4ec84f50a06153c62290a519523874041871501d632224ecc49d0926122c24c90fd13b242941f58d79074e363a4ecc3e907ea31841d38c6493af018c07349cd873a045c0bc85370ab23d241b18589039644da4e2c4ed082d23ae1a980ab0d091a6e1e389c482f3045c1ce8ce10ab2) (q (ReplayFast.packedGroup 6 0xc0405552d585d2095a969c2ef0d8d4b466d8863b1b6b1d6c3c8823b1b69435e18e90d723d946be5e591af14fd16be18385ae9933326453152579b3a495c14452cf860e184436952cd860e0b92965c2050b264b2629f85c0a58f02341e252c58b6a16ec6204d67827e359c83752a58cae4a92961c6590dd9359e2da8d66a583129c21e52bf8b42082295ec0fb08794976179810124ba298a94bc3230dee4a5a95dd0530f394ae62fe8427049d4ade90686d092a3254493ec32105fe49f295ac311255946e618e91b89abb0c446ae4429885217fa92cc23b24b14ace81588470ef14ac62c1847b07714abe17492a2850b08ec142528782923d1c07d9286a55b41ac53152ab8dfa4aa61538346815712a40554f1f9e3e2f32953c6fd252d3c7e78f8ac88f1704543c552a588de44fa142c6b50c760a12951c311066d4a86185831116794a7e0888138a53b114494ac4ab25294a6e2fb866ea53316849145297855e0d1a94ac5b90c3a1b3a6bcc3291af1088e25590790da616cc2dc8222a5270c7c1528346a51f155c28f528d8c3e1b3a71bc6ef1c6d42561939094a5170ca432c92898dee1ba2943c601215949c618a90fd8f1a0a0a110d0fd0e9d022e110808a909b49c4531478b862e1914426882e8e931d243c55285861e0cca941c24905c94a063099088a4ff40ac4238d5505b61de293ec1df20a6212c3ac87789e27040478952798b0e49de29c843aa4eb14ec10452738b420f82938c755108a411a935c6010d59411693590448c47188c3098c44a4d7495c19952678f3a3672829c2fb0e9a40bc8294779863a1de2932c74b14c5498e01f810698330c5460c505393b2414c363525f8e9a052292ec74f0f12095291fc01b020d47de08c84bb050e47dc0a9523982e63c7290fc5390c61486e1908346a42b3d1c421833d14c5483e311851e8d870bec36189d8a41b082c10391f3808a3c2a866c1bb037237c25e7c35708692efe022804304e5183e3078bcf0c7e2f02307c63b0c8a2efa305d0cd0f3513e630784f90c1507e617581f8988b177c62251e582420f6a8f0c55f0bc5477618290db0dad475e13b804704e94756260831d02a5472e182862d09521b5a5f0c31d17c147260829080a38f129c1f284950879275e1c189d6a38314542c351b9866e40b46d851b3891a05828d7c5ab173d46ae29d853904f1469e08a810f1361468e28c85130ce54676236841f2101463629e85c2831b063413c4d5d9aba1b7a8c5c4c70dd945f60de8ddaa2e709cc87681929c7738ec6d851718a7e170a8b0c6bd22c1459620f846d22bf129c21a51258a6e161c28985c2a09f211c82786b5062a40ac4238be1224a02bc21f81d9044d4536090811b0049450e033910aa26f129c8565125862e130436e828102a5325635d8c94a22f010c0228278a217089c2af81b2912b0c143108894a14f129c853408b8116468a883c4ab20f216cc6b347e18c7e4722224c7e1089144161758338a2031d6c87ec747027136f61938dbca1df24240124d5589820c7481588471aa943b6139854104ed30861218c20a1cf200c2b750db84ea14fc67450d7909e1d7c3d850cd908e1b72861c53f20b90a16189878d050a10fa860c10304ed42e637b8e36a15b11bc81850a58992058284fc6590539425e3d28f469b73090c6dc5095899204940b046c38eaa1b0a845c497091210da83dc4cb207141ae8208336a0d346c409e426185b609841034d678d6e1d9c79084cb0ab6359a832c6b706063154103848b04d61b5a82fc5170a36178a2f2c55f0bc9416e181862b0b761b42827c5cd244540de65c875aa0370bec0a44f899e423134346870c9ab30c742608d5924453d3e70d81bb1bb13d0e2c98c5497d330445f44f3b870e380a65ec2fb19793a8e0498ea29d5f379c75781351dad351e17d8d468d8721143614f39a1f2161c2aa86ec9e6f0b6c1024f298b0e43e42aa86e69e4f0c6c8f64f1f8bae2ec2789c2fb23820522760c25f05c93a9e3c6874a9d470cf44ec4e9d80b604ba739c1890d3539c68fa91530dcd39ae113855f1ccb01740d94e3d80ba445a71dd029244533361968ccc9c6f19643b34e1d86561fe26dfc43b083e11fa6dec65f1b73049414e4db5821e0a1a6d8c4c121b936a61e786c69b4b1c4485c4da1a2a639dc0d6806708c930261218d3f20661aec6044d9d86160cda65ec1491e8e03ec65e4d8f84320b141414d8b83c6081a67fc4cb065e33fa6c3c2db04f535fe17786c49af319ac3764d75891648340024c09a0661af4604465d860619741394d7182fa0822666c5e10bbe33326b6c3f5122d359e81c90c69a1317842b18c4c99ff342467f8c4c9acb1b2413c4d61897a475a6aecc3110a1356681481529aab1b748b881528ef3488c3bc8be09aa30f447c84d478d8e41544ec4d438d7a078c1724d3f8606062431282749a771684300869a9a6f08e421f4285858a0a12699c141048a1fe2067c2fb1a660522066c0cf019934ce82a8f468e3b17c433d871c9a57019c0d845b1a0d216c2693d02d029d3476300867c9a33129c1ee4d15861e29843d84d118b26081a686c30305b6097c1024d099bae423403183da9a0b1e6c680d02b20922ec267fcf29211a019c0b04cfb822a04e267bc2db059a0b8405f4cf585b60b3413a40cd819a009259acb3502222632676c2470bfd) (ReplayFast.packedGroup 6 0xbc1e5804f201d209603585651d922092781cd171a0e438c63b482587fa159403591868f5f4e040e18d0a8c6f00bc7814575838615d429f8d1a8aeb4e040e185019a1613fe35e86bb06a63d8227ac1c703864eec2a281c509ea0ff435e86bb1a3614fc28f8353076623f227ac49b07fa12242d083dd0a8a06dc35e86bb1a0e0f2c27a8c0d0a3e0d4c1d988ec89eb126c1fe84890b420f7427a84ff005e0f2c1ae87ad0f5e41b44078825100616b468b85751a42181c28084f509121ae424b860d15f62bbc33c8637086a11b488f8d24a777070c0e28beaa703070c0e2938117d54ee635e86b722e2170410183c717b200d4438539d88b24e729dbc5a3000e1fea9c0c1c727024e860e18d16a7030e3c02881c3036e341c29393ab27022f7433c93a11a514e7635d86b90ac60a6c33b511f8d761ae49db45258a4a447c33c939ca76f158c33653af8d761ae434993aea76b200c83693aca767122424b8434a7630e1c4e553a98d761adc9d453af8ac2115433653ad8a4e0e548b446318d761adc135869f0c614eae017919ea75309ac31853a78d7217a233ac3450ce94e9638486aaa74718e46e353a18d6e1ae49ca8703273f13c46b7528f8d7a1aec1a9928ea73b344c9ca8d28a7370f441ae5399871e4e5e1ca8d2c91a735ac465cd4f0712304a463c8d3118e18e446553958d6e1ae42778702a7272fec6ab83891a694e4669a83911add4e3e5438acf04562db29c6c0e527174e2c1c583911a594e2e6a983871a614e265c08b7b08022de29c3cdb30e6634f29c2cd5b1a720e245ff53838a4e14946a24bd7879614b45eb840ca703149c1c3911ea6ff129c896d12d08794df618782e904760ccc87e879aa6a30c449a850d5861e12d486a4ccd8d723332628c32518a1484e18284a524254a26191928882f700bc296913c801b14d40064037806e14cc0bd51f384d647ca9bdc3030ff2350c2f3537980b6444a9bad3751fd14dde70c8fe9071a3fda8c7d18f1fd14dd670c83891fa5463e7e983851fed20461e880351022463a9b9d14920454dc625383e4a6df12cc8ed9206a43b4874584536d894210d29b5c1731e0131266248d18890f12542438434a6d3128421a9367891a13ca9b2cdf31eca06e478d536381520822347c6890d1e1a447d649d382920bdc4e953618826128c8a584f2a6bf0c04368535d821e0c5491e5031894211ac8184c89860605f4644535b8ad60e660388398841b0c0c16d820ca6b313448338f46a6af1fb43a6902f13b22c840499272a2c7406c8b18152a6ab298c8b187b0a6a712cc1778311269e135a9a8c2ef0fa24d3e61887f6a69b1884992529d8dde4a343b385b325394d2e19b92eba5d61e8a96bc6fd25ad4d2619686e6a68f155c1bc459f8b66167a9a2c5b90c521b5a9a1c2e9066d4d063798f2ea67f0bcc0a4531b8c72113a7b9c31b0f553dbe7b98395071e3dba447c055111d4b76176931a9ac30c1c96e47078d061c1a614c1e7185110a618d8d60849b0934214533d85c200142d082cf041503be03080eea6670bb49994e738a7239ca8f7c4b323de135299dc311061a0c2c55453399bf60e4470a533785ee052a98dc2f726354cd600c801101594cce835814aa66312cc25a84af136937867b88de107123dda997d0550fc54cb618787b0a657019c88e53298e9a2764049830304160b6c41c50279072276416d9026a61f091c30d85fe90830c3c4204fab8fda135a3abc75709ad3d862b2851e9ebb3d840df83951eb93dce7b983891ef13d867ca83891f3d37967d58f609bbf4c346fd930f1c2937766f28ddd070e377a993c2f702914c9618286d6a3b7476c42751efa3de1faa991c2d3059209d2990c24721110ede23d83b6a63f0c445f15315a62a338a912c06324494c7616d824319354c6e17d8a56a6330054122810322e54576211915ca5eb091c97a5317872a3f12610c13f184121ee17b887aa62b2fac0df8d16a6270bb40a5530da61a3f3c1c48fe4a6234c346fd930f870e3812986c38f072a3ef2985c5a10009489691283ed21c93eae6f781bf1f554c2629c853b04e94c1e816910484c30c0c13048eb85ee08bc4755305860a491c36b47ab89661eaa981c4ab07b94c0618c923c91570c3445552ff8306012297ecbbf01594bee0538024a2bb09148ae4e398a7e38e23fac50b0fe94be6135843ca5df09a497752f78c5e09d297ac61b211110ae217842aa183186c8604c85860632126a8cd511f4d29565ab8a2d14a94bce3a68a2c8eaf1d5c0a9523d896a48f40a94c5198821bb2131c26318a13aa635c82431d514bc616d82cd04f54bbe135843aa5db3374172503f85de40fa76ac4d70eae0552755c30b1549378e76a8de3026a3aaa975c79909b14ba625790d298db00646364779908e40ac0ef83250ef143f618c90fca41f184c90752e7945a4104882528d89524a32972c3190f614a66033846086e7122c94c8372a5c712a486c86d2a57f0bec3a6902f13b21b1c04992bea5c3044488087b0a34f107c477504da09a1b1a59ad1a7166936d618a8db4a5bf14dc82e46318a8218c2822c30b208931a681c8c69093d4b762dd861d0da1441e09f9106a3ef0c548fb52db895210d2938c10f24e14b66264913ea4ff0c9493f521d943e05cc53f5121a37e4874890917f238d4aa618f92a8a5570c0418f92aaa5af)))) (q (q (ReplayFast.packedGroup 6 0x27ec00082651a72152c0e383a906c60ecc075835b1a9203ec8b38f0286b7000428582651a72148c2a581c70ae2200487880fb009e1f9c64b91b71e0503ae13283a9000234e40e3804f0d7a1aec1ad8d490c6e03ac440910881d7148c2a58d310ae220044098803069a35041f485910bb20dac43c80ea86b71af435d835b0ac6147a1adc04f1101099600083a9038e013c29d82651a621af435d88750a3e154c6a083e913e9099629d804f0d7a1aec132804f0a7619e485d42659102234c5134001875215d4027826506b6000407d83a911f60d7e84586311a1d0d6e1e58a0684cb0ea42ba86bd0d6e09941acd2c91aed099600080fb2116000407d83a90aea071c0278489092e10f41ac835b04ca0d7c4f9847b14110d7e02781c706b60994292840106bd149629289fd08f227e2292c47b08ee28821afca1308f627d21adc46d13f509960e3804f0d7209941ad835f13ee11dc50b840114190d7e35c8639140211dc512840114290d6e5058639140509962a086bd0d6e170435c8d9f04ca02021acc54b21c500061d48575038e013c24486b9092e21fc8da84351916000401a83cd13e621dc505835b08f611b48368a091406200c31c835f0a4a0d642a5882a8a4b1af435d86b70a76147c2aa85c101010d7e0e3852519420d6688f8daa8003322c027887f236a125c2448435075215d40e386b70d720d7c4c48001079627cc1ac847b08ee41b440185250e0636ba292c54b1031000602791b506be26240e386bd0d7214943db82690a1614fc8bf8d9f03d633e45ee8803100a41b43bf913d00021d8c6d991890bd9149602791b518d60d7c6158d1b038e013c6538bd90a4a30fa635c04f1b6e329c62549898a4e14c46d3435f809e46d41b18ca106be31ac6438ca70a6236da1afd0070a76071c027849105b21ae416f8497075a3c8c500911306be11a402c829d13ee05844f089890c8a32ba643c1c7009e31ac6538c871805328629d81c7009e1af435d86b70d720f2c4f98877141611ec23684770a3e282450185550c721c0c6e34c8b90fe0ea46458d73200e343a645c87f075215d46388d770a96013c8da8d7d0a62071c2b8880320da45a46418c8b17ed14969da85249917037c61b4c83806a4e6a638c6bd0d6e4b22635c53b0d7a1adc2e08c429857037c615487f8912125c21e908b0c6231da410cc03037e33e21d4c8211a2621fc41083a909d624dc3458d24926f1adc35c870290ff34a4410c821075221fc0998dc68ceb1a9433a487f90fe208247dc489092e4af2337c6bb0d72158c149866e90ff18c42448497087a1a4c027826905260ad2410c3a90912125c6cb84350d0e4ea238ac489092e10f22edc5270be219ec2b6880320da20849d6913d06b218249db8c0287530ea42ed41338d4a04ca320c6b70d720d1427887088bb7176c35e86b923c2370a2edc5db0a1619041d48d9b0e2a15446ab81c7009e24dc9c1856d100634a483687b71b8a353c9d88c8a8f6f011c8bd47158c6234a21d4c6410c660d8c2a881c70922125c1d48d3508be149c38a87b70ada200c400906d21e21f9c6508067052242a464189cb1b261a649d447b78cf632946c947159a260ea66ab81330d4a071c02783a9262a11ec4fd43a980820ea473d46419aae36246d786410265176e35e86bb0f6e176c28f87150c62013c6ab81c710fe0ea447e4715809e1aec35e851f002e065438a8d5711f631c4635887e98e3071c6ab893711fa24ec1d486a5182523ee6ab8937009e23ec49d82a3036523ee0278d5711f531ae1d4807e91f701b443fd3151101176e6ab87b70a8224dc29f85210aa2071c2ed8d9f0ada200487890bd01ba31aa2edcd570f6e150449b85210aa20d340e3804f0b22176c69c8d450ada17c440188010ff643c447d887f0fce0ea464b91b72629176e6ab87b70a8224dc0e385db08de11b45c449378cf204cc6d7867b1b8904ce35b86b90265176e2a085210f6e355c0e3804f0d6e1ae42ed8daf09d61c0c320c6a51a2d176e2c88551069a15b440090f110261f9c85e89370e2217c46568c7100c2369432085db042206c26d2cb7d19e20ea460549378aa215b4401906d000f001c89e47b78aa218cc6ab8363069a071c0278491092e362469a845f0a4e1edc29f85411b1a364c2c885f10cf615b440188010ff643c449b87e70d5e46dc65047b78a4e071c02786bd09361aec24884890d6e1ae424b851f1b4a363465385c10f6e0f1c01a835d128624948368639234136962c888551286249431c86411b49355e7a483a72766329602791b52115234e2bc851e8fe71af435b85c08aeb013c24d848907be329c1ee41c78aea071c9c987f3009e0e0c2c686a111a51fce3f98575038e4e12412d399104a2fca649d0fb17ee0e3c6a947f38aea1fcc1c78825870e2fba3f9c1c70aea4e5c5f9457580ba0e0c2ba47af9a6a355c1c28d6e8edb013c17182d1031e065429f820a8c6f19e433d8d07275235122bac04f1d991406027807e89eb14ec94741c787064502027c04f070645043d7404fa702070c68585650a0213d49dd81c3036e15d4687804f038e4e82027c06b1926013c9d587331a3e1fcc68945759a1e1db468945018386341a27ad381038613d42a0850089eb4eec0e181c7038a06dc27a85750f5e13fc2908825194a15c4401906d0c6e341a652cd39194a) (ReplayFast.packedGroup 6 0x71c02783cb13e606fc67540bb80b20004696802f00da001c1fe8575038e013c35e86bb0a7602ec6af852d07960d743d6880f01ae07ac8ad8d630aa6147c47690f91ad61a841d840d78a76013c35e86bb1cea005c2924059800e0ff42ba800105c60b4402c853b09ea34b45f9899f0176357c10583cb01ae358c5ca80d301d5035e35e86bb0aa6243428f40598002016406b8bf281d70fbc62f40d78002013c0e38d2d1ab602ec6af8ceb01ae038606f8c3281af149c408880b1ac6207462f40bb800e0ff42ba8c7080b3001c1fe857500b202ec6388c0280b3016405dc041009e02ec27f8541276502ee02f83a300fd016602c8353000e0ff42ba81c7009e1af435d8bff180e2fbc291855d0796147c2a08c0b0176035c71780dba0e6200a06bcbff0a92303c03587b5262a281a05dc67b181e2fec9d78bea80b3001c05d8bef07960d2c5ff85470b420ff42ba81c7009e281c070931500ca1ed402c8c0f0bb6302a05dc00707fa15d40e3804f01ae148c06d80bb079620445bc83a301c2034c61d40e18b9a0b8c16c80ea8177173417182d90176034c07540bb8b420b8c168820b017630ba06dc1c7000e0ff42ba84ff0a82122424b8ce707962de41d1843481af001c69c83cb000e0ff42ba81c70912125c5bc83a309fe150421a400781ae000402780071ab614ec070855919a235aa003c4f501ae345c06d800681af001c00080d701c201649d981331ad503860008d0a81af001c06b839b2281035e06b86bd0d7205ac6c840d7800e035c67180db01c1016602791b500b103860008cea81af001c07080d70082017c1cf850081af001c07080d71a0e036e0278491092e1594098806b1ffa0a4c84c907f0736118a06bc00701c2036c29185a1038e013c40880ef01ae2f648f98c0b0696151c0e3804f0bb6455460740d7838e148c40885cd0b42013c0df8733100641b406b81c7009e0b8c168820b139a312c4e58c1b04d245fa077c1c70ace4c54399880320da001c070854701b6013c244849702f6438c5ef91b522820e6c21a40d785c60b6406b80eb844e2562070c0db0a4600040e38d2d102230cc0758733100641b4070817b17e503ae00080db038e148c6968811186606fc0708bf281b700040758d2d1abe013c0e78bf31c7207ac6538c33006a03bc6ad81c718e20f1c43887ad0e7614bc06d8c5e839f03bc6ad8ceb038e1af435c81bf039e1ccc8f08d62839f149c0278ca7186600d40e390de81df14fc3f984111e9103ae27a80eb01de367a075c6bd0d7205ac07584ff0a7e45041cf882081d703ac0778d3c81d7071c075938701df14fc27f40eb900641b429381c7009e27ec1cd839f1b1a14fc63893b9078e00bc1ae40078d7a1adc2ba83591a1e00046a984f51ae603ac6be800b1a62149c0e3804f026201ac7fe827f052632746c085f10a92001c6bd881d19de318c029856d1002201c41491350c9611041bf8d6f07462fdc0179196800f15242f8852706961644406880320da001c3fd40eb809e46d41af40598c62422a005c67b1b02343c9d78d6e80030ea4000805901d60dac6b981cf1afa03bc005804f0e2a45fc1348d0e81df071c0278ca70a7e33bc0df8bf71a1e01048b387b70eda36041ad8c80801707ac02c83a901d60dac6b98527038e35dc2ee8d7b0b22002c61b83d10b62320a005c0eb075235dc1b58d730bba35ec2c8800100b2073c6be85270a960d340e3804519de06fc5fb8d0f22ce36042f8867b101a200c400906d0ff643c44e5800b10aa0dc43f390bd1902110464e80ef18c5177607583a9000201641b58d73039e35f4293854b038e013c67781bf17ee343c8b3855f1b0246dc33d8c9d0ada45143f341cf99de06fc5fb81cf1a1d0dae1d485750a761fcc29d86bd0d76149402780171cea03ac1d482e305a2122424b820b1a1e401c1b540eb81d6176635e86b923c1099602a83eb17d903ae07583a900b215d435e86bb18e236cc1e582651b4614ec48685258ab2147a132c05901d60ea42ba8c711b660f2c1b181c7009e159c5ca8b7907d60ecc637804104ca142c0c982e305a2034c10542658ace0ea41b181c70aea2de41d9804f0922125c68f91b722ce11a46558dc1088e2e72075c3a90aea0fa45ca83a90aea01641b1826507d2071c0758c7116f60ecc1e68c430a4a142c02782e305b201740d880d3044d149602c83cd075215d46388c43009e122424b8d1b0f6e0dae8f9843c86b7094438e426587d20992075c3cb172901661d485750d7a1adc02c8d390a760d6c1d48d3101d635041f4836a81d703ac027881c86d7016469c82658a76156435e86bb1236147a075c0591a720ea469881c718b60fac13287b901d6339a132c0550d7a1ae41b790bd0a8a178c6a040eb8d7a1ae440a85dd22ae350202cc3a91a6200040e3854b00b2316c29287bd100e339c0e3804f037e341c5f781cf00ba1ed49c18d490c6e15b202cc0eb0a9600040e3804f19ce06fc6838bef00b2073c3da93831a9218dc2b6880121e243cc3f38441192e0a443fe40eb875234c402783e907d6350440e8c5a80030ea40e3804f000234c40758c7b236a099469c854b27060dac6178571100243c429280d518b5149602a83eb219d0dae049800101d631ec023876d04d2341a1adc5c11a7903ae1d480010aea1af435b80eb259234f2075c1c7009e)) (q (ReplayFast.packedGroup 6 0x37c3fd90e10b811fee1a98e4b046e02147e083e1079e1fec48247f38f6e0d4c0428fbd100a3f0a3dbc7e7010a0e341c587b71c0207347ea47b7810a08dc1c5838d06aa1fcc6fe80df01b23a341f58917080a1eda3f9c0850fce1fcc402c5110706145c3fec6a10b091fee011801d002e00841ff840321dd1fce1c5838d1bf63f3c0ea8f928fcf02141c1801d002e01fc11b80850ff60e0c28b851106a61f9c7068df91c26380c1c387f28fcf0e0c28b851106a61ff41c283911c0a382c3f38e068ffb0e0c28b851106a638046fd8df707161f9c6fe47fb846e02141c185170a220d4c3fe87fb0fda13641c9838d072e3f0c7de87e71f7d1fee042874d205e1fec4ec8b21012616841f0807110ed1ff6042807110f91fee04283830a2e14441a9867b02263f347dd838f1f8a1fce7ef87e78d42162a3dec51b0a2e1444011801d002e147401087bd21de1f9c421833d203628b407d8897060605f46c3903c8fcf146c28b85110a3a2c843f185a11ae2225a3dec35506ae129c21e83e501f61684325c64b20351db61218303240508de11b876c8f534cbc516478385fe4a5a11bc0850706105c11b87ed205e2c842d080e30ef70d549b8423787fa1362119c4b109b21fdc39587f10f821fac35983bd20fa1f542f987830ef6207c306935b046e43d4119473d8f06313a361c4ed09de136c2728d831b0a40e22eec4f11b3116c69cf8d9a810b16c404284770bb91406049801d081111d61aa83d9894e10441ef434985fa071e121829f107102163b680398a02136404280390b621fb43a6902f13b22c8404985a1018310441f04085818202143f681138e9a40bc4ec83d11641021628084d88073140426c8853018214042d883490fd61fb43e387dd0e9a40bc80d89d91e8e2c8401c81c70a6211d436187a90f5a243c236880f0e76180c48380fd095e2414089809d010602148ad83fa8183030428085230b621cf423a87ed0eda0f6426b47b5894e2f3a39ec4ad0a021cf426b87ed0b6211d4060473d8a02148c3b643d986a60d5c25784b1096624541ec892088eb11ec36143d988ea21b2060c5010a461db439e809301820d541ec87b50f6f438448247b58a02148c3b680c101260f643da83531f7616c41a484b109ae1fb43fb874d205e1cac80d8f471642411c07d80310c0214ac30185a107c2214c45986c308da241c07e836706d21edc44880950b4a482a3dbc3e11a5e34c47e68c8910ee3e441a282b711ae40cc19d822d11491ed6487891d07c212c42d084d720ce2c821ecc93b0a02148c3b684d90a02148c04d80c11f9a1fb48179047205e2c842d086bf0e1a226c45e83452651030628085230eda16c435f80c107b21ed404984110e1a243404d889b12360bfc258904b09ae22a43f5902b2092058c43247b58a02148c3b6873d93b21cb63a687158fda13621ecc5010d7e146c28885a116421704381884307b21ae43cc84d7095a12d42589039027e217a060c3531f861404291876d0b621afc28d85170a22104407180e501ba17047288e011d1e3dd47ec802900a2020c36691191fb63f542f383a70b0e084436181b70fda01cc26b872d096a12c439e80c08a471c5427884e70a451c567e68d311a5e1c72387c4ef1f9914062d885010e1e11dc3b6470f8a021c3c3f687148e1f1d3481783fd13b22c8404985a107c218da089c0950b4a1c3c388811306d218f4227471588da1c522b6c909094e15b238ac71509a91dfe03e85868a0314042ee876d8a36145c288851d19c11c7627084e920711c5625884af122919ee17d874d205e36a44ec450187fa140431bc91b080224322d8c63711f219ec26c85b10fda1b0e3a6902f185a406a33dc63711f216c41fe88f3080214044764675879a0f2c6a3464ba0aa2c8231bc5b10bbb0d5c25085dd086e17b630080fb019d17761ab936c8b6316c42f684a10bba1d640b3816511aa4cb442c46318d72131481c45dd86ae1d34817901b1e8e176e07d8601087916c62d888ed0bb623e426a87ed0e9a40bc80d89d9145a3d1c59080fb012622342d086010046007400b80210bb917b62d888ed0bb6008c00e8017004223dc23588f909aa1fb43a6902f203627645168f47164203ec049888d0c0216842eeca63116232247408f148bb7177447b846b0bb5177625b88f28b6316c42ee84ed0bb517762b684a30bb723e425888f28b63176c1fe84ed0b6223e22edc56d094623e49ab84d48b6313649ac87ed0c0216463a6902f2036276459080fb0aeb024c2b9c5a1238d15b61aa924907be1684299c0931a8d148e6a58d4f09be40e2280c35506ae129c21a8d1907be18042d080930d8513fe24a8d1886d70e5c293802f06ba440c1b5428f851e0a3227ac5930b2e089a1d4c50b22610dfe02e911286d701341cb807286bf01440168c1c86b74214192926086b33dbc6ee4293879a15ca0e7c20914bd071e2968c8282f714cc0f88fb51e4905ae0778952826710142018b9481df15ac4de40eb8a5206ec5ee40d79792287c2b58b8081772e0c5c88b8f09664d6202cc2fb20862c82027c2a32161001e277867480030004035856509ea0164036800707fa450483f846d0771000602c806d000e0ff42ba8001038e013c69680bb1ab60ecc06b8d5f194e30cc67583cd037e27ca06bc0011a5a02ec6ad800707fa016403683b30aea) (q (ReplayFast.packedGroup 6 0x243444d84b111a7490451647f3803a005c18381df1c6a08123d7c2f703ea052a2d8c5b10efe05dc11987af082224023d7c5b10efe05dc011801d0d6e0c04255905f0de621dc83c85a1000a40e4263841110b223dc09581111ded16c628d85170bc616c43798023002e1fcc40845b1810a24cc3bf83fd046624440b1887f0b6212d417f84d711a622722d8c23312220214499851b0a2217043bf83fd10fe12d426b87ed0e9a28b444e877f0a36145c07185b08eff021449985170a220d4c82f82e70efe1eba464c3010de60d1a3bfc3b10efe0eba343c4ab0b850b9e173816305ce0cbc46486872469232617388c91c6e114a464c92511be2324257893589aa247e3fb872b11830bb46ce48a585d23672343c6ef08a708cc49f42e79e2e0c8c37b88810dee0c8c34383470602146c28882ff0b860b9c42f83551182229426987ed0e9a052c04983e514c6114a460c6f706461a1c1a3885f094e18dc44b84538602114c46048a586aa0ff41ee86368d0f008c00b81070d0e4a242418357114a10da343c0170046041c34986870875245e37b832311030bf4440490f85da4352484c6f72551241e1c78df891f70cc40b448f986ca0fda471c1112479236e26a88d585de4d3a469d2f30fd9233e20084d690ef04fc43b48ab84660bb443784d511821fb43fb874d0e56052c455809308e922ae11982ed029624446ce809b119e227419b9033115522de119891e916b08cc8118101118122c644b88b0914b008c00b835705561a7c3498107114922ce1979234914b10f42419288910f22cc516888690bf12c425a885e912f134c3e5c7cb14c5223618c935491030aac1a3487f846621a243ec101027121e60008e3290ef1ae483d4875a65a0444880459d8b3a21141608c30843b076c05b821c90e312a491447a58f4a49ea436c29f1e6921561778d14900b0bf44024853860a09da415c2430652427a414c3570c5a2086254843c902b08ec31f91f690270d542df80a920c520461ab880d895210da405d0410291201e7e683d11cb92016121829f04ed1ff61778d9c8ff70bb487a47158466244428d8511002e008405685c9113a026c5168e511cce1d341e587148f8b0ab40be82788b63412c2f344e7804e11dc2d8445385fe0bf444388b3116a16ac3e24039810a236c0bb80390952238a1d5c4c508a5021604284e707551ef617992b487570eac28b851106a616142c384150f791fce3ed81068fcf129426286f109e51ef603e83b08f6f144428b877e810b05dc042893e87570d4c3d783ab07691ed600e8c248f5f05dc47e471d8986117a2d8c233120115b648685ab1135148e261846086c308cc4714237878e0d820bbc1770b6215b411b852303aa3e4c1c28fa28d371a0c79045dd87ea246a0bbc3531f7a15b411b85b11fba0e440bb45b181ca08da2b6c2370706007400b807e8a63037c10445238a463f141c38ff08a470e2c1c28fce846f148c11b83531f3a0e247c9452386a608dc98683830a22145c2c286a326e91406263849e89cf187c291400d8076003211bc3830a2e0d4c11b931109ce385211bc7b50706140411b84168a470d5c96d44e7a28e4dd211bc3532726139c280835506ae08da280c3530a0237ec70283851c1914061a98501071a0e4c7de450186a63f141c48fdc89cf0d4c64f8bf8885f12d418a875684670214089802784660d4c1aa8357004e1b0c27784db09ca0e146b48d6b093d009e1a984e7085e177401344e786a61ebc1fe85b0885f0d4c1aa83570e3a463c11bc4e709be127a119c35306aa0d5c29183fd0466463c27484e10f5e009c24f423389de136c2728d4f1a9640e2089c7e7010a0e0c28b851106a608cc08983930cea0e141c88237085e382c3fe8e06885f07141c283910a0210bc1a98f7b100a3de2280c3531e66201479e442f81b2037c1c88385036e0d4c01d8535085e07547488e55010607c46ca8f24885f0d4c7cf88051f4108de119808502260e441c283930fce0d4c70281779fca07547ce411384661f9c11b808506a6044c0bb8fdd07120e1c70681cd1fe105de11b8085070614441a9817701be074c7ef842f0712384c35090eb1c2203546b68dca885f024c4ec8755108a2c842d08f470c021f9c11b8353002e0d540108fe30d4224d482388b71a3202b40be81cb0d35074e1ca8f3a82ef08dc3f380850a36145c28883530a3a15b40bb8755108a2c843f185a107a2225c7298389070e08246e481d31cb505de11b856d0fce02141c1851b0a2e144428e901b13b228b407d8501112e298c45b817d06061ef481e842f05b60b8c81c8273055225ac2648168822706dc042835309b21fb43a6902f0226406c4ec8f47164200c404985310b420f841b087b30e4205dc1078a63116605f444881f51eee37841c381d31efd08ce11b87b71f9a0d4c7dd8fc5010a0e0c28882330126037c06a89d91bf23a2c3a6838f0fda3f1c26c86a121d635b47e542338f6e146c28b85110a3a08cc3a687ed0ff508ce80d82370f6e1fcc7e480851ee2201c7a3852b1c9a07d41f083531f761f9c17d8a6301fa202c48d890d06ca08ca405c51b0a2e144428e88971ae222da403c51b0a2e144428e88430f321fee26c8ce08fe71afc28d85110b42170459083c710861e6426c856c8f6f08dc04286bf0a3614441a983550f6e1fcc7df83971bee) (ReplayFast.packedGroup 6 0x59404285170a3a132433680210a220d4c011801706ae1fb43fb874d0e561c2c3ed8107086e11fc00e84750822037c1d990bb022e06642168fb8803b008400e8891255e0d82361c0cb0656420a273c4a908a50216499802100123c843f98876804f009c0108169010a1b0c2734027804e1b9c235802102d1009e373872d0df224cc23b802710b11dee9a784d48e5b008439686e702d211dc01388f68e5b1b9c37c893308f211dc01388ff21ae240a37cc0211e2d1b9e010808502d11b0e00487cd0d851a1e19591c28c6f1314372435585da4a8a173c8df0043059c499816310ca12d431b802105fe002426b86870fde250c39282e71276114c0cb86f309061b4c1aa86010c6619f2343c16310ca0c740b38933096a18dc010800909ae1fac815884702aa02bc88a8687115118de0108167126618dc40984528d0f10a448d451b8996065a27bc31f0d0d0e7619188c88467476c8e241978de63d2a010c89b02ce24cc01083fd04664b5c28d87ed0e9a12a428b851106a6005c1ab82f7266e052404980fb087a2044414819709ee0e7425986e708221dec2c288b10d9203941ac81f11bb23cf41c48f2c8dcf08cc1fd8360873b0ff41ce44f7860200840b380090de641bc7a584f70efd146e01083fd02ce136449942338a3614442e18233113a1cb451693371222024c3bd4687853e4392318c31d0f6117761a28f628b8b0c04953435586461b9a010c89b00420d54870809302ce24cc48d84b1266e15b63a690f6855f12cc318402182ce24cc01086f90042145c28885c50b12171401085170a2215b415785848adb15b463f8fa68b8b146c28885c50ada00841a98fe11f923fe41c388fc8adb1edc01085a10ada23f40b389330a22005c48685dd0d0d1ede01085170a2215b496b85848bbb226c0f9820f2396065a010c51106a6005c44587b707660084107807d0325008628d85110b8a222c0108807111600242ee92691f01177640383530f6e0ecc445889b03ee07cc7208f7701a6177474248078a3614442e2888b068a3e9a3dbc51b0a22171444588570f6e201c2b6885b0d463e9a403c88b10ae1edc1a983b1133e083c28d85110b8a1bf401047b786a61edc1d84021802e00847ff80ad100e21b472e485b8a3614442e2887090af215c28d85110b8a222c42d88718ada3ffa42dc51b0a2217144384857875a222c0b38933110e058c1a280af09b21fac3f6902b0e9a216c37988571123244c516889e90b7146c28885c50ada3e9a42bcbe110b628b442b488b82ce18dc4994887802e008405680e690ff035411347238e461b1a436c1f7112121a6000820f03e633ba1bec2e306f9217e1c583971bed10b621688c7128a19144934821800208123dac31126651c5606590948df31be4482840511e51be6200840311d91b8e639932c8d0f0d4c2028f7f1ee20e1c7bb4631896224822bbc2fd10d9138e18b8be287f71cb4531439d924223142588896859f38043da8e0a8227413491140398196442a004c35520be00241fe803912660b3c22984ab260621dc1ef85bf0126217c08942cf807224cc31b8008822713543f6874d02960bdc44d40398072417c00483fd08ee23f428b851106a611e42508585086618c2004c0090d0e0fec82f8039002e0d540108113059e1be405684130aed0b3e25286c3059e41ba089c4e30d0e044c1fd893309b21fdc395839d1116210442b439d88a60d541ce84ab1891138e00483fb20be05944998877094e21dc254871480131a1c08983fb20be00e4371800909c624cc3f9c2e709521c321cec4d90fda1d34516890c803b222c51688d680131ae400e8017004221dc81c839d0fe602b42b680090de224cc46f890f10c91fce00e835510411a1e1fd851b0a22170c2d0905f0d0e24cc00286c28d0f417c1fd868710ee044c78b47b5870e386a343c51b0a221a1c2e246f98d721314272851b0a22170c1aa903907ca15b41ce4113a0be0fec35c851b0a2200741aa87b502261be437985c302c61fcc81c839d0ada208661283dc8fe7129c4998233113a244443484b511a515b62b6893e82271ed482f86b900721fcc08984a9261648a23f9c3fb0a3614442e187f30942129c38a89328fe71fcc0b389328fe70fec3da905f0d7240e400e8355184a34643f947b5a0be131449986e309060fec3da87f38a3614442e292290e291ed628d905f098a24cc1738039098e11fc19183fb0a220d4c1aa841121c2346406f85c30766045c464477f898e11fa361c4a50c6116c637985ae87f7417c2d889330b9a146c28b85e712361b0c25881df065a1ae411984d3127e1fac3f68813060e1f1c3a687c3121a0ef41fd80af0efe024c0a58bdb05da0bcc2d088df117a4194464477f8a2e144400e80170812039c10281c51c651b0e0ef832d0d72145c2888023003a005c28e87b50466038c49f830705ca08147198199207a093a2d8c6c3007110b6463863b0c7e24b21bec001040d0d8628d85110b8a472c4434177860a4842089c35506ae10b421588208073146c28b85e30b621dfc042893302ee00741be803910ee0d8443f8c25022612d43f94039810a24cc1be85b102ee122c01c8113116e12c43f9c08512661ae44554113822624021bec77f02ee0df420888fc86fb0214499877f01c6039400e8c250a36145c2f386b907fa105c1be87f31236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248f8436b8012119a16cc009221d073e004910881d7002486c40e180121b5206dc009218d0206004851e804b0024012400b89661c8a003c00b0ace001c00080e103ae02040758d2b0abe036c35c9315140227548a089f50bae358c66b87bb180d03ae0058567000e000407081d7262a036c040849105b21ae416f83ed00c6058439640e180ba036c040800700160dac8a082d905be03841f681b7039e037c072800101d632dc67e8ceb19de150c64840eb800212246b18cd7188e35ec29680ea89130004244820f146230da244c0010936124424484970a4a23c461186cd01b2314a292c529146230cc2928c1e8a8714a4292c0570ec5073e04093a681c34e9c9ce9141039e06dc06c852519c6038468f452d9006428489540e18002150c401852d2142330c89580e08a8700048c08cba8a5b00044018801214243c485e8c532256037c60b41cf80ba06c4899803d01ca0b8c1688001040a126c24486b707be1fd402d81ce81b7036c00591412719036e0059141104902062ec852d00020b44003800b2282159c17182d9044e036498a80dd01aa324c10289c719c6020406d452d800e002c2b3800105c60b640eb888500121aec35e819d0a3e1ae482b45258a92151c6e043ed87da0a740d6436b800e344a01cc8510e563672005c00b00720dac01c80070d6e1aec29283e72765149600486bd0d760b4416f93090a490f9e34a921e87bb000465d8d2104a631da1bfc5370b85016e000805b196e309c0fb8cf886d71a849ca42938ab20734732400b9a2e001e00386410071001e01c800b000e33ca11bc1c91cf5036e000820f199e2f946618c2319ae06fc39b408183e230fc5ec87bb1865016e000805b0efe334a02dc1f303e2310a005c05b001615c401c400b8102000406d820f1a6214d40dd85d91af60f74000820f037617646bd82930a8e34c49c5839517ee017c005912b100d002e000820f0a6a00ec35e86b70ed6428485188030ade002c6be853d046e1722149c001041e06ec698803b05c60b440f582050fca42844018733072a0dfc5fb40db8072036c1b585d9072200041f38cd70376037c14943e780020f9c0038cca87cf151c1c881bb0fe50dae040800105c6126c16884890d6e0dac1ef909c8527000466b8293188d0dae01c80db07221af435c836b07ce478460343e780022f940dd852707b90dae01c80db037e0f9c06a83910d6e2e2c0008c530cea0daa1f3c3910d7a1ae43dd91e122822dec6b183ef01aa317a1eec3e70e65036e0008cbf01b607c461783dd01be2fba1eec00107ba32fa06dc001197e036c5f783dd8f761eda06dc2e305a2000406d820506ff002401e82df092e07241bf805d226603e48ff40db87ba297a040c05b0072020469c80db07bb001c9c840db800232fc69e81f305c60b441038a5e8103122424d83dd00b600e400080810a5a036c2a1866f0d3220441078d7d10d200ec0dd87cd0fca4e2c850800b21cd204634c83cb07222de234cc00105c60b441038ccf1ae607cc1e58a668cdf002435e86bb1021036e01c805b0102122424d83dd00020b8c16882070d32204c06d85491032206c1e58a5b03e619bc66d481b8cde360240cc39127164e449d78d80902700e402d8571800e362206dc48909360f7400082e305a2081c06d839127160e541078bf70376017c2b883d1100f30dc01e81c900fd15c643481c91391036e29680010f9a083c1e58a5b03ea308c06d81bf01be2f9206dc0db0ae11f36296803b03e649b2040c0011aee334c6cf853503760e4440386990f9a15243378080900f00246cf80010d7a1aec2a188071023151428f48078002334c3f9c5350f9b20641f3c3e710051ede8a08d2c8eff07d4611472d929628044ea802313e9016e02d80388df32ea456085d7178d016e35b86b90d460d143824039807236bc694805b0df206dc24484970ab21cb202dc0391b5e34a48a08d6b00b6353c465838503aa36147a98d9a80b700e46d78d290d72016c220877f0396447c50093a313f91dfe3538d9a80b700e46d791411a521dfc24884971e7e11a402d84608eff00e46d78d29039627da01ccd9b1a5200e402dc6930cdd00e601c8c130efe45046b5838f0a96000466f9181071e000466f8051005a467a01cc77f1a520b8c16c87b700b60724148913318c200e489447b79b8e45046b58491092e32cc2348447228235ac69481c913ee0e1c6a7477f8002337c0dd8d028e5b44bc21e43e7a0da0f9a37ccd03036e000466f81b906fe304a373c41f08d610d228ec009064a090c8198d3302864cf45df81a50049145e191918a8a230b6c166827289cf06ec0f8881a88eb1a3c2c644538012028497d442d9bd637c41c58dec86c308bc5334357801214fc41b4353801205e420442e7802a449a099c13316f10abe202840116f5057e0af82af1cb20f2c72742af879e0f447e2415f9fe6397c1e68fd082bb039c042c0cb02d1009e07d9022804710a4814904880431c2c3ed401d8fa2005e868835480130b9c01381651266002404282af09aa1fb43a684e706ae408c07d843d0c4e187c45a400989ce009c0b28933010a0abc09f802108a61adc81c84c909aa1fac3fb8009108e1cac00b88e90ff622ba00bc021002e236448a92091239005e010842906aa228a004c009004e139c09f84530d6e40e40af815d2106) (ReplayFast.packedGroup 6 0x150a474c4c7217e167c0ae48df898e057437448d9898e235e180832301b517fe12585fe81b71bcc06d819691a71bbc05548cba4fe1e6a464c3230dee48d2463c3b70e1a3cba462c423086d08063788200917b0c1c2df91d8916f11bc21d48b58d6e4b32458c32d05c922be188805891572f8410a9222915308ec96a48a385da4dca44fc4c50dd522763a687ed0f9d216e300885a9137489c27943ab8dea0eaa448c6f5098a147a445c2750bda09ca443c2ef24f522163a68a6290ef469c3cd4871a12e0cda436ce191dee04d475f4869898611ac2794865896a135242dc0fb2061216620f885788de10d241fc847106b12cc36f478b8d261d9a0fbcea11c4e07dc756477d8f364412398d03723a91c1e19b88350cfd1a8678d8f6503e2391a2c5d2bf24cd147e250847909e5147628e851f1d7a0e4c75c451f87120e3475d451d9b9e37341c28dd08867103c279442d816e3a1a1ddc61f21590ede26392a484631c2c837420387760cea0bcc6890b0d05d629290b680c705040a18024808b215c19082fd068e08440f581df1a6605d4022813f09320b74249933d177e09cc13b808702fa05e428e8dbb00ba01ac3838be91a46059c05480e300ce11a40318359040628144f38b35141e0ffc31f8c8f1e12328a101c2030802253c9ae89e4840725349ae89e280c7280c5068a1708020d62022c0630152215c19081df040640940c480631a66011404385470b9a08c48198163076e10b420089a3174a38ec594442d976e2cb471d89aa876f215c03183211a6605d406f80e308ce019c1accedb1d6204d46f6420380c60c840ef82fd192a05d410182790a7a0354138c51f044d08c6031817506420bf41a3823104e2080c6b24271a39608c6031832110ae1fe411c903305fa34cc0ef8347046240943988189008a021c2e6854704e242ec38086890d42058c233806b00ce11945e68b351ab226c43c5898c84e3077c11890250312018c42b83211a660114043854705fa0d1c13881670e06037c071846700d60eda138c06301aa058c19081df10ae40cc3fc806304621cc481281891a660114043854702ce442c02e806b01c60d641388a2512a2288a1accb85170e49f44cc42719eba10b2118c063015205d4031820304f214f419085c101aa13d2031c85720660c843fc81df05fa40f4102818700c6194c062910a80c70bf40ef8321192a0d5c031911482eb077c42b82fd064205d4686933d05c905d6054832103be05d481282fd10ae097c172817900ba05f41388d750926122c24c813f0a3a06240218d33010e0d1c0b380e30abe04c40338435046211b4234846f0b161b842198be910b6252a118c131046211fc85d83b2846304fc19082fd068e11ec3508433046230449c48bf482eb038c0ba423193c2252c9ae89f882eb0c8417e88590a6e142c29088570b4200148198347040607ac128821102ea037c60241758662399409883b30bba0d64118877d214205d441f89fa86b30d644fd45dd90ca17748be8f0090cb433478c81bf1ba9216e500927d13fd216619088570b4200140ef82fd192a010c699851f010d215e17e82df000209d419083470d6e1ae40b386270e052146110901a907b29840a94837838a3992414c30d104b08ac973459f83ce167a004c311061a2d0c0048aa290374a8c477879a903340b48244813845620f206dc0db0dd11f0e213811d08c505763338661010100260b28b3b02c62c7c176800902961d343f6881880130cb4065813f012605745318ae110360024525415d82ca2cec06583db0212058c3a7874d0e8e1fb409d881309b1002604d8b2902c62c7c25381651676408c07d8b2d0962057459f8627001242b45a08b370f9e1fb43fb902f0e562c843a2c1f5067505760b18b1f02ca2cec0ae83bba1a213520aec0930e8a40bc3e1867905da0cc419686b924f60cec4c7813f099605940658a6320462b8407d815d1036292c51681f516522c8425384111682472c31683bb1b7e127a40dc1df06063254405415d81960f6c084816516760574036813b0e8e1fbc40cc4d509622cb23a2c2ed06621d143ce87ed06aa49ec19b8b43131e0c34551816501962cec1ed8109029604ec26c8093102701b41fe815c8ea70c448f6875306a9204617791fa86af077c1ab480b83be420c1abd04b06ae0812403c4a91007187c21a480185da202c1aa47f58e9a40bc94343d385d24ab21ddc5a107fa0eec1ea83d316511b9e252861f0dcd1fce88081528fcb1d34817901b206a1b123e6c6f1060a1b4a3ddd02b2091080626284a50dd2036c37541ff83fe080417247b789421b9a3bfc4c50bd11a46369848308a21ba227ec4fd0d2232323b5c1f501391d8e31690748eaf38e41f04737860e4b3c6b0906f0e6716d404040db8ab641bc2c980da8e5b1964404472380ca0dea36ac4c3198d1b3625a87568cdb19cc754866c8113165404483c48013002494e46998012314233ac009190919be00493048ca7002466e464180124bb2311c00925c51766004920e8b930024962457180124532111c009044515be0048c448a93002431140cd801203322a3c009199902fe00480be8a87002467b452d80123022292c0091881021e004808688a300242284179801205e228fc009106d0a2e004828a8937002432944918012494a244c009248d119e00491fe87db)) (q (ReplayFast.packedGroup 6 0x301e0be903d04121b2467a4c03826a3ada5ffc40f08ee0ec25fec30701552fee6b0845097f311449a446558dde358439b92cf0ade19549a4464f8c9e15ba399c5bb0e65182e30588c097ef143c86449ad861a26b25fac66d05b64dea4d4c4b513511c6e38d850897e712c45ae4bf18e9a409a4d4c4b113512fbe181866c97db103c23b8c1496730c441858b388d771aec8594717841a4dea0aac1550e2d003e0aa800e8e3f055438f450982aa14223ebc1550fad1c460aa87108e37055438d4beb83c215c25f2d07f07652f768248ba8977f13b470c4ac389e213b47e949ad86162a7a36dc5d10db615441fb412f9a6640cc097466d992a19b24a3ca631609251612188389273298c56e492b92562b0a498c29f24fe1faa495d047152524a699584f692471d6c3c8828292330c1c10041fd8b4209d40b881fc91cf36d486e48bf860a168436488be91170c0c0be8243111523763ce87fc81eb03d446e48e186220bac214822b13592376033812e91a30aac02248cd861e08ac98390489187063c8df894490771d2c41d87af164122fe13d817103f121ae1648d5490cf1d6442586dd23aa2176319810909ed15863c68777061608b46c74351894e114c89d434f8ac22efa0aac155126224e448c434b8cd604944a042bf8e961fac41d89d91b52135a0aac8dd12620d441a7834b057e1acc78284b102aa058c42e434b92620d441a788670696218c2568f0490cf05545ee816310d50afe0aa816310cd055649884b502aa0afc49184d50d660b0c3f587ed247a40ac3a6810917ca23840888a6321ba24a445f88cd114f19ac27b42bf82aa24c45ee89470d66248a0aac931096a2f7449184d5057e1fac3f6902b0e9a052407d815514c6437446188d1114e18b440288e682ab053449584a911b205525f2c331029a05560aa816897bf03ec21d492b829a2f74498815512460b0c91e816906960444495434b86961bcc6a64bdd926212cc1a8834f0d6a3c125edc65f09ed2f6631391648d9f12a407586ce979f189c4024bbfa0fe0e0403283da972303ec1dd4b8f81361ed25c2c29f00892e0e1d4916c94c312a436986cf059616e42d9852502ea42242b74a5b86021bcc369411985da046425d883c94630ca433186ec944f026c512c30f266528862128cec9283313420f84cb07b625042314a17899212440b04a1583c607848dd4a09882227e624383de8b3b0bbc2ce8d7e93ab43443fe493182aa24c24b5c4c7083e0cbc2488c4d02c24b644a0c46908da3f5a49ec32f0cd636e249cc4b1114d248e1a8834f096a3c1242bc41f0c3e215a46bc76708b211747f440c3818e030c01248a786a20d3c26a88a70fd60afc3ea48bb8b7e39fa453c351069e1dec1618f0490c712a446b469f8d3e1a9436948538546214a0aac15502ce237242dd22307de2f8240dd02f0e9a406c42d8f468f93130c4b544498c5a09721a6c6fb10d1055622482ed02aa1bc449e816510c60c3c68a8871124649ec300879d20621d3401341558942112426289f9069a0d3c27983fd02ca2464431830f097e0554453922f0b9a0fdc3e4874d13aa298c35988bb0fb624f2224c941141227e4188816510c6285437d89390892248c20f8a17239622ec26182e91035285e36487b6942b28243ed87bd1175283e8bb860c941305944a08863127a1ad450484c1141d27e6235892302ca27e44314a0986a20d3c50449f9897627e4865932c94270bb447ed14914c5055605b81548c73045447e444986a20d3425c8639089247b24e5c2431b7914ce4e58601182a121c2d0853321c1283e25e885c82ab0d341a784bf07f20552506c87706a928263ea8a038f36221a4ffc07d256110ce251843293fb131437a84f293f30d441a68111089527d617e910c93e7186c04040cd819a05824f3d1cb0c5a33024f2c9e51faa0e247f549e5872a0e3c7e148aba056211c45548538486214a4f1ca631d4e17aa4eac34f06a21e5a4e6c2e9020241ac0a249cb894e033c7a380fb10863a8c89d49c98b6602024e3c4a911b1036e19183010956036a4cec1e5012118de37a8636926705944ce46898aaa1a242c241c5838a24ca4d8c1ff032508762eb821c933f130c83f49998cae313240cc819215d26261818ea8913f0cb444f496b883e11ac2314951865622d24a5c18117f92516023843a8dcb47d48a986e49287061c329429985320a5c172471780a6020c38b493f849248aa240c3bd090124ee00a8011025d24ce0208e7a89d713ac1d38f06925b0504233933c924f12cc6ae489d913a298a492c4b1095e2832490c79b06a91af619286bb0d72420c35e9057039d202e19281df034a1adc183880b08ce0504941480b860e1adc19281df267a42cc405491d85da434a48dc4c70cae1bbc19686e8922b3acc09a8dee92270c9416d824b04e124462df825d236a0822487c4b9263507fe00081fe921b12a43b14133855e04ca482c13f1c39074e1c881d290d3128443443bb89520eea36ac46b0da91f0e26487c292070bfc90d482b8086172a396c2a310550f5e2559344806f094c01b42e385aa0b8a1bec6f50e5902261eb808885a30b441be49018b6e30e2146c325051923fe169931c91fb0ba482248f785d24962479c31525a114b6151852c806700cc5f848f1848e4302476c5371ce5098e00082628a870c1c6b342e385c6) (q (ReplayFast.packedGroup 6 0x9be1378c1494171bbc5fd49f5863e27d24c8c30f13211fd617d87f48d231bbc348487185da21c241ec30f107927c61c68f548a870c341858a9a82670c34187897080130c2c004400f801e150c09948dd8cf62372366c4011355150e78b8543172a150c366497985da3572366c6cd09621c6455945438a86003c366840115762ed4176867b061a46b22a1c8070a8524fe1e98b008a87003c36685430f77100400e8bb68a87003c3668401099e2aec414830d14e20f4c2a18aff08da312a38dc10122c51b360078b550b4f10045af44d3896a1b34269810f0fd61eec597400f801e3c5a04ccf470be2025e4ec8b210132025c2d185a70e35247e0be82ad1a7523962eb89aa91131fdc39590f4910712c44d5436386064afc1b18bf08e7b1b8482d815c8db7298c4bc45f3a0922d7a2eac17d0342325a1b1c17d056d090652c87a916b507765168a63146d003e472800f03ba17541208ab726a62ad2120c30d04822ac45cc42418962090426b87eb0fee211c3958429102629b2120c4b1061a135c3f587ed0fee211c395842918364d0c5d38a0b15f605f495f41dd801e2394220888903ba1f5c51784b1119e1fb4817874d0fd61f1c42383bd145a408c51a8a33110603f498f936f24a21b6c96985cf0bea1dc465141dd91121cf448f84b1119e1fdc39587ed205e1d343f583bd03d6110417690232626298c07d80fd012e27c435992d31afe1ff43ea85a30be61dc40ee8241087e0d5499d8a99024a425449f80c706c527c61aa8ad68e7b27c4186873d09ae12cc5db4a5786062fc2517ca2f0f522af2444ca5711112bb697590f495630bbc9a54a578962233c3f587c7193e1fdc39589f114ab230455149f18962233c3fb872b0ff523962ea800f11ca1f5c55884b109ae1fdc3958c4491cb175400788e50fae247e55f80178966005c26b48e58baa003c25888cf0fda1d344728b912045239625888cf099e1c2c47287f70e560d541fd87db1531239625887188bab1754007888995761f5e186876989b21cf63fb82ed18611c6618686c585da1dea2eac5d5001e0d2c26c891f1651150e25485428bab12c446787eb0f8e327c67f400f801e2d7a1b1d02f1642168495f84670606061c60e400f955a003c6178b55088202d41de86790962225c26987ed205e1d343f5884708522dd4359901b26b22c8478280fd0be614ac39e40b58962134c3f587c7077a132432b89990b9a0fdc1b1841f24dd003e5af800f16a900de10c821b016a175438d400f955a30bc2208037077a12c426987eb0fda1f1c3a6902f14aa4b74516814b0292295c4448099012e03f435986c71e0a1b142d185a70c061c643eb800f0baa02d462a4037877a12c4617844103d6329c46787eb0fda1fc4423874d205e1dbc2148aed11ca2dd45b986b316423d1c4ec901b1e0a16842d185a70c06024c04c809701fa35c438c89f10ed21f5c007856900de00dc0e04ca7985e329a655c32f014a027c06a8a16993f13246bc90950b9a327a653c4cf0e1a3cbc67f4c2f96aa2ab461784d90fd6211c5af842916e13296182862b0da130be5af832f0d6e132409f84b1119e1fb43a6886f145a2bac529830519fe19ac610824303c630ba409c2eb1025328e2d385089943476c2144c9f815e3152119c4b30465327601591a4991711b489f4bf1a05e2fc2232c95922de0a4423241bd837a3c3a638c1351d5e06fc77c4bf1a3ce2fc20d8c2ff098e30246bc866b0abe34ac0d88c970bce13dc0088c708bcb322c2f24c979916179a61cc0810e6630e2649c1bf03723d5a601cc031dc5315625891de85a30b4417f8c55068d324617f85e90d720c8c1a38c85056a078c7a14c8f8646237a645c1e31a21321e92781090d9932162f48c012465320e26386e108d1093e9ae8b3282ff00540bf824e8d971b2c2da91ba9903098c10245018d721402406c41f101931fe29b927498f7120c8a540f985b603e416c4665a2da199263cc4c71af10d66083835898ef39dc326924e8ccb30e42f345ff898e31e2212c4250bfd11866eb84608b83082c62985c08bff19942ff4c73898e423473b929898e314340ca4c5f8a7a317a637c1df05fe47ac8304c6b964226fa24cc50b2331125e24c849698c70c840ef82ff20c2314c27a85c081e305040784c5fa32a082262dc17d19ea40f2629c20b0a7e0812628c6bb0b79125e24b92b905c912761de80b70939313e26385b50b76151c0ae90be9897107c386862d25b531063708c40989318bc8af4c47883e117c034913e93230c441858990988b0d5455b4a9d86160c3454e4c43895619ba620c90102b930fe2b788e8987745942f6919c900f11bc20f8806982311bc96c865b88de196c6084c3388aa30ca4a8c1df12a122ce37788b2940740ac5014c3983c6082a458c6b903be22c261bc4b51da930ce6268fd707b530be37688b50abe077c2f34c2d8c520572615c547010d309e2cc92c6984730043754c1f824e047c0124c1d85b2082a60dc22d0675093e12785150365272e15189ca8b7b16f42db8080982f188412e4bbb89622eea34bc6970d4a09da60ac0011d81241e7ef81d3120e3eea576caed16e6411c5ba45798af215f404040cd86560332609c42508c527967858434859f27941674c11883e17648af4c0f8246056424882d91c7d302e00f8427237530268fa91530a2d) (ReplayFast.packedGroup 6 0x13da0d8c3fb1309047e26787030549014e08f8053096a135c3f687eb205606c486e8aa28363003c464874d063e0a9c0d8824f94c62a5a0d8c2431aaa2b4a08fc0531562003c0268053023e06c43358c79001e2adc0e4c5d50c9906c633584f7156d047e25a814d0502047a029c1b1001e2324026834100a506c625a84d70fd640ac824804d001e07240d884d306b20bf425a84d70fda40bc1b887e3049e2fc41a28d8308c10d66007804d03620d62269c1b1039212d426b87eb205641243f6902f06e21f8c127835905fe1fb4071933d17e211862638345055232447a54371a6ba2cc2127d35d148d06c60e484b509ae1fac815831902a60424824824f14e23cbc3358c7906460bfc1a2829d0abe06c41248665033e119a127c7ed205e1f8c5da41c986e212d426b87eb205641240a684cf0e06093c13f81c886e312d426b87eb20560c640a9810920921fb48178847029a1b743198b75176a1ffc823837108ab13dc57f411f89ae1fb48178ad715aa41f45549047146a2a6417f829f0369026608f800f01320d7e0b18970823f003c08f809911922b4c00780990503053442e4217863e0a9c95482cb1aa90856531897e81330264007811f119203b60b1845481330d7c007811f11920134029c05305560bf426c87ed042a0bf40a684d90fda4d745c88bf11681014e029935d08c1014e18c8c372602014c26c87ed205e1d347b991ef042e174c0b7828101da02645a04455938213643f58847085226aa1afc11f0683003c18f82a702c62324597421789b21fac35a91ef042e10fc17d83fb1625085610a935d168d08563a68bf126ba259a0dad02f15ae2b543f19047146a2fc454c411f8682047c26381b5042a1b921a0c4d90fd640ac10a84cf001e047c0b1804d054a0d04824841712c90d0626c87ed205e1d343f5884720560a94554935d17c21b7491191d5154a228455380530a9a18d40858096842b003c08f8f2f09b21fac815827f02c615dc1528ab7209207264b9854a836b003c10a84c7023e0c8c37481b509b21fb40b18341068e134c7fb845525e63f8c0db81c3039607241078ffb1c2614a41c7835e86830bfc5b94215823e06d40078163054a258c1548341156e0c6461b84d31f0608540e190010bca2af24b1c00f009a047c0b182a5036a13643f5902b12c6412426989659f0622ac127496389b21fb43a68ab726ba0bf45158bf1154d0a964b289c0836b13643f6874d0fd6003c18f8f2f25260a9416582ff02c606d46aa88eda5e62a2a0dacafb12c5047e0078163036a047c026800f099e1c0c4768c08946f1fac815895320922842476c4cf0e061b843268ab7098e06c44ac8a37174d1936191829f21ca17fe2af8d2a89a7133c20b41b5899e0134381800f023e31e4604418d8c5e04140c6411f801e058c007841f009a06d408f84cf0e060c8c8a085ff1905047e00784cf009a1c0c0da86e1156a107c2639141190628dc093811f174e0bfc233855f0cc906d6007834511da133c0268703001e0c8c26386ed156a105c32684590cce31e471e81b486b313643f5902b20920c649ae84d315b6213459841b5836a006c008835891db133c0268703001e0c8c26386ed156a105c32684590cce31e417e82a922ba23b403a8bfb16e52ad6007841f099e01343818323156e450455a8c830bfe175615482fd0baa049c12181a10bce166c754814382864bf42044ab5899e013455a870291db31dc0da80e7266a30144768688982b01e40734bfb82fa119c6b88c5f18b52ad663c8ab4974f1efc26c4b7389b21fb43a68735157b13643f6874d16e528ae5168a2a8c9b131c63c86ed0c9a2af2026c00f25ae01325c8c4d90fda1d3457d8b73a6ba2a6e5168a4a949f09d42d0800503fd062e2338733041608240f182d90316020251bc319190d259e5168a4e88c30fec57242af820a0092119c46108bd01360268a9b001e0abc4b3816316ea08cc4b9885d89b21fac423902b12e22ad41fd91d50dba217454b497389b21fac4238429165a0e6c18f829f165d259e0268a9b001e058c15784d90fd640ac51b4963945a258a4b2cb7312e608cc1fd89670aee25925b9cf73137a18ec1fd898f0aee261257dc4b309ae1efe3f6874d0e6b28b44af404d801e4b5c0078a9b009a0cfe0b18401001e2ecc5db8abb13561ffc259831b247a2cb47b984d5021218cc3f684f70e9a298c57f404d801e4b5c54d800f067e01322a5c9af26ba0fec5998577160101360b18b7508822bec26c87eb108e40ac2f480e301ca03740268a37238a0dc42bb839b0bae2ada1cdc3fb15fd0dc655a8429165901361c1900b1f163a7c7348e2107360e9c0268fef2026152c1b881bf0f7e1cd480b4afb88da3fda55bc3fb152d28de57d8ad2867f2a6c0078a37068a0cfc26c87eb16e62cbc4b88ad31aaa0fec55b4b2f89b21fac423902b165d2dce26c87eb108e40ac5b98ab515f610a47b9863b16592dd639484d70fd640ac5b9c9bd176641245674b5b8962233a597cafb085226ac1fd8d5504862bfa57dc9c120922eda55ecff51efa08547494ab784862a5a554caa926ba25d255ac97115634d745514a9b938e003a52cc6f30e6634749af4a3782c6003a0bfc01102fd046618a81189413129c50449e7860a279a240c6b3090126c629f89b08bbb0d142ee446588ca3682517c4571865)))) (q (q (ReplayFast.packedGroup 6 0x1bf40bb403382c6005c01980ed002e268c01984b3001e005c389832120564acc86e82db09a62ca2019c143002e268c9ae8b29002e268c25a800f09aa1fb44378af9170a15dc3a680330de60a645364033970a15dc14f82fd0e9a133c381803318f2229c99b821f024e024c2048ea885330bdc1b54143801e005c14c89a3203e1ffc0a18b25096621bc26a893115e90a6600b829913450dae0a480fb0c5a201214ccba109b21fac815884723aa1b7408482990ffe18cc27b8b2885330fec57c4143863a47bc1f79290816b298c4be4033a05e29ac5349047128a28ea00bc033002e050c00780cb212a058c20086b9165a169c176830b1b3a0f4c43d879d15fe29c433d8299176900ce00b8143001e032c84a8033016a22cc1b582ed076a0c2c6ce87a30f32135c258887b14e10ed6525885d096241f45a0436b81960f6c0918109212a0cac0ef8cab221640f40c088f711821e8c3cc84d709622bfa0c0cb2d0962233c3f6874d14c62b8205ac0330286003c05a80cb212a13643f687f70e9a1cac1768d9d153502d60a18017001e032c1ed812302c6425419584cf03be32ac902910b1a12177c81e82b3016a1c341838205092e0daa05ac8df1f5231fc0c080e503ad00ce019814302c6005c05a8b5e8067005c0a1800f01960f6c0848163006613643f687ef0e9a1d1c1da81dd027203ec48643b5801e032c84a86b90656133c0ef8cab0532481418384971a12177c102836b906e039c39484168067058c06583db212a133c38687671e4219841b5845908ba148446b8ff71d32015407180e5082e398470c8f85070600cc7a8853b07691eee20c87d489c7060c0eb4405896212cc5b240178286003c06590950f96101427180170012201c43d8a8911ba292a00bc00f0286101427187cb002e201c54587a917a9138e19580cb214a048c08e90950f75062e2af90a5023a048c0c544058286058c2d3814302c62dc40078143080a12cc26b87ed0e9a28b40b18a52880b0cac06590a5024604740b1909503be420c233910b0b9a40f427183fd080a039c03e8b4a89c742542718b708f97050c00780cb02c6425444187cb0012007443d8a8a8f97003c0a1832b019642540b190a5023a048c44187bb83be420c233910b0b9a157c81e87bb0f96062e183905903151f2e8528109212a4c7c3e54883963e2db49228b7090bb1ea459847cb8f960c2c47b893f162e12c44ea88ce8f972ccc57284b10f96233a3dfc07d01cd1cf63f68b5a89c712cc27184d70f962b62394c4a901d611b421a46e58552486a326c95f0b5626fa2f2c34524fd174e192910c88c30314064802488ab08bc4ef43f587ea3e82217cc5304e1050e0a18f1686830cb4263922f0bbe237c37486610bc21adc0ef830705321ccc4a592b685330c1c19681df1a660a642458005267a168405290250dae021c0c486190add0a6619681df189e3a0481280a5031230aa0a1c1430682003c14c92d7137d0a66464829925ae2f5214cd2d7096a0c8414c902b2566437416d84d316810a663a58a63145a2c4c4688a8882870d040078143053226fc4e389c085330a644de9245131d0a6625982990f7e135214ccb85032f21bc4c24143896a0d040078461032e050c9ae84d50fda1d3454d4143896a050c9a084d511da1fb20e4ca2d1515050e25a85d509aa1fb43a68a2d151e290c35c8c79114e0bf4121829f00ce087c0a18298832f12d4007832105fe077c2e985e50d6e072426a87ef0e4a065c22a80451a6641942d085bb000a317464a8467019209c20cbc321098e1bcc0cb86e90bc218cc3308a588393193453181c9021e407c21741c9968a2b8c37981c88c9b12d43a5902b21ba2cfa2f2c00f0ba64d745a045d5896a21ba2e9c1df05fe0c845c285d32682202c064892d116a08e41248467040a05c492e8b148ba712d42a6c4d50a971fb43a6852994c62c4a230c4b5064221943f587ed2056211c959874d21ba475436e81df14c628b40848633148213dc52543418682003c3d4846112be1184464811f05fe414c3f68461119e26aa230c2fb0f52232419084b508c22a2c15f92b3209e0b6c52584d3854e355215fc2fb057d118625a88c905fe414c93e87ed119e2eda22ac7eb0fda40ac3a690dd06b3298c5724341801e0d641a083718f52257c1afc84d0f5221949ae87ed14820d24525434185fe0d041684359867e0bfc394901f09ae0d0682987ec867f1ea454342d189aa219444142a58b562f520e4c4c706461ba4333866111b2122c7a5873d0e66078c1684053820204248b1404d8c5e10ea007c04d15660724026800f00a603b64648ba480a7003c02681c901da0c6402982811732271c5cd40538632014c140c0b72521014e5cb8b9b10ca4d7491e87ed164a0424817866b00a507260268ab3009a003c076804d00462e52076c163134502665318a9080a713dc8238af4809b014c2008abb00a61004007809911922edc0298401009a2ed433d84b321ed0266029804d001e0264200901f176a2edc0768163135503b6980886526ba04243f68b2d205e19ac823845481331b64029833f001d014e04c805306be003a04cc00f0132232402980ec823f12c425989ae8133047c0298099009a003c0e48323083e11b463941c9899e1c0c0b182a4823f014c026800f02c6047c007816300a606c463c866b0392) (ReplayFast.packedGroup 6 0x1bbc31087651ac216d4348441781f23c5c197813f0d72003c20b84eb819622841ed441781f233fc78b42bfa346300210ac163042a003c09682bf1106011415484af09aa1fbc3a384cf09d604549ae81390276254c36680fb00da0d1477a8ef718e20e9c20b44eb895e13543f6874d0fd640ac31e898e857f03e41918303057e0d1c1548e70857f085425784d5057e263c08a800f025a1fbc3a386cd068a15a44a9813b1dba3b6c03684eb180915a609d8ed11dba3b6c0df84eb1dbd08560b18214885f2d6c5d4421581f2003c0d881c38de61f6a0d8c215136505fe007817f0ad2085a0bfc1ab0362169c25784d50fda1d343f5902b03be0bfc07c800f02c604b436d86f3073a188c366842f022a32c477a88b101c64184102817f038647a2311c151015e48142ef85e10c451b6e0b184af09aa1fb43a687eb2056065c31ec8e302a20aec0578c630126052a2d3c00f02c626a426a87eb0fda40ac3a6893921ba1f2a0d8c1ab036110be53189768363003c0d882bf02c6065e2578196857f134c55841b182c610bc0b189a90361085625a82be83631fac3f6902b0e9a169c13190490f9506ae07c86b9099e06c412181ab170a24140b441ab842a06c40078b67060603e435c863d03563084394835983c20d622e4c24305421b6a1acc2430c5a1cf413d41ab81f218f425784d50fde1d1c1818329001e18b48e585bb0b6a1724763808106b247f487281ab22390d66316824306060a8444b835904f5225e13491cb13ce4cf40ff463d84860c0c19486b9099e18f409f8c210e52350c0f082430e7a09cc1518f890e1a319a444d02f0e9a32f2394c17d0e511cf608281030ae2030c1ed47298d720c0c61081e10652090c09f8d430312061c2928571189a20741ed46db94ba068424442158362085414f80f9073a058c36d84af09aa1fb41818bf1137d1b6e25784d50fda134c14f830317e22b4210ac1b1053e03e4007839d02c610bc00787ed06062fc45e241b1842a003c0d88217095e13543f6874d0fd640ac39480af0196054436d47298e9a07ac5318728842f085c147c74d0e7a2d720d8c215001e22240b180f903be0bfc35c81b110160e7406487d9051d06c625784d50fd640ac17f81b102a202bc63181a508ce24b412488b083631b340d848899112058c4d4488989aa20863f687d78e9a251a31ec99509a62ab21acc0fb253e265210ac00f042a0d6410a81630ad32274575435982c62d9a10ac359095e13543f6874d0ad208540d84569895e135426987ed0e9a093a1acc359085f26a426a43598fd61fb4815874d0f960d64200826286b312d442e904904c7298c57e421794c62ba20e4c4af0ef503e646e8217001e03e45e384af09aa1fb43a688dd039106d6257826281f303e40da8bc7095e13543f6874d06060bb40a5809306b21b14184933b1322077c065813f23963254217435985da13543f683030ef60c2c99d9053168d098e44484d4836b06d425784d50fda1d34362830b06b106d659c894a81f3258c3eb84af09aa1fb43a68897095e13543f5902b265a1c643f6874d04860c0c176814b012603e44ab81b504862b5c45a89dc81f30bb425784d50fda1d340a580930fd640ac996871904860c0c4b281b515ae03e41518838836b0c0c0ef8821120903e618184af09aa1fb43f5902b265a1c643fb872b12ca0bb43a6814b01264cf419b82c30612408c07e80fb0fde1c948178ad7115a06d456a8d7f0d8e4afc30183c9030e098c78281e1083215c407c804b012e18f42b4867e92cb270c829897492af090c4e18957116b0a8441c47d78486050c4da87d7158e241406586bc8ef3090c193813f116a07841818d430ef11f5e3eb8401175d258e4b184af09aa1fb43a6896492cf0fdc782841b86d20d9c20d809692cb298c58a4963960e298c3a687ed16b62eba4a5c3d3160d24fe15191dc9263306c4b848978662225c0138852921b306c56048ed97d610c246fc7a30f321f4246ec01d042d235e4678ba883f30ba4117817303f20b1412a48538c42214a468c4f705ce019c88e91728b4f2a7c86e896c842f085c2d38b708ef30a8c3108d3f23ae126c2b890e48b4f003c0b19331178e13543f5902b0b4e1de2441c045068a1f6a3bccb43183227022d3d33109aa1fb43a68a63145a169c58a8b851515169e5e389c109a62b4a10bc00f099e12cc10b816916ce13543f58847105e2c7c25984d50fda1d345168a630b4e032c394caeb14a60c0c405905316dd169e2598aad0e522d7a10bc4b302c6085c29084d50fd6211c417898f096613543f6874d0fd6211c2908a630e9a1cd44c282ff170a0a7c4b88bf11e4e26fc95589bc842f058c441816311a2058c25989b309aa1fac3f685e524fe1de43a682170b4d23464d98ac1096613549808f730fda0424319874d09ee251a450c067025d225e2678020857f2cdc86e902b057e2f12441cb3726ba26ca42ec897152520de5e287a914f11f2e53189808e531004650444388861f5210ac4010429169e5318a2d14f628f4922829f1491148618e88e289a70c6447144978f3620ec88243ef86160c3c4c543b5861e31d21b5d35d1631050e17684b5061e1dea019c0f1020d005e258877a801f050c00780cb212a005c0198b5505da0a643d1879909aa12c45ca429980120cda0bbc30b11b5050e0198f1681db)) (q (ReplayFast.packedGroup 6 0x234c04c824f02a2025c19f4099849e07fc0a88099012e2c6417687cf0fee1cac14c41ff9e2e05461af80b50386098a05ac24f016a025c3e787f70e5605440ff88c116b107fe3e787f70e56025c3fe8b5482a3025c04c8151016b02d41af891704c502d604c8097001e07fc05a828f067f04543e787eb0f1a12bc19f893516ad0a3e04b809903fe0546007826306be02d40a887cf0fda40bc3a684af16562c6496986c50406150c3d7839b148905463e787eb205612bc1e4815105de0fbc3bd40b5964e2d4c18580b50d8907fe0b1800f012e026414787cf0fd61e340ff8b2926ba269419fc63f05110a3e593935d067d07fe08a8111131505461b589928133098c04b800f051e02641af86b906522e74257815105da080c3bd830d060a3084121813f156624140ff83610542281a0a8cb550d720c1461086f30a360a7c3b3859b0cd214942448ca50a7e33d205ac4b11725026614784cf013205a413186f30aed026604b800f013202d43e787eb0fda40ac3a68a6306e102d65a9814313410266147826306521ae404b800f0de60c045ce87cf0fd61fb4815874d016a134c0a88099015e218c254849314b648a430b86291016244c1d480be851f003c04b826306ce2e743e783f706be2e8c3f6828f16aa1fb48178b210e9a27643fb872b0e8a299a1fbc3671e2d0f264d3932d16b10dc6573932d01690da632c8c4d0abe090c09f83290d724dea1b3c00f012e2e741af829f04860bf43e787ed10722e8a1afc00f012e2e743e787ed0e9a298c57c433f82c626820dac3050c5a06d2131c09704c62e9218bc3170c8a1eaa0ffd1cb0c5a165c13a81ff21250b0e254862d23b9098e04b8263003a2d52131c163012e093c29089a2849f025c0078b9c844307940124215854625120c0c101044105fe181813f064e0a8c12191fd23ae09d46a18d3f04de126c476412f92be08bc4a940f995822f744d9409782fe04bc04b800f01f212bc3e787ed0e9a408c07d8a63145a0bb45388a410ef60ef40c087da836b0a848fe4181a3960b0c8e7818081f329e4516874d06d1025e04b812f02fe03e4007883706ce1f3c3f6874d204603f417687f70e56367451687eb0f8e12bc10a8a4b0cb231342e68a890e9a4c4c516902f0d664b4c1e48a711132106c3cb409782fe04bc00780f90b4e20dc25784d50fda1d34516902301fa06d404b82158e9a28b4200867b14e9025e25784d50fda1d3481787eb0f8e132c1978a2d095e0cc4267870d1512226453886eb1afe180c1de85cd012e0fda0dac33f151906ae183835e832f03d41ed418189521b2421e412f801e03e40bf812f030206ac25784d50fee1cac3f6874d06ce065c17690231b3a03ec1cd8307154618b4121872904f5065e25784d50fda1d3412787f70e561fb43a682ed14c636740cb8ae083570c341b8418183561ae40c08263036a08521cdc32f027e1ae4275435f8486350c2e441b5827e2b040da90330011098e18681b5975212c436241818ed20c34185830f030213643f6874d04c624e4258885d032f032c4054181935221bc4c0412f82fe03e435c800f025e12bc26a87eb0fee40ac395932d06be06040cb8303036a077c4df8c2105da36745a041b5895e13543fb872b0ff62b420cbc4af0a99060625784d50fda06d40c0830320a5060625784d50fee1cac3fe87eb20564cb40cb81810cb231342e684af09aa1fb481792d30d661d343f587c70cf6408c9898a63073603f41e488b912cd106e20d83f6836b12bc26a87ed205e35fc30087f70e561ff421781b50a521fec5514529827e2624151872919e906d625784d50fda0bbc3a681b5049d10be25784d50fda40bc6bf86010fee1cac3fe87eb20564cb40cb898f126225c4151824314ba28da1afc00f01f205fc09784af09aa0cc4267870d06be0d9c09f832f1e421d9c2ad842f03be2fbc2a5442f82fe0cc4267870d01f2003c09784af09aa1fb41af83670ece3c842ad813f0e9a13ec600867303c62624294435f8662133c386812f095e13543fb872b0fda1d3435c87fd06ce04fc1978f210ece17342ad835f0d22077c5f784af09aa1fb481792d31afe1d343f587c70cf6408c9898a63073603f41e48b11117210bc1fb46919802093c55181e30c7b0c0c6104623861a4d0a2d3c36702fd10be301809686e312bc362436786623c5a1afc4af09aa0c3446a412f8d720d7c10a813f065e0d9c06583db00ce04bc3eb83698fda10ba1b3cba90962233c3f687f70e9a40bc395890d178a35fc9698947123e28621afc331099e085438687670c660d7c06583db02120a6c59b82ed24ad0d7e10a81ab06be12c45d68ab905de2bb21afc4d70fda1b14817830d135a2b14495828f8e524afa10ac143136506c62af85e6835710045d4417f82fe003c0d581b1095e13543f6874d145a294a04bc36906ce025a0d8ca51051e28b20d5c16301f206ac0bf81b1038603e41918215042f1bdc4404215842a26fc1b8833e842b12bc26a87ed0e9a28b4544835f150d06c60d5817f01f2070c07c800f05fa06c44d488d70fda1d3410a8909145a29f41af8a7a842b28b44ad41dd87063d320d5c17f001e06ac0b18217095e13543f6874d03b906ae0bf800f042a06aa20bc1b91ea1085625784d50fda1d345168a63148106ae4d48ba91042233a0bfc1ab02fe085420b45698606) (q (ReplayFast.packedGroup 6 0x2145668b3d02c608ec4dd8a63021e43f43a54219831602140b189c7166a08620c5c08502c615340c58bcc832f0044083403394c61d3c3c4810105e6035c18386b724ba095c0b88601040a12a4052803320e9062e042816326822c244db8181177902165b580d704b2062c28d808525420a1a0c5c259010a0acc0cb92a10e160bc40b480d703be1a1c065832b20b241447dc818b0c1d0bc61e98ade832f09640428197161209640b480cb07b6042447b419781ae077c1838adf07a60b04654925d027e032c4a88171032e32ac102408581ae0214405408f893e1b2c04742b5861e0f249a1428d85d20dc419b428787a62c2212ccb6b15922c24114c30d07a50876062924a836b045404c413988a60f8206bc139179a06d45b5821d0452035c0da8b6b04860a7c161422982722f340da8b6b04b2087659d8163136e4b5c0b7c7ff1791035e0da8b6b02de035c59d8b0902722f340da828716d5035e0da8b6b063e0ad490e8a1f161229fc09c8bcd06021adc0b189b702020c749708bbd0952485c10e8ac901ae0d1c1b986d3245214f430b828d034e0b8a06bca1f0cf20d142f2874b0f0a28b41788b9f0c02459406b8606843b08a410e42b5836a2dac5848139179a096459d828791e6058c4db4259836a2dac09c8bcd02c626dc0cc854a827306d45b5813902df4b5c5e44139836a2dac37987db0cf205bc53f81b516d60bdc584921d073a058c15a89b7268204045de811125c20b0409c874904a905be0da8b6b06461bcc18092930b8a058c59d8bc9136e05bc4e38bbc847b18b48e583d703f631347a28305220e18b48e583d703f6032c0fc41fba49a4c842b741f98a860f6c1828c4d0fd20a1a0f6c1e707c507665508a9511e62b2a0dac1b5173e29fc0fd81d916762f34255833103da2c24460879b108e1f6c417870b10ae2ef20f6cb3b179a08ec2ff83110d6a0bac1aa89cd0f3607b421f41d983f62f3418881d9036a2e7c2558a7f11f6032c5d89095177a1d4c5e48199143e08bc882879d0ee61e1c30f8611143e12f453f82eb0d7e2c2490e810104aa07e412c823d0a5618244118d5d101e173c2d641fb83b229fc17581b5173e088c5e481fb167617ac4db80cb07b604243058b090a862ef430cc63f24ad182e17592588bff0c2c17588fc8bd72ec425f83b483f706d45cf81d903f626dc06583db0212167c8e5821981322c220fdca7f03f608bc50f819903b105d62f58a610b6616e430b856f02e907ee18781b5173e076453f82eb06661e6c81587b1177a150c3058b0883b307645d88bcd1592238453f41d983b22cec53f8ac903b617fc18682eb036a2e7c25586b70cde26dc09f84cb10261e6c3ce879f0f1a1dcc8d4874716120c1444a91cb0fb60f5c5e485a10b6618640fd8bbd0126429c0ae83c107aa250431b849083b329fc56481d9176223845e641d98caa26dc56485ff14fe06d45cf881303b2204c3cf87470f361ddc0ed830d161221f408483db015e0862337cd051025195653f8ac90bfe0c343be8d011591191620887be8c77035406e86410c6f12ac31681052259186667d87e101f608e445f43e38b3e12ac9928c430c56178434c41d9860a04fc75481d9196a12ac1ed8c5901aa03742d983e283b31e7c3a3879d0ee604fc1828ea903b2441c1218109239622fc07d81388c23090c49f460b861e284a118c305269a08c2303c58d1e3117ae6148a610d9e18a42f081748b3f132c2d985b903fa1a643b3856f0d923b1a27dc4fb1461150e2a185b30b7230fc0ae86191441150e25593251852310c31585e111d113ae07d9074850f0f5c19684ab0d6e167c11382db05c2067405f80eb084210f2111c32d0dde4a541438223059613ac2b7859f010113ae377861121890a1e28985e117f107f62d985b90a4906d653f82eb145a1d343ce81b51b3a2cea0dac1b514fe150c0fe8bcd062228b43a6879d11d6204c50f8199159107f6516874d0f3a1d443ba874b0f1a026c17586ef1c6e13ac3b38b3b00122ef43198115050e17ac4758b09143e188415681fc8a8729fc516874d0f3a1d2c8158331136e0c3c3d88bbd09d62f342a18db1167606644758a1e89d7246c4098ac8843b08745d841b5836a2cec1858606836b06d42758b8f179913ae0da83310e162a1418883d30fb628fa0dac60b066229fc4db84eb145a032c3a7874d07b61d1c3ce8109067608bc04c8139143e2c2407d81b48c170c3c303c87b14fd17fe1158a7e85a70b4c2f6c2db058b091c13841fd84720b1418281fd0da1172646583368b4f1b2486d454d936e152e56480231761150e2758a7e8a371bbc28d448b860e077c103904b065a1ae46998189010e17842ef8547091619ba194c329258514a619490e50bfe1bb228dc32d0caa120c91786e90bbe282a288c3071016035406487d920961aec0d3873282df20543ed8b0882db05b40b7843e89d72b244148b6a89370a8413a4201860a0802240c4b7077a0ffc47c442f89821ad43dd88ee88374aec4434335861a08b419a440185f61f921fbc76109010fbe0be903d18b617b428843c991561e6a1b8d03b04b10dae31d860a84c309849064367860e16ec29c86d686c30ae42e982b686bf0ee42ab83b0867f0044068428f8c0e21c2131c6f5246d093e32b863683ff04243e44181822202660c08a62812f0d7c05a830504c6) (ReplayFast.packedGroup 6 0x61497b41b18362166c4fa4299865e04fc79087671802156c0f1866c84bb0c4c31f81150fc2113411c8419199107a62eb8b5e816b02d400b81e884af12c420184d0846303ec2b941e983d20c6c1a041e982c62dc205ac01702c62d7a00bc0b5152e02d4176830d002e2bfa05ac0b5087e07a404b40c7818e47920f4c2ed0462095c17885450fda1fdc3a6872b204603ec182832f027e18b48e5825d0b660a641218ea923fa09ec0f482a1002626c2178c25704620bb433c8331099e1c3479087670ab6129c600916d0a8a16643f6874d0296024c1f24257803a2b4a118c23104ae0a1635c84c9027e0bc48e583d5214d095e19f82318662133c14283030462007456b825709261fb4121909506b222240c380c2850b0cc433c84cf0e161f6c142801d15ae2afc12b84b1050f1fb4101874d205e0a1a21fc097016a13ac2888acf0996189c2a5872d0cb20a8c19483590242157c29484530bce09f42cd843f0ae1152e2a287f70e5629522a2c4d50f9e12c455c4511959e0bb4313849304ae1fb43a6902f0296408c04980fb10a62b442b992d289f3457408180f7232513ae05a84eb07762b3a275c49313962b3a249c2ed26764d3c12b439d81f6096212bc7d109aa12c455f40b584ae02d2178c30509960cbc35c813f0c5a472c1eb90a709d6459417885b307820414517815d0739095e04b849304ae0bb418683370f3a1d3481180fb09d712ac3b1436981520c0c3b38f210ab6199212bc2570662133c33c870d05da0c341b48f2f09221dea1b4c2570662133c33c870d0ece3c842ad918504ae0cfe19884cf0cf21c342a2425785da0c3400e877b09622eda05ac257012e02d4224833e86a3097405485bf1ae213ac3158305220e0984265832f06a2310415b8369189913ae054891086d302a42df83050cba061c45e866503c215741ce433f812e02d40e482ed067e0c34198938f25d22f0a19fc0b503920c342558331271e18b427588a283930c1431086ef0da23c848838b82816b02d419f8303065e1ae4198813f099e07243868f210ece156c2a28bf4839307241b480a909f20eec288822d143205dc4f444f9855a0fba0e4c3bb05da0c340e48bc4867f02d427c833e8a8b3c84265832f0d7204fc28dd0a7077e321227cc4f90169144685787a30f32124426a44f98776124e38c8491895e12c45d44469882214ca21fc0c31c7d0f8e2588bac877704fc35c84cb0cae26648538bd908de311c1339178867f0cfc38c8371895e12c45d54359823645721a8d09518f224f4150881c867f0c34253841f0e3212c45398bb9045640fc2ed88a285e3132c35c813f214e0f041df841f189205744b58c470f8604141a8425785e2095a118c4ab0b7e08c2178c2f10662133c19f870b0b5e025a19fcc17012d0bc619f82ed061a0cc42678a8b0456204c45187a301f61f6c3cc870b0f9e0eec178433f85da0d64470833e86b312cc1868a710456247212bc09706b2095c1868331099e0dc438485e912020f8c5e9862702fe2d0c0bb8bc687c70f8c5e9442783c238fa1f1c4c90c4e11bc608841f17b2196c35481232136117a1e4c6270846040c34b9192873b285c2488469084e030a1b8c2ed17761dea1acc09704ae0e741768303015217a4480835906e2249a1acc2ed06b22ecc12c8c1102060414607439d85da0d645da4373a2ba030a1b8c5d70df22ecc3e783170fda085459643598bae249a1a0c5d723dd095e176809704ae2a2c19fc9270bae29c212bc25717a6204c3d187990f9e0c3411588a301f60964178c30d175e12c486942878f5e4b4a142ca3326a228d2130c32f0ad10966313913684af237c4094177895e05da109c10f1246053c109921884330c3c37141b59a6e35520abc31902ad06be8b6850b20b906b687083bf07c2463450441a3a67238320c5c069025505be009833e81af01ec03b8024819b3f9c8018e97111e3fd2019c0d7060e1adc019816f027e062c0ef86870656254464a83571a660294233855f0336019c39980cd04c2120c992418b82de058c01987db0316035c019816f03461de404281b5035e1a940d68c6100ce378a0d7c6210cf2094435f8f6909f239dc0d791530ab206b46308067103e3d7c2a28f6b1ec6376c76890f1088e0e3c67841b581ae05bc0c5803303461de404286ef01f606d45b5901d0f3a1d3481141b5963a200459e41a38066068c3ed41ab814a315a0d1c1a30e1633fc0b741a381ae0c1c019870b02de1ca435b83591841062e06b8033060e1adc0be818b0c420ab43e28cf5264603c40d1418b80661f6c06b803302de062c67f870a831704fc19381aa82df00cc3ed816903161bf437989b7167605bc5e641a38fb6472c3168c0714ba119c12381a30e65062e06b8033048605a414f831f060e18b452791ca810b2dac564822d143d00ce042816325ae021406b818b060e08640198adf1616260c3ff8b0f0de60d04581863f23ee08e44318493116100ce12b8219010a062c19080d703be00cc12c823b036a26e49389264836b23cc4db4033810a062c19080d703be2cf40da823b00662f0212cc98d2566499212bc2190316035c04286f306822cd404c4219810a062c19080d703be14420c5c08525ae062a0ecc31526a9062e584818b010a08640b181d904ae2f220ecc1d912dd095e59d82f3050a499210cc18b0432))))) (q (q (q (ReplayFast.packedGroup 6 0x133c0f6824322c207ec2e1925b001e11fa0fdc1a5027107b624782b703da0b6c0fcc22720ae417468c41ed83da436c63d41ed838e31ea024c049012d07068eb818d13e501260da819d000e1104128802b0656072405c8049059a089c033855f221646dc08d845302ae039c2b8833f0eae00fc0e38278809309440158007088206740da81c901720cac09f919b0382090c090811b22c204e422981c722e20124073937904f502e6267841108fe02e20e0c2510056001c220816303920adc49d8c6d2632019c01241b58fb606760ce8096830715bc2108182833b094401580cb04a200ac26781630e1a1c2c0da819909560c140038441065604fc1ed80f522c2067499285b903f607e20cec19d091106d6128802b0196094401584cf02c61c2c265870d060a24dc0038441027e06d415b81ed06c106d6267870b07b61c34255862d239611248ee859f01e9060e419930f0add001e0b1800680430bf43724007812e00840da800704a200ac0e481832336133c38680b9019607c40e040b981960cac0a6821101c6039420891411fd202e474c8e611f0a3864286851309ea161480491192009060e128802b03060726195813f03be0c0c36180a9192a0d5a0c1c021036a001c8cd8182838f13d48c64183804206d400384cf08fe104425382510056032c195800f02c2070402480a7014215c40e4404982ae43841f083bf231a170c9bf8537020a040c1d985711d39003e208848f18f60f7c06f84f506fe0eca003c2510056032c195813f0992003c8528123023a114c0ab8a17024e0944015800f08a602ec0ab84570092305400340bb83be0c0c7a0400788a602ec00390a7094e04e408283bf231a41d205dc0d707c244941d94049801e133c38683fd01ca104426c80070fde429c25381050e4a0f5483a80490c0209ac0c1858d059e02ec3408e891c923db47db8fa1223237d20dac0970042094401584cf0e1a06d41cd8ba901960f6c3b383811e42177c0a68211038e02e40f8ce991fd20fac7fb40b9878e3a647f480550053038c0728e611f0a3864041802901721cfc39c809d0ed607c480491711ea1071e128802b099e00843868f21038e18bc30d856e838f094401584cf00421c340da847f08220e6c3b38f21038e34641e083410e7a2ea40e4c4b116ce002414241c78bc2032c1ed8bf7053619ca0dac0cb07b61d9c79085df001e116422d8c4902b9008604b84cf036a00820e0cb5d003a2eba0dac30504a200ac0659107047a0f6a0cfc0690391055e0f28e3e824f107c8e440ef87ee055a018c50f0a1619da015c031035e134c12e8017035e00c401580ef0486025c07682ab05fa1f3c4df88390fd903be12e8017035e00c402789170057134c04b84cf005603bc0938449033d049e077802b012e11042678127033f1c0c2bb4127853e090c25382fd0d6e472c31683d723ba16cc40291d704ea040c494819f034200941a983c1099a31a2077c02b009f263c18b89c080570bf402787cf0fda071c4de8441025a1f3c3f787250e8e1fb481787eb0fba1e34257898f01de0c4c08a863f0fc233ec09d844f0cfe0af401591a50d8d03be08a908e809f070c4df4031802e06bc01889b306324a4405b8ba8806309740278030812b054c86e810917b62d02027c1af01de013c18c84b52522135405b87ed06920252027c127009e02dc5da8449001d049e02780b726ba12d426a87eb06322edc5388b2d0d6a076c17b831f053e06d2077c319009e02dc91e8109114e02569ae8b2c809f0c6494840379356175c4e0403184ba06bc00b8031001e03b44df804f001d00c612e81af002e003c143803112be26fc05480371876254c4d5899b01de095c03887ed0fe24afc3b78171038100de15483ee80630a1c00789bd137e30ec4cd886103b607ac4d584b10806095c9ac8ca10fd61fb4302860313821ddc3a6902f20364cdc63580fd0062024c04a81f50b4a049c4c78313006d0a1e00784ab11b2270418d88e523dd08ce73b8232809f26ac20f846f094e013c20089c1109610a2027c4c70cae0edc5ec841f08de0964623845f210e426c027428591b62f12130c21510cd06be54b8017035e09740a880ed12e22b4425a84d515621fb417e8214836308543f641af802e09742678971035e06c43818577156106c60a88449096a18b4558831f04860a7c40280fb09aa1fac3f68d550e9a4c9c51a41af92e206bc43287ed26ba0bf40e38aa2835f070c56841278d72229c63c8127036206bc61283e084bb005c78b40b5850e135200bc017016a058c55640ed895603b2118c341093d02d60b180b5002e2baa0feced71ef6111c7c641c9869e2d2462640b5816a005c04b8163099e072418181fd04620a64224870c84630d44386836883fb072404b80a904c2058c5b78163077610fc3f6902f0e9a189c80d82311641072604b84cb099e072412e84fb06b20a1418291cb07ae07f42d980810abe3132142c0c708a6129c0b1870d1e421d9c0d78c010b320f9212ec1c9012e058c265832f0d7204fc26784a7057e1c341828285087e1fac3c687dd089a2c7c2588b6d04ba2d9a226cb1b16c22d74257825c857f132c19786b9027e3c843b3851b057d10fe3e78bf309a90d0624a92c08393058c0e4834116ce025c5b786270f9e16443f6437386e60f6a1a0c3bb012d0cfe07283e085e3) (ReplayFast.packedGroup 6 0x2860f280c5078202840484087819217b2007c00704a200ac267816905fa0c841a2800f025a45740438103024e060c0c6819b044a07e2093c21d0336114c012810500f24bfa081c4cf000e05a4128802b05fa0c841a2800f025a021c0e181030a1618bc093847f0b1a10ec07d81fb1cca3792093c1030c5e001c00782510056133c0b482fd06420d14096815b22ba10440ab81270a6e46ac1f080fb0126051e26a87ed0e9a051a0adc4af1351055e06c807702b5049e20880f48207133c003816904a200ac17e8321068a003c0968087038645740c1821d020611fc2c6812719d21e9c47f81a90ca5049e00382510056133c0b483210c02049c6f280d901be03940e383e0824f249426a87eb0fda40ac81789531e8e286c60c89ea8207087420880d701ea161c79c85130b8631ea07ad19b0765021e8ae89370e06472c31682370b420b0c8eb827704ea0014137400f899e001c0b4834504a200ac19082fd094e24dc20f823d03da03d408180870a1e0634178800f05ba066c32083c10a01021e0f680870b09040e0f6832105fa08d40fe80d900ea037c03181570c820094478800e810f07b42a1832108224594236919d0c3606b409381030ade0b8c04340f584a200ac267800702d20bf41908345047a07b42a184a701ea18bc8b290750b1a03ec0fd8e650bba097c16880070fda09143a6932710724d7452642458e9a16440a482f712c107ee0fd87ed09aa12d4258894e83f71d342c889d281eb07b40fd92f501e908f649b8703239618b42d08005046e0b0c8eb827705ca040c1384237a396168400283d705b617b406280c90c75089e12182fd11a107f617e832d046a30340cd806303fa091c329856f043907f60f6832d017e0b94330821f0a2d07ee19686e10cc209aa0f6c5e10cce145a0e4d0210bc506768b2826d233905de91681fa82c33ca427e8f530a6e31ec37440f58ade145a024c2430ba6000413a4007812e094401581c9000e025a014d25f0fd9001e128802b000e032c01483db02ee0a8c19582ad2286058c2678227043e3e22018c6a50f1500a60038177055a0a8c128802b057e032c195919b047a00a435385591e7e16240b0848d189100a6128802b000e05dc151832b057e032c8cd823d099e058c11387090c4e091415683c7029a084407a84f90d52012473e803100961a1c0c981e700ba06f40f6937700523a6207ac2510056001c0bb82a306560afc065919b047a189c122823704a200ac003817705460cac15f80cb233608f42678163044e1c243138245055a04fc07a83fd03f606f40ce81ec83f7129c12d8269136213fc21e40f584a200ac003817705460afc8cd823d099e058c1138709055a03d40718fe31c263e0c7fd838f037e07b207ac4d90fda1d340bb80070d26094401582a306560afc065919b047a133c0b182270e12189c12282ad027e084407a8285037a4b740a581fb03fa09742738ecf1eb6111c79e428584b60a1207ac25100560cac003862705460914156813f01ea0a140de82cf03d90a1613489b1238d09162538105127646cc21e423d88f610441d782930761089e0038177055a0a8c128802b094e032c313832b060a1f6c8e583d70b661a7c14c868d0f4e012497a81a9010107ee4f6801d143907b614289f682ef09440158007057e032c313832b099e07ec11e817707b631b40f6832b0c4e032c0fd84a7033600942118103087907b6128802b22860b3498c806702b505de1958627019607ec11e8177057e129c0b1870903da089c16d824501ea05840cd848f004a114c04842278656189c06581fb047a0afc1438103186a09e413b82cd044e3d2415442878196066c0fc426f84e209ba11ec0cb06b206940fcc23d004907b60f6868705b60b340fc41ed83da0aa20bbc32b0c4e032c0fd813f0d6e0c143ed91cb07ae0a642f6817705ca09c60f2819b004907ee2538105031a07ec143843d084209c215fc46f024e095a154ce7d0d5507e667481f90062335214cc24507910a1e0829117238d0a164f08317140109ae1718c9a84bb40547f584471df102f605e8f84837b06f46498f4e837b3e1c0de8de684af032c19590a50246047450b823d88a6055a11ac07909c508866018df483f70b6c16691d683f34c2467441ed8aa64b7c73c8e7d0bc61ab41d39020833b100c50841778326169c67a82c482b7442c02482db23ad02f620b8e18817301048de40498442442a007c2db05e20b8a003c2510056032c128802b033a01240038441065602e41ed81612336066433887db017a025c241832b0392003a05ec441099e07ea05cc251005606740248021000e11040cc87db017a1ae47908767033e0e6c2ef85e10ce6186c04b84410ce617ec646863302b60424267813f094e02e4634834101f608d421a847f0766159c0f682ed00121c1c5e88177167d07b64288b6e817b025c003844104a200ac02484cf033a066433887db029a072405c81ed2336084474c900d1fd207c402a8551017a1d043dc918f06dd07b625381990ce24bd4195847f00fa466c1d981b509ea40820dac57b0b020202024c2510056032c02483db033a3d143b3404984a200ac065809704a200ac195804902c2123c0038441036a058c0ce81c9017207b416681f883f711fc77b8fe9088e40320f6d15d08820cac0e480b902c2120c246919b027e)) (q (ReplayFast.packedGroup 6 0x133c0a18985004200243bd402181960f6c68482970536008494080bd0b7a011a076c0f5014e028c04b818315fe12c40a186c504062614004819901d903d605180db15d5029e05180170056261405181af014e00ac07a84b5061a236c58940f581ea029c01580a3035e29044668afe81eb025c01580a3035e2bfc824902b0fd613641fe88ba814f028c06d802b15d5028e04b889d14c61d5442280a302860f4c64c82c124ba05c40538b210b4207cc9b1895f01f229e2053c0a307a60c34531874d0f3a22940a1889d012e029c07a8223178a26fc38a8b4081eb25c456088b315a1028e080889d012e029c06d80a304462dbc0678601094e21645b340a3913a025c05380db01ea028c5b340f594c61d2c81580db01e903e604b80a708de107c0c940a3899604fc35c865701f22662023c0a307b602a42b891c7008e082207cd0a708de0efc5f3917881eb03d44ca40a781f2029c0a8834b00120f4a0a8c49110dd029e04b80f902a2132c09f80db0d720fec0aa886f0132029c08490a722ca25041df8c2c82a3025c06d84cf02a2055c0ad817501f2067401080cb07b6116422d8193827e131c35c90a7090e064c840419d82b60d2c1e9830d1d55064e07d86010b3905d60ab837110dd056e04b80db113a2da461d8b4d07f6100c5b04157909a054626780db02a2055c0ad80f904a20d2c15981750042032c1ed84590e1a3eb20bac3d310de12c454e415b87c621ba0abc4410359054606d886f09622d8a07ccf1701b703e404b816301b602a4007815102b6055c4c2935d15c1056e054815103be0bfc10585b718a6003c19186f70f0611443748c6f0906123c00883df01ba442a0abc0db012e16c40c941518646069c0ab40db81f2058c04b815b0de6036c2638151000e06744c0935d02ea2b720cec0f902c6025c0ad83010de6088c83c81510956296c2d980070f9e1fbc392819d130e4d740ba8ae282a305440ad419d8c021bcc33e863326921784075415b800e06a40ad819d01f2058c04b88c90dee261458282fb11c60c540148ae1094e03ec9459123091a152421e419d833a056e0b181a91192056c43741ad913a2f120d4c007012e064c0b181a9130a2c4c1fe935710c906a60c981a9000e025c0b1898514820bec25a886500524d643f680fb0c021d3481793370aea1b1a0d4c193033b001c589415783be0bfc830933d18a103e607c8157002e06bc04b802b01b6131c0ce415781f205460a880db095a21ba07cc02b01f2005c0ab81ae833b2c14269898482af261418c8157252103e60b181931192298c3a5902b113a03e20c9c19302c6040442682f5005226f20c9c16302020bcc01489be80070364001418d87b211ec1df85d9090d060e05485bf060e412a0bbc41113fd05862658f2106521c3201bc03712e105560aa8b5e82af02dc57f415588062d2a059cb1515d60dac57040b182aa0fcc05980b10faa1c7c22285f50839051e35c832d017634cc24584610b4216ec16980050ff1050625b91cc807b00f419f40bb814a02ea015c2510055028e0518426824f05046054029896a00a426a411f8b562dba08bc31d0d6a2f8c26b8c370fd61fb41f987bb0801040e3a5874d1f5640ac423885a81eb17cc55640ed88aa290205ec0bd0a92313205ec5490d35029e2578bf2812b0fc4221408790d60852027c5790d5d012e2bf8c0c808b12d408f40218e1a1d9a007c6b9065a34cc18180a9001e4cf4458400f8606077c05480a10176082c62980870049001e26782510056001c007809702d20c0c0ef8321008a02a499e8c80801f025c00384cf02d209440158007001e012c17e8021012a013c05380bd178e1f3c9ae87ed042a2d0a05ec52101da4d7459b40a7978a14845ea404f937e26cc3e781b1009d0256128802b000e003c0258021017a12d404a80a717a90256003800f00420944015804b017a0c7404a800704a200ac02580bd096a029a076c2fd04c1025625a8a89012a1d643a6839d264d02f64df89c10966029e25387f521ed012e19082168043025c00780ed000e3c5a007c09704a200ac00784cf000e05a4010804b0b1a040c10880a7025a11fc77b8f85200a02f470c80d901be03943ab800309ce398205ecf85037e45441c791411fd1029e128802b001e133c00381690042040c19087db014e036473581e701be399428585c3067d029e128802b0096003c267800702d20084081832105fa0d1c253841f0b1a04c405e8011014e06f40c9854104d241d205ec1310b1a06cc28580a7037a339497c40a78b1a0b3c4fd404b800e0944015800f099e05a4081832105fa0d1c0ce812d22ba1f6c05080d7024e114c02580a708220e0c01083c701ea366470c8fd302ee02f42f740f584a200ac00784cf000e05a419082fd068e06740508103025a457406b84110042045c0b080f4822f001c128802b001e133c0b4810306420bf41a3819d025a45743ed80a101ae049c049841123360ecc08b85390a6e34641a080fb2662051a093c41121c20f8407383bf0b8614dc064850b17c9040e19282fd053e0d1a007c4cf126e001c128802b02d2003c0818127068a0664121832105fa028498c82270cc619a40d28453081200940c680be824f133c128802b000e05a40078243068a1c0c0cc82c28207090c1a2832105fa028411e8c79114e07b42ef81c1183d) (q (ReplayFast.packedGroup 6 0x1afc17681e5015201641e9933310e20cdc2d08029012618043ce87a10e9a1f0423c84772036266c07d91c7012616844d1823d07a20f3c644895302d60e62054c12f13821ae40f2830b0266263c1be89bd109a00a423b899b0152268c3d4895f033240cc0b5858d09de36b2054c1e509de02a40f2841309b604bc4e0818506120c2c09990190dd6263c331856f07c218bc2d0937f01f6192a0c2c0a903ca104c9398058825f07941aa879d103611e44d98753137902a604980a912be07943da89d91a8e4ccc4e0874d0b420c2418581330f3a30a480c898f0676149409781f3030a0a8478e426f85da3452136c03303f502ae37d80aa84d71e6c41d833a84d31ae439492f10c79098625287cc84bf189c818425d8be2283c324417f8542090c193813f02fe34fc30a81a10ce9096e52b879c810f0a8c121879b010e1e7201cc039105d095e080802884ab076412a895e83b3095c53c81a30976096c529830f0222076401492131512458c3138bde84b7068c38081d900520bf4155825b06120d1a12dc1a303b200a49098a89055629e40888257097605348b180fb179e04b476e425788f2068a12ac1650345076623c810103b229e41278a8b063a130412a91630dce2a2212ac109021e1f2432f8a4a849f107c26184a10dea195c12792350daa157416b843524aa17620ecc25515160df40ec8a4a84ab0c749aa4247821e4df209acee11d6a04d46f941c9a1220722122ca8b054a2e9211ec64d134508d60888115131d056616f800104e5047611d810104a9022e01981630e1a1d9c04582b71e8a0cbc85280cb010a3db2045c03302c61c343b38f210ab60cbc35c813f046a047485280cb01aa0374045916d07c21c341118efd1f6e387c159916b026a3b0a08ec03302c61c343b3845908ba04740ac8123046a08f4229864526ea045a11ec0330e1a088c2e39008846b00cc0b1870d0ece01e467f82570446171c8b38fb682830c0c1728641128602940a041bd83f6054e014884d02a105061658f3681fb12fc0a940cd82b641240b640b3872608d2014c1bd005205944c240298046033407e4023819a2bac187814d037a008c2768029160a12ec08887b10eb61d1c3ef847908ee2c445798753162a04ec0598ae1025a0acc31f8edb071a113a059c1bd101218cc0a08afe805306f401184ed10d1008e0de80cd15d612840148b05083e2bfc25f8023162a3cbc57090dd0eb21d348e89022804706f40148b0510d22bfc2098af9077a037406686d9047a29040818b130166008c54b40b3900e202c0598b10847b2be40de84c3145a10bc3a54029837a12840668aeb061e1ec4815879b00520d5458a4029819a2bac18781bd0f621d7439384c509e610542098af315f22bfc24080290b9a227c54b40cd82ce06f2003c007019908de0038f1e810b001c0424033800e00ca11ac00717ad089e003921c8447001c8d74217800e223a101c00720e107fe003840683fb001c49741fb800e2f2a0fcc007081907d6003840a83db001c53b41e9800e2ef20f3c0071305079600389b6838f001c5b541c3800e28fa0e0c00715ed06f60038b088367001c58641b1800e2c3a0d7c007150506b6003895c8353001c53241a3800e29fa0cec0071501064e00389ce8317001c5114183800e28120bac007143d05b60038bb082b7001c5644157800e2e7a0aac007167505460038bc88297001c5e64143800e2a1208bc0071701042e0038b8682070c74260881b10961d6436e81530c6607fa07ec00715d62c241768d1524f62c143cd879d098611ac20f88ef10362c543788b1281f3077c965904a804319ac01040f58122035a076c4370762108c0c540db8a6e0a5205ec4a50df613ca05bc68f24d635fa05ac47d082a0eaa058c2ef0769028e37a80a3014d005e2528016814f0cb480c40a38c9e48c204bc53b2271013e35081f303ea38c2023c71f0fa5011604d87e310860cf48e88144805312ec82483bd06ca0ffc05b83f8803b068c00e8ff107263f3a00ec397262d005e37d8736801712e4903400983d22ab2003c0070016058c0228009003a2baa005c009130a01142598029012e002400b8521008e49f445c8b051482129c61d8aff15e6002c2018b1108de045a023c0450966025c004801704222c4c0c18a4105ee2bfc0819327029603fc07e80470e25011600480a6805300244c2800902862baa005c2f9063a12cc35a886523de1eac91e929100161fac2e885cf0c6a042c1f985a90a121dc43ea4009816a00a40048a630e9a1e743f684d509622ccc452804f02c60112027c009080900a605a8028808f211c81586b5063a2f848ea92230dba05b4058402985e6005c0048a6302021d3401487ed09aa12c42488715135d00ae23d804e802f028c0158017017a1ef40238aac817b011c015801700122afc53184b10ad9011e0158163008e00ac00b831b14c60f4c3a581e9107d028e0b1802a808f00ac0b1802b002e08a4023402b8012028c01581af12ea02d6259886e8057028c0158985016a0c6c0518009006e20d4442884a816b028c00489c08147028c2ea81ae814f002458a40a3814600ac01185d515fd028e18c84b500560a04004886f1601011e0048b708043307c2314009800e028c07a80ed16262bfc2588009016a2902004c0a3012e029c57f84b101ea03b458982ef01b6) (ReplayFast.packedGroup 6 0x31c04286330cb2002c0a5408580b6071c186821104da00cc0318431024203740428d2b24c240fc2af860102c24e9206ec0630862048408d805b038e0c341368033020a068c24b822b03b61ddc10d85cd02c20372082c46707dd031e136884b108e031a06ec03300b61c240a58211038e05b411b85e911c2370c0bf81a2819b016c282407f8066018c03f40c79072125c18181a280b700cc02d40a182c60792048c02901220794050802b14c61d2c81580cc814302440f2826d00520bd401981c70142071c187806302961c242e48f6d056a056a048c02902c6071c53187bd0e9a052c3ce83db0c46032c0ad4063818e071c048814b00c6054415180cf8f7a00a2031c0c7012200cc38480cf038e052c3de8753005207a440082a1024a425438a80fb01b2018a067c0c70a0a0792048c091038e031e15380bd82a2013e019804e812309b4177809103ca02f4061c109107a02fe25f816c817b02440f2826d0066028617783311a2a231c0f4409184da00cc14883db0196035406e815b061a01641e985a100520f840d5822280ff013c0e381fb0cf21c3428281e5109a00a41ac807f02963cbc0b08767018e18cc4188fad0c0211fc048810910a203ec13482790346430c3d480bd082204e2048c359064e0f6c06580c304fa489203fc753100207a407d8125212a03641104063810a3aba027c05b009e00a202dc16303ca00ac14f824305fa07ec41c87590199013e42681fa809348040eb403d83c20e441c58ee48057059c000c03d0002058c136814b24fa0792000c19902ea01240cc804f054e0004347802b1eda3ec40df81bb1bea23d478e402b809200040cc804f0d1e197c34588c30055013e0248033037900f6000804902c619ac0f28029030207a2015c5dd01ca018a000c167006600040fd4025894a00ca000c001054e01240a94001809200a40b38163000201240128199064a089c0f28a6324ba1d2c11c82c120560a743d8810903d2475428b814a804b059c019911505fe035482585a10202192c0fd400180920c94000890302ce0d1c18082cb053a06640ba802502ce058c015818f03220b9c79790568057171c111936501ca037c0148287030a06a2012c325000206644818049068e0b2c14e816702c6448408480251e5e00a491c81ad030207b2012c5cd004a48e405f4025835a35640a14001834a0d0c0004015824627442d58a288003059c019821f0092000400a80250056171c0cc803d009e088c7b28faf037606fc78d80411be5013e01e85c7020a36ec7f682231e363ecc0b982530c9606ba01ec18b03261ea40c1402b800200542298409004a012411281992242066419286bb0056039401f803d05164dfa015c16701ce10440ba85dd0b1a1bdc73c4025864a077c49684670d760d5a000c04900020b6c1258249020e009423080a1052e066402d802b08ce31ba015c1670066063c08285c7019e037c03f804f01220f0c01540cf8b8e088c09a404f81be013a015c1af109a00ac0ce404f8202013c0fb405b82ce00cc1f38f0b0516081c02d80df00fe024424780ce820b06cc0e187a90381033e0b380331e16016c0728c8b00c7089c001405b8bba04d40c581930b56060a000c06302ce00cc0b185cd064a012414e8199044a087c08485cb05ca1aec35c80010d7a02fc1ee860107ce016c06f85dd0202033a05fc1e71ab206c202dc6010516016c0d79215038501261928b8505fa090c14f857702ce00cc08280fb0332069405f821f009218048da8dbb019e177406f840922c21aec31781ce817f05640d380bf09ed056614d8293020a059c0198577053e0bf45c286e1043e01243418702809306640d2824304ea2ddc0244105820a158c17e829f034a09da082c2fd053e1b040ac84f7034a069c1a989f5043e02fe121829f034a0bf419280bf034a058c192821d223a041460f40cf819e062a149c29f034a0bf4192821d034e09dc8ae82ae84ef090c19280bf82b21b0413b90ed06a6186c05f4287809e4daa142c3cd1092205c0fc42818b7227220d5c1ab06e509ce150876c84e3161c1af858c840728447ac895283e7044481b87b0801300245b841d385ce44ca0abc157120e074c42f41e19de63bbc1c28ee8830b3e5c7d383cd1c8d05ae35684750d61055e483815707260e1470341579bfa0e347df412785c2285204fc1e1013e02441e185c08247055c05e816716a902f60ab80bd05da11ac0b58b9c817b055c093815702462e945ca80bd082a06145ce84c3040607cc5d0420382462e945ca8157017a10540c28b9d083e12844018103174506165bc84bd02ae044499683650eb6280c3ef8ba3121e112c2528ba10832200a05ec123174a055c0b289a3030a07cc5d080bd1746040c5018631173907ce3a9835510ee2e720c2c1570622130c5ce932d0ebe213c8f68ba114062e8c37d861f26d1049e0b289a28247055c09384150245049e0ab8185094213140b284f31346080c443881b0f39048e0ab8185172a107c2628127003200440108b29024601ac8f141238616107c0ab84a10212048c4d184bf23a21fca093c157030a1284262812723c61b543358165083e421c21b41278942131435c8267213231e42898667024e313409487c8830b2e74176816b82d634544d1416b82ca055a097c4c505aa077c0f18c23203102de05b86b08153)))) (q (q (ReplayFast.packedGroup 6 0x5f42c58b228047045c0058b8d00ce2abc03f8117029a13b401140918cd62c8a033c117013e027404882eb16f612fc05b86f100cd02de04f832d022e027404882eb016e2bcc100806797162154033927a816f027c1968117098a1ba4319809d0202239c43a8b231e5e2df2050c74d0f3a210204fc00b17190276042899a812b2e2c1478af28123002c5c680910f3a0214420899a81231d3452f800f14c62bca045c2a11115019e033879c8017045c0058b890ea62df426183550f3611ac20f88ef00ff05944cd400b80fe2e2c005811680ff0bbc042899b00fe02144cd8103022d02160b2811680cf2df440d8b8a80170cc49098029169611e437d800b0dce019c1888b7d02ca4d544cd407f9a2a2df2033cb7f00ce2d3c085826f1265019e0b3810a80cb11e421d4063890a4d9a02dc4c3113500f601e8ef31dce0e1c77640279cda3b6476f82171db5008e1be8b230dea0c3400582ed004e08ac1168b8b133627ec52f86b3042608e411d8023055a189c52e40278dea0bb41be830d098a0ce43ce874d0a3e093c072812d004e378a005c7e7001647e4209805b06fa2c8c189921300c628e44128aee80c712941be8b230c3e1b4c1649019246a18cc5be8255045618e202dc0e11695002e0708b4b242603841be8b230616059455782630146029c4cb868f0c3a18cc35882b1051206dc3c9875f001625ec3d88af080a7130c000404f82ca000201cc6e125ea15ba018c0651691003e01c8147176a00e4000816701761ae41968d3308c2077c0a3800f0606027c018806707b62d7c20d89aa807300040b380bb0d720cb4699846103be051c0078303013e00c40d2805d0336420c07c80930bc200e425f804f13b21d2c8158d470b42081c0c480a30b0e151c15b90dd17d227a2027c039028e00040b38b6f097e0cb40ef80bb0d7234cc230800f0606027c01881a5210603e404993130e9640ac86e8b40807300040b3800f0606051c19680bb0d7234cc230908301f2024c0ef809f0062019c1ed81a5132a263c1859332806324b40a0400b85da0c2c080823b05061e3c3c8874d0f0e1e7c0a288a9023a05ec19940018002055401881e5021e0c54005816d04da12fc38d403182c600040aa81c706160f4c005c029001600e417e826d0002055401882ab02c6079418a82fb00a61d646d887b1029623240f440398002055408780a08063028401881e902a20bf400081550ffe052c263832300b600e431986e9068a014c027405b85f609b2027c759009d00e6136800102aa1ffc0a582fd006620c4428860101f600e43a6902f13b21b1c04985a100a6016c13d8063238e088a031c32305fa4cf46a18189068a323a02dc5a1012600040aa831504da1acc11c820d058e07bc0d1405384da40bc363874d13b200040aa83150d6620e411c82c703de295c0d14039800205543c7828880630544136800102aa110431f816303ca04b418a87b1097647dc970908f0eb21d6c15e902f0e8e1f7c39286c70276113c64e867e801700a4136800102aa071c177800b006207a408a80390c32054201cc029006609b40e382ef001600c40f4800102aa045418586b303fa19e43fe879b0f3a00e43ee88712666016430085a10a561a140d1822303de16940bb82c702da045c11f84b706ca1834227881f0c8e1c42018c26d038e00040aa87fd000205543cd879d205600c402781e480631d34018800102aa071c185826d10e2406c30080fb116e295c045403184da071c00081550066052c38487fd0f361e74423902f02da3d1c8e9860102a211bc05b400b805209b40e382ef000205541858033001607a4018814b23721ff40f2879b0f3a211c3a6902f02da406c59091d3097a10a407d81510dbe056c12c85cd0d86088a018c26d038e00040aa830b00620ab402c93330b42024c6b8808b02d100c613684c70d7200040aa81c7061600cc15b86570a0a079409f80311f120cbc3fe805926661e742d08093083e1fd4623845f094e099c1ba87170445013e05f90dc801700a4019826d038e0bbc00586b90002055408a84410616013c33c81190e1a0adc02c88712666079442885a10c02024c09f8f8909961d9c07d8c890ab619cc1118421094e08c2027c02902a20ab401cc1750002055408a802904da071c177800b061607f43fe805910e24ccc3cd879d0a561e343a6901b01fe00e432186470c1a207c41187110e7616942d1809d0346048c041800f0ac2056a01cc00105120552005c00102aa071c01c814a8003002c0148001038e0ba402d81e501860242000c05b03ca013c0a584c10002056c18c800b04da00a40298090809f002c000815b00b60794014804f02a2232444681e880b7016c03190b90179018e031815b001600a411481c680c7002c014802b038e09b4048810907a6066478982c1193249740dc817480b7052c0058163019e071a005c00b019a0792005c26d00b6071c359824300c604fc03f81511b7a07a4005815b019614b40d180850622052c3968659033205d40b6819f045e12dc7af826b1d0602547b5408580b6071c136813f00fe054412180631b7a07a4005815b0a5a068c128827f018e021436c872d0cb206640ba819f045e3d7c81f88111ed61544295825c810b032c12180631b7a07a4019814b0e1212e436f816d23360fd4744400b80b6071c1218063061a) (ReplayFast.packedGroup 6 0x2a047c387001502261c2800a80f30e5c00540758ad6002a010c4c7004101c625f80ee80db0e441424069805e02ca001c0e50005019e25480668097156404b403384c200ca024c025264900f69098032806f0c742e4401b8036065a00cc9b3004e2cdc00c8b66804f00dc00040198002131437a810f062a09fc0a68027003248dc096803d0052484c00781d90a3e038c20981230b8e23ac04d80151c5500f608780988033009c1768001098a1bd4024804b13b6006423c851f007a298c014404b8002131437a810f00962aec28f84bf082a4374005875b00e232e2025c0270002131437a8019045a091c23c851f007a00a2024c10f062a05343a5874d20561e7486e814f097e080c19a8aba807b000437a812f06061bd4313841501c605ac9778204804f000426286f5004e11e428f83fd0826038c1278123009200a490982ad0c4e316c01e404980021314087831513c64d543198ac1093a2ea2013c0010dea043c13f814d246e48c405380a3025a1a3c01380990051009e156862500961ac402e8cc5044a13b4013403d80322b4405884bf1575006600080190456095401bc473049d00661768247250a0864014879b0f3a40ac3a69049029203ec000825f1751004e3288c12802315540bc40098aca01ac4cf4007800e03940198007082a002c0098019001213c43ed937506f63cc400d8011020e023200cc033000e13b401984c3000e105418380ab083e4b6c01e91410016117c2c78dde802700cc0038025060e141c019800709be006431680090066001c20980250d6e10dc01b85a10b6a001424f83c50026010600f8106806f00940198007060e00da01ec033000e104c01283070d6e16ec2a0906f040e13740934019800e00cc0128307003200de278906e803300643648bfc80331b242fc873301ba1f6c15981a10571002601984ed000f00240368033000e13bc3ed8257006d001e45d8007003200cc270800901be009418386b7083e049c04f820a800f002400380fb006605940b3806d027a46c405e4007800e18b421d40078012037c00c803309c200f43f38165019a0c1c9318007087618a436482090416065403a82d8807b4cf401283070d6e007c211808e803300cc004802509e6130c00c807d00163cac8c74037805241a499f40198066009427984c3060e41bc2dd80630fce002406f816502ce01b406687810fb60ae40ca820503be17a40148101267e1d3c3a38137006e02fc06180c71ece080c088822d1581001e052807900f60104173820500163cac2c680e103be00f42f48037000d00260668033004a00640b2801d06ce0124004843b101a10dc46280630d92022401980250032002421d862d118a20340b280e708ce027407680690016095c28e409d804a006400480cd003a0d9c02481cb011b245476e40898066059c05780d50f2a08240e880f88013009400c80cd003a0d9c02481cb0011019e30b8c3c809309c400e400980320024012801d06ce033418380890092146428985851872490c052923e8093007402484350c2e03ac0da855700ce002a024c4211df606d40244089804a472c316817d14ba16d421a80490bfa03fa004c08901f6009400c801d06ce00cc0b287e71176033418386b7098621a43db841f013e478c3e486ff0c0218b430b81270aae3b14344929b036a081c10580cf06ee05c406a892d08ce202c92a80f1061200a41468009155a2d7c21689948113022445d802500660c1c35b84c30f6e107c04f862d024e20ac1054089806600640b280cd060e4474173812d00d2172c1d8862d0486027424d80ca8033009401983070d6e006407384ef09b641bc36985a10112001421540198032032406280331176033401284772282022c1b385850a260f1426d892d004a00cc18386b70856041200cc03308d611dc391802500660c1c00c892d02ca1adc068808d09de136c0854019804a022c1b3803308ee03342c2851311760c1c35b8019078a035427784db267a042e21586d2806f00dc08886f8820b13bc36940ff836a075a070c0a501c103e60618edc81c3209c0b740dd82ce00ca067c30703a206d42da8d8a819b47e4019401d803a0ee400540cb8016163400e40c3806602fc063810f02222cdc1f680c3178e40ac49040c7806626cc4de82350ea60fb44e040c382222f845e340bf932a04445b340bda04605244ca8b6705764b8205bc3cf1aa1027e3db86c910d102760be81870b1a44cc045409580e2002a048c1851c860f2c722408b8766055c00540859bbe002a03fc25b215d019e7ce8fa3071a37ba005c00b1696008e0b38000801701fc0058067022e027c26286f10fb6008c1fe8413155e0594014899b02462dec1748219048e12740488b7c8047045c03f809f0de2008c005886902ca0bb4199879b20562df43d8899a80ff002c0338b8b155e02144cd881916f5008e18680228017019c045800b17122abc5c5830d045608b41778a5f00fe27ea011c067022e0c3c0b289688017008c005811711222e32045c0670016045c5578b8d04561bc452f816507da266c591810f01321f6c579402380ce002c08b83fd08262abc5c6812316f608ac11684c514be27ec01186f11232129418383ed065e41bc591899b0b7616d424e815d08a22df45c487db102a00a2011c2ed00ce2abc1868b8b00462e2403fc0950116)) (q (ReplayFast.packedGroup 6 0x1c8c18085011e00c602180410159005e0188017230603aa018c01700620194027823c80cb005c8c18031028600fc05a8583009e026434a8125018602e403d80df00ca10d424a80f3017a17a205cc6a3028600fc2c1808526ca39d440e80b8818725544a687a9129102660a1808501fe3eda018c143007e02d401180170b9a00c406180990489030e04c8bd505da1e9436340318b9a038c5b782fb0226090200bc553002e036c0a1803f0b0604f401880c300f6453c08a85308187050c01f8085006203b409e8143007e160c04284351b7601748cd4031828600fc2a9857d092a107c21184210102078c061803108ce01ac24a80850846030c0764031810a039c01880ec8187037c06c80f4817b030c06b40a9815a4cd48554099898225e204ac13d028204ba048ce0100f23f52044c235166e043c4d940759dea027477c407382de3bc202ec053027e04ba00ac11b0aba0722006c107001a041c04c8089013a3faa006c15f00ea3fea001c0a9020e008c0428143028204dc00187db0572049c06e40038282050c0428023015204dc0838095002a0f848708495017a017488992c1028a071400183bf078e46340f58099001a0244039409982be3f0c04c8fd4817f050c2c640bd810a02a4083814101a102a604a8107010a05140a0872302e2039a04ac1450282242c09b80df010a022a048c2510571023e048812280eb023c7f14015820e013c0118085028605140a080150152163405f8b6d13de025403a8e0f01e23bca054c58d009e02141768ffb018a345405e4015828a041400a804f024602a4077c2ed10823454512879d178a40bc6d44015804627bc0a080950286008c07782b9020a013c0a28b67132a02fc5b6813b0e6201d43a18b71002a40ac00792e5155903be0a081430b1a041c042814102e603ba082c143028216340838023010a1f6c08282b902e500560a181410b1a041c0428145002a02540a58df102e7049c0b8c05f02d5052e2c6804f00460ae43ed85c7002a052c071823d061e07cc53c88eb0245052e2c69010826f050c0a0858c824f049c044809d1f3d049e7ca80991f1d02a605489be823b008c5b780e30c9503fe34e814a807f4504042809b01c215640e680ff0b1200fc93b40ff80ba4642072c24d084a04a2042c0f901fe04dc8a080e5010903fe072813701f2049c08e817101fe45048f140ff826e444407f4171a68e03fa0b7ceeb01123bd20b6c559012d05ae0aa837a820b00740aa81050e46022a082c00701ce4cd40a2810481e3013c0e9409b81e2026c6fd80891c09026e078809b013e3ef2070c0e11f8a3ef404c8fce81c303847ee808f1fe10386044809d1fc90006070800082d32fb400040ff81fe0002075c0eb000103b607680008197032c000406580ca00020b3c87300010026004800082cb097c000416388660002031c0630001016e02d800082c30d3400040b5816a0002081c1030001005e00b800082bf1c3c000415b903600020acc9fd0001055e3e4800082ab21a4000415386fa00020a8c77f0001053e3db8000829b1f9c000414ba6d200020a4d3610001051e4e28000828b11ac000414388f200020a0c477000104fe2388000827b12840004139898a000209bc415000104d62078000825f13cc000412789e20002092c4e9000104862728000823f1384000411d89be000208dc4a30001033606683a88233136c000402d93ae440c016411787d2153c0524115800212844f2410b8e3a0002083c4ef000104161bd808a82032ffc00040978b1a025c2c240c981be0302052c0c90149034605b80d081c3103c25183ad09e6037c247907680e73ec47cc808f1f4100b601681b900e5025e07081010b0245040e681cb012d03460688fcc812f3e447cd80971bd90406072800109da16048a084f101ff2efc56180971fd103e6276800081e33f1470680971fb9038629b8581000203c409180e1079603fc0ea80f881ff00041e583fd01f2037c04840e181fe1604078812307fa041c082810101be0382080c0df0201041629b815e820300040808104820f160400080ff039a13bc05b40ff8b02142c29c80fe820b041c00040f18a6e14e42c0850b01e20ff400083e101be041403480890216450405b410b81be13bc8a08e04820b00041fe83e101be0414700810789de37ea082c00107fa0f8406f80ff0203026c05b84ef1f7903fe07f800081e314dc1fe800107c214e42c0850b01be03c407fc7b706f103e604f8e1f09de385a078c0f10112026c6ff40f19f82027c70440338c5a00ca077c0f101de027c04e8df081e33e446f6800b1f4903be6f480791f2903b623e83b081d71bec94640b7816e022404d8e00816f382c04f8fc2802b171c00a90108123061405b809081c7294c08f812281c33f4c7fb809f1c3103767d28f91011e3e6a068ce13012e3f8a067c527006a31f2055c54f07d202aa066c007093102ae05580a4814701541f580c90145032e0318522815743fc05540c9a1fe02ca063ca53151629e43a98a868177090c181933d03be02ec740832513620812062cbc300ea286205ec0bd1379030e230899c817b01d44a94073870601ca059c38303fd02c61c181f881570e0c0fa40a787060d72052c38306dd028e1c1836c80170e54005409f8726002a04ec3910015026e1c6800a81330e2c00540978712) (q (ReplayFast.packedGroup 6 0x1194294401794f22a2c0ad803315110056002800b010a01f413982a101ce29e4057813f122a0052009c0a1000900060058001027e00140298a0c80132104002400180261b64011800b010a04f40a08017018e001c38280010082002409740178006048c51380048027004c00282ed010a058418783d30052040c00291b9061e2d045da82a314de00dc5684013800a0bb468a8005061e0bb41e991b900522cdc01e8bc5010e0cda002c013000e00140278003002e0d543ce874d0e6a048a00bc00b02820214009814d009e2702009c04f002600140018123137e27043d487bd12be00a400b804912a622bc3da85a1079e024c00d8e8112e1006e181804f010a306c116879d00fe056c10a8cd901123b4a00bc04f00162704002813d0046021438289bd00ba1d4c4d94013800a013c0058141027a000c0428159024626fc4de87a9109a257c014800f026625c49998059012616841e78d7112a600461168f7c800b013c01189948007000c011802116de002c0a08468800700840018025020e04e435c82ed00361684002804f010a14cc4df830f1a2a21045e2879b029e429c8158bb50a7a165407e815d0212055a001c00305da002c04281410a66007c68a8bc48007000c06f80168007002c01580230e0a05dc005813f0022000c005846914510046005802b027e014c011804f010a143c020801d06ee1c1400880130d2a039200bc00b005604fc00d8023010a01f438283d9092a005c1d783750319009600581390282058a010c01b001602140a0806705020d7c00080df0d92282200fc00b0282046c042801f13f2037c010401f8016050400d804f010a008403e89550006007c309803918c90086005919b0201006e0058141010a002c06080df003a0d7c0a484ff023640840b490810d2a42d40da861b0bee20ac00d81572485007e28a80030199005e09f8537074a0044085400b807e041c005400d85da0092000c017010a018c027800d002e021400080851fee005e0428021005e002c1d6808500423fec7e68d851b06005c09f807b00ee01f402780df024204640958e5d003e03dc02583d1093e0f1c91d8ffe8043037c00b802d001604fc1d68077009e0364095803b01d201541f582171faa398c01a83cd0106008402180b2802f0364016801700160eb403d807700fa021406f8409008e3fec7e68e951cba012c1e383d11ffe01343d980ce809b02147fd8f830e4244ac107853f019a21e2025c083006a149c0428f83014e1eb43d9873b0e4214bc3b5912b03d63ffc910820e808f015c01d83eb042e3f547318035079a020c051802101660434021c503008d00ee74d8e2500da3a3a016c00b07460eb40428fe31f863fac036802c805f036474a400d82ce05547144001801600bc7e9800d0196005c06f80d9009e000473081f1079a446a017c00d075e002a016c0df1cad0036005839f074a037c006916700b6466a006cfb11c923ea40368f9880170034005805f010a05aa006c03f028602140b6800c801700fc07c802d005e002c03c8fcc805f384c04e8e00805b00bc70980b7005e00b470d402f805e00ec7fd402f805e00ee01680d0805f027c0484017802e021477a4017802e3baa016c155268d008602a802e802f005c02683c700c23b5c0008dd30042160c01d83a11de20144016804b1d9d00860308017009a00046e980691dfa046c1fe80211dfe3c34021882c8043005c02680610002374c015802123363bc2030c01707fa027c0398e231ba5008602880210099005e00b8ef900da38b2017c3eb0149005e06f83fd00ea3be46e98017005e0f1c87488170161013600b804d007e037c7168061074a01b477c4061802e037c71680d91cde0994778404d802e0ff402680751c4601ca026c3a3075a3bc477c82171cde01b40698e2c802f374c04f802f00d23bf401d8143027e01341d080171de206dc03780ab1e1a3bfa026c3fd2336022a00bc3a11de227c477f801701b500ee76b8dd3005e027c1fe801d10da3eb48038ecf112614d40dc8e2d01aa39bc0ee872f20da00ea024c143007e01f42c18085003900ae029813f02c5003600680e0802b49ec1878d26800701340018015020100861e38116800706dc0428049002a008400183ae804b0bec5b74021836e008405f803e8043009404280df21c20efc2bc81b7217500562b28014800706dc0014015809a018406081b700ca0a040c683d90782125409a81b7233604c44ac813f003a00ac00a807b004100ae09a811b00ba31e4015870480cb155c1ec80c1077e15e47524061809a0184026806501be04d400e4065809a0e842ab8e23026a046c0db8065010240842cb859300d625641ad887e80cb14e429b816880c304fc8cd404d836e0126001803e8087050c0ac40418762026a01dcc7d007600bc6ec40398a1e4702018c04d0071009629b80c8802f009400b80072306072c2a98147216a012415c4025808202142a98017012e009409f814d1e22010c2a98017012e0214012813f009e053400380311d96039a018c13f006202348ac9335225245d40944043800e460c8e54025800e460c8e5802480830214003918301be023a012c553002e025c0a08041004a01f493c4025810a013c0a68007011a0b9c09680250152039a012c017004a1adc61380d500c21e5478884090846127c0cc81508083) (ReplayFast.packedGroup 4 0x280030046002c0008009022212ec006812316be2dc41de86b5063a18c49aa87590ebe00a43a68797109e28b420c8a53000e2dbc8f6916316da03ec09e8141087100360018005001204440008023001602140918b5f027a05040ac814d16da2dbc42687a90052294c0078aad209201c43ac841908010026011800900220214005800116ce04fc0a6800d16de009c5b68b5f000a04f420f8401008a21343ac8a53005241240078aac8013004409c8001000a000c011800b010a2d445a984bf027e009c0a68b5716de2134573800902b61d6482490dd15562c640078c79023a03ec01840118022041c08f8001000a000c011812316be2d9c5b883bd085e1d2c5168a53000e040c5b740118002008c042815516cd00260058085012900060008005061e008c02783d30052004c81180fb00121e6c815932d002205945e38153003100460018005061e048c1e980290002004c51680090f3a1e6c815932d002e001c011800b00220d8c5ea8bc50272003c0a0841f046500460008003000a0c3c09183d30052004c51680090f3a1e6c815932d002e4c4c049902301f6001c176800b010a005405d801b143203bc56081410021006e0038023010a006c38281548037002c09f80530cd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35819 : (runProg 6 (evenMask 217) (s35819,get4 s35819 0) p35819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h46 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s35819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7814 u64 64),(R u1 Z3 1)⟩,⟨Z1139,Z5381,Z1139,Z1139⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨Z2946,(R (R Z6847 u64 64) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z194,(R (R Z4300 u56 56) u120 120),Z194,Z194⟩,⟨Z1376,Z5500,Z1376,Z1376⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6204,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7093,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4584,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1530 93),(R Z5631 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2496 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3309,(R (R Z7501 u28 28) u88 88),Z3309,Z3309⟩⟩,⟨⟨Z922,Z5241,Z922,Z922⟩,⟨(R Z1817 u103 103),(R (R Z5779 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2670,Z6624,Z2670,Z2670⟩,⟨Z3550,(R Z7663 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,Z5409,Z1190,Z1190⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6046,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2985,(R Z6880 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z277 72),Z4373,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1441,Z5527,Z1441,Z1441⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6268 u44 44),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3095,(R Z7203 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z555,(R Z4648 u103 103),Z555,Z555⟩,⟨(R u93 Z1581 93),Z5666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z6524 u28 28),Z2522,Z2522⟩,⟨Z3328,(R Z7523 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u83 Z971 83),Z5279,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1852,(R (R Z5811 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2734,Z6658,Z2734,Z2734⟩,⟨Z3617,(R (R Z7704 u28 28) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1278,(R (R Z5439 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨Z3011,(R Z6974 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z326,Z4464,Z326,Z326⟩,⟨(R u29 Z1473 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z6366,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7285,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4719 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),(R (R Z5703 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),(R Z6556 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,Z7540,Z3385,Z3385⟩⟩,⟨⟨(R (R Z1013 u19 19) u28 28),(R (R Z5309 u56 56) u120 120),(R (R Z1013 u19 19) u28 28),(R (R Z1013 u19 19) u28 28)⟩,⟨(R u109 Z1906 109),Z5856,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),Z6696,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3656,(R Z7736 u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4237 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,(R Z5473 u103 103),Z1342,Z1342⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,⟨Z3037,(R (R Z7021 u44 44) u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u72 Z392 72),Z4547,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1496 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2471 80),(R (R Z6450 u28 28) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3242,(R Z7348 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z776,Z5220,Z776,Z776⟩,⟨(R Z1737 u42 42),(R Z5729 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2615 113),Z6586,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1076 93),Z5353,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u98 98),Z5966,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2831,(R Z6821 u88 88),Z2831,Z2831⟩,⟨Z3722,Z7771,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R (R Z7826 u44 44) u64 64),(R u1 Z8 1)⟩,⟨(R Z1144 u88 88),Z5387,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6018,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2967 u42 42),Z6851,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4325,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1384 u19 19) u28 28),(R (R Z5504 u56 56) u120 120),(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,(R (R Z7127 u28 28) u64 64),Z3083,Z3083⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨Z1553,(R (R Z5643 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z6498 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3314 u120 120),(R (R Z7505 u44 44) u88 88),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z927,Z5248,Z927,Z927⟩,⟨Z1822,(R (R Z5783 u56 56) u120 120),Z1822,Z1822⟩,⟨(R Z2677 u120 120),(R Z6632 u44 44),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3566,(R Z7680 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,(R (R Z5413 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u109 Z2128 109),(R Z6058 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2989 106),Z6918,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4408 u56 56) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1450,Z5531,Z1450,Z1450⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6278,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3099,Z7207,Z3099,Z3099⟩⟩,⟨⟨(R Z559 u76 76),Z4687,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R (R Z6532 u28 28) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R Z7528 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u83 Z981 83),(R Z5286 u103 103),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1862,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1862,Z1862⟩,⟨Z2752,Z6666,Z2752,Z2752⟩,⟨Z3632,(R (R Z7711 u28 28) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3881,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1292 93),Z5448,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2210 u44 44),Z6090,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3021,(R (R Z6991 u28 28) u64 64),Z3021,Z3021⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4500 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6374 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,Z7311,Z3195,Z3195⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5193,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1659,(R Z5709 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2577 49),(R Z6564 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3437,Z7544,Z3437,Z3437⟩⟩,⟨⟨(R u83 Z1023 83),Z5318,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1934,(R (R Z5863 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2785,Z6723,Z2785,Z2785⟩,⟨Z3682,(R Z7743 u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z5478,Z1347,Z1347⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨Z3043,(R Z7033 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z406,Z4552,Z406,Z406⟩,⟨(R u29 Z1501 29),Z5602,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),(R Z6458 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3260,(R Z7356 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5225,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1783,Z5740,Z1783,Z1783⟩,⟨Z2637,(R Z6598 u64 64),Z2637,Z2637⟩,⟨Z3493,(R (R Z7640 u28 28) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z5359 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1983,(R Z5986 u28 28),Z1983,Z1983⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6829 u28 28) u98 98),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3756,(R (R Z7781 u44 44) u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7836 u64 64),(R u65 Z19 65)⟩,⟨Z1148,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1148,Z1148⟩,⟨(R u72 Z2069 72),(R Z6026 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2973,Z6859,Z2973,Z2973⟩⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨(R u83 Z1394 83),Z5512,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u109 Z2320 109),(R Z6248 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,Z7139,Z3087,Z3087⟩⟩,⟨⟨(R u12 Z519 12),Z4616,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),(R (R Z5647 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R (R Z6506 u28 28) u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R (R Z7512 u28 28) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z931 u81 81),Z5257,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1830,Z5787,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z6640 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3575,(R (R Z7689 u28 28) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1222 u8 8),(R (R Z5427 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2175 106),Z6066,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2994,(R Z6948 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z315,Z4432,Z315,Z315⟩,⟨(R Z1460 u76 76),(R Z5551 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2384 45),(R Z6290 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3104,(R Z7240 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4695 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,(R Z5685 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6540 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R Z7532 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5298,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R Z1866 u98 98),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2757 u56 56),Z6674,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3639,(R (R Z7722 u28 28) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨Z2219,Z6114,Z2219,Z2219⟩,⟨Z3028,(R (R Z7000 u64 64) u98 98),Z3028,Z3028⟩⟩,⟨⟨(R Z352 u103 103),Z4511,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6382,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3206,(R (R Z7332 u28 28) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5203,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6570,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3455,(R (R Z7551 u44 44) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z1030,(R (R Z5323 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1943,(R (R Z5869 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2804,Z6756,Z2804,Z2804⟩,⟨Z3691,(R (R Z7749 u44 44) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4265,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1353,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨Z2273,Z6160,Z2273,Z2273⟩,⟨Z3048,(R Z7084 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z440 65),(R Z4559 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1505 29),Z5611,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),(R (R Z6466 u44 44) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3293,(R Z7369 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z883,(R (R Z5231 u56 56) u120 120),Z883,Z883⟩,⟨Z1789,(R (R Z5749 u56 56) u120 120),Z1789,Z1789⟩,⟨(R Z2651 u56 56),Z6606,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3524,(R (R Z7644 u88 88) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z1107,Z5372,Z1107,Z1107⟩,⟨Z1990,Z5994,Z1990,Z1990⟩,⟨(R u49 Z2895 49),(R Z6833 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3761,(R Z7797 u44 44),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,Z7846,(R u65 Z24 65)⟩,⟨(R Z1169 u19 19),(R (R Z5404 u56 56) u120 120),(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨Z2979,(R (R Z6868 u44 44) u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4353 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u83 Z1403 83),Z5520,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 Z2324 109),Z6258,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3091,(R (R Z7157 u44 44) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z531,(R (R (R Z4635 u56 56) u103 103) u120 120),Z531,Z531⟩,⟨(R u29 Z1567 29),Z5654,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6514 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,(R Z7516 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u83 Z967 83),Z5272,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1844 u44 44),(R Z5794 u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2719 113),(R (R Z6650 u44 44) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z5433,Z1254,Z1254⟩,⟨(R u106 Z2185 106),(R Z6074 u44 44),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3005,(R Z6952 u44 44),Z3005,Z3005⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4453 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1465 u76 76),(R Z5560 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2394 45),(R Z6358 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7248 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4711 u56 56) u120 120),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5697,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6548 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,Z7536,Z3373,Z3373⟩⟩,⟨⟨Z1001,Z5304,Z1001,Z1001⟩,⟨(R Z1870 u98 98),(R Z5835 u103 103),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2777,Z6682,Z2777,Z2777⟩,⟨Z3645,(R (R Z7732 u28 28) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4216,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1333 u28 28),Z5463,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2225,(R Z6130 u98 98),Z2225,Z2225⟩,⟨Z3032,(R Z7009 u44 44),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4524 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1492 93),Z5587,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6394,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3211,(R Z7344 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z755 80),Z5213,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1733 u42 42),Z5723,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6578,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3462,Z7559,Z3462,Z3462⟩⟩,⟨⟨Z1042,Z5335,Z1042,Z1042⟩,⟨Z1964,Z5956,Z1964,Z1964⟩,⟨(R Z2808 u56 56),(R Z6805 u64 64),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3704,(R (R Z7762 u64 64) u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4281 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1357,(R (R Z5495 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u106 Z2280 106),(R Z6194 u98 98),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3052,(R Z7088 u44 44),Z3052,Z3052⟩⟩,⟨⟨Z455,Z4572,Z455,Z455⟩,⟨(R u29 Z1509 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R Z6476 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3300,(R Z7387 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z907,Z5236,Z907,Z907⟩,⟨(R Z1812 u103 103),(R (R Z5757 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,Z6614,Z2662,Z2662⟩,⟨Z3542,(R Z7654 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z1117,Z5377,Z1117,Z1117⟩,⟨Z1999,(R Z6002 u44 44),Z1999,Z1999⟩,⟨(R u113 Z2927 113),(R Z6840 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3765,Z7803,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7819 u44 44),(R u1 Z4 1)⟩,⟨Z1140,Z5384,Z1140,Z1140⟩,⟨Z2035,Z6012,Z2035,Z2035⟩,⟨Z2947,Z6848,Z2947,Z2947⟩⟩,⟨⟨(R u1 Z195 1),Z4313,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5501,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2313 109),(R Z6208 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3079,(R (R Z7107 u28 28) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z495 106),Z4588,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1531 93),Z5638,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3311 u120 120),(R (R Z7502 u88 88) u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z923,Z5242,Z923,Z923⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,⟨Z2674,(R Z6626 u64 64),Z2674,Z2674⟩,⟨Z3560,(R (R Z7666 u64 64) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1192 83),Z5410,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6048,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2986 106),Z6887,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z283,Z4380,Z283,Z283⟩,⟨Z1443,(R (R Z5528 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u109 Z2357 109),Z6270,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3096,(R Z7204 u28 28),Z3096,Z3096⟩⟩,⟨⟨Z556,(R (R Z4679 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1583 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R Z6526 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,(R (R Z7524 u44 44) u98 98),Z3331,Z3331⟩⟩,⟨⟨(R u83 Z972 83),(R (R Z5281 u56 56) u120 120),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1853,(R (R Z5812 u56 56) u120 120),Z1853,Z1853⟩,⟨Z2742,Z6660,Z2742,Z2742⟩,⟨Z3618,(R (R Z7705 u28 28) u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),Z5441,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2203,Z6084,Z2203,Z2203⟩,⟨Z3015,(R (R Z6982 u28 28) u98 98),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z328 72),Z4467,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1476 29),Z5574,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z6368,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3180 u64 64),(R Z7286 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4720 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1648 80),(R (R Z5704 u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2574 u98 98),(R Z6558 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3432,Z7541,Z3432,Z3432⟩⟩,⟨⟨(R u83 Z1017 83),Z5312,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u109 Z1917 109),(R (R Z5857 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),(R Z6700 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3672,(R (R Z7740 u64 64) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z4239 u56 56) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1344,Z5475,Z1344,Z1344⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨Z3038,(R Z7026 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4548,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1497 93),Z5595,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,(R (R Z6452 u28 28) u88 88),Z2473,Z2473⟩,⟨Z3245,(R (R Z7352 u28 28) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5221,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,(R Z5730 u103 103),Z1765,Z1765⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6588,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3488,(R (R Z7637 u28 28) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1077 93),Z5354,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6822 u44 44) u88 88),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3733,(R Z7775 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R (R Z7829 u44 44) u64 64),(R u1 Z10 1)⟩,⟨(R Z1145 u88 88),Z5389,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6020,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2969 u42 42),(R Z6855 u64 64),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),Z4328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1385 u19 19) u28 28),(R (R Z5505 u56 56) u120 120),(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u109 Z2317 109),(R Z6232 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3084,(R Z7129 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4605 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1554 29),Z5644,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6500 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u120 120),(R Z7506 u88 88),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z928,Z5249,Z928,Z928⟩,⟨Z1824,(R (R Z5784 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2678,(R Z6634 u44 44),Z2678,Z2678⟩,⟨Z3569,(R (R Z7684 u64 64) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1203,Z5419,Z1203,Z1203⟩,⟨(R u106 Z2165 106),(R Z6060 u28 28),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2990,Z6927,Z2990,Z2990⟩⟩,⟨⟨Z292,Z4416,Z292,Z292⟩,⟨Z1452,Z5533,Z1452,Z1452⟩,⟨(R u109 Z2363 109),Z6280,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3100,(R (R Z7231 u44 44) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R Z560 u76 76),Z4691,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),Z5678,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z6534 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R Z7529 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u83 Z982 83),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u83 Z982 83),(R u83 Z982 83)⟩,⟨Z1863,(R Z5825 u103 103),Z1863,Z1863⟩,⟨Z2754,Z6668,Z2754,Z2754⟩,⟨Z3633,(R (R Z7712 u28 28) u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R u93 Z1293 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2211 u44 44),Z6092,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3023,(R Z6992 u98 98),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z334 72),Z4504,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),Z5578,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),(R Z6376 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3198,Z7312,Z3198,Z3198⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5198,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5713 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3451,(R Z7545 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u83 Z1024 83),(R Z5319 u103 103),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1936,(R (R Z5864 u56 56) u120 120),Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z6740,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3684,(R Z7744 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4251,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1348,Z5479,Z1348,Z1348⟩,⟨(R u106 Z2269 106),Z6152,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3044,Z7054,Z3044,Z3044⟩⟩,⟨⟨(R u1 Z408 1),Z4553,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2478,(R Z6460 u88 88),Z2478,Z2478⟩,⟨Z3261,(R (R Z7361 u64 64) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1786,(R (R Z5743 u56 56) u120 120),Z1786,Z1786⟩,⟨Z2648,(R Z6600 u64 64),Z2648,Z2648⟩,⟨Z3495,(R (R Z7641 u28 28) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1095,Z5361,Z1095,Z1095⟩,⟨Z1984,(R Z5988 u28 28),Z1984,Z1984⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6830 u28 28),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3758,(R Z7786 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R Z7839 u64 64),(R u65 Z20 65)⟩,⟨Z1151,(R Z5394 u103 103),Z1151,Z1151⟩,⟨(R u72 Z2071 72),(R Z6028 u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u106 Z2975 106),(R Z6862 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z247,(R Z4340 u103 103),Z247,Z247⟩,⟨(R u83 Z1395 83),Z5515,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u109 Z2321 109),(R Z6252 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3088,(R Z7145 u44 44),Z3088,Z3088⟩⟩,⟨⟨(R u12 Z521 12),Z4620,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1564 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z7513 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u81 81),Z5259,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1831,(R Z5790 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6644 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3578,(R (R (R Z7690 u28 28) u44 44) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5429,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2178 106),Z6068,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,(R Z6949 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z318,Z4436,Z318,Z318⟩,⟨(R Z1462 u76 76),(R (R Z5555 u56 56) u120 120),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2385 45),(R Z6292 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7241 u28 28) u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z564,(R (R Z4696 u56 56) u120 120),Z564,Z564⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5686 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2531 49),(R (R Z6542 u44 44) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R (R Z5299 u56 56) u120 120),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R Z1867 u98 98),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2768,Z6676,Z2768,Z2768⟩,⟨Z3641,(R Z7724 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,(R (R Z5460 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2222,Z6116,Z2222,Z2222⟩,⟨Z3029,Z7001,Z3029,Z3029⟩⟩,⟨⟨(R u72 Z380 72),Z4512,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1489 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6384,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3207,(R Z7335 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5204 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6572,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z7553,Z3456,Z3456⟩⟩,⟨⟨Z1031,Z5325,Z1031,Z1031⟩,⟨(R Z1948 u46 46),(R (R Z5870 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2805,(R Z6778 u64 64),Z2805,Z2805⟩,⟨Z3696,(R (R (R Z7753 u44 44) u64 64) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4273,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1354,(R Z5485 u103 103),Z1354,Z1354⟩,⟨Z2274,Z6162,Z2274,Z2274⟩,⟨Z3049,(R Z7085 u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z441 65),(R Z4560 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5613 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2482,(R (R Z6468 u44 44) u88 88),Z2482,Z2482⟩,⟨Z3294,Z7371,Z3294,Z3294⟩⟩,⟨⟨Z894,Z5232,Z894,Z894⟩,⟨Z1791,Z5751,Z1791,Z1791⟩,⟨Z2652,Z6608,Z2652,Z2652⟩,⟨Z3528,(R (R Z7646 u88 88) u98 98),Z3528,Z3528⟩⟩,⟨⟨Z1108,Z5373,Z1108,Z1108⟩,⟨Z1993,Z5996,Z1993,Z1993⟩,⟨(R u49 Z2901 49),(R Z6834 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3762,(R Z7798 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u19 19),Z5406,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨(R u45 Z2095 45),Z6036,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u106 Z2982 106),(R Z6873 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4356 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u83 Z1406 83),Z5523,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2325 109),Z6262,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3092,(R Z7162 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z550,(R (R (R Z4636 u56 56) u103 103) u120 120),Z550,Z550⟩,⟨(R u29 Z1568 29),(R Z5655 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z6516 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R Z7517 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z5273 u56 56) u120 120),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1849,(R Z5795 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2720 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3614,(R Z7697 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6076 u44 44),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3006,Z6953,Z3006,Z3006⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4455 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1468 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),(R Z6360 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7249 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4712 u56 56) u120 120),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5698 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6550 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,Z7537,Z3375,Z3375⟩⟩,⟨⟨Z1002,Z5306,Z1002,Z1002⟩,⟨Z1871,(R Z5837 u103 103),Z1871,Z1871⟩,⟨Z2778,Z6684,Z2778,Z2778⟩,⟨Z3647,(R Z7733 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4220,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,Z5464,Z1335,Z1335⟩,⟨Z2231,(R Z6132 u98 98),Z2231,Z2231⟩,⟨Z3033,Z7010,Z3033,Z3033⟩⟩,⟨⟨(R u72 Z386 72),Z4536,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1493 93),(R Z5590 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2468 80),Z6396,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3232 u64 64),(R Z7345 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z5216,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1734 u42 42),Z5724,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2612 113),Z6580,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,(R Z7566 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R Z2809 u56 56),(R (R Z6818 u28 28) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3706,(R (R Z7765 u64 64) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4284 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1358,Z5496,Z1358,Z1358⟩,⟨(R u106 Z2282 106),(R Z6196 u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3054,Z7089,Z3054,Z3054⟩⟩,⟨⟨Z459,(R (R Z4573 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5624,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2493 49),(R Z6478 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3302,Z7390,Z3302,Z3302⟩⟩,⟨⟨Z908,Z5237,Z908,Z908⟩,⟨(R Z1813 u103 103),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2664,Z6616,Z2664,Z2664⟩,⟨Z3545,(R (R Z7659 u64 64) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z1119,(R (R Z5378 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2001,(R Z6004 u44 44),Z2001,Z2001⟩,⟨(R u113 Z2933 113),(R (R Z6841 u44 44) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3767,(R Z7807 u64 64),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R (R Z7822 u44 44) u64 64),(R u1 Z5 1)⟩,⟨(R Z1142 u88 88),Z5385,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,Z6014,Z2041,Z2041⟩,⟨Z2957,(R Z6849 u44 44),Z2957,Z2957⟩⟩,⟨⟨(R u1 Z201 1),Z4316,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5502,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R Z7110 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z505 106),(R Z4592 u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1533 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2501 49),(R (R Z6494 u28 28) u98 98),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3312 u120 120),(R Z7503 u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z924,(R (R Z5243 u56 56) u120 120),Z924,Z924⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨(R Z2675 u120 120),(R Z6628 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3563,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3847,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 Z1193 83),Z5411,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u109 Z2121 109),(R Z6054 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,(R Z6900 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z285 72),Z4388,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1444,Z5529,Z1444,Z1444⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3097,(R Z7205 u98 98),Z3097,Z3097⟩⟩,⟨⟨Z557,(R (R Z4680 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1590 93),(R Z5672 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6528 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R Z7525 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u83 Z979 83),Z5282,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1854,(R (R Z5813 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2743,Z6662,Z2743,Z2743⟩,⟨Z3619,(R Z7706 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z5445,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,Z6086,Z2205,Z2205⟩,⟨Z3018,(R Z6984 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z329 72),Z4468,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),Z5575,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6370,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7309 u28 28),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4728,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1651 80),Z5706,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,(R Z6560 u98 98),Z2575,Z2575⟩,⟨Z3433,Z7542,Z3433,Z3433⟩⟩,⟨⟨(R u83 Z1018 83),Z5313,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R Z1920 u103 103),(R (R Z5858 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),(R Z6708 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3675,(R (R Z7741 u44 44) u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4240 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,Z5476,Z1345,Z1345⟩,⟨Z2239,(R Z6142 u44 44),Z2239,Z2239⟩,⟨Z3041,Z7029,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4549,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1499 93),Z5597,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),(R (R Z6454 u88 88) u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3258,(R Z7353 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5222,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1770,(R Z5731 u103 103),Z1770,Z1770⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6590,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3489,(R (R Z7638 u28 28) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5355 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1975 u98 98),Z5976,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2835 u120 120),(R Z6823 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3735,(R Z7776 u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3811,(R (R Z7832 u44 44) u64 64),(R u1 Z11 1)⟩,⟨Z1146,(R Z5391 u103 103),Z1146,Z1146⟩,⟨(R (R Z2056 u8 8) u56 56),Z6022,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2970 u42 42),(R Z6856 u44 44),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4332,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u83 Z1388 83),Z5506,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3085,(R Z7131 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4608 u56 56) u120 120),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1555 29),Z5645,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6502 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u120 120),(R Z7509 u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z929,Z5253,Z929,Z929⟩,⟨Z1825,(R (R Z5785 u56 56) u120 120),Z1825,Z1825⟩,⟨(R Z2679 u120 120),(R Z6636 u44 44),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3572,(R (R Z7687 u64 64) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3855,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,Z5422,Z1206,Z1206⟩,⟨(R u106 Z2166 106),(R Z6062 u98 98),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2991 106),(R Z6931 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z298 u78 78),Z4417,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1454,(R (R Z5538 u56 56) u120 120),Z1454,Z1454⟩,⟨Z2382,Z6284,Z2382,Z2382⟩,⟨Z3101,(R Z7233 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z561 u76 76),Z4692,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z6536 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R (R Z7530 u64 64) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z5289 u103 103),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1864,(R Z5826 u103 103),Z1864,Z1864⟩,⟨(R Z2755 u56 56),(R Z6670 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3635,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z5452,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u44 44),Z6094,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3025,(R Z6993 u98 98),Z3025,Z3025⟩⟩,⟨⟨Z340,Z4507,Z340,Z340⟩,⟨(R u93 Z1486 93),Z5580,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2433 u103 103),Z6378,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3202,Z7314,Z3202,Z3202⟩⟩,⟨⟨Z724,Z5199,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5714,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6567 u64 64) u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,(R Z7546 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u83 Z1025 83),Z5321,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1937,(R (R Z5865 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2787,(R Z6754 u98 98),Z2787,Z2787⟩,⟨Z3689,(R (R Z7747 u64 64) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z4256,Z141,Z141⟩,⟨Z1349,Z5480,Z1349,Z1349⟩,⟨(R u106 Z2270 106),Z6154,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3046,(R Z7057 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R u1 Z420 1),Z4556,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5607,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2479 80),(R Z6462 u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3263,Z7362,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5229,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1787,(R (R Z5747 u56 56) u120 120),Z1787,Z1787⟩,⟨(R Z2649 u56 56),(R Z6602 u44 44),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3496,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1098,Z5367,Z1098,Z1098⟩,⟨Z1986,(R Z5990 u98 98),Z1986,Z1986⟩,⟨(R Z2839 u103 103),(R Z6831 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3759,Z7789,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z7842 u64 64),(R u65 Z21 65)⟩,⟨Z1158,(R Z5396 u103 103),Z1158,Z1158⟩,⟨(R u72 Z2074 72),Z6030,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2976,(R Z6863 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z255 14),Z4348,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1396,Z5516,Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z6254 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,(R Z7151 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u12 Z522 12),(R Z4628 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1565 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R Z6510 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R Z7514 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5264 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1834,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R Z6646 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3589,(R (R Z7691 u28 28) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5430,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6070,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z3000,Z6950,Z3000,Z3000⟩⟩,⟨⟨Z319,(R Z4440 u103 103),Z319,Z319⟩,⟨(R Z1463 u76 76),Z5557,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2386 45),(R Z6354 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7243 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4700,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5693,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6544 u44 44) u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5302,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1868 u98 98),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2769,Z6678,Z2769,Z2769⟩,⟨Z3642,(R Z7725 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3958 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1328 u28 28),Z5461,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2223,(R Z6122 u88 88),Z2223,Z2223⟩,⟨Z3030,Z7003,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4516,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1490 93),Z5585,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6386,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3208,(R (R Z7336 u44 44) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5206,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5721 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6574 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7555,Z3458,Z3458⟩⟩,⟨⟨Z1035,Z5330,Z1035,Z1035⟩,⟨Z1953,(R (R Z5871 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2806,(R Z6795 u28 28),Z2806,Z2806⟩,⟨Z3697,(R (R Z7758 u64 64) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4276,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1355,(R Z5486 u103 103),Z1355,Z1355⟩,⟨Z2276,(R Z6186 u88 88),Z2276,Z2276⟩,⟨Z3050,Z7086,Z3050,Z3050⟩⟩,⟨⟨(R u65 Z446 65),Z4565,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),(R Z5617 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R Z6470 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3296,(R Z7376 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z905,Z5234,Z905,Z905⟩,⟨Z1799,Z5752,Z1799,Z1799⟩,⟨(R Z2653 u56 56),Z6610,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3531,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3531,Z3531⟩⟩,⟨⟨Z1111,(R Z5374 u103 103),Z1111,Z1111⟩,⟨Z1996,Z5998,Z1996,Z1996⟩,⟨(R u49 Z2907 49),(R (R Z6838 u28 28) u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3763,(R Z7799 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,Z5407,Z1172,Z1172⟩,⟨(R Z2107 u42 42),Z6038,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2983,Z6876,Z2983,Z2983⟩⟩,⟨⟨(R Z270 u8 8),Z4364,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1409,(R Z5524 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6264,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,Z7165,Z3093,Z3093⟩⟩,⟨⟨Z551,(R Z4640 u103 103),Z551,Z551⟩,⟨(R u29 Z1569 29),Z5658,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R Z6518 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R (R Z7521 u28 28) u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u83 Z969 83),Z5276,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1850,(R (R Z5803 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z6654,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3615,(R (R Z7698 u28 28) u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1261 29),Z5437,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6078,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3007,Z6955,Z3007,Z3007⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4456 u56 56) u120 120),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5564 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2396 45),(R Z6362 u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7257,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z4715 u56 56) u120 120),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5701,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6552 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,(R Z7538 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1005,(R (R Z5307 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u45 Z1873 45),(R (R Z5853 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2779,Z6690,Z2779,Z2779⟩,⟨Z3649,(R (R Z7734 u44 44) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4223 u103 103),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1336,(R Z5465 u103 103),Z1336,Z1336⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨Z3034,(R Z7015 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4539 u56 56) u120 120),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1494 93),Z5592,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,(R Z6398 u64 64),Z2469,Z2469⟩,⟨(R Z3234 u64 64),(R (R Z7346 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z5217,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1735,(R Z5726 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z6582,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,(R (R (R Z7633 u28 28) u88 88) u98 98),Z3464,Z3464⟩⟩,⟨⟨Z1065,Z5339,Z1065,Z1065⟩,⟨(R Z1971 u98 98),Z5962,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2810 u56 56),(R (R Z6819 u88 88) u98 98),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3716,(R Z7769 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4296,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1359,Z5497,Z1359,Z1359⟩,⟨Z2285,Z6198,Z2285,Z2285⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7091,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4576 u56 56) u120 120),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1527 93),(R Z5626 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),(R Z6480 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3303,(R Z7391 u64 64),Z3303,Z3303⟩⟩,⟨⟨Z920,Z5238,Z920,Z920⟩,⟨(R Z1814 u103 103),(R (R Z5775 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2668,Z6620,Z2668,Z2668⟩,⟨Z3546,(R (R Z7660 u44 44) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1120,Z5379,Z1120,Z1120⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R Z6842 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3771,Z7810,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R Z7825 u44 44),(R u1 Z6 1)⟩,⟨(R Z1143 u88 88),(R (R Z5386 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2052 u8 8),Z6016,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2959,Z6850,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z221 65),Z4320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1383 u28 28),(R (R Z5503 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2315 109),Z6214,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,(R Z7124 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4600,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),Z5642,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2503 49),(R (R Z6496 u28 28) u98 98),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3313,(R Z7504 u88 88),Z3313,Z3313⟩⟩,⟨⟨Z926,Z5244,Z926,Z926⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨(R Z2676 u120 120),(R Z6630 u44 44),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3564,(R (R Z7677 u64 64) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨(R Z1198 u88 88),(R (R Z5412 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6056 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2988 106),(R Z6905 u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4407 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1446,Z5530,Z1446,Z1446⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6274,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3098,Z7206,Z3098,Z3098⟩⟩,⟨⟨Z558,Z4684,Z558,Z558⟩,⟨(R u93 Z1591 93),Z5674,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z6530 u28 28) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,(R Z7527 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u83 Z980 83),Z5283,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1861,Z5816,Z1861,Z1861⟩,⟨Z2751,Z6664,Z2751,Z2751⟩,⟨Z3620,(R Z7707 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R Z5446 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6088,Z2209,Z2209⟩,⟨Z3019,(R Z6987 u28 28),Z3019,Z3019⟩⟩,⟨⟨(R u72 Z331 72),Z4492,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5576,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2420 109),Z6372,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7310 u98 98),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4731,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1654 u88 88),Z5707,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),(R Z6562 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,Z7543,Z3434,Z3434⟩⟩,⟨⟨(R u83 Z1019 83),Z5317,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1924,(R (R Z5859 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2784 u120 120),(R Z6712 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3680,(R Z7742 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4247,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1346,(R (R Z5477 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2240,Z6146,Z2240,Z2240⟩,⟨Z3042,(R Z7030 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4551,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1500,Z5599,Z1500,Z1500⟩,⟨(R u80 Z2476 80),(R (R Z6456 u88 88) u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3259,(R Z7354 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5223,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1782,(R (R Z5739 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2628,Z6594,Z2628,Z2628⟩,⟨Z3491,(R (R Z7639 u28 28) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1083 93),Z5358,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u98 98),(R Z5982 u88 88),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6828 u64 64) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3741,(R Z7778 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,Z7835,(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R Z5392 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2067,Z6024,Z2067,Z2067⟩,⟨(R Z2972 u42 42),Z6857,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4333,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u83 Z1391 83),Z5508,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u109 Z2319 109),(R Z6246 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3086,(R (R Z7136 u64 64) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u12 Z518 12),Z4612,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1556 29),Z5646,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6504 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R (R Z7511 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5254 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z5786,Z1828,Z1828⟩,⟨(R Z2680 u120 120),(R Z6638 u44 44),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3574,(R (R Z7688 u28 28) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3856,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1212,(R Z5423 u103 103),Z1212,Z1212⟩,⟨(R u106 Z2174 106),(R Z6064 u98 98),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2992 106),(R Z6947 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z300,Z4420,Z300,Z300⟩,⟨Z1457,(R (R Z5547 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u45 Z2383 45),Z6288,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3102,(R (R Z7237 u64 64) u88 88),Z3102,Z3102⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4693 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),(R Z5684 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z6538 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z7531,Z3352,Z3352⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z5291 u103 103),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1865 u98 98),(R Z5827 u103 103),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2756 u56 56),(R Z6672 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3637,(R Z7718 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1304 u81 81),Z5453,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2214 u44 44),Z6106,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3026,(R (R Z6994 u44 44) u98 98),Z3026,Z3026⟩⟩,⟨⟨Z343,Z4508,Z343,Z343⟩,⟨(R u93 Z1487 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6380,Z2435,Z2435⟩,⟨Z3205,(R Z7319 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5200 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5716,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6568 u64 64) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,(R Z7548 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z1029,Z5322,Z1029,Z1029⟩,⟨Z1940,Z5867,Z1940,Z1940⟩,⟨Z2801,Z6755,Z2801,Z2801⟩,⟨Z3690,(R (R Z7748 u44 44) u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4257,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1350,(R Z5482 u103 103),Z1350,Z1350⟩,⟨(R u106 Z2271 106),Z6156,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3047,(R Z7067 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z434 65),(R Z4557 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),Z5608,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2480 80),(R Z6464 u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3291,Z7364,Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5230,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1788,(R (R Z5748 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2650 u56 56),(R Z6604 u44 44),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3512,(R (R Z7643 u88 88) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z1105,(R (R Z5369 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1987,(R Z5992 u98 98),Z1987,Z1987⟩,⟨Z2893,(R (R Z6832 u28 28) u44 44),Z2893,Z2893⟩,⟨Z3760,(R Z7793 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7844,(R u65 Z23 65)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨(R (R Z2077 u103 103) u120 120),Z6032,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u106 Z2978 106),(R Z6864 u44 44),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u14 Z256 14),Z4352,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u83 Z1400 83),(R (R Z5517 u56 56) u120 120),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 Z2323 109),(R Z6256 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3090,(R Z7154 u44 44),Z3090,Z3090⟩⟩,⟨⟨Z525,(R Z4632 u103 103),Z525,Z525⟩,⟨(R u29 Z1566 29),Z5652,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z6512 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,(R (R Z7515 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨(R Z934 u81 81),Z5271,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1837,(R Z5793 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z6648 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3591,(R (R Z7692 u28 28) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5432,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6072,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3004,Z6951,Z3004,Z3004⟩⟩,⟨⟨Z320,Z4452,Z320,Z320⟩,⟨(R Z1464 u76 76),Z5558,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2393 45),(R Z6356 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7247 u28 28) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4709 u56 56) u120 120),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5694 u56 56) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6546 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩,⟨⟨Z989,(R (R Z5303 u56 56) u120 120),Z989,Z989⟩,⟨Z1869,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1869,Z1869⟩,⟨Z2770,Z6680,Z2770,Z2770⟩,⟨Z3644,(R (R Z7726 u28 28) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4196,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1330 u28 28),Z5462,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2224,(R Z6126 u28 28),Z2224,Z2224⟩,⟨Z3031,(R Z7008 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z383 72),Z4520,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1491 93),Z5586,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6388,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3209,(R (R Z7342 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z750 u13 13),Z5207,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5722,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6576 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,(R Z7556 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z1041 u88 88),Z5331,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1960,Z5954,Z1960,Z1960⟩,⟨Z2807,Z6798,Z2807,Z2807⟩,⟨Z3703,(R Z7761 u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4280,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨(R u106 Z2279 106),(R Z6192 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3051,Z7087,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),Z4568,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5620,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2491 49),(R Z6474 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3297,(R (R Z7382 u44 44) u64 64),Z3297,Z3297⟩⟩,⟨⟨Z906,Z5235,Z906,Z906⟩,⟨Z1800,(R Z5753 u103 103),Z1800,Z1800⟩,⟨(R Z2654 u56 56),Z6612,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3536,(R Z7652 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1114,Z5376,Z1114,Z1114⟩,⟨Z1998,Z6000,Z1998,Z1998⟩,⟨(R u113 Z2921 113),(R Z6839 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3764,(R (R Z7802 u44 44) u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z1187 83),(R (R Z5408 u56 56) u120 120),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6040,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2984 106),(R Z6877 u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u72 Z276 72),Z4368,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1440,Z5526,Z1440,Z1440⟩,⟨(R u109 Z2328 109),(R Z6266 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3094,(R Z7169 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z554,(R Z4644 u103 103),Z554,Z554⟩,⟨(R u93 Z1580 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6520 u28 28),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3327,(R Z7522 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u83 Z970 83),(R Z5277 u103 103),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1851,(R (R Z5807 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2731,Z6656,Z2731,Z2731⟩,⟨Z3616,(R Z7699 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1267 29),Z5438,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6080,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3009,Z6957,Z3009,Z3009⟩⟩,⟨⟨(R Z325 u8 8),Z4463,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1472 29),(R Z5565 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2397 45),(R Z6364 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3158,(R (R Z7277 u44 44) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4716 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1642 80),(R (R Z5702 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2555 113),(R Z6554 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3384,(R Z7539 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z1008,(R (R Z5308 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u109 Z1905 109),Z5854,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6694,Z2780,Z2780⟩,⟨Z3651,(R Z7735 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4224 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R (R Z5469 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨Z3035,(R Z7017 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4540 u56 56) u120 120),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1495 93),Z5593,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),(R Z6400 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3235 u64 64),(R Z7347 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z5218 u56 56) u120 120),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1736 u42 42),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6584,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3465,(R (R Z7634 u28 28) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u98 98),Z5964,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2828,(R Z6820 u88 88),Z2828,Z2828⟩,⟨Z3719,Z7770,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4297 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1360,(R (R Z5499 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2293 u76 76),Z6202,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7092,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4580,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1528 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),(R Z6486 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3306,(R Z7394 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z921,(R Z5239 u103 103),Z921,Z921⟩,⟨Z1815,Z5778,Z1815,Z1815⟩,⟨Z2669,Z6622,Z2669,Z2669⟩,⟨Z3547,(R Z7661 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1128,Z5380,Z1128,Z1128⟩,⟨Z2031,Z6008,Z2031,Z2031⟩,⟨Z2942,(R Z6843 u98 98),Z2942,Z2942⟩,⟨Z3773,(R Z7811 u64 64),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35819 ok35819)
