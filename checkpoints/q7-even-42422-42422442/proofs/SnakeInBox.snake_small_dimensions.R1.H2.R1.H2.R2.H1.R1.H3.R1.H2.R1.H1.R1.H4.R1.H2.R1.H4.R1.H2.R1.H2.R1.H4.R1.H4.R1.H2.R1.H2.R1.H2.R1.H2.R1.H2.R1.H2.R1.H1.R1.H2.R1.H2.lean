import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s25078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 131951865233436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744825) (lf 1044949473161969744) (lf 141300197744825) (lf 141300197744825)) (lf 1585320401457348696)) (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068316684945203691532) (lf 7084360464600666636328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 90169483231246) (lf 128106595147973) (lf 128106595147973)) (lf 16040911015)) (node (node (lf 1155209) (lf 918829992434565166) (lf 1155209) (lf 1155209)) (node (lf 103916265447589) (lf 8855337970971087274030) (lf 103916265447589) (lf 103916265447589)) (node (lf 130855843971214) (lf 118760409858116) (lf 130855843971214) (lf 130855843971214)) (lf 1657386792662171728)) (node (node (lf 13745439023113) (lf 8264952076524132401176) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 8855401037858544992332) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441748119) (lf 8707908129171172032550) (lf 119311441748119) (lf 119311441748119)) (lf 17248952545))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 7527046288075924013086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 129751499767816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1892581)) (node (node (lf 7379454317793297612932) (lf 783715955829489692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585063) (lf 109962437656616) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 91269531746326) (lf 128107132035209) (lf 128107132035209)) (lf 1049465172316979368)) (node (node (lf 99516071190675) (lf 900825489529700416) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 109963242962996) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712329) (lf 135253889826896) (lf 1712329) (lf 1712329)) (lf 17248952553)) (node (node (lf 119309428007063) (lf 8855446045267516456984) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 1044920335097200652) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 1153040265016705092) (lf 5973401625) (lf 5973401625)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 98966650126366) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 7674728314962298044424) (lf 14430052551) (lf 14430052551)) (lf 7852597349)) (node (node (lf 11610988683) (lf 918841536971112478) (lf 11610988683) (lf 11610988683)) (node (lf 1974447) (lf 8264952087519248678956) (lf 1974447) (lf 1974447)) (node (lf 1679437) (lf 91270471270436) (lf 1679437) (lf 1679437)) (lf 132507057873069)) (node (node (lf 17044108140563) (lf 13691543628) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 8855337975369133785142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 17181802604) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 1269899) (lf 8264898035527627112476) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 13288562758) (lf 4094009373) (lf 4094009373)) (lf 778333) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 8855337962174994251806) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 91268860657676) (lf 48933166964745) (lf 48933166964745)) (lf 16443547813)) (node (node (lf 10671480971) (lf 11274838056) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 129753513033766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194347)) (node (node (lf 100615582834823) (lf 6346391613663047041048) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 8855355995265201438784) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269854691524) (lf 7969876235535350530084) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7047159865)) (node (node (lf 87421510402190) (lf 7527091322972686172188) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953575583) (lf 747687708499165220) (lf 12953575583) (lf 12953575583)) (lf 6510321741) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 6715371534432717832222) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 1108013062084804712) (lf 17248559289) (lf 17248559289)) (lf 123709890961617)) (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11611234445) (lf 7379517376979811090472) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614601) (lf 127552879132686) (lf 114912455614601) (lf 114912455614601)) (lf 1908841)) (node (node (lf 114358739894408) (lf 1080959579020197934) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702591025317) (lf 112161863598126) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 135253084520516) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107217)) (node (node (lf 48929945346057) (lf 8264961083723387158552) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495894168) (lf 123159664394326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804116066455) (lf 8707800052675719594040) (lf 135804116066455) (lf 135804116066455)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 94568603549726) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758963909) (lf 6789140484234552836104) (lf 13758963909) (lf 13758963909)) (lf 1876131)) (node (node (lf 11476770955) (lf 1080949679992365084) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 8265105207707556298792) (lf 11745452199) (lf 11745452199)) (node (lf 8560226109437932765320) (lf 118757322850326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 109412288176133265261412394)) (node (node (lf 12147925139) (lf 12886237248) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 8855401024664405458996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 130856380121176) (lf 14027432137) (lf 14027432137)) (lf 1990771)) (node (node (lf 119309428007049) (lf 6346391615862070296604) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 1044920335231418382) (lf 1564843) (lf 1564843)) (node (lf 5973286937) (lf 1153040265150922822) (lf 5973286937) (lf 5973286937)) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 8264961087021922041886) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503909063) (lf 7674737322161552801800) (lf 15503909063) (lf 15503909063)) (lf 7315693605)) (node (node (lf 13758472325) (lf 10603749406) (lf 13758472325) (lf 13758472325)) (node (lf 1581229) (lf 8855256905078282829868) (lf 1581229) (lf 1581229)) (node (lf 59928820162573) (lf 114360215797796) (lf 59928820162573) (lf 59928820162573)) (lf 1080994218402152652)) (node (node (lf 47832447000599) (lf 14362632278) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400389) (lf 17181884534) (lf 16443400389) (lf 16443400389)) (lf 16577781975)) (node (node (lf 10478164998020038606860) (lf 7379472334386467536924) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 14496784472) (lf 12685058221) (lf 12685058221)) (lf 1007711) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3359083) (lf 13355786375) (lf 13355786375)) (node (lf 15637749897) (lf 8855355976573503766558) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 118756651761676) (lf 44535120437257) (lf 44535120437257)) (lf 7047274567)) (node (node (lf 1171591) (lf 864785690750451747) (lf 1171591) (lf 1171591)) (node (lf 31339638579237) (lf 131952938975276) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730827) (lf 107764488110136) (lf 16040730827) (lf 16040730827)) (lf 16175194287)) (node (node (lf 118208171532435) (lf 86871619387416) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 123158187999296) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269451923604) (lf 8560181053094384680996) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1693418338057388088)) (node (node (lf 319523) (lf 7896071240443822080028) (lf 319523) (lf 319523)) (node (lf 1564855) (lf 828753601303609382) (lf 1564855) (lf 1564855)) (lf 15101305037) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 8264898036627138740254) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 90169080578056) (lf 614467) (lf 614467)) (lf 123709823844560)) (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 7527136365566029725736) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013061) (lf 7969732108252646506510) (lf 119311039013061) (lf 119311039013061)) (lf 7584161833)) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 131953073193006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1513271052884082760) (lf 127556637229126) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16175194345)) (node (node (lf 48932092846101) (lf 105563317338136) (lf 48932092846101) (lf 48932092846101)) (node (lf 1007677) (lf 738675560167014408) (lf 1007677) (lf 1007677)) (node (lf 1108004270018969750) (lf 1153051259327840312) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 8855220868584682405918) (lf 1384489) (lf 1384489)) (node (lf 13758931077) (lf 6789149491433807593480) (lf 13758931077) (lf 13758931077)) (lf 1892515)) (node (node (lf 1155085) (lf 756694358199435294) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (node (lf 1663051) (lf 135249997512726) (lf 1663051) (lf 1663051)) (lf 15772246187)) (node (node (lf 10268876933) (lf 918844288233209928) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669491) (lf 7379562420672666271798) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 129757942218856) (lf 132506252353737) (lf 132506252353737)) (lf 16577880243)) (node (node (lf 7969822186296669536392) (lf 7084261378811794538524) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 738675561106538518) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 1153049061915164752) (lf 123709622509769) (lf 123709622509769)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 15637749927) (lf 7527136360068471586846) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453701) (lf 7969930263337716285448) (lf 44535120453701) (lf 44535120453701)) (lf 15906709733)) (node (node (lf 112710479093893) (lf 810740302842593320) (lf 112710479093893) (lf 112710479093893)) (node (lf 1974441) (lf 7527172396562072010796) (lf 1974441) (lf 1974441)) (node (lf 112713566560397) (lf 130852890460196) (lf 112713566560397) (lf 112713566560397)) (lf 1067481769849749676)) (node (node (lf 84022336846697872777953286) (lf 15033172035) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 123157516910646) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832836757) (lf 8707610890496253411364) (lf 14832836757) (lf 14832836757)) (lf 7986913385)) (node (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 15838961772) (lf 1564735) (lf 1564735)) (lf 1810643) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 117658348077086) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 135249326424076) (lf 57730333810761) (lf 57730333810761)) (lf 7986798663)) (node (node (lf 11745222795) (lf 1008913530458210348) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 7084369475098456277038) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730767) (lf 127555697705016) (lf 16040730767) (lf 16040730767)) (lf 1958063)) (node (node (lf 118209782145159) (lf 8264898033328603856920) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543129) (lf 112163608428616) (lf 4362543129) (lf 4362543129)) (node (lf 48934106488855) (lf 9076770951952484466724) (lf 48934106488855) (lf 48934106488855)) (lf 17249001663)) (node (node (lf 1368227) (lf 8855337961075482624028) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1044936279022436408) (lf 1581121) (lf 1581121)) (lf 14832738461) (lf 3375405)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 6641602572536254922782) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 108860778528776) (lf 1663171) (lf 1663171)) (lf 843877)) (node (node (lf 11342651529) (lf 10201096216) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 7527172394363048755240) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 118757188632596) (lf 119310502109321) (lf 119310502109321)) (lf 128108474212521)) (node (node (lf 29139004465171) (lf 864791194952532022) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 8265006135112823734324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948557) (lf 118761215164496) (lf 16174948557) (lf 16174948557)) (lf 16175177961)) (node (node (lf 84122774184073) (lf 7896125281440327368728) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007679) (lf 1071931486360158216) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 1153030369411907652) (lf 6510288983) (lf 6510288983)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 7527082316872943042590) (lf 31338833174537) (lf 31338833174537)) (node (lf 56630687899719) (lf 8560117987306438590472) (lf 56630687899719) (lf 56630687899719)) (lf 1990851)) (node (node (lf 42333143932933) (lf 900806791724818462) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174669997) (lf 95669054717996) (lf 16174669997) (lf 16174669997)) (node (lf 13758980235) (lf 9076536757075279380502) (lf 13758980235) (lf 13758980235)) (lf 62129722466349)) (node (node (lf 12147990677) (lf 13423108168) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 8855301946572114755638) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 17181769832) (lf 1728595) (lf 1728595)) (lf 7852564533)) (node (node (lf 253979) (lf 8264852999531353325596) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 12349300792) (lf 4362575917) (lf 4362575917)) (lf 15101272217) (lf 3195157))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852103) (lf 8707908112678497615880) (lf 48933703852103) (lf 48933703852103)) (lf 16443613413)) (node (node (lf 25840603750411) (lf 918826693899681832) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 101166210285606) (lf 121509793800333) (lf 121509793800333)) (lf 1648379043718709350)) (node (node (lf 118207768879251) (lf 16107724912) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 8855337980866691924032) (lf 4362543159) (lf 4362543159)) (node (lf 16443482309) (lf 8707691955289546227748) (lf 16443482309) (lf 16443482309)) (lf 7986683961)) (node (node (lf 10551960965571011592206) (lf 95667980976156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 16510050422) (lf 4228309039) (lf 4228309039)) (lf 1728667) (lf 3178789))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 6715398561528040243240) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 8707691942095406694412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577798375)) (node (node (lf 9597722761) (lf 11543273516) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740181) (lf 7527136368864564609070) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040648847) (lf 135252279214136) (lf 16040648847) (lf 16040648847)) (lf 62129856913489)) (node (node (lf 7896026202252887867526) (lf 7084333434206809341976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 8855446071655795523656) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 8707691956389057855526) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140753999085758)) (node (node (lf 29140078370853) (lf 112160655638556) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 972885282054144068) (lf 175926223028284) (lf 175926223028284)) (lf 1843297) (lf 3359023))))) (node (node (node (node (node (lf 155659) (lf 3473719) (lf 155659) (lf 155659)) (node (lf 88255274414894044026257412) (lf 6346436652957855711262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559295) (lf 140751448268880) (lf 17248559295) (lf 17248559295)) (lf 1585320401457348688)) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532865973856059428) (lf 8264952085320225423400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 91268994875406) (lf 110514274869385) (lf 110514274869385)) (lf 16577781959)) (node (node (lf 14026907785) (lf 963865983540641827) (lf 14026907785) (lf 14026907785)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 130855441318030) (lf 127556503011396) (lf 130855441318030) (lf 130855441318030)) (lf 1657386792662138960)) (node (node (lf 31337759301653) (lf 98966247473176) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992488) (lf 117661435084876) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415303) (lf 1153049059096592422) (lf 135804250415303) (lf 135804250415303)) (lf 17248952513))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7895981169550786134046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 135249057988616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925349)) (node (node (lf 1138699) (lf 864780749122306076) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 7896125290236420390952) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 101165136543766) (lf 128107668906121) (lf 128107668906121)) (lf 1080992019110232232)) (node (node (lf 10268876947) (lf 918839888039215168) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 8855355988668131672116) (lf 65424633159703) (lf 65424633159703)) (node (lf 16175079633) (lf 17181573200) (lf 16175079633) (lf 16175079633)) (lf 16175145169)) (node (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 10403037198) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 7969930297422576746566) (lf 6510288969) (lf 6510288969)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 7084369466302363254814) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 7969876220142187741192) (lf 15503794375) (lf 15503794375)) (lf 7047258181)) (node (node (lf 13758472331) (lf 963877533244899358) (lf 13758472331) (lf 13758472331)) (node (lf 12953428137) (lf 8855247897879028072492) (lf 12953428137) (lf 12953428137)) (node (lf 59928551710789) (lf 101166076067876) (lf 59928551710789) (lf 59928551710789)) (lf 130307900154029)) (node (node (lf 47830433718291) (lf 13690830915) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564352197) (lf 135255903092846) (lf 14564352197) (lf 14564352197)) (lf 7986667575)) (node (node (lf 1286173) (lf 92369446043676) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 13959913552) (lf 12953559221) (lf 12953559221)) (lf 761939) (lf 3424537))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 109961766567966) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 101164465455116) (lf 57729259986953) (lf 57729259986953)) (lf 15369543845)) (node (node (lf 11745222795) (lf 13087604776) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 8855401020266358947884) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 130853024677926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194343)) (node (node (lf 118207768879239) (lf 7379409281792660979736) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 112163071557696) (lf 35737953542169) (lf 35737953542169)) (node (lf 990910679371776148) (lf 8560172045895129923620) (lf 990910679371776148) (lf 990910679371776148)) (lf 1693418338862825560)) (node (node (lf 104464276209814) (lf 100066027552796) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581247) (lf 828752501791981604) (lf 1581247) (lf 1581247)) (lf 6510321693) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 7084306415907579953182) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 76974940848136) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 141302345474265)) (node (node (lf 10268778631) (lf 878297595049787416) (lf 10268778631) (lf 10268778631)) (node (lf 15906218155) (lf 7527091329569755938856) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906183) (lf 129751902421006) (lf 128107668906183) (lf 128107668906183)) (lf 7584161895)) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 8855401021365870575662) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 17181474884) (lf 62128917192781) (lf 62128917192781)) (lf 16175194349)) (node (node (lf 48932092846103) (lf 100065759117336) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845361676440) (lf 131955757547606) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1108004270019068102) (lf 1153035866164822072) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 7527055295275178770462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369576645) (lf 8560027915313891016712) (lf 15369576645) (lf 15369576645)) (lf 1925351)) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (node (lf 8560262138234951729288) (lf 127553416003606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 134154915053656) (lf 132506252353741) (lf 132506252353741)) (lf 7852679219)) (node (node (lf 828746454143238280) (lf 6420178592157042720796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 10403086356) (lf 1564827) (lf 1564827)) (node (lf 15101272279) (lf 8560262142076933308496) (lf 15101272279) (lf 15101272279)) (lf 3195149))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 8855256897381701435422) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 7969885227341442498568) (lf 14430036103) (lf 14430036103)) (lf 7852564549)) (node (node (lf 11611119757) (lf 13087522846) (lf 11611119757) (lf 11611119757)) (node (lf 16174817453) (lf 100067101294636) (lf 16174817453) (lf 16174817453)) (node (lf 59928551661581) (lf 118758262374436) (lf 59928551661581) (lf 59928551661581)) (lf 1080994218402152620)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 14161584277) (lf 6789149506826970382372) (lf 14161584277) (lf 14161584277)) (lf 16577781943)) (node (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 14496522328) (lf 12685058205) (lf 12685058205)) (lf 778267) (lf 3473693))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 112160789856286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 127552744914956) (lf 57730333745221) (lf 57730333745221)) (lf 7047274535)) (node (node (lf 1302671) (lf 864785697394393132) (lf 1302671) (lf 1302671)) (node (lf 29140480991253) (lf 8264952088618760306734) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027415695) (lf 108863999754296) (lf 14027415695) (lf 14027415695)) (lf 1958123)) (node (node (lf 100615985488007) (lf 6641584554839210524696) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 131954281152576) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854576788) (lf 9076689887159191650340) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1693417238545760312)) (node (node (lf 352291) (lf 8855301932278463594524) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 1044926383417786406) (lf 12819226783) (lf 12819226783)) (lf 15101304989) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 8855193846986918133790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 91268592222216) (lf 680003) (lf 680003)) (lf 140752589652184)) (node (node (lf 10268778629) (lf 900803493190197272) (lf 10268778629) (lf 10268778629)) (node (lf 12684992653) (lf 7896071247040891846696) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035269) (lf 82473304375316) (lf 128107132035269) (lf 128107132035269)) (lf 62129453998121)) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7084369478396991160372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513271053890756680) (lf 129755660517446) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17248952559)) (node (node (lf 48932092846089) (lf 7896107267041817853976) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 747682759421771784) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 7674737355146901635140) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3539273) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 95668115193886) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369543813) (lf 8560036922513145774088) (lf 15369543813) (lf 15369543813)) (lf 1990891)) (node (node (lf 24740957888523) (lf 783715955963707422) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384938639) (lf 6715398563727063498796) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 17181098006) (lf 7181279307) (lf 7181279307)) (lf 1071986469458493610)) (node (node (lf 12147957909) (lf 963880277192015939) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 7527136373262611120182) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 130857453863016) (lf 15101206729) (lf 15101206729)) (lf 1108019665060905138)) (node (node (lf 972878684850667656) (lf 7379409283991684235292) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 855787295240175770) (lf 1044920335768289302) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622509721) (lf 1153051260938453072) (lf 123709622509721) (lf 123709622509721)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 7896071241543333707806) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 8560226073697495678984) (lf 48933166964805) (lf 48933166964805)) (lf 16443580645)) (node (node (lf 112711552966797) (lf 819747502097350696) (lf 112711552966797) (lf 112711552966797)) (node (lf 1974465) (lf 7896107278036934131756) (lf 1974465) (lf 1974465)) (node (lf 121510062301381) (lf 134151425392676) (lf 121510062301381) (lf 121510062301381)) (lf 1080994217999302828)) (node (node (lf 84023517546404981246148614) (lf 15033983072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 131953610063926) (lf 3825655861) (lf 3825655861)) (node (lf 16443449541) (lf 1153012775078117412) (lf 16443449541) (lf 16443449541)) (lf 7986913369)) (node (node (lf 8117414155484147122316) (lf 6715398554930970476572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 15973179502) (lf 4362592311) (lf 4362592311)) (lf 1810635) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 123155906297886) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 17181016076) (lf 48933703852041) (lf 48933703852041)) (lf 7986798631)) (node (node (lf 10671480967) (lf 1080958476085461027) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 8264961095818015064110) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 129754720993336) (lf 16040681671) (lf 16040681671)) (lf 1974385)) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 8265105225299742343240) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 8707908128071660404772) (lf 65426915254295) (lf 65426915254295)) (lf 17248936127)) (node (node (lf 1400995) (lf 109961632350236) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 1071957876786708536) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6510338135) (lf 3391789)))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 6715389548831227346974) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 114358336749576) (lf 1728707) (lf 1728707)) (lf 827427)) (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 7896107275837910876200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 127553281785876) (lf 128106595131529) (lf 128106595131529)) (lf 1080992019110461640)) (node (node (lf 29139004497941) (lf 12215148598) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 105565196386356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712333) (lf 127557308317776) (lf 1712333) (lf 1712333)) (lf 17248952557)) (node (node (lf 101715094462613) (lf 112160387203096) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 10403020812) (lf 417835) (lf 417835)) (node (lf 53332287348761) (lf 7969930296323065118788) (lf 53332287348761) (lf 53332287348761)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 7896017198347805163550) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027664485213765386246) (lf 8707691939896383438856) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1990819)) (node (node (lf 42334217805837) (lf 900806791725080606) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433769) (lf 7084360466799689891884) (lf 1433769) (lf 1433769)) (node (lf 1925323) (lf 8707836062781040951318) (lf 1925323) (lf 1925323)) (lf 13429734148749317144652)) (node (node (lf 12147925125) (lf 13422362691) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761491) (lf 130857722298476) (lf 1761491) (lf 1761491)) (lf 16443662517)) (node (node (lf 1286299) (lf 8855148809891132719132) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 13154607172) (lf 4362575901) (lf 4362575901)) (lf 14564270233) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 11342749833) (lf 7527172388865490616350) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874311) (lf 1153049057083326472) (lf 57729796874311) (lf 57729796874311)) (lf 15906676933)) (node (node (lf 25840603750407) (lf 1008898686447255592) (lf 25840603750407) (lf 25840603750407)) (node (lf 3557187603) (lf 8265060173910305767468) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 114360350015526) (lf 130305886822541) (lf 130305886822541)) (lf 13503521126143666995246)) (node (node (lf 87421443301511) (lf 8855139800492854706200) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772715033) (lf 109964048269376) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832672917) (lf 9076626836764408348708) (lf 14832672917) (lf 14832672917)) (lf 7852597337)) (node (node (lf 10551960982613777399830) (lf 7527082315773431414812) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 16509788278) (lf 4228309023) (lf 4228309023)) (lf 1663131) (lf 3195173))) (node (node (node (lf 40134925950983) (lf 3252619) (lf 40134925950983) (lf 40134925950983)) (node (lf 8633859947400709554314) (lf 7084333443002902364200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485861384) (lf 1153022669072302092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257863)) (node (node (lf 1171597) (lf 13087637548) (lf 1171597) (lf 1171597)) (node (lf 134702591025331) (lf 7896071250339426730030) (lf 134702591025331) (lf 134702591025331)) (node (lf 130855844004038) (lf 17181376568) (lf 130855844004038) (lf 130855844004038)) (lf 62129722695761)) (node (node (lf 7896026205551489900678) (lf 95667712540696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 123158724870216) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 1153022670817132582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17181884606)) (node (node (lf 29140078338053) (lf 8855401011470265925660) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028280) (lf 1044942876092203076) (lf 175926223028280) (lf 175926223028280)) (lf 53332555800657) (lf 3457327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 6420223629252828135454) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 1044953871208480856) (lf 141300197728441) (lf 141300197728441)) (lf 1585320401457315920)) (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856059404) (lf 98967321215016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013063) (lf 101164599672846) (lf 119311039013063) (lf 119311039013063)) (lf 16577781927)) (node (node (lf 1712269) (lf 963877534318641198) (lf 1712269) (lf 1712269)) (node (lf 134702859493557) (lf 8265060175009817395246) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712209) (lf 129755526299716) (lf 1712209) (lf 1712209)) (lf 1657386792527921232)) (node (node (lf 48929945346069) (lf 7084369463003828371480) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 123158993305676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441649815) (lf 8707746009480191049784) (lf 119311441649815) (lf 119311441649815)) (lf 17248821441))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 8264916051025648255006) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 17180983304) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1990885)) (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 8265060171711282511912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 108861718052886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992018976014504)) (node (node (lf 99516339626131) (lf 1008911880586788928) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 112162266251316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843409) (lf 127557845188696) (lf 1843409) (lf 1843409)) (lf 17248952529)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 738675560569667598) (lf 1548443) (lf 1548443)) (node (lf 53332287234073) (lf 8560226107782356140102) (lf 53332287234073) (lf 53332287234073)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 7379517371482252951582) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 8560172030501967134728) (lf 13490512007) (lf 13490512007)) (lf 7047258149)) (node (node (lf 10537246853) (lf 1080971123556745246) (lf 10537246853) (lf 10537246853)) (node (lf 1417385) (lf 98967589650476) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 107763145932836) (lf 59928820162629) (lf 59928820162629)) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 13691805772) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7896125297933001785398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449555) (lf 17181818990) (lf 16443449555) (lf 16443449555)) (lf 16577880279)) (node (node (lf 10478020865789331144716) (lf 6641602571436743295004) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 13959651408) (lf 12953559213) (lf 12953559213)) (lf 1007709) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 7896125284738862252062) (lf 12416524425) (lf 12416524425)) (node (lf 48933703852101) (lf 107761535320076) (lf 48933703852101) (lf 48933703852101)) (lf 9003074085041038983332)) (node (node (lf 1171595) (lf 783720904101576748) (lf 1171595) (lf 1171595)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 135251071254566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974511)) (node (node (lf 118209782161559) (lf 8264852997332330070040) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 8855401031261475225664) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269854691476) (lf 8707745998485074772004) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1693418338862825528)) (node (node (lf 104464276209806) (lf 7379562406379015110684) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819292335) (lf 828752499644497956) (lf 12819292335) (lf 12819292335)) (lf 6241755165) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 7379454321087469649950) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 81372987424776) (lf 565315) (lf 565315)) (lf 141302345441489)) (node (node (lf 13490004103) (lf 810737553325326360) (lf 13490004103) (lf 13490004103)) (node (lf 12684992677) (lf 8264961092519480180776) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125705) (lf 135249460641806) (lf 119310502125705) (lf 119310502125705)) (lf 7047274537)) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 117659421818926) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192777) (lf 114362497499206) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363561)) (node (node (lf 31337759285257) (lf 7527136356769936703512) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 131956428636256) (lf 516157) (lf 516157)) (node (lf 972895731106496662) (lf 8707908139066776682552) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 7895990176750040891422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490495621) (lf 8707601867903835865096) (lf 13490495621) (lf 13490495621)) (lf 1990887)) (node (node (lf 13624270987) (lf 10469531676) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 8855446054063609479208) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 129752439291926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091)) (node (node (lf 10537345173) (lf 13087801408) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 135254426697816) (lf 15101206733) (lf 15101206733)) (lf 16577896691)) (node (node (lf 972861642219094152) (lf 6641539521041959993372) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 828747553519894548) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 1153040265822011472) (lf 14564384969) (lf 14564384969)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 100066161770526) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 8560181037701221892104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852564517)) (node (node (lf 13758603405) (lf 774711505823563816) (lf 13758603405) (lf 13758603405)) (node (lf 1974445) (lf 8855301941074556616748) (lf 1974445) (lf 1974445)) (node (lf 100344827939109294114947084) (lf 127554355527716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8855504637150434525356)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 8855401025763917086774) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832836805) (lf 7969741127546529169444) (lf 14832836805) (lf 14832836805)) (lf 16577650871)) (node (node (lf 990878240020267148) (lf 7895981168451274506268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 15570526312) (lf 12684992669) (lf 12684992669)) (lf 1007699) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 8265105202209998159902) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 129751768203276) (lf 48933166948361) (lf 48933166948361)) (lf 7449927751)) (node (node (lf 1433743) (lf 918828892922937388) (lf 1433743) (lf 1433743)) (node (lf 64324987412517) (lf 8855247898978539700270) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730823) (lf 114361557975096) (lf 16040730823) (lf 16040730823)) (lf 16040943791)) (node (node (lf 118208171532423) (lf 7084306412609045069848) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 7896125307828606435400) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761367) (lf 1153030367264423972) (lf 1761367) (lf 1761367)) (lf 1007723)) (node (node (lf 417827) (lf 105563585773596) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 882806692436803640) (lf 1564847) (lf 1564847)) (lf 1810637) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 92369580261406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 101164197019656) (lf 1614019) (lf 1614019)) (lf 140752589652176)) (node (node (lf 13490004101) (lf 963877532842246168) (lf 13490004101) (lf 13490004101)) (node (lf 15906349229) (lf 8265006128515753967656) (lf 15906349229) (lf 15906349229)) (node (lf 114912455598217) (lf 90169885884436) (lf 114912455598217) (lf 114912455598217)) (lf 7047028777)) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8264961099116549947444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 135253218738246) (lf 14027432137) (lf 14027432137)) (lf 141303419347177)) (node (node (lf 10330573028832560988180) (lf 8855337958876459368472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516139) (lf 828747552714588168) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 7969885260326791331908) (lf 1777753) (lf 1777753)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7084360459103108497438) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 8707610875103090622472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925315)) (node (node (lf 42333143932939) (lf 878297595452440606) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679563) (lf 6789140491931134230550) (lf 1679563) (lf 1679563)) (lf 1941613)) (node (node (lf 99516339626117) (lf 963880284506996808) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 16174948553) (lf 134155988795496) (lf 16174948553) (lf 16174948553)) (lf 2007157)) (node (node (lf 972878684850651272) (lf 7526983236581629083676) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 11007123492) (lf 1548349) (lf 1548349)) (node (lf 119311441666201) (lf 1153049062452035672) (lf 119311441666201) (lf 119311441666201)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 8265006123018195828766) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 8560262102494514708488) (lf 57729259987013) (lf 57729259987013)) (lf 15638241477)) (node (node (lf 7527046286980775231620) (lf 864783498371137576) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475363537064) (lf 8855337969871575646252) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130306155323589) (lf 135250937036836) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 87421443301523) (lf 16107462768) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558569) (lf 7527172407557188288576) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564237461) (lf 7969822192339821985828) (lf 14564237461) (lf 14564237461)) (lf 7986815065)) (node (node (lf 1302559) (lf 7527055294175667142684) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 16375832692) (lf 4362592303) (lf 4362592303)) (lf 1810587) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 131951999451166) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 8707601870102859120652) (lf 57729796874249) (lf 57729796874249)) (lf 6912794663)) (node (node (lf 11745222791) (lf 11543085091) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 8855256906177794457646) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 130854232637496) (lf 13624729743) (lf 13624729743)) (lf 62129856946281)) (node (node (lf 7895918115861830975622) (lf 8264916047727113371672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 8855401035659521736776) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 1153049058962374692) (lf 65426781003847) (lf 65426781003847)) (lf 16577847487)) (node (node (lf 1466531) (lf 7896125283639350624284) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 891820488761327684) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6510338079) (lf 3457325)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 7084324430306089467934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 118756383326216) (lf 1613893) (lf 1613893)) (lf 843843)) (node (node (lf 13490266249) (lf 734173611149213724) (lf 13490266249) (lf 13490266249)) (node (lf 1433647) (lf 8265042157312772997160) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 135249863294996) (lf 128107668971721) (lf 128107668971721)) (lf 1080992019110461608)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 7896107282434980642868) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 129756331606096) (lf 15101206729) (lf 15101206729)) (lf 16175177937)) (node (node (lf 101715094462601) (lf 8265105198911463276568) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 882790748511567884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 8560226106682844512324) (lf 5973401673) (lf 5973401673)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 8264952079822667284510) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 1153022668803866632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8929278100447367282850)) (node (node (lf 9887797121270128132100) (lf 900827138461597726) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1581231) (lf 7379508371979579588652) (lf 1581231) (lf 1581231)) (node (lf 1663115) (lf 8781623039076013375510) (lf 1663115) (lf 1663115)) (lf 110016382146554406048989228)) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990867) (lf 134156257230956) (lf 1990867) (lf 1990867)) (lf 16443547829)) (node (node (lf 1302683) (lf 86871887822876) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 13154345028) (lf 4094074925) (lf 4094074925)) (lf 123709622395033) (lf 3162391))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 15637749925) (lf 7896107270340352737310) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453641) (lf 78074720927756) (lf 44535120453641) (lf 44535120453641)) (lf 15906676901)) (node (node (lf 1215988393071165446) (lf 1080956280485314600) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12282405043) (lf 8855355984270085161004) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 118758396592166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1648379043718676526)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 7896125303430559924288) (lf 3825655849) (lf 3825655849)) (node (lf 16443482261) (lf 1153022670682914852) (lf 16443482261) (lf 16443482261)) (lf 7852597305)) (node (node (lf 10551960982613777399822) (lf 8855247889082935050268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 2097307) (lf 4228243487) (lf 4228243487)) (lf 120960373571738) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 95668786282536) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1153029266142167052) (lf 114912455614661) (lf 114912455614661)) (lf 15638257831)) (node (node (lf 1171593) (lf 819750800632234030) (lf 1171593) (lf 1171593)) (node (lf 99517816152213) (lf 8265006131814288850990) (lf 99517816152213) (lf 99517816152213)) (node (lf 114362766901390) (lf 108864805060676) (lf 114362766901390) (lf 114362766901390)) (lf 13577312605488510992464)) (node (node (lf 7896026205551422750854) (lf 6715425574329711493144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107875993) (lf 131954818023496) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038939215052822) (lf 8707745999584586399782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17181819070)) (node (node (lf 88253503491431971867082756) (lf 117658213859356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 936857584546742342) (lf 175926223011896) (lf 175926223011896)) (lf 12986944728738600517712) (lf 3359031))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 6641584558137745408030) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 1071984265065775208) (lf 17248559293) (lf 17248559293)) (lf 1585320401323098192)) (node (node (lf 9740205152083657170950) (lf 3416479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11611234469) (lf 7084369471799921393704) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035271) (lf 118756785979406) (lf 128107132035271) (lf 128107132035271)) (lf 15503777959)) (node (node (lf 1712265) (lf 1008901984982138926) (lf 1712265) (lf 1712265)) (node (lf 101716973625493) (lf 8855355985369596788782) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 130855037943876) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107241)) (node (node (lf 31337759301641) (lf 7379517368183718068248) (lf 31337759301641) (lf 31337759301641)) (node (lf 833265998702641304) (lf 131955086458956) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415255) (lf 7969930289725995352120) (lf 135804250415255) (lf 135804250415255)) (lf 141303352131776))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 8855211861385427648542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940561512599404548) (lf 6125057697579801018376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1876163)) (node (node (lf 9597722763) (lf 1008895937198424092) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 112161460944936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 114359276273686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939)) (node (node (lf 10537312403) (lf 12885426211) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 8265105214304626065460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1974481) (lf 129756868477016) (lf 1974481) (lf 1974481)) (lf 9445818464107210014928)) (node (node (lf 119309428007061) (lf 6198817663272125448220) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 828747553117241358) (lf 1564851) (lf 1564851)) (node (lf 6510288921) (lf 8560262136579375169606) (lf 6510288921) (lf 6510288921)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 7527091324072197799966) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497927) (lf 1153029265873731592) (lf 118210990497927) (lf 118210990497927)) (lf 7315693637)) (node (node (lf 11610988677) (lf 10940039198) (lf 11610988677) (lf 11610988677)) (node (lf 16174653609) (lf 8264961094718503436332) (lf 16174653609) (lf 16174653609)) (node (lf 44535388872717) (lf 108862657576996) (lf 44535388872717) (lf 44535388872717)) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 14362001443) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352149) (lf 135256305746036) (lf 14564352149) (lf 14564352149)) (lf 16577880247)) (node (node (lf 10478164998020038606868) (lf 7084324429206577840156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 14496235547) (lf 12953559197) (lf 12953559197)) (lf 778315) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 15637881001) (lf 8265060166213724373022) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 114358605185036) (lf 57729796874309) (lf 57729796874309)) (lf 7449944167)) (node (node (lf 10671480967) (lf 810742494416699427) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 14027415751) (lf 17181229094) (lf 14027415751) (lf 14027415751)) (lf 16175194287)) (node (node (lf 100615985488019) (lf 8855148807692109463576) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098997070428668052) (lf 7969885242734605287460) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1693418338862694456)) (node (node (lf 303139) (lf 7527136358968959959068) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (lf 1843421) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 7527028273677414498334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 82472499068936) (lf 581699) (lf 581699)) (lf 1153045214430691536)) (node (node (lf 92919001325703) (lf 819744752580083736) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611185293) (lf 100066832859176) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 17181032462) (lf 128106595147913) (lf 128106595147913)) (lf 7584161865)) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791060552) (lf 118760544075846) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 132507192074449)) (node (node (lf 48929945329673) (lf 8265006119719660945432) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 10402988040) (lf 499739) (lf 499739)) (node (lf 1108004270019068054) (lf 1153049060304551992) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8264925058224903012382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369609413) (lf 1153011673687425032) (lf 15369609413) (lf 15369609413)) (lf 1892547)) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443753096) (lf 130851950936086) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943787)) (node (node (lf 99516071190661) (lf 918844280247222307) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948557) (lf 17181638744) (lf 16174948557) (lf 16174948557)) (lf 16577880275)) (node (node (lf 972878684850667668) (lf 6715326497336932417564) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 10403102742) (lf 1466523) (lf 1466523)) (node (lf 14564384921) (lf 8707908152260916215888) (lf 14564384921) (lf 14564384921)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 7379562407478526738462) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 1153030365385375752) (lf 1646665) (lf 1646665)) (lf 6778560549)) (node (node (lf 13758734477) (lf 783718705078321192) (lf 13758734477) (lf 13758734477)) (node (lf 1581225) (lf 105564659515436) (lf 1581225) (lf 1581225)) (node (lf 114912724082885) (lf 129753378816036) (lf 114912724082885) (lf 114912724082885)) (lf 1080994218401956012)) (node (node (lf 47832447049751) (lf 15033720928) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 117659958689846) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443482329) (lf 8560036937906308562980) (lf 16443482329) (lf 16443482329)) (lf 1112522164304265398)) (node (node (lf 990895282651873428) (lf 8855211860285916020764) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 15570264168) (lf 864795044384964764) (lf 864795044384964764)) (lf 104576584825608356753915930) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (node (lf 7181033515) (lf 8855401012569777553438) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 130851279847436) (lf 57729259970569) (lf 57729259970569)) (lf 7449927719)) (node (node (lf 10671480971) (lf 1008900885470511148) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027382927) (lf 118759604551736) (lf 14027382927) (lf 14027382927)) (lf 1958119)) (node (node (lf 118209782210711) (lf 7379454317788934766616) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543145) (lf 8855355999663247949896) (lf 4362543145) (lf 4362543145)) (node (lf 65426915254343) (lf 8560262117887677497380) (lf 65426915254343) (lf 65426915254343)) (lf 17249001711)) (node (node (lf 1351843) (lf 7527172387765978988572) (lf 1351843) (lf 1351843)) (node (lf 1564831) (lf 972878684984377400) (lf 1564831) (lf 1564831)) (lf 1810589) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 6420241643651337650206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 107761266884616) (lf 1630403) (lf 1630403)) (lf 140752589619408)) (node (node (lf 110511187370117) (lf 10939990040) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218125) (lf 105564391079976) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 101165002326036) (lf 128107668906181) (lf 128107668906181)) (lf 108807456308923179341512744)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 100067638165556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 17181491270) (lf 15101206733) (lf 15101206733)) (lf 132507057856721)) (node (node (lf 10330573028832560988168) (lf 109961363914776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516123) (lf 1044920334828765192) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 8560181070686570725444) (lf 53332287348809) (lf 53332287348809)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3539277) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 7379508364282998194206) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 1153012773199069192) (lf 1630279) (lf 1630279)) (lf 1925283)) (node (node (lf 24740957888517) (lf 819744752982736926) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433773) (lf 8264925065921484406828) (lf 1433773) (lf 1433773)) (node (lf 15772262603) (lf 8560027923010472411158) (lf 15772262603) (lf 15772262603)) (lf 62129722712141)) (node (node (lf 10537312389) (lf 1080973874818842696) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 16175079633) (lf 135255500439656) (lf 16175079633) (lf 16175079633)) (lf 7852679221)) (node (node (lf 237595) (lf 7895918118056491204636) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 11141341222) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 1153051262549065832) (lf 15101272265) (lf 15101272265)) (lf 3178773))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 8855301933377975222302) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 1153040260990173192) (lf 40136939708425) (lf 40136939708425)) (lf 15638241445)) (node (node (lf 1171471) (lf 900812289283219496) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 17181212708) (lf 114912724033677) (lf 114912724033677)) (lf 62129856929839)) (node (node (lf 100615582834835) (lf 16107044931) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 7896107289032050409536) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443449493) (lf 8560118002699601379364) (lf 16443449493) (lf 16443449493)) (lf 7986815033)) (node (node (lf 10551816850382935736334) (lf 8855220867485170778140) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 16509747227) (lf 4362592287) (lf 4362592287)) (lf 1728715) (lf 3522847))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 94569274638376) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 8707610877302113878028) (lf 57730333745161) (lf 57730333745161)) (lf 16040927463)) (node (node (lf 11745353871) (lf 11544059948) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 100067235512366) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681615) (lf 134152767569976) (lf 16040681615) (lf 16040681615)) (lf 62129856946257)) (node (node (lf 7896026205551489900690) (lf 94568200896536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974313) (lf 117661166649416) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 8560118003799113007142) (lf 65426780905495) (lf 65426780905495)) (lf 17181884654)) (node (node (lf 1351717) (lf 8855355975473992138780) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 936856485035114564) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6376054815) (lf 3506477)))) (node (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 7379472335485979164702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755778) (lf 127552476479496) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 106994141370981130044981282)) (node (node (lf 110512261243017) (lf 756694358065217564) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 8855337967672552390696) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013001) (lf 90170020102166) (lf 119311039013001) (lf 119311039013001)) (lf 8855486620552901755048)) (node (node (lf 10182836929063844724740) (lf 13087719478) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8855337974269622157364) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 130855843250256) (lf 16174948553) (lf 16174948553)) (lf 141303419314385)) (node (node (lf 119307280507017) (lf 117657945423896) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 936833944040112140) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 8560262135479863541828) (lf 48934106505241) (lf 48934106505241)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 8855247890182446678046) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 7305793433487435923464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315726437)) (node (node (lf 10537246859) (lf 918823944785068062) (lf 10537246859) (lf 10537246859)) (node (lf 16174817455) (lf 7527082324569524437036) (lf 16174817455) (lf 16174817455)) (node (lf 15772246155) (lf 1153049058022850582) (lf 15772246155) (lf 15772246155)) (lf 132507057873101)) (node (node (lf 1237015) (lf 1008918477656555596) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 135255768875116) (lf 1728659) (lf 1728659)) (lf 134706416615604)) (node (node (lf 1269907) (lf 7084306414808068325404) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 13288824902) (lf 4094074909) (lf 4094074909)) (lf 1008925627905540248) (lf 3211543))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 8265042151815214858270) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 90169349013516) (lf 57730333745223) (lf 57730333745223)) (lf 16443547845)) (node (node (lf 1215997189164187654) (lf 11275624488) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 127554489745446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194347)) (node (node (lf 118208171548823) (lf 6198817661073102192664) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 8265060184905422045248) (lf 3825655833) (lf 3825655833)) (node (lf 16443285653) (lf 7305793448880598712356) (lf 16443285653) (lf 16443285653)) (lf 7852466233)) (node (node (lf 855771350710796430) (lf 98966515908636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 2097275) (lf 12953575607) (lf 12953575607)) (lf 1810525) (lf 3260709))) (node (node (node (lf 9740061028098481635332) (lf 3449251) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 6715425583125804515368) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 1153051256375050252) (lf 119310502125765) (lf 119310502125765)) (lf 16040911047)) (node (node (lf 1712271) (lf 878301994572759086) (lf 1712271) (lf 1712271)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 130855844003982) (lf 114362363281476) (lf 130855844003982) (lf 130855844003982)) (lf 1657386792662171752)) (node (node (lf 1253401) (lf 7084360455804573614104) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8265105227498765598796) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748167) (lf 8707800042780114944038) (lf 119311441748167) (lf 119311441748167)) (lf 16510730430)) (node (node (lf 88255274378863047984037892) (lf 123155772080156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 1044943975603830854) (lf 12953575609) (lf 12953575609)) (lf 12986944728738600517712) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p25078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2e334878a9de319a421e4de983e237a2777c025031e0212776c0f1003d3bae2b8843e9dd3103432184249bd30cdc6f44ea98d0a3aa2433c7a710ce1a5a773c6f11c293b9640e80849dc704340c281529db3068c76c4e8780e63a1a2a3c5470bb93b8620b80730b1211323f5c05d0fd53b7e1348ede9d4f09a475340038006037a76fc7110d3d3b7625a85dc8f63220c3d8487390f621ca76dc1a51db300e40504ed78146037a76ac7810c29201e4448807073913962f684e49d5719ec755429385260422769cec71d6d3b4676580809d9f194435587070d993b3630c843c9d971e9c405882f0877103c21d4e9b80c23a6c74f4ec983e237a22b5c1990141159e2b385d10ad53a6e74d87ee9d8f037c3da88289d8b19e434e4eaf89363aba761c033021a10940a9881b0f7b220c3de461b8c361864760c31f04413afe2eb858a89b3105402184d885f30c0c17c83b29d3b015474e80849d7b12d427f408983d2022275dc6550d393ae608681529d0f19ec20b848b1d0d382e1568e0a89b718bc318801e89b3136c21a44d189b213442ee4eab8caa3aaa706c4170cf2122c7064eb78cda10f274cc0551d313ad612887190d393ace240869e9d6307c41164eaf8caa1a82756c81d0101209674e8080811319cc41240878d561b32000c08700020222755c4810d353aa619c822c9d4710347514ea78e221a8a72bc7c70fa1207672b881c9d4b00a47474ea380521092750c67d04a21c8434e4e9f83d219d41104e138cfa384a74ec7a71d37202c4178e5e9d33103c338856f087d3a5e1578e0a9d2b0fbc0f14e938a76164a149c29305120eca748cdeb104d16062c085dc9d1f103432584249c1f16bc707472d8e5a197c31e4875864621d2746c0850f4b21343d24e8b833e019405043478d0601a42264345868a0e9c1a34e898ca61a82716c1e71c5921d60f488748fd31fa43dac87b0f693a1e2c2844c9d0b001c0ba48758cd6017411047eb83d204340c1831f0442054c3f587c190ea1f0218dc5250c210c5e18d83a1062d37a603a8de89d0704b42f785648a47148c30a4e818dca1dda6f9c3ed1be539fe24986550d3539f658d8e7b876e0ee4562417b82f6325c0c78cee82f706340c98c9882ef05ec00981769cf307bc020820e9cef0f5c2fa8e1e9ceb0dcc1b7897e9ce712d427e46d38bce16dc30846cf8da6188c36747f590f21fd210bc663042d39c62f781cc9cdf152c2ee4e6d8e5a1cfa077c0ef003d39ae087817483a306ec0e848679016219a734c65b1a6907fe0f3802d04fe07fa0e8c5ef03a10fae09383ea9ccf17a43084e658ba613ea43fc5e70c21200643f880087d717bc1fe40f787d603da731c1bb03a1394602a8e50904b0c84110478b8f3e1e2c412843c9cc314f43994e5f8cea10f6207843c9cbb103c030843e9cb70c641c54e598fca1e7a3edc7db1caf22143d04e558a861772729ce3f10713946207843d1c9f020c726c82511061e7a725c5f90f0d392624b869a9c8f19dc34e4e45800a1f6444187889c87079c6f182029c8316dc3c3487d87aa0fd23ccc79910f9108e20684229c7f220c4124e3d8baa176c26f4e3b83ce07fa2a2c5450bb938e603484fc9c6f01d427e4e358616158a5e4cbd917921d545e64e33881a190c23384229c631eb43ee4e2f896a137a716c2ef0c8a00c41004e2b87de1df20aec3e702b9387e70f86009c5317b421484de9c4f1d343bd4e2583720f6c0a281da9c4717cc710c6031c3f0fe470ec85710b220520f1c1bd03c5386e3c28e1987c61df270bc57b0f1f21043e9425f83de00ec330830904be08523c6c0050f1e1e323e1c87f0f8538561f6877e9c2707c419b82550459384632281fe8ef30fa43bc4e0f8a76163a706c5830899382e0f8867d04a208aa704c5ed09c1381e16e83409c0b14ec2ee4e038bda17723dcc8850f7121be441886e9c03198c02484349043213441047e3910a1f6a3cbc7970fc502be0e080ae85530aac15483b29bf317a425a851709bd1e763eb86030f3a216a3e7cdf90f9d08be11786810d0a1dfa6ffc685045937f608781729bf70f340e74df99112213a6fbc137024e007a6fac1230262007a0e7c5ef039d07962f6856281ef06f407b81e49bcb06ec6f24df38de21df26f8c1f10d0e08ba6f7c6b5050537b629d85688f5b21ec3d647bb90ea1eea435c87b10d537ae442881c9bd31a1c1164de790d621ec40f483f911220fa421c7c710a11fce44387f290831e644204805908621644024de58be20f1c0e84de3904221343f04dbf8be236fa6f0c81d110a218a69ac6ab0d9534ae33c869a99ef194c39f862d0d351a96352875b0eba33ba352ccf10ebe3492351c6a30c421a9243bccf71a561d8469a479b8f3621da6efc1f303ea0eca6eec6910e05376e40787c7910e1f1a6ecc419083617726ebc2dd04e137561dd89f284e309c41e483b29ba714e42ee4dd1879604ac1fe4dcf826606d20aec1bd02ba078a3f2c8830fc9205e3ce881690bb1e2c42e861e9b9b05840d947fb90f21fea3fcc8890ff1372e087801e9b9306f40f24dc78a7615926e2c1b907ae0fe40ee8dc3901a370644487ce9b7f06ec06983cd03a1073e0dd812d039d0ff60dd81ce87f70ff41c683fa9b7b06dc2f183bb038d181e0dc85f507ae076a302c6070b8218126ddc35707a60fea6dcc4bb09f5) (q (ReplayFast.packedGroup 6 0xf432a84349dbf3ce42914eb584d23a9e6648eb500d221dc790844d0c42332478f803d1e59356e33c86a090f7332443d806910ee356a74dcea70a013a261e383fc9adf00cc747408f8202023a6b1c3e703bd32d618f8e9a95333c2c66148898e1a1a6a047ccc90112023c44481a91ac632d454c81a50a023c1c576867701323a242b44a9998be33240478889011206a46b18cb5198a131c54c4cb79dbe3c3254cc5011e0e38bc04c808b1986333454c8d4d0476330265ac069068e21dc43c8345196a330c6668cb7198122e606e88b90f21358e6b18cc708a233126b1c06910ee3c7a3c8c7b50f2122264448c809ac33a4421f488991123cc40478f0715da3cbc32985609973093c0338d4c911335840d18cc91972023c44480890a02330c04c808b1a9a3ccc6604d61811e32e47944d55907a207a65cc08f011201a41a388791aa932de18f823b01322a2265accb7196a1d5c65c4d559ac2068c6aa4d61993e332c02b8ccd192a331462f8cc110320434015840d014a07a476f4889911201a443b8d631ac2119c6b7408f9902023c32a8f2f9e623cda047cf2f1e76068c04780890132022c2808f431a9a33027a1ccc7081e397c4138f4180b207a464a8c5f193e043401580a50f193cee7978f3b00ce02646af4f3b9e5e023c0448cc119863cce79d8f331d36331a79fc65b09c13cf6666876119853cee18f8c9e9e5f00f40348f2e9e731c843514f3180d221da757c6770a01023e79c8069011e3cc428086771d5d3ce67988877007a195421a85ed0a0219dc34d870709c13cde42685009e63332479880691d693cc66648f311d693cd625c80ae9e6708ec6664f31807a3cbe2268f210c423cb675e84349e5737ac2104ecd898e108a442cecd084502260448065110a21dc7954edf8f12206a442cedf01130194044800b11093b7e76f8f2b811200f401c819f1e533c1c57685629dbf02240058065110a3b840ce819f1aab3b7c6aa4d6388e211946b14f279bd61092792c5990b4e264a791c6430d2d3c8633f844c9e3f33342338cc4811302240328f1f014206746614f1f84ca330a6adcccd08e2332a6aacd551ab61d546ab4f0d898e38ca044c0650112028474581991dbe21dc2808f0715da19dc786869f0e1a335a786c6550ac5022613480888217131c210408981123b7c0cf8f0d02153c7632d8434821701941278101190222146638cc118be016c085810f081e07a472f80a5192a209c015878c9e1b3b84785cccd0eae335276fcccb0ec23332761c10f11092bb62eb84fc8113332457680889d6b333422d8cc695db067c1a5806504d2093c16882bb19023334660888508b6119c0878cc7198a325422685530cfe0c5c6698cd105e61be41518aec81130224664487b999611646634089846209a4127887b1dc202242388ccc9c931c4c16a4e11817e007a6b8c5eb0399359e06f87e9043d21ee43d8d6708b635ba6afc5011a9b0abc648c681045522264448d6708a23582444c46508b2357a443c5e70c29217e1f78dc8811332446b78d4d1ae2016442f8088910b05d40bc888387ce372242fc66b00b21fb4416885f1ace116c21e487b88e211646b448798d0e113243bc67b089921a606c878c90bf3b843ab8d7090b30614761485789063c32116c24d045908be0f8822e8d4b1a9443b44d7882a135a426c6771dbd186e02e861a9097194475a472d882a1cb2424c1e71c21211e32a8e48838f06dc0e341d78372075a0eec1b903b9080e0f3820283fb079c0fe420183ce08020e4c1b7039107160db81c4883f103420f4421881a1082213c40d084d076e0dc81da83b306e40ec422383d2088a10ec1e9043910fe207843e843f07a410f481988d63c2a3ebc8190fad1f3640c87cc906b216442b480b90b220d23cac80b0f291e9e40587a6905b213441647af909a1eba418c87910611e4e4438792873b221c1ce46a991121aa2404c88910111ff644487fc907b21ec41e47ab910a1eaa3c4c8830f111aa643486a88c3f217c30f45cf9096173a404c8470b9d1e4e42485ce873b20241ce40058f2600123c8c79100091e263c480048f2b1e540024e71837639c275bc05b1d6d3c6e2f586109e3316ac43f4e9f80c23a7a1a3c417068d3a662308e98842f07bc10b41ff8c9207fa72fc0611cbd38b61208e2c822b06fc08a427b83e609ea115c1f1045508a60f88228839706ec0e541cd837607320e9c1bb03a508560f78214842307bc108421383de084a113c1f1044d113620b844c85cb07d4172420f83de083a0f0c1bd03c1077e0de81de886b105421a433d80e20cf2770c6831dc1384e0388e129c1701b47054e2787d2389a6f8c0751be1380620a8e0089af135c21a4f178a76162a78ac155003d3c4e1298de89e23019c0f8824f055a08aa787c5d309fd3c3601e84170cbe10d42ac85491db93ba62358ee89e1700cc7744f09891a105c2c183469e0f174c27e44d98cb613626ebc3e51bad3c1603382531d511fbe40587ee9d8308ec7604f03865e0eca270c4b509c137fe01e84991d150cf60f8833d1bfd3c062eb85929dff0a7406f4efd83e20ce434282289df712d427d422d83e208b4115832f05513aa60f88ea89df309346f44ef79bb60fca775c40f1dd53bd625d86c89cdf156c7374425881a1092110c1e904413b060f4866b1d813bce12683370711) (ReplayFast.packedGroup 6 0x20043e94fd38cbe10d27e8c2291be21bbc2804fcf8d0208a27e6c3cd1f99220640b88809f9b17ac7d44fcb8d221c127e4c53b0b193f1e224863c9f8b086c1934fc38a4a18527e0c5b30c213efe09983149f7b179c2dc831a910f14944434fbb8bce033c401c52d09c11fee3fd88029f7316643024fb78236071a7dac5c709993ece09c83fc9f6305241944faf8bd60f1c0828e629f5b19f41144fab8cc208427d4c0cb1cc53c760238f1c9f4f196439f86330d913e96022820e9f47195c1084fa18422083c310800704553e7e2f58e629f3b014c2308675010a393421f4f9b833239aa7ccc6571f2f00ec1094f31891e3cc2759c6551d653e560c68f3b0fb600026e5c06b1b953e4e33a821e8e1f1c3c34f4ee58052064c747cee51d1d3e2e32b869c9dd30094777881d1dd13cce0148f50856701b41594869804a3e2a30ec041042505463cf87bd0fca1e840f48f33063e043430e821d10d20542402c8050af53e4603f8f8f8fb608027bbc0451eed3e363278c909f1711b42124dd78cc601246eb4f89808a198418782149f0f09ec1d94f85805202127c1c259061208527c0c0230cce219e37c88670105139e2a684e70aff15fc2ee47df8fbe08024c9c2a31325135e23e84d689d715342a184eb0bb93dfe32a849309ad3df60248e5289af010c26b4e538496394a7bdc6551e953de627a85dc9eef098432b830704293dc61788f709eeb194c34d4f738c9e108a72cc66f004639627b8c64d04013b363278ecc8cdb19b47b64f6f8e46124c34f4f6d804639427b5c7230d453da625b86b29ecf19ec34f4f6585ba0d0a7b1c44f0d453d86337821e9ebf224c3cf4f5d8caa125c3504f5b80ea08b27acc66f00a6396615180831cb2087a7a8cf5101093d5e24e86a29eab19ec24586a09ea7029415180de9ea33c9c3d04f4f9e9a08b4310821504260bdc14382a907660ccc1134f4d851a0c041074f4b890210d27a4c68704553d1e14383b29e8b008c7a1c04f1d6e39340404f4180ce028279ec7a9017937862118de10d2d3cee01982ef04013a2e251803b04c63a2a799c05d063e0882797c66104293cb616e83e506853ca632b848f0cf61a8278fc15902293c36032819d01413c16131803b00ce394a775c65704253b7e2f684e09d8300d43278f269d6b224c3ec4ea78a7e0452444c67711111f7e3ef87bb023d3a6e3278e3b1bc61092729c67d0cae375e758822b042a375c1094e338cc608526b6c7230d3d334e3318212998f3c9c4134cc58076083a65bc12b079632562f883fc992300d421249938cd608f410f48858f421e7c3f187e5040238ec10f8221077a0bac13683d9073a21ee3ff832890e7014c11e8eee88031e1c200877e884300cc2104551821e03bc73542b3856632422a3c5510a8d0546086818302a1218602f8eea811302246404511805e131c28848398c021e4c42845118a2220ec41c8deb1c7e2212414c2dd06211d66342822a8ea7157c18946dd85c63982338c5d709fd022643d8089196e1b747828cd50ce2128c665875319a6335c3298ea08ce3016c2278f0519aa19c421e88271bd6333466387511996334c24c8cc50c86155c212803319291b7665b805b199210dc43d808919861b742518ccb0eb2264a36eccc300ce113c6668f3d0cd21d5c665843d19aa335c24c88291c7e1a143b78cc510e6218466886430df21a5c36e8231053a08aa6b5c5db09f935a67488eb68d5f18ac3644405860a10141c540a98d5e02a413d4d6382ae007a65bc0891ac632da663ccc71999358e43d8067049e35346b185010112123c6664d6390f61a24663cf3d0eaa3c1466a48bb8cee1944383869c90f732046608089089e332445d8e5f104e37ac43d849b0202331462f802f0215264e4c98cd69177022443d848f198d21ee43d88bb1982332c66680890932113c6648e5f104e37ac66281410202317a6afc4c51c6532de65b8cca9177022445d8cb7891a331a45dc87b199522e66aa851090f721ec65b88b91982333402c8cc9011204042278761198622ec62f4cb7886e333466b87551327264c28048b9998a02242418d690eaa22e46b54cb59cbe394c2874c9f8e22391a59ec6510d392a661f483b294bb1f1c6de49938ede3352499c05d1d8122ee0528141005e131c40d881f0f621eb441e80df017a144414e827d0de60b542048cd6917335b43b78500912738fc72f487b813a02221a3c5e909b902260448067068e21e46af4347849e02220a1c129022905060178f0c811302247988e9a81bb037452e8145167903760a481471489023e6f0841e811332046608cc90112023c43d8141068e224c0a18101198e22e402b8e5f10521ed445d893301b922ee43d8cc91cbe20a441e8ccd028e317c28086910a222dd4264870b199d22e64c98571199a33046658e5f105216fc41e86910bf2144a449c089193d0d1e0a0887b011209941188c9f198e330465a8cc2828321ec0478089199201a479083470142008401e8037007205020a1ca991ac63a9a0a0c1e1193e015c449814114ba22ec0a188b91267029462f414180ae33346608141028e317c66281e91266029465b489380ae224c6608c5f19a23d0405282a30f66037a753c96f1536051c5064a9992de2a6c0a48a88868f09941a38a988f231e4406f487b811e3ad4753887b0b7e179c76f86a29e17))) (q (q (ReplayFast.packedGroup 6 0x12401bc0450acd000e60082310ea2008401b8bc9172a2ec44108c05000601d45ff857108c22f9c013818900a23b42001c2310ea2008401b8bc9172a2ec44108be7004e30140c480510bb23aa4604858f00061e7c040844f08c221e45ff40038ae6062402882311c7e1ec43de8e9917fe3d24764829d055a0c745d2800302a52e560df85d9037a01c419e83371bd2212e2c5817c9043090c5da4021806e008442588211ab5212e5ca884b172d008601b8b930ea208c47fc80450082001c01080491a9a2eac07f8b8f006e2e4c1188ba71752013c5d68c0517e22e845fd846d032602940408f430f3e2ffc3d88eff1e912eb60278bf9048a2eb45f68bef031e3ab440c4bab972608c40038d4d17c52e4e5d58b97172608ec5ca4ba997e609146034ba7975209145d34b9197c22e445c9823317291d463a880370462176c5f58e370ca22fa25f5c2310bb617547fc82910082012426f8bea9c6f08c42ed8bc920e641ec2ed8e3717912fae83886ce97d33d5482d4be38bb641cc27f4bc997d62f245cb4bd58e9a0d225d9c03f02111d462908be318021c741188bb30cba0a447ab8231179a08f41228bb717723aa481c8bd90ea22f525d9cc011cb630041188bb297c7300411880071ff22fa25d9d07f17c52e965d4824317492ec65d982431761300601b8b8e97572eac6004be99cb641fc24e8be38e2e2f865f1823f04722f825f1cbe9046a2f8a72dcbb504862f326adcbf104862f8a410c24510412fae6ad8beb046a2f9a6adc23d04862f82600cbf1047a2fa25e4cb93046e2e425d5c24504722faa425c241048a2e42410cb97047e2f9a26dc4db18011c5e38c867d20cd0a6632e8299042500de38b8037176e1b0633e884a806f00dc5dc823104661b0238bc03704622ee45e682410d8100de1188037035220845d58ea9179206a40ce85d91d52163c2ed86511e6219f434e88bb0e2d2eae01b819d035208c42ec8e5b175619442478d5b1e61396e5d5823120c208c4250905c904308c4031806700d220845d5c231210a1b063608bb49043176c45d850289b7417c5ff403784621b0401b81bf037a2ebc032817502e60cec19b8bb5210a1c6426d46c180763fe226dc6a30bb2123c251858a806f08c426d8021007a00ec01b80391cb6188c315906504fa1b043618b9b176a2eec32781071786131c5d582030fc220847b98141089e1a7c5e64bab97560b9c17a8fa717a9419683284da9cb7136c72d9065a0e2176c01e85d5006e041c26f86cea0c31c643514f678e3219447b34e5b89b600dc01e85db0baa041c16482cd09be136c01c803b04620e941d786c90cb2396a26dc13f0462176c2ea8107210603f484380a10202136c844907120c2137c83286cd056e1a7411884db045642145da5065837e070483250618bb2126c24c9061090616340f89085011142260df81c10c6a18dc00f508780d203f40838d6aa10b2edc11b8bcca10708c47fcc2911ff13bbe40e8eee9f0719847c147df8c9a0bd43ef50818cae1c8c12e869e887b115c21e507f8e46099c7ab507d837e07040f88075003d41ee6a684fea0e70ab40368d4d20e541e611a8082a0ef01a401e9061090618a421a4d67854619bc6b350758c7e08f434b50738bb63d2427d50718e362f72837c3bb0bc639da836cdc307ed2fe6237847717f13d2603a8f48a0d711d432282431f0141a63fa88128cdb117433647178e2e13ea833c6510d3d3e760c485711f3941963138629003d2fd622d846717e9418e20b84fa8e2b1c5434e5061837e070420a803d003d417e2288bfaa0bb176c82dc8bb09f5416633e869c9ab7356c2c750578cfa095434e4e319c6202f282ac7a100fd021e32d8086a0a716bc226408789aa021a21fc055087d413e32d904ea0a3196c248904f89aa10d2825c055047e412a826c2392097064c04244db837e070426d50498c561b42823c03d0072158a822c5530631410e2fa90249d7315b418e805103023ae2820c67d045540fe2c18342a07b105c2814b9f87ae0fda5cecb9f099213145ce4b9f973e132c5fb503b828e07626ebc68700ea375a81cc309042140de05d81c8a06b04cc1c081b0a0671afc362863c9003200440850318bc63eda817c16902da007a816c53b0b5a158a815c15f03c540a61f3816b03bd409e2eb858ea04b077480bc7cf0c013c062d790169b4b3c042814c538a323af2384cd9d18a6115c6d240878e12021a811c0e908961402810c3b91fd5407e066901aa03b146c717501b825a39c27fec3cb1ff940663c090158dce4052800c74d2001405e0968562a02b0fb43be4dd18bd63742809c0cd0399148e3c08522a0231fe415246858d0a08a2807c541022940360fc83690d2210246ab500b8d222a82804c3c7039d401e1e1837f081540160368226a0073b8443c8340a00305941a14fff897a02ba7fec12b03953fe632e82129f5f17ac7d78ff89ff71e144434ed58bce3b527fcc7850c293fde03882269feb19741084ff384360a927f8c5eb0a45171e29585e91da9133626685c70bf93fbe3a0877e9fdb3b842804de5819a37927f5c26d05093fa625a84dc9fcf1d0c1944fdb897a3f6a363c6c70d8218f27f2c20505be0c427f1c3e91fc31b943be4e678a5a399a7eec0c71fb93f7e1b083f49fbb030400f4fdb81ca02ba7ecc2dd06293f5e2f3831a9fab) (ReplayFast.packedGroup 6 0x44062d6853b03cb10a40f2427784ee3ffa87fc4bb1c0940e6188866104253e9e29d85ad0bda10a42b0416b8ca21a7431586ca82cf05ac0b3801e982712d481c4c11983e304c11b8c10981731846358c0b047a31846358c0b18be319c63680270c8a080423a87e310c63e9a6aacd551d9942b685690faa1fb12d437284fe9f631d0c7d845418a82177284dcdd9213543ee1dc83f89f6708647d950f98fa61f0c0ca4fc789fe140425d8fc68c3b198430e83108cc30c443308314a06f0b7481b50f79b823e62838d071076543d68468284a1d30f8c87450f384da0a02803c3e30f06401a878c4c51ee543be3478704a1db3d242804c3385ba3e6a618c0ad09763e1a613cc31184e09046195091a19233c4848823d182943ae1e18783081543a63c18fe0a1cf432460a8cd9047a33c2867c677219d2ffe2fb8bfea1cb11042c650b7a16e262454a50e3846e33624c4c35d06e62622870c77d0ef61bac82650df88861402363c6c721bb41ec31e42b58de20ad286dcce7064233ea5fac5f717e9436622a8c48a1af0b7419f50d583c601ac6e450d38ba6140a866c3c921993bd627e8e731de94346723869d219f19e43bf4c37888213ea1cdc39b186d1b8e32886530dc54336105865306253fbe36a8feea197432c11f82391981432e609823318214326864823b0472307a864ccdf048a304a2aec63d0aba3762312c6790e9e189434e50c79af630dc11f8d52a15f078c8578dc8a18b090466050c380ca05e2860c0670eb13ac60338eb0a17f04fc0f141398bde04e285ec3e90e9a40ea6d2c0711b4942ee2f884e0a1732bb42c6439b985e08dc62d42a5854a0e6c19250b7a16e0db41ab8a8ca16f26241aa8970a16b1e1c67d422f87de08ba854d0a916a142ce3a6877ea16320341fd50af82aa03ba359c4bb0dd61aca856d069204142ae22084a6a1532abc10d8b0ea14f010c2b150a5888214022e8c5d10bae138a851c36f07f542860fa9074a13f09d41d94f1582b63c5284ec26d0505426e0778dc883a7034c0e940f382aa3a9a077c0f301dd42660a785f7212f0fcc6e181da9f8b1ff43fc821b06aa3f1242bc8570ac53a0e2d7853b1d05425616b8806a1270f740ee4eed81ea3bb27e8d0051fa14246642900519b1423e10d8cd8a11b1fd43e5508b82660c42842c36f21093f167e2839b054942262f78dd8a02301c41154135a0222032092c125026a007a843cdc303ad42161ac8a8ca107376c1fc505b8bda416a83ec3d706e241b45fd4a2f87aa0f5c517422f845e01b46e4503d87d21dfa4b2c99d029e25925a5c419207929264c48b4b028e2922478c79b102523be47788f10c7941ee25d86b2a0eb0b7c00f4fb78bda10a47db856083a717c40e9504d8e964132839c5ed09b941c625b84b904f53226341874e9907346c664823719b532066418c81046e3222833c3d707a62922832c0411dd52bce1ea8af2a0c704cc1c45061902e0fea579c3d315e51996215873d0cc9417e31286210e9d1b8e37183188fbb21ac3ee486f8832418a36cc86f0db13d1e1e482f71e8d41760338226a0b710a426e504f87de1dfa09cc13903a541363a3863c9d1b17bc746504b8bee077281dc6e50efd40e628a8e289ed3145427046ed8dda3da281bc3e707653f9e09f8fe69e970f2c7a55001829e3fb62fb81da9f6f175c26e4fb38daa0a9a7d4c4290acd3e061b683fa8dc70eb414d46e185ae0c520a8c6e10dc618f202ec05d02a13d3e23a8f808a231144288424984923d3a196c4550659359e02c8d669f4f19ac83a4f5b80a6413279dc46120953ba62358ee89da71a1c7ad4e5980b63b4a6f4c0591cb12fa625a8de897933cec5f44bab8c9a2f2226dcbab09b510f602a843c9f370fa48004f018a763c027ccc5f720753dbe1df8fb690e711dc4394f258caa3dba4c9c05313253b360168ecc9d3700d474d476d8b463c92354c76d0d513e561e08ec4900717a44014f73806a3dca38bc2510e2d3e4e0308f929d6719ec7594ea588da3a927a8c0651f353d361e68fa89e9717bc7d94f3f84b23d3279dc41720f9334e0248cd29e4f098c7cc4f0b89363c2a43cc07510f1085e02482169dff178428586029d8b179481b4ea98bca0fdc6ed90369d33178c1df85a70c02210c8184e8d87fa398c0538df69cb7137427285d7016215a408b81c49c6f12d428b84fe8a5717a4295860e9c2f0ee41f94de99e7e137a6f1c0cb1ff935861f780eb0efe3fb40f04d5b8f0e37ca604c1450c0d301e3c38e2a980b17cc2f1860098030dc41fd4bff9c2e076a5fec3cb039d2fee2fb814703b52fe6075810897ef166c3024bf581ae07725f9c0eb1b912fc61f7877a97df38743014bed8dca38aa3cec5f11cc510963ce81dc872700ec12d8ff8865b00a43218f510cd200a432185a11ac21092195c32d07260caa5f5cf31091e2f9c7854be98caa12047a5807510ee2f9e2f684b51c092f8e3f181fe97c316a42d385a116e52f2617a8200976300d47934bad8a2a39ca5d4c64f17512eae5fa8bfd08aa2fda5d4c0351751092e12582989753108c6f18e3a974f2e840c68e8d0fc12e963278f949743193c79d4b978c86108a5cac74d0b25208623e904e8533010414c47158ca21c52001cbd100061c64328823107563b1445d877e804301147fc400397a2000c32e82310522008481c87511ff2)) (q (ReplayFast.packedGroup 6 0x10cc025495f9162454c46a4921a30216542fc834b22fe2bc43b648bfa30216542fc85bf217a0e2457890911406282a425c5950b7616b47b4918110961db4864895f06e2282a425c5f52086454c1ee860115f625e487b884e8edb46043b691830c011db6428885b0f8e205c1fd8a51143a3e544d840c98192007a27ac2dd07d20cfa224c77f0c6245da0a1c2df028510ae1ee8a7a85f71b9429380ed1e9e03a407580d71e961e0c2158721089213ec2eb85d30bb612d48c0871b059a03ec07e84f5148604cc0d68dcf0ac6159439e830505f610d4618800b0ee2212a27ac6e5217a13d43b68d7689eb0de46e744498e4210ac372852701da3d3c07480eb01ae3d2c3c184f522ea1c6c07d80fd1c1221bc8c08a43026606b46e7813f1dc20d2c8b6877f074e0e7c1d483d1063241ec39e873b117e112431e88c70bea07746e0880d109e0fec30189210a0e248a45fcd7722ba456244ec65d1f2d156616f8f1e8a9f1884824444381aa04ec853442b8a4e10ac39080fd095910ae07e84430882149c7a587830e4212bc214842b085a1c6c372852701da039407480eb0de60b3407d821309ea3d3c06b886f05ce2e3c6bb8c0b1cde152418b834b0a9e0de40d6817d21ba04fc16f8e6122ba1d048aa915707f620342ac8a0f0176269a2accfc5017626f22a7c38905ba0fa42a7877e8a9315642a48f788a9f0d2c19d854f113a457c2d38890913b455c45f80bb1139457e2fa90b322bd43763a7817d0efe00741d490dca2bb45746e0880d231216645b35189a16644a28b6c30722d9215e42b8564a30f1cf41895185826606b28c1c5f314e146062f185e113f145fe85e83790b7d3d3e0368f4ea1c7438c661430f99a6158c18785608a9f3a9c00f45458a9e15128bed04f07de3b840f150178c7618c43a74a099996280c1fd8e771906203c80b87c70391280e6658e771412269c5078a03140a0f54754517b87d245d41bc807321ad45de00f83a7022942ce1dd859913f940f63e38f949f8b28ac52383d51f89405e4d9850713693d3e7e88759207935de6928c1d22ee08f466e4a43871242445214b9d973a2f425c7cbd117a62f0c5e68bb7171e2e6c31f8053047a3d3a521c38922f233bc5788a0994860dbc1ac8a089a9f0fa41bc8d4e9ac70fa46a7c7472165352e097804a99970eec1dc89d098d30f544c04c39990e34a46348ccb1a4a3374615c0a5046e359a3e7c7cf03b530a62fa901703b52a6616e8a98841b07bc16e8379209a0cfc1068d62984f30ac61c8c29046e090c6134c399856091411d8c26985330a411e8d4a985730ac61c8233047e309a61ccd77046a30e2615cd571a9e08e461551798b4e168c4b7517798d2349468c8d2919ba349c60e863f00a63d3a8bac6e5217a0fa4226874b0efd42c66e090b0a2e70b7c0908114a2e31784535516f877223da8b6ce0122d70c242b351698bc22d8a8b3cdc11c4945961e581bb20eb377c83a83b2a2c71a543b54af1a086454c1ee83db15e11e76066879ca2c317d41eb8424a2bf0f5c836d06d03b9290e505835d148545762fa81d8a2b70f5487d8a28a2b3168c53151578b32288a8aac59914a540965438a93141617dc1ed9024a2a717d41eb9024a1df20d430250af8b4e1da2762c5f31c3d18e60af90af0c7218bc3a7429f87ba06e414f4ddb896a033c28d8e0894db142487749819f2a376c87d47fb87ce2fca198c0eb10bd0c9e05d86b91d890a9e59682c91be62c3c19882cf1be60f8c3bd8e190daa0c9455783690e8229cc1ee8b5115ce42a416c826d054e1fec19343319be638641f1877b130206ec1e3840b05920cc45364981859226028a7c3dd17f526061678aaf06d22e341678df3064a2abc71389810d220dec57381f919863e8c6784981930229cc8a783dd161d453e4ff914f1345454673c84e49bdf146c6f784e0a29f2e2408d85a1028e43e45fd4a498bde3d32192c3e117e50a7e6e087fd100e075c14f832493032604541836b12e125964b28a48a29b194469a4f018bde3c025d3c029174d29b61d980a903a125965368964966f2cdc5468a83069a2a528a5c5b521c91cc62768e1885cb1cc41724fd585b20f6c7ea5149844e417403881aa937306dc0dc89b883a70f340e94f698bda3da28a3c5ef1c09451613683bd07390bb63f9839d05da0a0a8a1cd4122832e1457386b91719200688d8801065544fe16c83d322362004193513d9b86446a89dc1750226177289cc6e5209d44de1f491330dd61dfa89ac351065144ce31e904d0dde1dfa898c34d223542ce17183408e731ce4596498f8e9a3b9a39cc36506d6263a39bc3e92165187e39b87390c3d3b167f5908d1d890bae1758280a25f2f745f3512d87ae43ea895c36507ed44a61eb83f8a24f05943a68e0ea24b195c10a5123885e4422890c1e50bae38a288fc1651c1d26061b48373130144763888e2aa2370f4c1fb51198d6a3f2a800c3db2001445e3e381c6a22b090c6c74e33809238ca7eac14f0bee0ca47ea81daa227194c39f4b37a2262c541b08b36a2270d3c1aa8b18a223010479750e3a1c633c2887c041007e0c42886c3b90505442e1dc8284a21317b427185d70ad118761e5861ca20f40e401d83108c3b04ac30e8ffca20b1b3c6a046e98dd2314a881c6570ca60c5a85cc441217129b60a4814514d918ce319862b0e9d) (ReplayFast.packedGroup 6 0x33f2232c8bf08a611ac2328417234a3442623c8bf082e105468b84531a15248620b84151242365c2388d929243117c22c8d9c917f248445f82691a4a311c22a84151a01311e20b8d0e9243105c687844f0c5e189c35084151a4a115468048bf882a105c45f8857089e18bc313869b082a105c45f8c4910ae1c7c623485790ae118423b846d1b2d22fe624892118aa1c7c62888be98ab105420b8c4698a3105c20a8d9b1897114c22f8c44989331246254c43806a315a45fc417082a22fa490c6270c5e113c6218415082e248434d8c549887189c317844f082e310c2298c509887105420b844f0c5e189c61f8c4308be1a6c6224da3882e106c2c54d9b987e36562358c4c98a311ac34d8c4c9897105c20a8d951886312c2288c509b2b105c20a8d9b08ba11a46ca4d9b882e10546cd84571b4546a62fa83db171d1c36386886ea34f17ac6ec51a5889e18bc3138417234a34348cf8d16a34b469422b91a71a463094313862f1ad9469e227862f0c4e1c8434d51a5889e18bc31384151a1633fc8cfc71f0d3531268cf8417082a312286cc46f21b131266248c3f08b23102624c46508a631228cfc46d233d0e76428860483db07ac0f6839ca34746845e18d230c16376276ac4c91a0914de29b8ed4a34318345ee86091bb1467e20b841508e611846c9519d89423daa781c3331e05466e310862b0d993b660338ed8a333013c23a8082a2b301448ac51978df62a7a8acc027030e08fc0424ca58c8e4562509d1971a4a346422d8d0e8ae71a543478a128adf15bc65285731a2915be2b8856f196139160868e44a32f465c68d845f1a19465e23884591a212de643c84fc909b126c32a884c955b2de4556868f15392de6348869516f14656341872ca327123476d519182023f6a8c7c05b0a21463605280bca317016c7785159805e45628c4c6690879460e02a8025031a0212387c6770e1d1af635386f50d79088e3f78222a07f3b2481f8878a2ff01440c38f84a2f700a46af51779d9602128afc7a11d4737ac321846f1d453d4e0298f52a2bb008c04151598996108a7c2c46f1f09359e0528d66a2570f1c0e551118cae09741488210a21f1bdc353827f0d7939262048e48a1ef3044121823d19812ece01c8bb2853f0f5c1db82d907e60a7c40650c787ae17d47104e4386b2446a701c1451c4a0d4487c4da1896a380a62bc64f1c85313e18491108ad7019401c856a988f311c62b8c4e8fb71f6c7b84d99a18e08e41198c2e98af36642368da8988f311c62b84571b41311e2298461188d234e06684e491a3234c46a834d11a1397612e8e5ca0f3009c83c5065851e334a72ec28f20c935b62508d6c853319d472e426384c60a626b6c2691ad943be6618cd9046a3052101c035040543768418dbc9dc30e7c1d08ee110f20cfa864c3c703a1429e2eb85d30ac142468488c2d187608cc61a5091a12208fc11c8d50a123356411a8d78a0f717b42b04e439c86109a824c5a70c0940de0a283db1851371e2f385ab1b8d395e72b81daa0633dbc72b8bfaa04b14743084fbf85ba0de47df4fc586ca3f12811c81721f5405e1fb9003a1de20527e2ca091f713da61db912a9e771a446784f1f8be616643004edf877e071a196c0550659353e0138f3a8ddb0eec6a740f3824603ca13cc2790dd92eae0188baa9d53194c82b4e61877e40c213bc0f104ed221601888848aa301ac2a84859881a21626d3c0732005319e1dd8c669b3f16146054d778bc622ba17dc13b05f535861e081c89a9f0f045674d4b8412352a633cef70391110e090844298730f5c5fd4c3180e239aa605c07308992e3e3e786028d8f18f413a86c695f7215c45fcc43117e3152578c5d70ba60bee17d8568954f175c2e9856494870f040e34a0b8c0a282670e83fa9407132c63349ef8bc22a9a4d3c5e313e50b7e00582df025240e209cc3cb0271050e29f814280fb01f40cb4979837a40da4afc3bb0391215e42b8d9f08ae369a490c857188622fe22a8c4a90af118c2378d949097168c4f7476d8ca6195c18946659b8643ea31cc3c11d51067e168819e8bb7158c2b2873d0869157609f8c288ab30f74614420d87de08340f1444983de07c413544438a7e156217dce01062d08361f7904f2056057480b8638833f3d2c3c186e50bf2149c437820d18a613fc28085d70ba612f438d872105820b347a482fb0b2a110c6b0855d026616bc8bd85db00d23c240cf8093089211322edcf49021202c406a800b000e010c020817d0ad206ac39a834b230228243b685f50c02214c3cc8b5b0ed61a5454b455d8dca149c27f84bd0a02314c2df90bd2046160c1c4877f074e0e7c2ae81091db6441a2aed10f01a9110e372852709fe12f425d85d30bae1404629886f21be123423f810901aa003409d80410ad2199439d863c85f70b3416086e50a4e13fc25e85db0ba6175c2808c5305f6110c084806910ae04cc09d80a08867168c5ab430f8b462dda17dc4ff0ba6175c18784bb097a14047a485db21be110433284330906215c2b0873b0aba040417d8c38886712bc084842d01a90bee2cc8948841b149c7a587830dca035c07580ed01d203947a782fb0e361c8416680fb01fa212c76f88bf0b5e04cc8c08595124206ac873895f041a280c812420d82661b9443782dd07d245d46a7834102ae36e400f820d2266)))) (q (q (ReplayFast.packedGroup 6 0x13827e1c1470b3630a278ad02310b53bbe2cd8600801f03840074eed9b9243545e34edb8e921d1431e4e8d8b363012742cdc10c0d39661eb8e53a1f2076a375c6ef0dd618f2721c4691269025e19b905c8123025c048801e9c3f1b2436582971c5d0a5614a8dde814f029c01f800e9c2337241cf8e62913b334c44e84e49923030c891493d830224f240ec64f127a207464847cf8bd214b430a45ff8bea1f3c2ff4df789761bac27f4dcb8e3e1a8a340c681055e3c0c114400f801e372a363c00f0d8d37d600790a09bb3003c83a4dd7801e4592092c00f0249059e00781669b47003c78a4d9d801e44ca6bbc00f226d325e0078fc682a3003c0a84c47801e4382617c00f1dd903be00780ee9807003c8264bc7801e3a325d9c00f205d2ec60078df4974f003c8194b95801e37da5c7c00f1fb9154600785508c7b003c31e401f801e007a5a5c46921e12a0625a8e0094bb00f40348483089a2f9c21a4a03808a394a4b6c2471bad2566777886892a7155c189494580ce093c76d43438eb20d0c113493d804e0144042425780ce095c76d49359d9a20748ae492d849e3d02490c05320f1247e8a2880e811f023c34b490f9e462ec443149058d0e367a462c5eb037603344628c5491ff07842c4850091f7420c0e448e386c64692465c53b0b561582462c4b50a36230e7378e2e91830eb41d183108193029472c40c3801e030c06448bf801e031470848bd994630540c08c96915f003c5d9801f017e04f244dc89b12da0d944b5489b86d60dc4540462780163a1220cc521095d005e1b083fa801f003c00b88ca873b178c1dd8e1e802f367400b839d12a610643138d7722a5189e06b86268a630f5c61440178b2a0e744a980170a61006e1db8fde801f003c00d486f8776390a00dc01b115d106600b892c882f1e1c3be401b8832105c00d44198b4e226a20bc017125a216c40b83fb06e2226a00dc01b082e10644378604916b297442848af873a254a44ac23f174d222e1f4877c90df141427d470d9b82213c78f44f187be13c2381c3751c0d18d62d3809e8c5f0f8c3bf462780362d2a304cce51a860a8c64644f186ea3d9226dc39b046a090c6c1420d8e1a335a06ac245048230ba007c01b001e083200bc2cf09b6102406a8107002e238a26dc01b1c3111962d38600882b116c23a8c3e873b11948d080d590de006e372801a813f2484730401b813e254c00d80d5128a142c4ac4347898e131463640d5803614142f684150832137c20b80fb1ce5027e04f85b70036141449e862f0c4e105c20a85e70d36136c6ec401b8c6a13c404f800f0832105400d839d117e182406a852d068d0e76198839d09e2027c2ca89530c0a216c40b892d119644b447d463589e218d431386ca8c1318d431386cb111617a430487031a39222e31a86270d96106420a8dd909c61c0c5e8439d9b3a13c404f86350c4e106420a839d0f0a1b2c192888b1bb22f4438184dd020a138a445c8af0bda177c4a9859511f6251446585f5207a17f2381c95911f61ae44a2439d89e2367404f85950e06179c2f6839d12a51c0e3818fc312a51c0e2788dd91b3a027c2ca8c030a360e72278cd9d013e468c378809f115e13c44a985950c0a216c40b892d07760fe41ea890e89e31b5404f895912a6165430288550f361c0c34882c311c5116667f8a031a39106e0678df8873b0e744574223844620ba193c3c1064d027e22c893d08361454278809f1a3113c63178627082e105428284f1188d106e232895308b2106c48f85050c5e189c20b841509e3129c252809d0d39106e460841b09e2027e232895308b2105c20a85991a461dbc6d18895126a027c253441b88b2105c20c885f09fa106c29088bc883711944a990131182106420b84fd08b2106c2cc91a688371bc442f888b07ba11944a985f5082e106c2c6813f171d222e2328953082e106c45a85990b4e24144458b950b1a23fc09f91a8918311944a990130de21b5420b84151a322f1c6878d01179613c442f8d2f0ede368c696890f08ca254c30288550f36213c6e091ab118a230446185f30aea20e42618700a35711944a984590bea0f740ed8577234f148449a409f8c5e189c20b8415094a027c34e513d869a0edc89e9000a34b30e46e18b9ea33f178c1dd90c69883118c6204e1d9c3a0fda877c19f1fc140f681e8850972b105c20d8b94a1970d641fd4b9582ca2e52844c2351991404e2f08944912b169c2cc88949b6f1a446db45698bda04cc2b44d9d837642226cdc0cd027131fe35a84e2802f08c43178627002e003c15e822b05a60b2434e8213184d31f60658138862b0f0c18a4c5787de40aa62ac5f1202531466758c1508c633c260fc457183d312604d81b4862b0b741ba8314929b149c691493785ba0dd41ef833e873b251431a8627001e105400d80d50da223ec05d8f9518fa31fc3e384c5073924c67ca89219086181248fc9310a1624da386cc25046a339a30bd0cb21dd14c64968417082a169c2cc889b129a3c047e4815f02ca22bc09f88cb123e0eec3038dc31c85119662389210a6211943868616988f116449e492188ca18bc313869b0a3b147443f48bf8376469a232c459127a105c20a851d0949116645f8c4908b2119462391a51241311e45f8c4908be1194623844f0c5e189c20a919f1a05312620a8465082e) (q (ReplayFast.packedGroup 6 0x237c4f785df18aa1e7409b8127073e426a007c1e3001e217a339ce1d0c0110ae1eb842a864707cc0fa83e307650c860f88ce703de335c1518c8f059a0b4407e80fb01fe30946398d23046a014c83588cd1a7209fc38c8d4085631dec158877682e70ac46a28403056207c4671839f002a00741f783e90ee2350c182891b06420c8c67a8caf02e6066c1fe85eb0f0d0c16182878685631dcc0f886731a720ac41f183e90eea1a7c16a82670da51a7e3398d3903de0e7c0f9869f053607bc66b81f119ce0404162902f18491a7e0f78cd703e2339c31886290e2a08c441082350d3e309424780fd1de91c5616288de8ce707bc66b81f119ce08dc1f783e90eea352438a867318491c560f888df04ca1b4e86d891a8ce707bc66b8673002a007402980270da6020c728879f1a2e1f9443a8755196634bc2c2817c8da7118c23a8d1709da348a016c02d1c6238ea352c1f119ce1dcc671460f8bca319a2d9c1f103de317c6308c5d18d631bc1518237119d16c65db8ba305462f4a299c3bb21b90d3e1a7891306aa2442295c5b120490be63188403073e18a40f881f303de0b1417c829b01960404067830507de135c34e889089af235446e88b1113e236c0bc88d8860b046c494430383e207bc6718cd1046e34ca17cc3ef058a100c18185050a4a041c18282f911aa22c444f919f11b50c0e14b83030c6e18c43b983ab0c521404787810914ba387a1f3c75719d90f461dd85e5038d05e6285919e82bf07843188015003a0424280815f02f2026c226415f801a00540af844101410c0e162839f01fa03ec0f981ef06060a6a182c6370c5236fc364430391be0be631881f103de1c5444842858812339a0b7c5971809046e08d85ab02de0a1408d88ab03ea07bc44b82f906e214cc18183130622179c2af8117060a0eec1fb880f0f8e1fd40e280b11bf10c1617c83bb0c6e18a447b83f70c72203c4a087c7038a02c4296860f21aa1392181c11b050a14cc1e488f7074a0a1444b837102360be4455863917ce25020b7c285023618a4006801d0c760f4408d816f0e82179c29d8f1710fe135c71a88ca82df0c0c142811b115618a4006801d0c760be40b783d085f30f5c1e988c707ce246a0b7c34b07760fdc40787c70a76163c09f82f906ee05bc46390970b8214ac0e3873521110be629d858f0bce07cc00a801d02e606f444783ef0bba0be41828aa686070d2c142811b11560eec006801d112e16cc08b813d06061d34447891b116e231c0a2886f212e203c2e091168b670d2c314863b1b8e1cd439f8305112e005400e874d111e246c0b9886f1f9220443cc8767088216a449c45338c52003400e863b07a31cfc09e8dc6850b046c45585b3050a0d2c299837907020f442f3853b02663f742b187350da61d04295c3bb07ee204446f87990eca1a444aa852b0d491b4e2f385b31f823c5a1e8c3d1205622da352c3bb21f20f246b645338c5218ec39f85b30bce232c6e3819b1f92135c43f4285850a14cc08d86290c761cfc31886a50d36179c4658e7f0da51a962d986290c761cfc35245339156046c14285328f970d941ac89108a6714cc314863b0e7e16cc1dd891506ca0fcc40787c71b8e045c76f85e50f9514ce80c85328f9714ac4a042859156422c1e4811b0b6623dc73382848f9316e443f453387ae0f4c1ea88b302ba23f208dc533226614cc3e589150c5218ec39f88ab001a007444b813d02361f242db8fa88f9318c431489390b8e255434d868f193514ce314863b0f961cfc48a88ab128217943e48f6f0a66225a3e4c8ab12921f2c48a86290c761cfc89188c71dee0e7c1b287c50f921ff43e18fe7112e246408d90bf03293f9e48a836502ba246c0f183d305b23f9a891c9410bca0d941dd83d72062225c29987c7101e2e7a299c9410bca0eec314800d038e045c2f385b90c22159c29984349def25041b2888f118e0f5c77b863911ed3bde1dd8d6d9dee1fd64a085e5077618dc31481f303de0724058829b059a1b223e5c7cb0792223c46383d7129222ac1dd81f3002a00743fa889702ea30e40a38dc1175e203454c83f306ae246a3fac88f118e25242fb83d721160d2c1bc9123212d1f2e45588f7050a44cc44b8949077641f419888c6850b0eec4a08f950176260463487cb072a242c3fa8285203235b2899c5b91ccd448e0a7891aa1f323dc31c8940a11707d40f7908aa1ef282478f50e183e207bc44850dba1b635227e0c4d71f8114ae3c0852aa1ab1e0436550a18bea38925eac5a10e861d9a447c1bd111d0f9e1f381f103ea05bc5ea48b787ae0f4c45b5089822e371a446c5a11119246644b85a11291223e1f78dde91030fdc440876886a30d44488891906c6223a268c54309a1420e6b688f6a0f314cc3694e6d8c02210c6b04de18462375e31886290d3935b64aa86b9128130462338de0912343dc6088cdf046a3332410c6310c5207c40f78cd719ce08dc11a8d391ada309226bc629001a208423e84d7100610d2446c5f7028e39621a7c34f06c224621a8c88d06a20d34448488d911a0d5c489401983e207d41a08629001a07cc00a80191bae39b283ac78111b5417638d8fe0a09b2ed413f8bd0a067422466d502f846a237a811c2d922691de66018778a0271d243bb4fdf8dce1dfa61fcc4b187d2eb62208bac9fbb04cc6e34fc78a36) (ReplayFast.packedGroup 6 0xe2419a8cb083fb01fc69b8d2d087e33e414c807f1a6e0cdc68a843f19f211c469681fd184632740128bd717b61914121847d19ca014c43988850f421e7c09f87e30fca06b4100822105ce0c741c284091a9111f603f8d3703fa308c1218645066e345421f8cf908e23274696818f08ee009477c8075049a32c40d68d4d12de01446a1847d10ce3482238c66b0cce33946a18075049a353221fc07f107a34da19bcc9d1a5a07f4611807f1a6e11dc02a833719f209143c59182866f01fc69b8c9d1a5a07f46118337053333540248f8305310cde1a580550cd210dc0c78477004a2f5c5ed8645048602143d0879f1a921f8c71f8409040210fc43082e70ade2214672824d066e0e0a0fecd2d00fe34dc64e84eb19aa11c40fe8d150ec233e46a48265092a1024415882f0f821fbc3dc857119620674779838919ca0c7411b8e9e8ae3017c2b88ee3063a026c1c447b99a5a13ac66a847103fa345403f8d370ec233e4132849510561f0441387b91a92102464e8031007a3c34658856f0b22043402f81851dc62d5c54d811f046e1fd224ac07f1a6e19a401e886119623c3424a80fd090734844478c8c83fb34b42758cd500fe34dc01e848317b21d6c6a3865f086a297407e810103fa19fc6468c7119ca30ac6a1447180fe34dc238870f820e3482275c07f1a6e34b4489825f0531136672f8ce485331d6c6a341fd97ce21e203fc2990caa32745ec81fd092e136403f8c2317d63cda03fcc9d053207f426c8d21191a01fc2758eaf1eb918667a18d4289d719547aa407f804a013c118826704ba094467c8cd519ca2e94177807f0f4201743f18cb104023a1c30c8bb71a29136624b8c8d1efe41fc6388cf90056225c6118ba509b208c412e825119aa0bbc04344d99efe31c439186551e4a1c3c759867d1a86345467282390fd107f614c81fd1846126e0838bd917d6195424d8f3683fb34b414c8c8d193a01e40278025031e13ac3f5823104ce09741288cf919aa0bbc0438d2108e602043ef87a11a2a1f8c24082010c921364084408799ca32340278f7f18e201fc3d0879f0fc61f940fe820103fe09f430c8d3f043e021c30447eb991a19543f587231efe124c3878eb318e2350c68a84611e891fae6468d2108e61f7c68a8eb30e4235223efc04f01021e7c71f8e5f1e86339474b8d4289d73274696818f004a0a64646804f09d632c403980711a2a3394230882489d73274696818f004a0a64646804f00f204fc0d684eb0462099c1288cf919ca017403f44eb80f234b42758cd50fba339403b82350cf612044b78f2508e634823eecc8d009e01d468a856f08c23b42275c00700f2397427580770cfa3c9408444eb9cba3fe433d84811ef63c945408e0885333274275806b00c601bc0368cb1184634546728181004a1f7c66a87eb1a5a244423087dd1c9a0a622a4cf391a9113ae2758cd50a9234b43f5c4971c02150c5ec8da08a932f642758cd50a9234547be8ce5193a03f46118025031e11847af87dd80a602022a4c049090221dc5f38f7a89d732742758e0b19c913ae07e8c23046a13ac68a848110ee13e4277856d1a86348433780fb18e21f7469f8f6704ce33e42a487eb08e6246465844eb81fa308c0188bd917a634846088c4708c213ac6964c47846a3a72608c18d031e33e483f8d2c97a719d407e8c23046a2ede22e8e508fbf03f46118235004e01ac0378cb11a2a3e7469685550aa632746a38181021a1f7a449c8931a29152607e8c23004e08d40298ba5010a1e843f18f711a8e1e7c71f8bd90ada0a642a48d14974b064c0c68d2d0aaa3272553c553193a2eac6a3475d8aa61d746a349ef89f2323226cc4d91a7d25262768d2092733e34684491b8abe351a48cc5851a59096e33386f90462119c79188631bd6190c6088f730052335412d8c228db30914611441f898a1be433384670c86107c35386d9103518fe65c8d4319f2093c1208cd500760e4c69f883d0932127c6848d21098a1d746a38f891e5e0c3417f8c9d220e00cc13e8d5f1bce18fa41ec7611a591a26033803b0491144e68486431a5a08c42278bd90d221d843ad8d4919f2351c12f8cd5046e339407e8c8d0d1212247898ec91da63484658831d080a015c0d18c9d1f1a216440f8599107a144a344c689020e129248ac26512271d8467c491180d601bc2b7453d8a7a3682269c43509a6133c72a48fd805211b474748e388da3b923eec4c90c9207fc3ee910e8fd30a8c7a987e91f25210e73088431d19236e1b2867291a70eec406880f1b821f1c3038185038d234629788d28feb0edc3fa48cb876e238a213c033084d231e2308c4a8d7b09148bf463f8c7e1af245bc46721b10d3e1a788d08e0f1c1c8a6489f87da3f7a381c3df0e05095e251825684a7094c76c489784d24672447c45b2315080e327820285db0ef417648758bda396a410c0331e551fd61a6913e8d8f0f54856415182a21b1a3bac3e91b391dc61af8fb08eab08fc5d2473f87d2311a399c51b17ce35ac0e081bf0896030c00f84311c791b4e25a851b09fd0b8e17187328d3f14ec2d690e486c704fc872413983762f9a09bc137142a27bc2f189c30b8217e40668de5203e04e454b8973150a0f5c1db8363212e238c09f814515562a3c29d8e2707d21d341c585930f0e3f7c0f1cf49068904de2f189c30376))) (q (q (ReplayFast.packedGroup 6 0x2e82051c7231ec6020202dc031193a0004684803f18463484234805b19f21d5466a80450066382c72e8c8d18e2013c263808110421e8202dc03f1846384c65880510002342423480450062327401980810f4237ac6b78d4700b631c46278f8d19a9016e000810b1a11011601f8c23006232740c6818119f2384c658403f800234240188c9d00662f64782806719aa410414e810118e2382c64680a5112e34842638cb91a8600fc05e827f1a7e1c5c227848f0192345201fc4c70c9e1ebc3d6886d103e443c7668d3f089e1c5a01accb91a8500c633e81f1006215b401a8c2304ae019c75880391e6234b482083e50ade06647a885511b9100d601a8d21000234240148469007e32c4028804519aa3ddc7c48cf91a8e061c32580810f4237ac21184c5098e34fc1258c70808b00fc65880011a1200d4690846900f219f45ec804519f2382c051822906660cbc3608d3f00b6350c6a482931c9101160008d0908d2061c11f881c807f00d4690867d03e22f640878e1300e2404467c8a03053a011466a82151a2a3a1c696819304aa000468484690052013c721808518e21e7c01f87b11dae007a10acbd900e2280c66a8e1319f219f480880450002342401a8d2108d200a402a80831d821e8201ac0310cfa000468480351846152424e84871a5a34542b780551c26404467c804511c6351c32982150d3901368ac823f0fb500d6018856d04ae12847988d2d0ad615ba018c0311eee335402680351846128412940358002342401a8e131962014412688230f4e08547ab8d2d08da0624040424d81c6085638f8d4881c700046848f571d5234b47528d46809b000468480311eee335469080e320823d2402680671a2a308c22b843b104e37ac5a58d3f0ca21c6482b40e3800234240188f7719aa193c01a8e131962038c6118253089e123c68a805f198e10ea071c0311eee335469080a38002342423482af1a86085402dc4c521e21bdc45c40318cfa00046848cf90062308c02d8e0b191a038c6908469014601141608717055e2a7c69f86f71a85028e0008d0908d2013c0148f492022028c68a40e39ed6016e0188c2319f22f64227805b1a2a122c03a8f491a5a280c0228cd51c160004684864f1846064c646804f1e65016e22780011a1200c4611802919f219f402a805b2022028e65881871da1016e67c803118460114227805a808b2f6411f8cd5008a3bac89282ab05fa09c202dcc2300aa000468480291d96020a018c1f100ce00e4820829d006215ac087844f091e007c0718d150146323402d8ec7087500c603390410cfa3ac45ec8f0519aa32c47968031089e12842478d211a2a017c12642559c163232126c0011a1210ec4138deb21e208563608d3e806300e4033867d1d6241045ec8f0519aa095c69680011a12028415b80311a2a447c7984031886e114c2c88a9b163a07e45694001806234dc0008c2301fa126a043c2691845000600080311a6e15540438cd51eee34b467c855f03fb1d7c6a34087800200c469b85551a5a2f6410a81fd1a2a12042ad854b049a32c40c48f79010d093633d8be71815021e6468001008e00c469b81fd1a2a2f2467282350abe351c33d8027049a3484792808704ce0bc467c424d8002011c0188d3703fa34545e48ce500a608d42af8d47004e155469684731eb202146a187a10e221f8c7598f7104ce33e20fec027000200c469b85551a5a11840fe8235047e339467c8e0b1c26323465881890fba1f7a0fec0010aaa34b42308055086e009c0fe8cb10ade06248bb41fd849a339400080311a6e15546968e1319f207f448d424d800208545ec82191a42133c7374219804e086210ac027000200c469b8655008e3dec21a8d150926348410a8ce5046a086633a8bb6842b00040188d370aaa34b40238f7b1a2a157c6a381fd19f2009c12a8e131962062470587dd0fd507f632680271a9e0bc411f8f8e806300042af8d47006201fe3ad8d2c80631554000c1fd000233e403f875d1a6d00966cf81070cfe348437c8d42800301fc69b80010cd211c468a400183fa01fc69b8c9d17b20854672824d0062308c000802519aa01243318f3f12da09241098d1500da01c41438463191a32c434081810c31000610a8ce5049a07f40188c2300fe34dc1218000806300f424c81a91e81000600082991a8d000610a8ce5049a07f403f8d37193a2eac3ec87bd000200c4611803d04b100c6227824d08c6345477c8ec910f23ae46584001993a2eac3f087a503ce08546728031184624f40008d49196205fc2048ef2842b07a410a8cd500fe34dc11b82190062308c64e82991a8e2eac3f087a512410a662a981fc8063327401881fd007a12642a9826501fa06a46ff80a10202235c6a38c8d196201346388bab014a391210cc21519aa07f403f8d370432308c01e826504b1086603f8d37046e0864029846308ea345469084ed066e1f643f28299043d0cde55381fc866b15fc226429989de182210ac1fd17b20854227854d0a862a042ee4259889e06a4050810700d2348422d8d14842b012412c8ff90cc6084c0fe807f1a6e085411e8c230932376c70042158092198c12c821317b208547a383ff1ff234fc7c18d4703fa01fc69b8c9d0532308c24c8107059a465c69042998c82352414c80010f4a219434b86f50ee6350a14cc17f0302) (ReplayFast.packedGroup 6 0xbc1188245047a090c348868d19f2339466a803117b23d24769829d055e0a341808d431fea1b6c3538d3e805f1f9c3d080251846000468480211a6e190c0178d2d065a1d6c3b08d151a8e33e46a48471081200e47c2895902fe062464e8cb106163be41c28ce5063a088201cc05300a2339477c8cb0805f1e840008d09004a308c0148d49005e05fc042805300a201546728cb1120a3452018c43d1a2900be43187a1000234240108d370c8600bc34b86690cce34540188d42805f1e840008d09004a308c0108d370de61a2c0178d150062350c37c8d210c1a16fc2c28cb10d7a100467c4031800234240128c230052008469b84f9191a46644a4402f904e00046848025087a308a012c02519ca32e401780fd020e1402017c02519ca21e42b6868700ce07c40008d09004234dc321824f02023c447648f49191a0c7413b802f1a5a00c464e881910461e5c01c803b19aa38b467c8f131962015c42c403980ce07c4496801f02ca0b848074031807215ac00f81110b1d00be080824f1e9209dc155829d1d920c743438f11191a21e42b6806703e2008469b89450b0a3274658810d00ae00bc67c903f03060b840a9801f0f7e00ec3f18e2d19a900be0808c71014a0004684802f081a2f643448cd503ce1e42012c0211a6e009466a803b006208c411d8cf904be351c02d8d1500d202840d4807e80b70004684802519aa008469b83931a7e04046388ca5103638fc07e8107090500c60128cd5006201161c98d3e8063008469b866b0002342432180310d2e218c6f58ca5020231c2018c0211a6e1bec3874025804234dc11b8aa1004234dc33582370062345402d88630002342479187e704ca245467c8d2d12660094658403f80023424019cec1104d00c638780011a12008469b810101fa31c464681411d22223a010c03119ca011466a80330042308c0008d091f1a206c71f803f091e028a01fc03f0a910116019803f0042308c0008d090cae00ec7948d15008a34b42518087193a038c0d4825f01421a846a380630cee35bc646810b9ad2350a071c021184601146968e8b1962128c7938033007e00c46728cf9068a0c7c54486a305960dbc59840878042308c0228d2d1d1632c42518f27006600fc0188ce51eee069467c8345063e261c544836d05922cc2022c087193a3ddc02240878042308c04388971a41021e0108c23007e3ca468a8033006233940008d091cbe209c6f58421098a131c69f826318e1011667c803f1f1207f2019c033007f00840434033889e1522010c0011a12008467c803308da11a4696907f1a4100ce0108cf9006233940008d09006600fc0228c9d01c6335432b8261193d038e029864f046a2562022c03f0066008467c803119ca3ddc66a80450193099c3298c9e808b00046848d471d4a208c3d38920807f00cc0108cf90062339402980011a1200fc69f80c901c63ddc314865319aa351c11a8ea511fa3a6c40d818904fe1f946588c71014e0112071cd43007e34fc35380011a12191c0188ce50cde00cc0108cf900a600a40f4840d17ae2f6c0648f7719aa08d40718d471d4a23f474d881b104606243f2885d0f2e087c110872b04020a848a287ff2045038e0188ce5004233e40648f7719aa099c6a1803f1a7e1a9c0008d090c8e19bc0f4840d01c618b4394869d10ba1c8c40d8b4b1a41038e1859112819300c467280330002342401f8d3f0c8e327443480530052063c756403f806616540108cf900623394000803f046a33547bb916b222100fe019802119f200c467280530002342401f8cd51eee32744ac864b1a8e0c24888403f806233946a1803f1a4204146388de901fe323201fc03119ca014c0008d09005224d47ac80c918e100ce0108cf90062339402980011a1200a4696803319aa08d483f8d21126a31c401f8d431eb2032607d8c8c80bb207c43586ba807f34b40108cf9006233940198cd520fe348413380011a1222ec3888d3f0d462d2c2458893103500ce0108cf91a5a195c1308f551a2a008467c82610062339402980011a12397483f8c711a42144437986a31a92102472040218062339402980011a1200a411c803300421fb43d2882d1eb60214696818719623a1c0514033806633540008d09089e115c2348d151a4219ec84040218062339411c80530002342401480211036208c3d38f5b010a34b40c38cb11d0e224a010c03f1a2a00cc66a803119ca08e402980011a1200a40648c8d008a13b4690808301c632c430d805d08463274262825d004234fa071c03119ca014c11c80011a12032401f8d15008a00cc66a8e871a5a3a946a380e3193a25642108647098234fc1488ece81c709747c440c9807e34540198cd5000234242778d2104ba397463884c7194a108469f8021193900fe0188ce50472014c0008d090052393c01884d8806700cc01f87a100b737ac02d40a39cbe345202dc001127101166728d430c123d8201fc03119ca014c0008d090066225464e823900523d6c8ac8d2d19623a1c68a803119ca3ad47b885571a8d00ce0188ce50472014c0008d090052113c22b846d08d234546968d210cf63a1c277872319623dd418f8d471ee21f643f2821d09da1822018c25100b6011401f8c23000234240188c9d006619f47058723191a013c05187a11bd61f8c0718cf901923e2c66a40c9847e)) (q (ReplayFast.packedGroup 6 0xd0419f869b0b0e16f40ba400d8bd60c6c2928019210606ec01c807f016204246b8854709ee0032031c019005a017c16a85eb06361494198808f22de420c0dd8f9f1bbe02c407d87730a02018c224834b07ea203c03fc7f311ee408448540638c6218a4245869a80bf0cc401c801900be0b14042405f80be24a408d805300fd017e00c8e4a80a703b402f400d83e200340f78d1d184234ec6678ce10cda014c6898e4320d634147bd8d30806718dc31486c8805b006431b862900661b24019810101fa041c01c80190c6e18a40f784c100c638f475e8bb517462e6c42680a5179a1914016827d0d95018e019810101fa041c00c86370c5239cc0318e2f1e1e1b2c3b9829480c718c43148a5c8067040407e81070c6218a401984e109ca175452e8f068067040407e810703e607bc01983a51ad641dc14d8b9d17364134476403380a2040401c801900c60be4162803317e6021646a811b09ad020e46e88d90d722332031c051020200648418063010631b445588f701762502041c39f01fa041c31880150796020c04e80850a02113478c8786810b03f4041809904ca07c40fa876f06820d446794063820203f401c801903e2377c636817319c2359c645405180720b3c46f4039803218dc3148063010a040404382c9080e100c36580511f8e420c01c40878032018c0438084812f11641a38ed4810f03f411883050107017c041805b05a9020e2018082810b00640f881ef1bc22242041c2f905a901d66cc8d7b1aba08d461e4063846200640f881ef1bae335c69c823719cd00d61198d82805f363c6bd82371ab90066160890b003201d40f881ef19ce335c19082371a8a1c4469c4019805e01d4031852705a60b3416882c103e207bc389871b0e423c3c3388501010604047e385b30606320c6408019010a021c0478097006a0a8c2648cc104fe23b204bc8e513022402047c3d507ae22ca043c2c1114a22842648034810b23ac45180bb12450066318862903e200540f781bb1cc6073452e839f0796464c0438561080a0064042408783e207d40f7819903460cfc042c34f21c5020e39090e100e901fe31b86310c5218ec49288ef127e241c63488a6805f1fec5f9807500c6149c16881ef005e04040af86d50e261c443528cd7046e34e203ac2d111bd018e16682d1058207bc07d807500c6233403f8cd718e61c2c13f8d4080ff233c1908d4480eb01d407580d705a60b3416882c100c62334458842b21f620346e081dd0bea41d203ac2d305a2018c46a406d89b60e6c6a9823d1ae9018e07e802f83e207bc017405f83e207cc1f682b480bb36ec0a2908680b706ec1e68dde80a317546ef404f8dca314a022c3c9153101063c08ff0807f046c3c3403b8f0e350201ccbd11bbd00de5e88322806b07c40f78ccf19c2322c11b82a31a621c4469d403383e607bc1e6829a805f2244390820c8053334c01b4025976237f2010cfcf0d0a1dda008c10d00ae1e22004c057014a1e42000c0211a6e0004684800908de308c233870e8013000468480211a6e004461180290066348400487a11bd62e5c8bd8141098234fc6388d49052e1c6c3674009807233e401080010022009401984a91a4234246118029001234dc32191990d7a3234658803500a633940f88687055a404401782471a863354333825b0df2131c34b8c7110c6029c3f18e2d193900e60088c23004200940008033095200e46848d3722be00d600080111a12308c0148009010500ce0088c23000234240108d3722be00446118009004a008469b80011a1200cc24284ef088211146968c8d009e3ba47c28c9d02fe06247618cb08067000468480111846008469b8d1500aa3bc4018cea3104d00be02789ee802300240008d09004234dc32180111a7e041c69086fb098a023c0108d370cd6199c01a8ce480230e4c66a80111a8632e4672803f004234dc012802f1a8e1d6c696848d014500be38586ab0002342400486591a6a1b2413e84c1175100460008d090726335400480211a6e190c333890f004234dc0008d090726335401286f91a42122468a80fd191a00cc75b4009804a008469b8001002234fc0178d430012308c01d86f91a42127c28940098062339411880211a6e2f64122824319f2002466a403b802234fc0188ce5004a08c40108d370002342401d8cd5048233e4289848d093e3454690810118e23b348c7881b191a38fc1568ef1012e017c658403b80220112018c021006234da017c0211a6e00bc6728031847a08dc611839319a900be11880211a6e2f640178009197233541218c22802308c401280011a12008469b86430022339411e82370476308c66a8cf90a26123424f80fd1a2a348464686fb098a223c8c7882718e237ac1478e79084e0c1c64e4011804a000468480211a6e004466a82431846144c65c849f1a86107c6904011804a00bc11880011a12008469b864317b200446a68d430dea1a9c124804118e23294265805c805f008469b8cf90c7e1b62008c231004234dc0008d0917b20044003806d00ce01d46468c231a2a091467c8f3f005e0a3c1438c710d02042c652402f9e7e083c10982f70c42188c154822904f63c0a004c65d05223fe41088009000e0c0417b822d055218ac13d8f03044d00960128c23000234240108d371d46009461180211a6e0004684882710e2) (ReplayFast.packedGroup 6 0x88e4c086b901763e541ca908d221508061ea8e208053083c7d5802883eb40f477f41f38ffa1fe41e9821b054907961b881f481130cc404488c8836f0fa43a6824a8113022412b85e3036e09240f2808904ae178c0db820104910796111892a836f165412b85f5036e0e641c881e5129614ec2d385a3113224ec893891d03e60d8c0ed41f384ae17d404485e30fa237043e3880d109e07240e3886f0c0602c408b892b0a0a448413141e58b32095a0dbc2570b3202240db84110826095c2f185f50b9e205c4a581e507760f5c12383f683cb02240db82570bc617d4130894b0a7607cc42885951256168c49d81e504c7250c77f826284c302240db82570bea178c20884130b9e1f3408b8edf122e04cc13041b18b7606c213dc0b10d6a3f1a13bc3bb213109c61f487470efd093e2d785ed049d0226044825683fb145482d4089811222b2053c53b175a12d40f280a71c5102ae81384fe811302240558599129502ae130859504e23c0421681fd02c6056400f853b0bde06ec2ee80ab203509c62d1893a83fb3c040968e830cbe06ec7078fc903fa06b2130c5a71131003e1f7800e84bf04ac2218ffd02ce058c04581ac84b31cd418a42298b5e34ba044c22901122542071c74d04c21cda044c8ad0112038c2f081bb17ce250a071c08901c622b2123c34b06b20d941b8891d122e30cc44c40e384be24ac11480e3119217d4124824717be0d643c390bd1239038e12f892b0452103c1f78c571d2a226407183710f0e091c2e482590b0e40ea12fc3f10446092412f4259849223242078d0f08820962111c40d081e2f7c5e58bbd17821e0c23f895704461a3c49d426189e6164a044c0891295092e3bd877f0dca1e1a124c413082206e42fa883884030e4473b40f9822e3252079cbe7034a07040df8bbb01d2092a071cbf10b0e16246d44089915a09841008229201204b45fe8dfb039e406c1d0839f018a02fc0718089128617844a840898452254446485f30ada24ac124891d01e609a40d580f9011109a60ab816102cd022647c891702060264662808903f22382079c34b048d038e07980e30282077a132c0e303c1098e874895684c3407c10042498826103c124420184022262073c0e72051091e20984110c0209844278391071e2022100c201028e091c4644261882610443398397073220e212ec3ad015d080612b88ad0402097412fc8c902e624aa12ec257081e104c2f98579108a096e40b8c008403103c20985f30af221143eb820103b60f7449582bd1219095e114895084ab020c738425181ce09520b9c3c707c205ca123c13f1d2908a6114892b0f0a179c30a86131c361cc4274840d081e33f45df8e54845b20dc3e68f9480bf12dc02f4223881a103c1114229845a08a44a1422d845a1654733422d9cce08b412382510d1e171c83c83ef04ae096642f84f922f9095e206840f1a1e33f468890cf108d08b62dc85ab04590956070825381063152128c5c712ad093e25a8e050a7607040df824d02c6112c7e4424d810e007c2188562849710c400f4249829e40043c78578846b001c21a42298bce148c114422d9132252c10088c88453255c1168247081a103c347822911320dc42d4847920c220ca114c247045a08a411a868f07ae374448b83651bf623e435c8e1711e21c12123d079127508062fb82010f1e30e211ac229115a0eec7eb82350b5641f44a542359fae16e444c422da0f2142449d422986622322111cbbd17823aac5e7422185ba0de47cd421f831a159432f902c843b026c0d64215813604220d8c09b03610806209840f028e15e20fec68314b907d62d38a0a83e71044209879283e30d641af835312fd025e6748cf108aa33aa037c06f10ed006604b801883df145c73941e981fe434a030c5171df5009603082231cbd00360068024834b0034399400f801a003a053c00d014d06660068778812300340484193801a1baa0c6c00d1db5061e0068c9082e700347764167801a22fa0b2c00d115d030e00680c282bf00348ca4151801a0542092c00d0249054e0068166828300346d1411b801a1dd2088c00d1aed043e0068c968217003439f40ef801a30ba071c00d01dd028e0068c02813b00345e3408f801a2eca043c00d176102160068ba6810700345ca407f801a2e3a031c00d0e59017e006863c803f003400f405b87da0fa411440598776178c2cc8ec480a7067c5f640519c4e0e2201fc721223900e619d8382806f38946e18dba805b0eac3be4019868e319200acc7b1b1613246c8400d801a00b43e784b50a36014401c80190c6e18a40f881ef006e0b1415d86cb003a339c66b8d231a82253c4aa86fb0a1a34e4133826919f6309400a892101f61e845f18c72802b07bc66b80270c5218dc3658d410c92348c0f88ce717ba00546478059007e05cc6ef82b1079e13f41738e0d1a5e064c7c8403f8dee0a8c48440378072237a019c0cd0be203ac708402d801a00e400c86370c521b246a087152105003601c8715005a014400686290c6e0064365801d007d00b60288928803b146c06690ba801b00e400c8033001a0b3c1648407010600da006c01900be003417c805a801b014c49480190f0e0064016805f05aa0cc4047916f006617ac18d8063073e0f2c00e83f5001a203a00ec6310c5207c400a801d03ea07bc1a587cb04d6))))) (q (q (q (ReplayFast.packedGroup 6 0x14620f1c06b03c6165428a86a322f20a8417a83e50812041c87342a18a761d3439b858b1e9213b41f241e98b46169c4b191a9130d078e03581e30a2a1a8c0f4876f000205941728d1b1e960e1c1f34165878e06ec15082e50bde0fac7028e891cc613dc071816483d30f1c1f187370efe3d2c0f441d1820a0742172c4e9089107a60dd85ef14920fac22490ff05ca12da0f1c06b064a1454351853b0c0a01ac0f4876f0592102400081e305f633b43ab8d1a85f701ac17a83e30bc2041c2428115027e28542ac82fa83c71b542f082a109b214642ac8423027e078a17dc84f1b82107c4bd42a187c610820f4c5150d46181442887c700d60f8c2f087370efe0bd424f82c908121b3c15080ff020e0c8c8738587081a050c0f442a18bc2347c66d8d1b1a3a0a8c15086f502e212820f4c3e30efe14ec07f81070b620c8c202858703d2140c03b90ff05f50c8e64383231a511036206896b140e40dc53f440d881a25ca17dc18d097a1cf417d801e893f01ac28a87370c0a21543cd88510f8e213c6e085e112f6127c20f869105921c1426d903709d511b629185e10c0a21543cd903716a611b42708a6d0a25148e4d2846d12ed027e4b48a41013e26f228cc60510aa1e6c42887c7094211b450c89a9013e258228ac2cf00d5144e55e86351391144635c897689d71ae451444e18d722b2a26dc9d31f2a2aca26cc97b13b2027c57744d787c61d3439b842188420dd47b284cf8dde404225bc4bd1f0d108e1ee84228943289c7ca89ba893f28c481b8af489371484691408f87722b7a035c5f9036e01ac04783310936128424f44a594d2143452d44a18b8245c401b8b48893f17e40db808f0662126c2d38b49206e29aa0c1c1831169126e047899a83e70d540f940a78b5a029a13bc3db04ed11fe2f188d2811f130404740e38bae038a22dc3c91fc9009633a8024809b009c02643ab876e0eaa14fc34d053d10461eb909687370d7c5ea432d87aa0f5c515408f88b6141c196808f073610442d385e1217a298c81b8b4288230e6c047845b0a0a00321cdc45b011e0cb428585f9036e169c2f08b53206e29d21ccc3d507ae28c2047c47f08b6142c28385050bf21e1c5be839b17e20fbc22080eb09fa078425e8587011e0e6404a869908210cb622d8507132e116c282850b06622694006c441217a003210fc3bb13f102b62f183bb0ce501ae0358331015a29444c68b550b4a45a42fc9037036e2cca056c45b00d6141c5ad406b96c6116c249849b088214142fc81b7001b1b9419690a5186e36e405685d708821a7c2d6806b001a087c2c5449d94b240dc59d449b88b611fc249c50b16d50ffe6149043027e035c1ff44618bc617844ea445b8926126c2fa845b0796180c4278dc112f630242fc81b715ed116e249845b09260794249849b0bea180c42d8817093a098c1668460893b180c42d88170bf21e1c71390cb1315126e249833103ca25a224ac85b102e098a249c5f9036e12248b485f50c06213c6e08991091f389459d40058f760012244c33114b1121e29090a4890b13b4749447f87de03ac23f4483a0060fe223fc6e50a4e23fc81d447d9f2a3dbc55d44718b4e0dc480b446d8d721c020cac19506be0dcc1628a8682db0ee443e416997e63a541d4816902da059c7ff825488b7178422d446183ca25da22dc1e51335116666583ab1cf9115e73d8672889306ec8a343e588120f92221c5ad0b2110fe39b8d63032510f669c843b984a08f4673442ba066306a213c1592295109606a8c5a88473a4c2c5813f0b2a17fa210c74d0e05107e50290a114f1104e25684a70caa391a1ffc44107fd104622084ad2156433c75d440f85663d3a206c09f138510162c184ed0c5d100e65c90ec880301940348fc887ff1404576876f0b250fc628084fd0ede3afa01ad0e3006a08ec8624035999a08cc66f402f805e00d411d82411aa500d601a8d7487cb346c676823b19b505ee0bd8c0d182a064460e43e18c421aba1e7c5e113350f366f890051f9e089c3428da48797178458443ab877e27b21d2c6ef20250e6e7158bf10e8a064a1ccc4a5007a12b21cbc19f225d0c4e099910086031cf4180415187921b940cf90ef20261cdc1638777074e1d140a8820b0e7a0c648318312871f17e43c3912e86c717e46ad435186b2278a1a7c5a313e50d1e2f189ec867f12d428c84fa866f0cdc19f8455183d0cfe688846f18310cde67e8d0308c6305a197c1bf0a81074e1eb8f6881a7034c0e9432d8dca147c7324323854633720b8c5f50849034e0dd85f101a612d446140e382e2038a0f8c32303e20dc41b2897c863f0acc18f432383e226141b58b1286433c047e98e82863f0b741a443058e1222dc6208d9286070e2418b4301885e41ea17ec5d3015d0be61db913085ef216c0b1c8171ed105660b1815885eb3f3c342862e82b3056400f42f1877623ea175c7f3076e0f5413682eb22890b2e17a876a856b2ddc5c186b914d90ac61df81c8855f1d0412542ad87da43ba08ac61721ce195c868405d87ae0172044c115003d004604480108013022400442ab8112187a002c08900090aa60448794854b02243c4429981121e3214ac3d707aa28b2149c5431b410a3634787688033006422c40d181a20952131c3d521f509862f189fc84af035c02742498812330a123c5a7206d) (q (ReplayFast.packedGroup 6 0x29ac04782bd161102761ed874317fd020e073888301c2027412a8083074203140b381531d4d08160fc909c83cb0d5c19541958be63bba029c33100a504ee1dc850b218d014e02985e10276014c01081e50042014c11785e10b4e0dc410283e921de0b042f08295032a115a117c2cd03cb05940f2420594e240dc5a7417386ee435a04fc09f0c0104ee1b890f68253142c09481f4813f096c42d406b98d228a2029c33100a6027c0108b670b3601ac191822e80d7178424e4053864a027c029813b1e96008487486cf0bc2166c2f98601109e20fc6e085f9048e051c7cc900101ae05cc77386f10e8215f421b806b0a0205dc5a9852109c216fc65d406b82e617842cd85f30c0221543cd88510f8e0aec1028f95140201ac4e1850b1f9505ce2f0808f0b3617cc30088510f8e05cc4ec424785ca26f2102c5e11f860e342cd85f30c02214c3cc88510f8e2ba44e88a77038e1a441b9811704b21daa0b9cf95157104ee04f805300423d2c8748a71171617d457281f513f9027e198820502e6014c04f813b045f17e46ad83e6840b17840b98053013e04ec37285270be6166c300884f107e0f1c52c80ed1dce051c0cbc5010e8210dc2be417380a6027c09d802116cd04ee0b9802105a61b3c09d82bd05a6166c2f085f9032e142c10286b909d6023c55c42059a3a349c0dec5210b7d065e2f08a75011e2c4209dc021027606562fa8a708277169c2f0860105a60f8c5c5850b05720b3c555409f8662027a094c6b91f69027e0298021013e17845b385f30b36180442887c708fa27b204fc0530bc2008487481290b3617cc30088510f8e027c04782f5057a2762094c5e114e22e2c2fa8eff10a21f1c17a89fc80a704a417d82c900a501e614388c080a7014c0de83ef0792178401085a7056e0b141178389048e17cc300884f10a604ec3fe87c30f32052403c8a7b07b20e6c102819480f30b141ad819700f20452123cb651526142c15c9048840b1dc408b87350dc104ee59c813b150d014e02981bd80420adc2f083c7037907861c48ca2837b178459a824714a5027e2f0859b0be6180442887c7063a142c04f4129856e0b2417d802102522d9a09dc50b057104a619183c90bf20f9c4bc813b04e60b740948319180e1cec39e8192827708140de4129827604a40a98264837b0f244bc827307d20b740de909f041608240518153209e0c7c0f043c5811e2962191c3e921dd0ae61b982b885f7292417d82c907890bee010832305f50f9e2f083c794b2023c57f43c58bc217cc2cd860110a21f1c58d8e6113d90c8e1928b66863b26ec7b78a3e85f70bec1e385f514a643a41f38a6e85f721443e385e113fa3dbc59542b990a61e6442a879b0d2237747f790ae83c719c42b2403180624622038c4f10e0601c40ba418b863a21520b8c2990f6505962858b8a811f0f747e1402182e2266c0f1817103160c8c0b280210bf2356c1e283710572023c17d43c587a60f5c52342fb87ee20346e08b49181229aa0c5c16502e22d8a0c1c3bb0bc617d41eb818b0c0219cc0c18c28850b0ee41dd89ca83e30d5c40041e381ee00820b8c02101ee05c20c8c3b913020e540124171832205c44b4419182e20f140b28191050a17842fa860310b6205c4c8912d12ed064601085070a160fac4ca4171804206440b882c103c60ffa0b8c17110b6205c205832303ca36ec2858b5282e3102c191819102ca008442d881707da227c37382b902e203b429390ef05f614041c281f11cf6160c88d8d870a0e2912205c16503222962202c50b0c0906462f085f508ca0c8c2fa884f1b82389442d8817032244b41428aca8323059419185f5109e3704247418b8776064423f8b9f0f8a062c74241919b7a0eec23f8191173d0ffe07686f10c0a121c0e843eb8de20bea1f3c50b20910f9689689c4878f178423243c5858200821c3c38b19f60d9e44d83671ce90c8e4c78020863b1e6c7e542fb81da121a17acf6f1f2a2b12172ca7503ea28a2142c2b7004107a62fa8e9883c71414283850b01da1bc48528a6082cb0af401040e38d72142c07187f71fd5038e2f0883510161332035c6b9140100967ca80bb21e900860108b0900d60c940108025079e45c42e085df00d646041e390c91d1211242d38f4b07d6045c59281671c06038c5a4402580d60c940108a6b0042266c2d385f5206e15640108b4900d6008409f874d0e6e009428a8164804b2d244fc84f11d322c92010c0210a16078c0128b1083c70094010850b0a0e14142f0806b064a2df44d28a750b4e0f741ff90371c4e2d4a012d0e900d5008601281e9004201ac16486cf064a0b2453a84eb0a4234720b8c5a712d100960b880250b4e25ea012c1710bc2078c03582cf02e20084227831d0882148439b86ef050a4044686802519b50a163a6844282e3008414285e10bea180c4278dc107ba05c406b81db027e1654150c52121710a162f083dd004214841ff8d2283d301ac01085350f06348a010c1e9129a00820f4c0210f0601aa0f1c97b206e2bda0e8c5a30b4e258a010c5e100d6078c19282e5004216540f4853b027e16343988d2280430b9428a86a300d6078c1928e1900421b540e882a107c6102c1428d231a7219ac3988107020a345c6128c7308c608f47b642e583c6389a0e8c3c703a2348a150c60510aa1e6c1e183c508da) (ReplayFast.packedGroup 6 0x28f412b81350e2602541f68737101a2c9c6e0904a826b005401f82c115d6095c1668ac105a23f8c04ac26d16320f545418b37162a05b410d8134807f0b445578015007202545b440398a5e0b441668e95009a44e400d803f067a110c01c8c26812b0d841668e7b0582005429782d1012a110c5738b0f03f205b440787f321e602c40cc8713040a09c41f4877f0e96017e2728e09085e017a102c7210582005429782d10706119c07e804e83333f8c04a8361059a39ec16082d1002a2bcc1fa880d1b8206640fc840b158e0bc420689748333005429782d1059a110c1c18d5c812b0d841668e7b0582005435a870b0e361b1435f819915e60fd440787f315ce0814587405b8016001c0be404d81fa217a00dc70b0e3638aa00ac01505920af416782d30d9e450400d8aaf009a33140808107012a016c7858239047608cc63b8d7d046e35fa11dd1410d9e31d466482371ac908e68a086cf18f236246c28237898e2e1204accb90129016e02d8237048208cc6c042379ae608ec6a8405b9b1a356411b8d78809b005416482cf00b63e8c00d82d30d9e450415e90910cfa404415386a31d42113c329804c80b7006c00a82d30592450436782cf057a2abc02d8211041e1884003822b00eb08f403a823b048a30d203acd810472316202dc05b00ea08fc1208c5880eb30ec1218d8c80b735646b982451859006e00a82d3083d005600a878700360b1402d91428037006c0bf8386802b00540808105059a0b441608e7904ce2abc23387210e22025403a4467984e1b9404a426785a20e0c1f4833905a20e0c1f482cd05822abc00a8e790202224477e903a805f099c1c54015802a006c0bf802f058a0e1e3c38386847b363461d823d1af1062664c8c9303123032205c40b144901366798c21195a34f40268cce80cf01cc0ba403b9a3a34c42338d04805f00548a0802f0075005601782cd05a2019c23687230e423e8c5578b2d06d2357400a81f915b511b6293806705820b4416686e5155e025401a8cc521cd02567a4840f0a01019e03383e9012a0ce63908fe0812b149c03383e905a20b34017903b06720e2c55780951122085c00c8b84812b1b9404d808b01fa45d4280406785a20e0a017c02f00b6019c166846d0035023604a808d003d11b60bf838a80cf016c01786cf07060fa482e405b858a0b44367402f80b60adc16682c50522006c1f0817f0f0e2abc39c8b3d1aba363c01782430456019c61e405b8d9e153c16887191fea2abc01a805b20b9119633d850088c7004479e41418126050222bc1ab089302648834443842e4542170c2e102463a9a012c3c10049057604d815c88471a446c6442186ea0b743b6869d20b219e4381441f88120a9a206d13d049e2b82205c1f914210a0610b8ff509c509ee886827b05010a362ce828c85d70394074801f018610c426f41c58f8e35840e285c505d50fde07683f687ff0dc444643f78de21b4a1f5c26d04c641a4886439b901a17248b342f1956e2b1c712814507350a5659f814f16e5006e00d8b8484ef03a400f415b84d206aa0aacbf31d2a0ea40aa815b028201fc7ed42758bca0bc2132cdc10012077200dc01b16d107ce13a86b282bb16ec0da401b83220fac5c682b702ba2d44162801b210a42a452489ff04ee2e241e6878719cd057658783d507d20b145578a4913fe0eec1fc880f10261f1c3cd82950f0e09943be401b961e2abc53983d510be3a540ae80d7027e42145a881f3101a21f400d83bb165a378c4ff43f38116007a1f7c2dd0c390fb618e8a8287d74504367803a84cb1b5413243e787d2381c7b284cf0efd015623c805505330a6482a43c7824204bc00f42158a420852139c2731fb50e6e2e4829e84cb1a44132438d8b6a0a821b7c2a9055509be25986d70d6e09bc354435586b209da195c5091bb90c7e002811e863b0dbc1fa42fb8a120bd634786fc85db3d2c4ae42e587aa0d541f94191934614dc0c842b987aa0d3416c891f02d90a562f2895e84cb1bfc2648ddc84b32bec42b8c3e83c712bc33d84a68323268c0c889a513361e147d7895d059225dc1938df312f506464c889a304b226944cd81e312ee14440c8895d04ca020c4b44265a25a204c3cd8a6d20f2265a0f1c1e30ff625a20f1cfcd12ba0eec4cd85e507d226941eb83f90a4a20344078813102237043e3879b0f3207240e3811704ca132416289730d220dbc0f186fe84cb266c7e6895d0bca0eec1eb89a507f2203c3e381c7022e20443cc88130f3620346e0852507d20b144b9869106de37740f1c6d50e6e1dfc4cf87410bee1d9444081dd0e6a165406b8f0f03c5096612c825b866225a212cc9a51322262c1e9899b04b225dc288819121f6257440688130bd637043cd9001133e29b4295899684b326444c583d31f9a25741dd82b707f220346e09001133e26444c5835912f60b144b983cd01cf0e2484740e181ce3d2c0704255813a170c81b40e186620382123c149028e291a117c3b711021d9c37d82ec82a70fa43bf8fb3069103860738053004203845c1822f0042014c0738b8302a603865c180e122e2051c592859b0be60dac2ef8e89022e0af472983dd079508be8b8916911962c92073d1810042014c0738b830be6027c5b14153832a213c6e08a6b18722d8a04fc5a7013d039e19291810042014c5c1805301c3))) (q (q (ReplayFast.packedGroup 6 0x130402986cf17162b9428583270d7234744fe81051ff9014e260805282570cc411b802d01e629c40a8812b170508ce2d18b7482572b946f2826106fe0f742fa89fd046618042ca812b061d05461988237005a03cc5388151049a2b9414183dd04e10a0e2d3899e84e3178c2fa86012086214406b82558f8e358405884b50a3600e427f424d9bca27f2079c02d01e60dfc1e182c90b5e04cc1268dcf035e0eb404981011fb60562119c8510f8e213c6e083c11ac2071c0588232849b16bc099812684870d7450a419f81260fca087c50d1a3103ce01080c38a3612d42f680f3034a2f9c197841d01d2030c71e402d821e00b400d82370662093412a805314e20b342fa8bfd0a4e332c1ea819f0dca43bc74083e920be18cc368872705a219e412183f90e9e1a842ca880d0e5e37040ee80d71e1e13fc28084bd088a12041e3856280a7014c4cf4255821e2d9a126c10f005a2e0a0a8c0e11331043e12a8271046e00b400d810f049a0b3401085e1199639dc2ca85a3047a2b5c634834e821f0954138802d003609340a880212302087c11b83dd0bea0a0c6e081dd0c0e035c09f81330b5e14ec70787450dca431c282810e850720341318ade821f3c3c087873d0ac909c6016802122d2095400d824d04e22d8a140c5a313c909c64f68151048316bc2fa8acf1f2a1f1c42882410c01099e2d1823d16a909561988237003600b412a848884bf168c11e8a1e84ab29ac12689bd18d20544514424d97fa0082016c24d00361b94877819f005a0cfc3bb83e90a7a3222129c26d1fe509464bb818313a109361cb801a83a3178c4de401b846e3d2c00d81d116ce0f742fa824321660fe4406880f1b821f1c0ee860701b2036c4fe85e3030614cc4af810d0056047c3db89470549090e2fa839d13f9074611b801b1e960744121824d0b2a28042d1818304a2008411e8b7c84a3093c4d2424d87ba17d41ce8a00848717e43c383dd0bea090c2ca824d0bc6060c1dd919f0a660fe4285850d101a203c6e087c703ba181c4af80d701b2036c09f810d00560a8408f87b7034a24bc152424d8b2a44bc010823d069d090e1ee85f50bf20e7489791810c02216c40b81b706a20fea0e8cb6b0bf21e1c0e88595225e0084120c5a316b608f629d84410a42026c253842d084e12f407284fc83a317e43c3823707ba27b42f1904301ae0744114802083a3146c5d68b5b0a1a348a00dc33114e20cc411b8f4b14b229d42fc8787047a006c2d18a6b14c6142c24d401b8a36006c12781d0847b0f542fc8787071e00844de83bb07f2205441a86050a1612942da8d2e846f04545774233822e08da093c4491b9d04560938331046643a41bf81150b2a168c581812b8266312208aca33162217d41bf83c307c60b3c53e82c90d222ae408a89d90782178c0fa81330c022c2442788510bda37043e387f31ac202c411b839507b62bdc16e842110522f340fb8cd320e231fc141411586fe0f8c16482cf025644ac1f791490202045211bc37f0786076c0ee813f01ae06ac22b808b01260eb479a8df48467049c1988233046e16545198aff0b32168c5868b0306262c241eb822115ee0d6412f89d90c720b3455c423b80560c7a119c233046e166458642378662049c51985f515fe0f5c5fe823684731f1c26584c303920e443c94233824e0cc451985f515fe2c4411985950b462c0c1898b091dfe213c42d8dc1102e181c851813f14fa026c81a423396222bfc2fa823916123bfc42d88170466428c1628a7c84730f5c2fa8cb7046f0e744ec4127824e2bba119caff225a2ae2093c12721d20cc4093897b0592169c0708a330bea37944ec85e30c0221443e3903715ee0dd416e8b110bda0f0c55c83c11ac2071c0588117062a198439d851b182638bc0888b031a56154c286868f1b55077e0a385a704a9049e198812701c225ea093cd9b15fe28cc4bd818313b1020e3ce8c55019a0e7c0418251024e077c861810883fb12d40fe420782921d0c2bd40a7840e461a023c5990865006e053869e801f31540078047003623420a0cbf307523a545fc8fdb028103ae29780eb21f9081624a8fb883470f541ce4199877243ca0b4c51b1ce6030c75e82151e41056e2f189de81530b641ec914510f5017e3a58747010a017a04ad01b025a056a044c5ed0499005604981a30111000e5968003064a000c16982cf057a0054164809501fe03f407d82a7081e102455784b50bda304c14086a3184d025600a851b00060b3c557800305a60a9c00a84b509fe0b3c15e84fd1e92102420380951bca26e41f182c915ce29cc1de826d03f20f741b481690162040473c80a921e62e445f283b3212a1fc20b4c00305a60b2401c8014812b000c15e8b0e8007000c5b44039896a17b47048e691c5d000e5968365066200e45c683b7002a29cc1eb83f5101a204c6e0879b012a0b1455784b50a36033c2f68c131bb638bc5bd86b5083a1a4c00180f30dfe17745c486d517ea19c204ac015007202542f880cd0a3600747178e691d7a03a40728252826b146c7ed82770211025600a803914e627fc04a83f7161d02561db83d707ea203c2f68ae703720714058851b096a3f1c7178be91826107473486cb09f603cc75e862b01d2113201fc25102d100e600a82d1007e2a0c01c803f16320b0457583d5059a39f456082d1002a) (ReplayFast.packedGroup 6 0xf5c2fa813b0c0202b442d881706ca09ea0a9c3d7037205340e885c50bc61784230828513b6272c136826305720c8c406880f102227843028dc10ff2201c3cc860705ae04fc0a983650e8208ba086c331021a058c5138399130229a20b1c14d06620c7c1db81631442285c28583d50905058e198810d0616088c0b140178132460400b427b829a43ec561413b85da04ea00bc1d10662053418f810d002e289c5348f950f8e203c42882f9180a292c8938a6e83f7178c2f089b4802f0534198831f002e2884285860510b6205c17c8a1b224e3f145114017821a0534198831f0446005c0b1c815106a30143028a65094a047e2d7823c802f005c15d8a0e821b05341988315063d02660bf814d0bda0fdc08f81b90bea0f5c197810d0b8a178c4eb88a9139e277413682b9077243ec5a9880d101e370440387f30c0e077416d805701b209ec0fd81f905d204dc14c809906fa3052086c11f065e0f5c2fa860110b6058c086432f83a20cbc19186050a1a141475e89a7013610a42dd81fd229a12ba197c1d10bc605344ef41d18bea05fc8a985310c02214442d87c7102e44b41768004823f0cc40e88331023e0964198811f065e30140d28a70865f0cc412c81a50c0217cc4db411f829a2902086c14d20de2772002c057029a0f944738dbd12be00ac086811f014a0012094ca1d14ae294405d8128847f0d3411f4329833213241f5432387ae0bda09dc14d13ba276c09d89c4863f28fc50c8a39044626b218ac331137626d412c8404862726c450e8a5104e2295a185c2631456088c51842f187d20d22176c3b71ced0bae05882b08097012c7d1833685b310b42b38fab00950a362f685dd09720222054c3d905b217cc1a985990e8602a419485cd100909861b2863884b30d94504424394ea090c35c81051b65090e53a850b14d508ee099815c840b26944bb89730316266a0e4c149038f06fc29f8edc83171ae4285818b0bf905360e381c905ce0964198814d03a200b408a8f1f10b6205c1318a5905ce09640168331029a0944099856d07860dfc10282dd07be20a40ae82cf08ae401c1768a62840b094480382e704a204cc1bf815d04b200b4198814d03a23c7c4298799149a298c53a8743051a0b3c12141c9866228a40a6c2e704b200b42cc814c838f2ff4128414d84a22ff40a685e305d60b9c12c811507ba0944099802d0be615b41a3826123020b1c102826306f214144068dc10c0e077409f80d7036312d40d88b7909e905361288bfd05ce096401685f30c02216c40b88510f8e04541ee8c29029a410c06d80d905d609440bf81c704c627b45218d61124e08ea0e3c2e704a205fc4e886ed038e072447a823a85d70b9c12c802d0b320b9c128837f078640240998259005a15b417585e3058e0b741ef882902ba0b3c22b89a705a60bb68838cd31b4e108419b42eb85ce09441bf83c304b204541ee8133185204fc0da84570126022c1d383ad075e46446ec419984c641a40cc42c793c602744fe42c38b322e0a156cb67013a2cea153cf1f15c9096615e8258854b0f5c78a42a19e3e2d9a141cb67029e2cea13cc09d159506d60da81ab0b2a1572138c50b126102de2f183d70bea43ec299880d101e37043e3860703ba358402b810d016e02cc08f80df0f621eda130c5e313a108fe0a7841081ab03542128c3c81ab035488a8d5c81ab08fc06a8d7484b317e41568d5a84a30b9c02982ad05ce014c2fc82511ab506364cd89771f2a2572042c6e70bda38543a28749010a09e40c6873d085e37b2128c2e7057a014a0f1c1e3095e1a7432986511f6d07de4fe900113c5077e7d3830b220104ae57d825910ae231c6ca40a78782178c0e340538256077c1288053025608dc7a580a7134a25744cd8327059225da053c053005a3d2c0ed870d014d076e2f1895c814f08dc016812b00a6077c198896907ba0dd41e185f303b6412c09f80d7126e13c416e851b1bee39cc05180a71e91077e029802d066225a44c5809da002053c6e0884f1f723c7c2e185fb013905262f684b505d5014e016812b046e0cc42cd83c302920f740a3808f0b862ffc3a081df07be0b741ba80530cc207dc7ec41df8292023c2f18f4b03be278a128c37507be43aa0a4d0e9029107de39d8110829303840a481f706ea29d41e182c3084228541b98f3a83ef0dd42f683c3145209b47a589bd03a23a341e088510f8e1fcc6b081c70162045c41481f71bdd05262b68177149a0524126c35f032b32cc2048ca282570cc411b802d0256065412689690b3209442f182ec84a30f54614814f0646262a126c991032b04ac0168237066209341ea8195011e2fec6e0880d04c63e0409b8f4b058e09420cac24d1e9607440ca885b102e3e0413082c7142909868ad824d94b2023c7a58346825700b411b8331025609344c88f4b07aa17cc2cc839d12b909360708261049a09c4047818318723704500884f17ee141428684b5134e033c71442718b3617cc1ea839d137909861268347078909366df80e0825700b411b83311e9604ac4c883d519960fe440a883512ba178c78f412b9e9604aa0a8cb5b0a1a2daa095c12b0bc607441a389d107ba199461c412b811e065442d881722b62962029c11707ba17cc2b6808f028e170c7298bff06961d047b28c311c0d00b601690e9005a0b2411b80f30256)) (q (ReplayFast.packedGroup 6 0x10b405f8158810f010c1988a28802b04b42d7853b039e39c40d781ad074202fc04580148087021c0358005025a16bc7808e71008602fc19081590439021e1dc80050662053409680d90bc2021c53885f507ae2cac1b284110ce604fc2ca821d061d021e06c80870bc202e2059c5f3016502e61dc80b8810f17cc06c85e1000a04b41dc806b066205347388a41010e0b042cc83650ce604361ea8a32810f17e43678787010d03660358b83077201ac0028331029a17cc06c832d14d62c9411f8b49015604b41dc8e71016209a40b3808b012a06b41a5837d0b2a19cc1e5813703f2066206cc2c106c502e62cc8e768167166446d4099948207e450a4087848629aa035d01f0009011e6e58ccc800b02640598047000a035c07680b90bea01ac0438ab50fa2424a05cc331008e296205bc51b029102ce02389ec815306e40a780a8808f011c1dd800501ae02cc2fa8dc481670cc45148331008e026400280ed146631a453540ab82ae0b8204cc0050a3617b40e44047802e17d400280d707ae07746e0880d029a3da41f24017866226f2002c005002e011c0278acf00d727b41a3806b10a22d8c12082a0810f2b3c035c7c71f2a2d8a023c489002f00141988017008e01ac2fa80870bc602640558c690a4e02b419186030a0e2b5c00682a6815b053456240ab957208dc1eb826081332c242938adf0dca3c3c33885011bee0f5c2fa81a304c61654299880d022e37042b185650c0e057c09f80ab0585021e0358047002e00140a689f908b227644e885e1029a431c4ef832903f20b444e1406b808e0cc44de808700d628ca043c331002e29aa023c2c10009005e0278004801304fc2084005800a00242fa8017008e27ac5668b610bc63e543e388510c02180c2ca80ac808f005c0048005010e011c567408194da1a3c26584790aee10e41558762808f17d40fa8b62802f005c002851b01863af40408046802f130400b8009000a021c04c85f50bc6180442887c7029a23a455d8ab505623b7c1ee802b208630a406c8462813300242fa80870bc6180412a8850810f00144f64081813610a42dd81fd0e0e106200bc0090bea001400b85e3010216540438acd01322d847ca87c710a2180c056c50716b208f42cc8b64813316640d28b64810f020400b8009000a0fdc56785950bea07d42cc826716b9020600b85e3001217d4002860110a21f1c1fb8081159a3e545b0408187ee005c0028acf04e22d8a00bc005002e16541408599047a27a200bc005138e27ac00485f507ee279c2f0818b057626fa004c005066226c450e85e30012005c528822d0251005e061915480130cc400289b10bc6295c50e83130bda146c0618ebd14a61b54602885110aa1f1c3cd8d610162304c7e38a4f0d6a143417a4005829a005c2ca80990bea020404385e3000a2b0c0048add0b322b8c893823d15922b5417c850717dd00262cc80c315c5001600b8099000a020404383d70b2a00242cc8153016631a45c0823d0b4602b2059cb07161618e4893834d15e902b65b78c69160100261dd83d7037216540a685990a3606945858b2904c614cc4078117038a02c48908008810f16544e783b9010e27dc2f080b7218d021e06180b28103026400b8595015a02e404385990b4602040bc8ad0810f16542cc85a3021a2b9404d85290852129c29d9101010e111c091813b83820a32086c0c315a502e600b8099015a1654111919f0a1a02e42cc8b71047a2e0a05cc5e3225a203c3e3895f01620f5c2998117233e14342828595224216640618b76815b17d40a680b9138a0c8c77f89cb018602b205cc5f50b2a44b440a88351dfe04342cc80c313f9001604c83d70bea005c0a6829d000a0fdc09d83bb02c62b0c4798add0b322b8c8938ac9069a0be4208860f101a052c05c826482c70f5c2ca859902a6058c2d181d1224e09845c041d1969a08f45a0416387ae0d3431c8b8682a7178c2fa814d16460a9459486030a0e08f458f413b87ee001404c85f5002e16544e789f7054a178430180b78a0e27c411e80b38b3227ea004c5990465001604c801702fe0fdc09d85e30012001400483d70bea16542cc85a301022b4417b8efe810308f40bc8ad8800b17d40a68abf0a163bfc8b0884f10a2216c6e087c7102e001430340098776178c14e83d70bea06e40bf80b7044644b48cf8533101a203c286811d023237043e387f30c0e07744af80570166002406f81eb03ce07b449787b5221a026c3d186f701021bc45cc413b8bea053409d89cb138a0c8c77f413b8bea16548968815106a3bfc086c59913ea08f442540ad8b322732043c09b085214a488084a7088e021a04cc017066202640568a2713760e644c0853314d2045c2cc8a6f2202168c53040ad821a0534198831f076e07ec2ca80ad1442285c28582010be604ea056c10d015a0534198831f076e07ec4d489b51356142c10085c90b9617cc15c89b7224e26ba086c331021a146c51485e31d7a00e4058895f0f8e203c1318a32821b0cc42cc824f136d02661988a75002e0cc40a683f7063e07ec04c80ad021a0f4c50d912722ad04361988a21076e1654086813b84be288a086c50b1c4502b6111859506621664532823d0b46296a04cc331029a0c7c2ca89b504b23bfc2f989b70b4608f44d940178132005c0868153015a178c2f089f6815b) (ReplayFast.packedGroup 6 0x54016899080a709444c1402d8012008400a899f0012094400a898300120054025802b07ae0edc059402b80120cc400a896880370b8c08d4009800a0adc00282c900aa08dc00d83dd0bea022c004809b0bc600142fc802b079200b4029859918520b34162839d0f0e0a0c54b810b06f20b74105876d01a900ae00d8055046e00ac1ee85f5011616641ce8b1a8057002408f8b2a80370014164800900aa08dc198808b0bc6006c51a802d1e3e216c40b802a803708dc1988057005a006a02bc3d500b2022a02ac005059202740048057000a0b3416280090a42022c04d85bb023e01540528b670bf21e1c2cc8b63092636b2052c3bf0bc6021c8cf81651705015e002805705922bfa02bc5f501160efc2f183d706ca0044208808118ce035c052813f00ae14cc1c680df023a04644818170813b00141648009013a0cc408f8a70813b0cc404582e70bc602d478f408787aa02ca040c3bf0bc602ca014c155018e050200dc11f1475002600282b7001100462fa83d70151002605680110116002400d82c90009006e00d8b5b20de16640168b208037178c1df8b0307ba006c5ad85f503a620545be88351dfe093c5b8401b96b602cc5bb401180120cc45314009800a0adc00282c9011600142fc85a3015a0024173801b005205bc42d88170f0e00ac04e801116d62cec347810b05ba0de48668d3880570014198808701150046837808a801302b42d1808b0bf20cc43c380b920de2c6c04585e30b4617d430088530f3221543cd883110a21f1c427800905623b7c015811916d6054457f892707ba410c61480a501b6004415482290f5202045b340b98b4602d4302850d14e902d605a8a58810302f41378080810f29641dd8087058a285205aca4110b6205c0868f68815b0b34002408b800a0b3404540a986ca41b2045c0050592022a053c01f04ed022e0028dfb13da280404583b7000a17e400b83d7014e177c8c080cf07f2203428d80c31b822fa40fb87870215029e2fa83b7014e02a44ec82010a1627e2054c0a7000a033c054850d182627ca054c5f5076e08044ec408b93be005c2fc80a700a61e1c002801f07920b1c16e83790216082c8668661078e022c0b080d509ea08944e1408982760222053c2b7000902562d0820681230f0c210408787aa0c72006c51f001901ee1ec825280d717b40e340538ada03ca025c3cf0321002613e8008808f05fc128404385ce014a016c2e7005900a61738114803f0304139401582fe0382005c49109a5001600282d3005200542fa80430b76026c00280092012002c00f814d13a22b145748eff0a1621443e38edf022e31240d6837b027e46a45654043800a43a40048ae9000a053400490090016007c1988a290bea00a42858eff10a21f1c42a88310d9e05fc4e88ad7158a23d476f82b10b461a3c0158119016a010c57285af1a4e349426586a30462012a021c005201200244e88331001628a42fa8029003e05345628eff10a21f1c15880b51dbe04640158ad70a161a3c2d188f510a61e6442a88310d9e05fc13c837b00861adc265847b08f2012c03d843906de011a021cd3119e633dc1798d3c805300240058ade803f178c2f089ca80170014004804315ae002c00280090051002e127800915ca002c2f180150bea143430188550f36001428d8bc30bda002400f8293059e3fa488c8a7680530b4c574401f8b2e043a00ac331001228a2005c009000a40244e84009800a0b4c00280290086002c00f85bb0bea08f400a800903ea16645c5401581360af458482c307ba34bc204801480870b4c035401f8086007a035c09b0b760b3c02ac5290852078a00fc005201205344ef83bd140200a42dd800b013608f415e89fd13b2166405489e306f602ac0ae81b30262058400f80e5042a05a405880e313f1012e02a847a808743a40024029800a43a400282cf00862df402186a3029a012c0148ab103f21a5466640299cf23e94014404b829a2cba021c6a30016021c00285f5029a07d40218b21009601ac550404b829a085c7fa8e791f4a3eac8848b708087002c2f180050bea0534286860310a2215442987c70f361e646b080a70162045c04880290d1e168c0214029842e083c1088cc50052012c003862120a5024654286931f9634e468d827f057a10240838ccd1f42439a043c005201205344ef86a31386280400585f5000a40240a6834f00d6085c7fa8e791f4a3eac8849181031627e2021cccd05de0b2a005c00521d20cc453a80050662053400582cf0b76026c0438a410132010c50a400b800a0b3c0028331029a1a8c0058091146e01ac50640918ae60264666400b800a4024198814d042e3fd41078211198a3e947d5800b000e18840c385670b2a16bc2268337136609c452d4087841e39e47d282d8803f02446e6801e80d71a440fc900d1ae9011e1b491628087335c0fc8369049100562f185f5036a06cc08b813f1cae029a004c5f50bc202ec736400580122b3c002806b025a39c40628043002a0c82021c14d066201ac004800516c604b47388a5916360ab4055826902ce022c0d680950b760df45ad8a971cf2141c34a81f919ae011c6644009810e010c035800515be17840a68e7b0bea02b440a88350c061804283859500122b5a056c1d30159002604d812d02ba06b41a58008802b04b478080151ce2)))) (q (q (ReplayFast.packedGroup 6 0x1114070c3c70359029635180db1b6236d465f8c5b08e6038405240f1858a0b341648787023e03be35180ed81b634e203cc0cf0a36007c0018079025e04840cf80a7021101e600183c905920adc16682c5019e146c07682dd06f20c4403c82911f8e175402240ed9fa21e1c0628ce681d70a446ed40e58a3639ca071c3d1017100160028a2e81c3001414a40df800a064206dc00515590366002896481ab00148a040d3800a42da068c0051311031e0029066818b001485440c1800a32d205fc005161d02f6002850e817700145c640b9800a2e1205ac005168d02ce0028b50815b00145bf40a9800a2e22052c00514bd027e0028a66813b001452a4095800a2d7a047c0051339023600289a0811700144d14087800a2b9a041c00512e102060028aa880df00145084065800a2a3202fc005152901660028aae80af00144e04055800a2a92025c005153901260028b048087001457e402f800a29ca013c00516f5008680d812d0f9216e41348103035900060028b69008600042d58b66800312240028b69000214dc5b54001800a010c5b485b9000a009c5ad804916d21a3c4c880430c1a051c2fb8001229e076457f80d70de20152000c005132215b4024802113da009c5b480430c1618340a385f70b2a2d6c3e987d71082012c3b786ef0002015c017843709e6302c2bc8baf1ba500be2fb81b909fa39cc2588b630a1217945e2802f1a19015e002804b0dde1f543cd87d1004e2d6c0248b690d1e26442b680430c16051c0ea80e909f213dc02b8cab179a44ea02bc005009200844f6876f00021b545b480430c16183437985f70372009c5ad8889108e194426e8b630a12179417d8d0d19fe15d411c404b800a1f4c42087d10f8e009c5ad804916d21a3c4c8856d004227b4021860b0c1a051c37985f703aa16540258aff07ba0154074805700c22d8c28485e51f2a329c68d9031159e05dc73581750d462c6c1bb845a80af15b421b806f0af22f3429c8f7880ab0014021802716b62da42808e3716c614246538e871a35012e07681971c290086002804316d218340138020809300144438b68808700147eb8b68807f02bc046402f8aea173a010c00516d23d2c3e4804116b63f34462899116360dac5b5868f16c6008436785091b1200bc6d74027800a41e45b4402387764692005cc1519e22ee423a8c5108de11dc6768ce919de002c273887880173054678847519da314400584ef1909002e8738cd9182a33c423b8cef08de33a423a8ced18a22ee401387e7004609ac33180490015009e4c984ed19e9008e5dc87ab0fc6008c6618027007e2124679827d0e3a1354828865b23361b342a680070d5a0cd2011d06519a63804631827d0982008c8c6403f83fe04146314003800a000a01bc00513fd00ce0028fbd000500b60028891153900865b58acf0d722d8a00ac7431fa900460028b2c801f00145b44009807e020a002c00500120942002c0150042003c004800513062cac1b880108043008401683628043001419880090086290400280330012010c025802d0bf21e1c2fa8021000a00dc28d8055019a17c45f4810b162d01560ad809e809700244c140338012010c00ac005005a2c6a008c01502fe0042015c3d70219001602c800500560054019802b000a005401685f900aa0014015804b076e015c1ea84710a0a00542f8806b019a007405b8e2f009e3af40698e6880af2c344658a3280970014025805700550166015800500af04e400a404b800a00ac02580330029012e016800516ce00ac00a8a59055a0fa4025802d0bf201560358d5b0dd203c407780f501a1012e002802d14b2051c2d385f915fe023c1ee85c3055e2ffa015c0050056012c04089fd03060cc4538404b8056001442188cb002d00ae0028015005a27b442180c316cd004601685f9036e2f9c1c28bb8800b0cc40028009005a2644010851b0186267c069804a800b01540158055000a25a40168991076e004406b8021019a06ec02b851b007219c46d04055866201543798005005a264402b89a4805b00b402c817f0086017c1988237002a37940ad8a41011e030c595405f80be016400a8de500ca27f4040c0c30029019600a832503d2030c538405f80b2210c00a8de513b20c942cd85f3137a0f74047814717f6170c3e9851b00d6210405b8579086e39ca02cc2c9066243a402f805580aa00144b440558bea00140a6898300aa266c25a806b0a36030c05b805909fd017e6f2802080b300140ed895d133e3c7c42880390f8e0baa029c06502e9011e73c8fa5039900b61fb8020801f00b40078331008e0084520805313be0b4c58d907d07fe0ed407c4053808e178c0c1808f16360afc11b400f80420fdc2b6805305a6008400780cd0a5e17e402f8a5900b20ab202fc02d00a60b4c010800f019a14bc2f985f9076e232c51983d5010e3da42e1880d107e025402c8a4c80a700b40298843137a232c87489ec80a703ac010402da1d200240298009132200b402b405987d2017c1254057876e0084004896904ae0042025c00912ba25a41eb8080805b00ac07b83ab001225ec4c8800903b6021a015c0330043002400a8021133e015c01580150012012c78f88510f8e00b4164818c8057002400a804b005a00ac2fa8599059e29241024057a1d200b202ac95d12ee07d44d2402d8012) (q (ReplayFast.packedGroup 6 0xea02ac0df0a4a00640378b870c160b74173807f0d46015422781091c1610ac37b80bd10761f8c046876f00f10236683820319a101fe292801900de2e1c173869100fd02066aa80bc80ff33346218d0280df2a4450785ab043e41f455140458046012402b80630036013429282e704fa01145e88bbb176a2f0c2628c4280370a1c105830903e6011405185d90035013602480631f76007c026801f00460b741e4806e80f303a420784f705e217742c0811302e9018e148802305ba0f2400f806300df1554822406380920a44145829700460f24173852504fa2a645dd8bb517862e6c2638c4280bf221c02440578046007c16282b700ae0b741e483e703e6028c10589530cc1015e01182dd0792007c1488953105101260118015059a0b1415b82c90f0e029467d805700920ccc77e824a80930b2416682c50f0e0124001801f01de0834673843b089e14841478291041634e46918c731a823d5426480c11a2d012600f82cd058a0adc1648107020203f4201878701de348c6738c73089e123424c8d171a1600b626380c08047008c16280150592034c16683892169008e016801501be0cc400f82cd058a0b2429280231e320e240bb85b7151e0d7c3518ca319e203740a285728047221c162801f0092015408082c9002a0e2415b85251fa200b401185b7006a0e4c700801880ab128c79c404985920b1400a801f07120adc2928fd10092309c2db8f3880930b1400f802d056e14947e882c9002a0e240248023051e0a4400c40498092309c026c5b71c0100b60168057058a0054067801f1bf2200c145804d1bf210c46fc8135037e0a4a026c4b50a3603f424c803d1c720282016c0cf003e00b46fc88030ea20a4a024c4971e7100b616280cf003e005416480031bb617b4148901d0aaa154c1814023803e008c01685ab016900b600f8023009a0b1415b83cd0592005406f802d00aa039c0244055803e16ac011404d858a16ac02a4023858a0b2400a80df005a0cc40bb804d01723f3402f8b4513c2008c523405f802a0cc416282c901be018c0bb805e80c7091c0a28a6480bf037c01681e0809b005406f8331058a0adc164809515222be45998a510a4a051410d8fd1194100b6016836d06b62cca016ca9106ae2a2a00fc02d020e21fc016804d003e015e1628058803f0b24007802d020e040407e8003003e015c02f8063018602a2031cf8110261e6c40787c701fa041c01b80e3022e01bc6b58f0715da02a42b2856307e2162c1d290ff00c501be00a82c500de01a405484410a76411c050406f859a03f40838f0f0daa02ec05480b908820cac013401f8792007c7a681cb024a01a4783405f86da00dc1dd91a5005d015e00a808a805b005401680df1cce022a016cfd7058a0b3402b86a305920adc16282cd011a016404e805700fe0c1c0168891044e3bf46a683330efd00b6198809d011a0b2415b82c5059a005402b807f060e0d2c08b80c71e92112c448802d0102017c037859f0bee01e472c40c781d20234164809d058a0b3402b807f060e0f2407280270256284c78e810505360ea41d8841709d239ba03fc6a300fe1e1c06d8d8e811b02340bd809d00ae032c1e48015058a0b24063873d0e760e2419d8110819703ac8b640c786320b741c4409d9fae000a02bc52100ae21fc001408d831202340c0818f1951023660e8185181d015e00a82c90a3a029416687870792148416282b70662023405880cf01960a241478057041a2f7467d8f031fa1023605287870a42042467d8389111613e42094043860a010c23484511899010e622845d1b2d0086063804307ba027200ac0150b7200a200ac0150bce00a200ac31b0051002607980cd011a008406f852d001200544b340cd9f7a02ea010c0f312b5005605d80151f7a256a00ac0bb01ea2cbc1b280cd004200545a940cd8bd6037c29680cd18aa18442aa901c81eb37446cd80de81e702ec1988a010bd603cc1fe811707fe29d2079c3b520fa29d203ec5a900f903c60a282f907360a7a076cccb20f9038615e80be8193145c73384b51c12134483940a789d629aa052c08b00ff0dc4007404f80d602dc02740798106051c0374077805e0d5405940298052000c11d82cd05921e1c03b405780be01bc02a805707ae09d2025cd3919f63094685824508de012a03bc2cd058a03ba036c78701dd00a61668003058a0adc16483790f0e00a40368fd120fe1484076406d81e20b1416480031bc60de401481a11d2a03cc0d4878701c20294077806d091601e40848aed00ee45cc03f40798592000c3c382c5005206a46f181a11d2a029407780f106f203cc0368497034e01e400f80e901f603246a58df4814b0b141648003005203840d081a9051e08240848143014d00a616480030f0e0de46f182b7058a03c403c801f014a06740cd8ff701c200a402d80f301ea03a407d8df5087a1e1c31280c90416391c3bb40c987920c6407c80c90d3a0f8414d83a90ef903d6164878700060f24162801f02120a3c077806d0206195432984a7063201cc6fa40f38102015c037806506aa017a070c7870a4203ba052c003003e038405281072309038607480fd01c10296001801f014a050c0cf40a580060de4162802905921e1c078801f014a03d4081865501e6129a081c69d1c8e437a07cc3c90dc503d605284ad01e7) (ReplayFast.packedGroup 6 0x1146784005801e001400a40078016004c16980031e96006416080070172004400ac015010d00461108020800f004c00c86f3000e004200ac001130200da003c015000604cc005801300b20b741bc83e900620c5c66985670b76001c88181ab0066369c00f40078016334c1f4800306f20b741608213000e00b46d380330672007a019c7250e46012a016c3e905ba00b2018c00306f204cc00982c1001608ec39e82dd0062013481c800707ce028c3a586df0d4211344458725003d00c639e830d07ce3b84051874b0dbe1a844458c270e4a1d6411a801e802b000c09980130582002c07e81010066026c00a82dd0156441c0cf83a3015e12fc57883e70e7a028a00ac0150025006e0288cfa8033013c009c01301c2006a009c00300160a7401d83c300320dfc099815d0d4600c416e8fbf220e198409384570e760164009833d0221004e16e83c31726004c54c86b10a8900c614e803b000600641bf813302ba1a8c00583c305be452402c80310a7616bc6e78401024e03f40808093033e02241d682fd0bb500c6005800305be04cc0188c27118203f40808fff033d00c6005800305be04cc1988cd3006206ac02d817d1ff240e4039807505fe007c06a81050ba215a2018c00b05be04cc08380fd02023e5c0cf889d220e1cf4578825c80330a7401d83310006002c00c80350696102401f80d9006100fe02c803f018602ec06a86cf1b6d00fe35181df01aa441201ac29d003200ec198800b00a6016401a8fad0d4600fc2148cd31e1603543679090806b0cc414e803b0032014c02c83cd01a200d487380bb0016041c0808393113a0354211403f8a76002c001803b07860b7c00c8fad0d4616b41f190d10e7a1db432b83010ca2429c1d6805901aa424407e8101007d014e06c817700a603440ca405382ee0364032824d01050066001803b07860cc4005809106ea0f7c16f804d00aa017c86b806700a6007c0de84ab0031017e00183310076002c1e1837505be013402a807101223d24860801f037a12ac06d8d2517c2015c04740558076135c001404d85ba334c3a9882880930ee48d240339f7a00ca00cc0191a2234940248d028033013402a801919f90136687804d1a0100ce02f83790065017e02f837f0005017e02f809b058201b202fc01500750066235801880bb16a400c40578b3a006202ac45f0031013622a80188093114c00c40458d2a0062021c68f0031004e1f48012807b0edc0e2401b8036016201dc00b05a900a60538a74804f142400c40239112119434d401f895200ec00cc01916b63fec01340198052009c01186f3003e2c0c5b88525007a3f3478d8ad70d9e1ae436380b11ae2155400c403d8046007c581802916e227cc193800b15ad00a61988027007a375401483d507f2298c4068dc10a5a1f24061899717f62dda01ec8c5004d00a600f8b0280472df429b8026803f010c0138023003e009c73380230b72265a011c023007a00a41dc907d07ee009c78c8b6c804713040139019005209f4367804513e617ac30a8b7d0d720aec79c80231a61011601e83d7130200a2021c525004d009631c8395004900f607b8a6280530adc56b401f8f92037a00ac6f30023004405d808b0166005400783d306b200f402c800317fa00dc014808721f620343fc8133008601dc00f8639015202fc04280b8808703dc42f80bf01ae01ea01ec2d10175007e1dd82e5101a203c3fc87c70052021c7ca807b04ae02e2008c011066200ba00ad0e90175004605d90e9002a02ec0088df3000202cc1ab80bf007a20340b6801f010e0eec63e8036803f007c000403d828a0f4c6e087fd1872075c05480d71d021b942938741090e14040f280270b12160c15185a91979007e05981451d021d040f882d10189004600080b3002a02ec008901501e202fa00ac0b3028a007c000835701760b0405f800b010e00541dc8811234a01743e180a901ae1b94243802700fa0b4402c403182ee0652016c34309e9008e347900a803f1e0c05d401b8016356c11882d4802b098c043401381460d02005c01500921494018800b01be033c2f48be8801700c4310801b05920b1400a838b00923f340118331003e0b3415b83670b6e00b4005822b2022004c003813d1179002e35183670716439c0058aa0805b16dc35188870716149408080fd08060114280802d0ede37fc1a24031858a012400f82cd006216dc351403180360b241628015071601240118331003e0adc01e804d0836037c1b38055008633a467580311829015616482c5002a006c15b802307163d246b180550976046a02ac2c5056e3d2400a80490592007c011801b0716149421f8d630326046c27f862b01d216dc226404d85920adc1628015003e0cc40118049003600f41c5852500aa3eec02686c31e92358c08d40558b6e0152026c06103de0acc02640558716037c2aa843506ce22f42d58626809b38cc1c58c27113633646758ced1986086460a403d8716149408080fd080601140f7802d007a126421a4045891a3c24034834501421614313402d9bf2037c1b3838b0a4a33a466c8ceb012e318c0168cec8087037c1b3838b19e100ee0218305116e105200dc0490a4a3f340118331003e005416682c5056e0b2413e805700be018c7dd804d003601141d88289003201546368d1d199e3414040844f0d46))) (q (q (ReplayFast.packedGroup 4 0x5400580ed0031001e0048015000e00641b880488013001c7a58015001a002c0048abb06e242c461c4009802a001c1b58009001a002c5674009876e4692003c331001628a400c81c30012002c19880070d6a007405340078006070c00c80091e96002c198801506e217ac0bf800d000e0aec1c58a15008e02643488d5902d6355a003c003001639ec00a8371066228cc43e88130f3641e400388c514d500660068000802b000c00c85b9001a00040058977002a013c25a8003003e0ee412d83d703720064296800d00162574894880d101e006c6e083f7007625ec2db85ab00d6267c05b83551fda13fc739898b027e1dcc01c8879016205cc01e8982803f006400a81bb18aa12d42a3401b80061f3c00a40198006399c00ac0031f7a037a009c0131e32000a009c525000500460058ccb173e20346e091a507ae000c06b80ff03ae051478c8b4e801f010c02b8768801b3fec00140058d72001a001c00d000a0cc416782bb0006002c7a58001005e00ac66583f90186146c40680a91b8230e47f690012096022c09f80b301ae0e0409981b0801b001416880bb059e000c0058f4b010e000401b82230171001e01380430e090016198801305820b4c0018f4b0016006402c8007014a037c0078ccb000a027c8d280ad003642f400687210712) (ReplayFast.packedGroup 3 0x2f32008c0130662000453880190012005400683fb10261e6c00b80030dfe1b543bf8e3707d2004200bc00100262e2a007c00b00260004572400d802600040058ae50032002400c83fb10261e6c00680030026000483c82b5118a000a006c003002600040208b8a80130dc400a40018002001e29b8002800300340008009000e0054198800b06e2003c014801714520094535400f8012003c0038016801f000c29680090036002c0038ccb002a0dc42d0833107f6203c40988110f8e1e6c3cc801d0b6e010c007876b0e821d0c39a8a4d07d21b743bf86d50dfe1ad443a842f03250076733800280370cc453a4009800e)) (q (ReplayFast.packedGroup 1 0xfec408879910261e6c40787c70006003c0058ccb00ba010c3b4876b0e821cd40028b830a5a27f400886b510ea10bc001852d00d61f3c05b80c90046) (ReplayFast.packedGroup 0 0x7000641e400c8009002a0004009800d002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25078 : (runProg 6 (evenMask 217) (s25078,get4 s25078 0) p25078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h72 h80 h88 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R (R Z5188 u62 62) u126 126),Z907,Z907⟩,⟨Z1639,Z6606,Z1639,Z1639⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R Z163 u8 8),Z3864,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1116 u24 24),Z5341,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R (R Z7068 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2614 113)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4386,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1344,Z5547,Z1344,Z1344⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7446 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z567,Z4986,Z567,Z567⟩,⟨Z1453,Z5803,Z1453,Z1453⟩,⟨Z2219,Z7618,Z2219,Z2219⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z960,Z5213,Z960,Z960⟩,⟨(R Z1734 u42 42),(R (R Z6788 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2506 113)⟩,⟨⟨Z191,Z4134,Z191,Z191⟩,⟨Z1166,(R (R Z5380 u62 62) u126 126),Z1166,Z1166⟩,⟨Z1863,(R (R Z7294 u16 16) u80 80),Z1863,Z1863⟩,(R Z2678 u124 124)⟩,⟨⟨Z488,Z4514,Z488,Z488⟩,⟨Z1369,(R (R Z5615 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z7466 u16 16) u80 80),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,(R u88 Z2884 88)⟩,⟨⟨Z601,Z5047,Z601,Z601⟩,⟨(R u93 Z1485 93),Z6078,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),(R Z7753 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z5245 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u103 Z1796 103),Z6840,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u72 Z276 72),Z4220,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5438,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1924,(R (R Z7398 u16 16) u80 80),Z1924,Z1924⟩,Z2764⟩,⟨⟨Z513,(R (R Z4614 u62 62) u126 126),Z513,Z513⟩,⟨Z1408,Z5668,Z1408,Z1408⟩,⟨(R u109 Z2122 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5083,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z6315 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2297 45),Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1030,Z5273,Z1030,Z1030⟩,⟨Z1827,(R (R Z6933 u16 16) u80 80),Z1827,Z1827⟩,(R u113 Z2557 113)⟩,⟨⟨(R u72 Z328 72),(R (R Z4307 u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),Z5494,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z7418 u16 16) u80 80),Z1974,Z1974⟩,(R u103 Z2816 103)⟩,⟨⟨Z546,Z4922,Z546,Z546⟩,⟨Z1424,Z5721,Z1424,Z1424⟩,⟨(R u106 Z2183 106),Z7524,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5129,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1582 93),Z6350,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2331 45),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z5196,Z926,Z926⟩,⟨(R u88 Z1650 88),Z6666,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2472⟩,⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1124 88),Z5353,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1851,(R (R Z7076 u16 16) u80 80),Z1851,Z1851⟩,Z2628⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4406,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1348,(R (R Z5557 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2042,(R (R Z7451 u16 16) u80 80),Z2042,Z2042⟩,Z2869⟩,⟨⟨Z574,Z4997,Z574,Z574⟩,⟨(R Z1464 u124 124),(R (R Z5855 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2235,Z7707,Z2235,Z2235⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R (R Z5220 u62 62) u126 126),Z984,Z984⟩,⟨(R u106 Z1749 106),Z6795,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u65 Z226 65),Z4173,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),Z5403,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1867,(R (R Z7300 u16 16) u80 80),Z1867,Z1867⟩,Z2705⟩,⟨⟨(R u106 Z495 106),(R (R Z4546 u62 62) u126 126),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,Z5639,Z1383,Z1383⟩,⟨(R u72 Z2069 72),(R (R Z7470 u16 16) u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2893⟩,⟨⟨Z611,Z5058,Z611,Z611⟩,⟨(R u93 Z1490 93),Z6146,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2262 60),(R Z7781 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,Z5253,Z1017,Z1017⟩,⟨(R u103 Z1808 103),Z6848,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u72 Z286 72),(R (R Z4247 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5450,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1940,(R (R Z7403 u16 16) u80 80),Z1940,Z1940⟩,(R Z2781 u126 126)⟩,⟨⟨Z522,(R (R Z4686 u62 62) u126 126),Z522,Z522⟩,⟨Z1412,(R (R Z5678 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u106 Z2170 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z695 u16 16),Z5092,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2304 45),Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3801,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1034 88),Z5281,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1831,(R (R Z6939 u16 16) u80 80),Z1831,Z1831⟩,(R u49 Z2578 49)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4325,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1309,(R (R Z5504 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u103 Z2006 103),(R (R Z7434 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u103 Z2823 103)⟩,⟨⟨Z551,(R (R Z4935 u62 62) u126 126),Z551,Z551⟩,⟨(R u60 Z1428 60),(R (R Z5745 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2187 106),Z7533,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5142,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6406,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u109 Z2357 109),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,Z5203,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2483 u80 80) u111 111)⟩,⟨⟨Z176,Z4078,Z176,Z176⟩,⟨(R u88 Z1134 88),Z5364,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1855,Z7088,Z1855,Z1855⟩,(R u60 Z2646 60)⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5582 u62 62) u126 126),Z1354,Z1354⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z7455 u16 16) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u88 Z2873 88)⟩,⟨⟨Z581,(R (R Z5010 u62 62) u126 126),Z581,Z581⟩,⟨(R u29 Z1472 29),Z5974,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2240 u111 111),(R Z7726 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5231,Z989,Z989⟩,⟨(R u106 Z1756 106),Z6807,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2514 113)⟩,⟨⟨Z247,Z4190,Z247,Z247⟩,⟨(R u88 Z1183 88),(R (R Z5413 u62 62) u126 126),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1871,(R (R Z7305 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2726 113)⟩,⟨⟨(R u106 Z500 106),Z4556,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨Z2073,(R (R Z7474 u16 16) u80 80),Z2073,Z2073⟩,(R u113 Z2934 113)⟩,⟨⟨Z615,Z5062,Z615,Z615⟩,⟨(R u93 Z1496 93),Z6238,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,(R Z7807 u64 64),Z2273,Z2273⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1022 88),Z5259,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,(R u113 Z2549 113)⟩,⟨⟨Z291,Z4262,Z291,Z291⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5464,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1957,(R (R Z7407 u16 16) u80 80),Z1957,Z1957⟩,(R Z2785 u126 126)⟩,⟨⟨Z533,(R (R Z4703 u62 62) u126 126),Z533,Z533⟩,⟨Z1416,(R (R Z5700 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u106 Z2175 106),Z7496,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z721 u80 80),(R (R Z5100 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R Z6330 u16 16) u80 80),Z1553,Z1553⟩,(R u109 Z2314 109),Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R (R Z6944 u16 16) u80 80),Z1835,Z1835⟩,(R u49 Z2589 49)⟩,⟨⟨(R u103 Z342 103),Z4352,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z5521,Z1322,Z1322⟩,⟨(R u103 Z2013 103),(R (R Z7438 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z558,Z4947,Z558,Z558⟩,⟨(R u60 Z1432 60),(R (R Z5759 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2198,Z7550,Z2198,Z2198⟩,(R u127 Z3244 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5153,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z6510,Z1606,Z1606⟩,(R u109 Z2364 109),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5209,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2490 49)⟩,⟨⟨(R u72 Z184 72),(R (R Z4115 u62 62) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,Z5373,Z1140,Z1140⟩,⟨Z1859,(R (R Z7195 u16 16) u80 80),Z1859,Z1859⟩,Z2670⟩,⟨⟨Z465,Z4470,Z465,Z465⟩,⟨Z1358,Z5603,Z1358,Z1358⟩,⟨(R u103 Z2059 103),(R (R Z7461 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u88 Z2879 88)⟩,⟨⟨Z593,Z5023,Z593,Z593⟩,⟨(R u29 Z1476 29),Z6015,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),(R Z7740 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,Z5238,Z997,Z997⟩,⟨Z1773,Z6833,Z1773,Z1773⟩,(R u113 Z2518 113)⟩,⟨⟨Z265,Z4213,Z265,Z265⟩,⟨(R u88 Z1231 88),(R (R Z5429 u62 62) u126 126),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z1906 109),Z7318,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2750⟩,⟨⟨(R u106 Z504 106),(R (R Z4582 u62 62) u126 126),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1395,Z5659,Z1395,Z1395⟩,⟨Z2083,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2083,Z2083⟩,(R u60 Z2961 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5068,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u106 Z2281 106),Z3413⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1026 88),(R (R Z5266 u62 62) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1823,Z6869,Z1823,Z1823⟩,(R u113 Z2553 113)⟩,⟨⟨Z314,Z4278,Z314,Z314⟩,⟨(R u29 Z1255 29),Z5475,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R (R Z7412 u16 16) u80 80),Z1968,Z1968⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z542,(R (R Z4716 u62 62) u126 126),Z542,Z542⟩,⟨(R u60 Z1420 60),Z5713,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2179 106),Z7517,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z746 u16 16),(R (R Z5113 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2324 109),Z3488⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u93 Z1083 93),Z5328,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1839,Z6987,Z1839,Z1839⟩,(R u113 Z2603 113)⟩,⟨⟨(R u72 Z380 72),(R (R Z4363 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1336,Z5533,Z1336,Z1336⟩,⟨(R u103 Z2022 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2846⟩,⟨⟨Z562,Z4968,Z562,Z562⟩,⟨Z1442,Z5779,Z1442,Z1442⟩,⟨Z2211,Z7583,Z2211,Z2211⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z894,(R (R Z5163 u62 62) u126 126),Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6542,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2435,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z5193,Z908,Z908⟩,⟨(R u88 Z1641 88),(R Z6626 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨(R Z164 u8 8),Z3866,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1117 u24 24),Z5347,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R (R Z7069 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2615 113)⟩,⟨⟨(R u72 Z392 72),Z4397,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1345,(R (R Z5549 u62 62) u126 126),Z1345,Z1345⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7447 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z568,(R (R Z4989 u62 62) u126 126),Z568,Z568⟩,⟨(R Z1461 u124 124),(R (R Z5805 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2223,(R Z7622 u64 64),Z2223,Z2223⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,Z5216,Z962,Z962⟩,⟨Z1735,(R (R Z6791 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2507 113)⟩,⟨⟨Z194,Z4146,Z194,Z194⟩,⟨Z1167,Z5384,Z1167,Z1167⟩,⟨Z1864,(R (R Z7296 u16 16) u80 80),Z1864,Z1864⟩,(R Z2679 u124 124)⟩,⟨⟨(R u106 Z489 106),Z4518,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1380,Z5621,Z1380,Z1380⟩,⟨(R u103 Z2064 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u88 Z2885 88)⟩,⟨⟨Z605,(R (R Z5049 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1486 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),Z7769,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z5247,Z1005,Z1005⟩,⟨(R u103 Z1797 103),Z6841,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u72 Z277 72),Z4232,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u88 Z1238 88),Z5439,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1930,(R (R Z7400 u16 16) u80 80),Z1930,Z1930⟩,Z2770⟩,⟨⟨Z516,(R (R Z4615 u62 62) u126 126),Z516,Z516⟩,⟨Z1409,(R (R Z5670 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u106 Z2164 106),(R (R Z7484 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3009 60)⟩,⟨⟨Z671,(R (R Z5086 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2298 45),Z3434⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R Z5275 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1828,(R (R Z6935 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2558 113)⟩,⟨⟨(R u72 Z329 72),(R (R Z4308 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),Z5495,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R Z7419 u16 16) u80 80),Z1975,Z1975⟩,(R u103 Z2819 103)⟩,⟨⟨Z547,Z4927,Z547,Z547⟩,⟨Z1425,(R (R Z5723 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u106 Z2184 106),Z7525,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5136 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6358,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u45 Z2333 45),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5197,Z927,Z927⟩,⟨(R Z1655 u80 80),(R (R Z6716 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2473⟩,⟨⟨(R u72 Z172 72),Z4068,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 Z1125 88),Z5354,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1852,(R (R Z7077 u16 16) u80 80),Z1852,Z1852⟩,(R u60 Z2633 60)⟩,⟨⟨Z406,(R (R Z4414 u62 62) u126 126),Z406,Z406⟩,⟨Z1349,Z5573,Z1349,Z1349⟩,⟨Z2044,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2044,Z2044⟩,(R u88 Z2870 88)⟩,⟨⟨Z575,(R (R Z5000 u62 62) u126 126),Z575,Z575⟩,⟨(R Z1465 u124 124),(R (R Z5858 u62 62) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2236 u111 111),(R Z7711 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,Z5226,Z985,Z985⟩,⟨(R u106 Z1752 106),Z6800,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4182 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1179 88),(R (R Z5406 u62 62) u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1868,(R (R Z7301 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2708 113)⟩,⟨⟨Z497,(R (R Z4547 u62 62) u126 126),Z497,Z497⟩,⟨Z1384,(R (R Z5641 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2070,(R (R Z7471 u16 16) u80 80),Z2070,Z2070⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z612 u80 80),Z5059,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2269 106),Z7797,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3373⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨Z1019,Z5254,Z1019,Z1019⟩,⟨(R u103 Z1809 103),Z6849,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u72 Z287 72),(R (R Z4248 u62 62) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u88 Z1242 88),(R (R Z5452 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1943,(R (R Z7404 u16 16) u80 80),Z1943,Z1943⟩,(R Z2782 u126 126)⟩,⟨⟨Z524,(R (R Z4687 u62 62) u126 126),Z524,Z524⟩,⟨Z1413,Z5693,Z1413,Z1413⟩,⟨(R u106 Z2171 106),Z7490,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z718 u80 80),Z5093,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6323 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2305 45),Z3455⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,(R (R Z5283 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1832,(R (R Z6940 u16 16) u80 80),Z1832,Z1832⟩,(R u49 Z2579 49)⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4326,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1315,Z5516,Z1315,Z1315⟩,⟨(R u103 Z2007 103),(R (R Z7435 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z555,Z4939,Z555,Z555⟩,⟨(R u60 Z1429 60),(R (R Z5748 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2188 106),Z7537,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5144,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z6426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2359 109),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z5204,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6780 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2484 u80 80) u111 111)⟩,⟨⟨(R u72 Z178 72),Z4083,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 Z1135 88),Z5367,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1856,(R (R Z7173 u16 16) u80 80),Z1856,Z1856⟩,Z2647⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z7456 u16 16) u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u88 Z2875 88)⟩,⟨⟨Z585,Z5015,Z585,Z585⟩,⟨(R u29 Z1473 29),Z5978,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2241 u111 111),Z7733,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R (R Z5233 u62 62) u126 126),Z991,Z991⟩,⟨(R u106 Z1758 106),Z6812,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2515 113)⟩,⟨⟨Z255,Z4198,Z255,Z255⟩,⟨Z1193,Z5419,Z1193,Z1193⟩,⟨(R u45 Z1879 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u106 Z501 106),Z4567,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1391,Z5654,Z1391,Z1391⟩,⟨(R u72 Z2074 72),(R (R Z7475 u16 16) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z616 u80 80),Z5063,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6270,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2275,(R Z7811 u64 64),Z2275,Z2275⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1820,Z6857,Z1820,Z1820⟩,(R u113 Z2550 113)⟩,⟨⟨Z293,Z4266,Z293,Z293⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5467,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1961,(R (R Z7408 u16 16) u80 80),Z1961,Z1961⟩,(R Z2786 u126 126)⟩,⟨⟨Z536,(R (R Z4704 u62 62) u126 126),Z536,Z536⟩,⟨(R u60 Z1417 60),(R (R Z5703 u62 62) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2176 106),(R Z7500 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3055 60)⟩,⟨⟨Z722,Z5103,Z722,Z722⟩,⟨(R u29 Z1554 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2315 109),Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1836,Z1836⟩,(R u49 Z2590 49)⟩,⟨⟨(R u103 Z344 103),Z4353,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z5527,Z1323,Z1323⟩,⟨(R u103 Z2015 103),(R (R Z7439 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2840⟩,⟨⟨Z559,(R (R Z4950 u62 62) u126 126),Z559,Z559⟩,⟨(R u60 Z1433 60),Z5774,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2199,Z7552,Z2199,Z2199⟩,(R u127 Z3246 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5155 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6518,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u45 Z2383 45),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5210,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6785 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2494 49)⟩,⟨⟨(R u72 Z185 72),(R (R Z4116 u62 62) u126 126),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1146,Z5376,Z1146,Z1146⟩,⟨Z1860,(R (R Z7196 u16 16) u80 80),Z1860,Z1860⟩,(R Z2675 u124 124)⟩,⟨⟨Z471,(R (R Z4506 u62 62) u126 126),Z471,Z471⟩,⟨Z1359,(R (R Z5606 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u103 (R u72 Z2060 72) 103),(R (R Z7462 u16 16) u80 80),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,(R u88 Z2881 88)⟩,⟨⟨Z594,(R (R Z5027 u62 62) u126 126),Z594,Z594⟩,⟨(R u29 Z1477 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2249,Z7741,Z2249,Z2249⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z5241,Z998,Z998⟩,⟨(R Z1787 u39 39),Z6834,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2519 113)⟩,⟨⟨Z267,Z4215,Z267,Z267⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5432,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7378,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2755 u62 62)⟩,⟨⟨(R u106 Z505 106),(R (R Z4583 u62 62) u126 126),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,(R (R Z5661 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7479 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5069,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u106 Z2283 106),Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1027 88),Z5268,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1824,(R Z6873 u64 64),Z1824,Z1824⟩,(R u113 Z2554 113)⟩,⟨⟨Z317,Z4294,Z317,Z317⟩,⟨(R u29 Z1260 29),Z5476,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,(R (R Z7415 u16 16) u80 80),Z1969,Z1969⟩,(R Z2810 u39 39)⟩,⟨⟨Z543,Z4917,Z543,Z543⟩,⟨Z1421,(R (R Z5715 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u106 Z2180 106),Z7520,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z747 u16 16),Z5118,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2326 109),Z3489⟩⟩,⟨⟨⟨Z151,Z3854,Z151,Z151⟩,⟨Z1091,Z5329,Z1091,Z1091⟩,⟨Z1844,(R Z6991 u64 64),Z1844,Z1844⟩,(R u113 Z2604 113)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4364 u62 62) u126 126),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1337,Z5536,Z1337,Z1337⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2852⟩,⟨⟨Z563,(R (R Z4977 u62 62) u126 126),Z563,Z563⟩,⟨Z1445,(R (R Z5781 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2212,(R Z7587 u64 64),Z2212,Z2212⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z900,Z5179,Z900,Z900⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6546,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2446,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z5194,Z920,Z920⟩,⟨Z1645,Z6630,Z1645,Z1645⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R Z1119 u24 24),(R (R Z5350 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1849,(R (R Z7071 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2616 113)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4400,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1346,Z5554,Z1346,Z1346⟩,⟨Z2030,(R (R Z7448 u16 16) u80 80),Z2030,Z2030⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z569,Z4991,Z569,Z569⟩,⟨(R Z1462 u124 124),(R (R Z5809 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2224,Z7692,Z2224,Z2224⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5217,Z970,Z970⟩,⟨(R Z1736 u42 42),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z5385,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,(R (R Z7298 u16 16) u80 80),Z1865,Z1865⟩,(R Z2680 u124 124)⟩,⟨⟨Z491,Z4534,Z491,Z491⟩,⟨Z1381,(R (R Z5623 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R Z7468 u16 16) u80 80),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,(R u88 Z2886 88)⟩,⟨⟨Z606,(R (R Z5052 u62 62) u126 126),Z606,Z606⟩,⟨(R u93 Z1487 93),Z6114,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,Z7770,Z2260,Z2260⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z5248,Z1009,Z1009⟩,⟨(R u103 Z1798 103),Z6842,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u72 Z284 72),Z4240,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5441 u62 62) u126 126),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1936,(R (R Z7401 u16 16) u80 80),Z1936,Z1936⟩,Z2772⟩,⟨⟨Z518,(R (R Z4616 u62 62) u126 126),Z518,Z518⟩,⟨Z1410,Z5674,Z1410,Z1410⟩,⟨(R u106 Z2165 106),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z692 u16 16),Z5089,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z6319 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2300 45),Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1032 88),Z5279,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1829,(R (R Z6936 u16 16) u80 80),Z1829,Z1829⟩,Z2574⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4314,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1304,(R (R Z5497 u62 62) u126 126),Z1304,Z1304⟩,⟨Z1976,(R (R Z7421 u16 16) u80 80),Z1976,Z1976⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z548,Z4932,Z548,Z548⟩,⟨(R u60 Z1426 60),Z5739,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2185 106),Z7526,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5138,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1590 93),Z6359,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2338 45),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z5198,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2478⟩,⟨⟨(R u72 Z174 72),Z4070,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 Z1132 88),Z5358,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1853,(R (R Z7080 u16 16) u80 80),Z1853,Z1853⟩,(R u60 Z2637 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z4415 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,(R (R Z5575 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2047,(R (R Z7453 u16 16) u80 80),Z2047,Z2047⟩,Z2871⟩,⟨⟨Z579,Z5003,Z579,Z579⟩,⟨(R u29 Z1468 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2237 u111 111),Z7718,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z5229,Z986,Z986⟩,⟨(R u106 Z1753 106),Z6801,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4183 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),Z5408,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1869,(R (R Z7302 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2713 113)⟩,⟨⟨(R u106 Z498 106),(R (R Z4548 u62 62) u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1385,(R (R Z5645 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u72 Z2071 72),(R (R Z7472 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z613 u80 80),Z5060,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z6190,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2270 106),(R Z7802 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u88 Z1020 88),(R (R Z5256 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1815,Z6850,Z1815,Z1815⟩,(R u49 Z2531 49)⟩,⟨⟨(R u72 Z288 72),Z4254,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5460,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1948,(R (R Z7405 u16 16) u80 80),Z1948,Z1948⟩,Z2783⟩,⟨⟨Z525,(R (R Z4688 u62 62) u126 126),Z525,Z525⟩,⟨Z1414,Z5694,Z1414,Z1414⟩,⟨(R u106 Z2173 106),Z7494,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z719 u80 80),Z5096,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2307 45),Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5298,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z6941 u16 16) u80 80),Z1833,Z1833⟩,(R u49 Z2587 49)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4334,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1316,Z5517,Z1316,Z1316⟩,⟨(R u103 Z2009 103),(R (R Z7436 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u127 Z2828 127)⟩,⟨⟨Z556,Z4941,Z556,Z556⟩,⟨Z1430,Z5755,Z1430,Z1430⟩,⟨Z2189,(R Z7538 u64 64),Z2189,Z2189⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5146 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6494,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u109 (R u106 Z2360 106) 109),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R Z5206 u62 62) u126 126),Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2485 u80 80) u111 111)⟩,⟨⟨(R u72 Z180 72),Z4100,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u88 Z1136 88),Z5368,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1857,(R (R Z7188 u16 16) u80 80),Z1857,Z1857⟩,(R u60 Z2648 60)⟩,⟨⟨Z455,(R (R Z4462 u62 62) u126 126),Z455,Z455⟩,⟨Z1356,Z5593,Z1356,Z1356⟩,⟨(R u103 Z2057 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2877⟩,⟨⟨(R Z588 u16 16),Z5017,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1474 29),Z5986,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z7734,Z2242,Z2242⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z5236,Z992,Z992⟩,⟨Z1761,Z6813,Z1761,Z1761⟩,(R u113 Z2516 113)⟩,⟨⟨Z256,Z4200,Z256,Z256⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7309,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2734⟩,⟨⟨Z502,Z4568,Z502,Z502⟩,⟨Z1392,Z5657,Z1392,Z1392⟩,⟨(R u72 Z2075 72),(R (R Z7476 u16 16) u80 80),(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2946⟩,⟨⟨(R Z617 u80 80),Z5064,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R (R Z6294 u16 16) u80 80),Z1500,Z1500⟩,⟨Z2277,(R Z7822 u64 64),Z2277,Z2277⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,Z5263,Z1024,Z1024⟩,⟨Z1821,Z6863,Z1821,Z1821⟩,(R u113 Z2551 113)⟩,⟨⟨Z298,Z4270,Z298,Z298⟩,⟨(R u88 Z1249 88),Z5469,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1962,(R (R Z7409 u16 16) u80 80),Z1962,Z1962⟩,Z2787⟩,⟨⟨Z539,(R (R Z4714 u62 62) u126 126),Z539,Z539⟩,⟨Z1418,Z5708,Z1418,Z1418⟩,⟨(R u106 Z2177 106),Z7515,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z724,Z5106,Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2317 109),Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6954,Z1837,Z1837⟩,(R u49 Z2591 49)⟩,⟨⟨(R u103 Z345 103),(R (R Z4361 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,Z5528,Z1327,Z1327⟩,⟨(R u103 Z2016 103),(R (R Z7440 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2841⟩,⟨⟨Z560,Z4961,Z560,Z560⟩,⟨Z1440,Z5775,Z1440,Z1440⟩,⟨Z2203,(R Z7556 u64 64),Z2203,Z2203⟩,(R u127 Z3255 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5159,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6534,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u45 Z2386 45),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z5211,Z957,Z957⟩,⟨Z1712,(R (R Z6786 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2497 49)⟩,⟨⟨(R u72 Z186 72),Z4122,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1148,Z5377,Z1148,Z1148⟩,⟨Z1861,(R (R Z7200 u16 16) u80 80),Z1861,Z1861⟩,(R Z2676 u124 124)⟩,⟨⟨Z476,(R (R Z4507 u62 62) u126 126),Z476,Z476⟩,⟨Z1360,Z5611,Z1360,Z1360⟩,⟨(R u103 Z2061 103),(R (R Z7463 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u88 Z2882 88)⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨(R u29 Z1483 29),Z6062,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),Z7742,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z5242,Z999,Z999⟩,⟨(R Z1788 u39 39),(R Z6838 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2521 113)⟩,⟨⟨(R Z270 u8 8),Z4216,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5433,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7379,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2757⟩,⟨⟨Z506,(R (R Z4584 u62 62) u126 126),Z506,Z506⟩,⟨Z1406,Z5666,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7480 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5071 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z6311 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2286,Z3422⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1028 88),Z5271,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1825,(R (R Z6886 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2555 113)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4298,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5477,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R (R Z7416 u16 16) u80 80),Z1971,Z1971⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z544,(R (R Z4919 u62 62) u126 126),Z544,Z544⟩,⟨(R u60 Z1422 60),Z5719,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2181 106),(R Z7521 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z748 u16 16),Z5123,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3491⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z1095,(R (R Z5338 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1845,(R Z7000 u64 64),Z1845,Z1845⟩,(R u113 Z2605 113)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4374,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1341,Z5537,Z1341,Z1341⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z7444 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R Z2861 u64 64)⟩,⟨⟨Z564,Z4979,Z564,Z564⟩,⟨Z1447,(R (R Z5784 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2214,Z7592,Z2214,Z2214⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z904,(R (R Z5181 u62 62) u126 126),Z904,Z904⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6570,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2456 u64 64),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5195,Z924,Z924⟩,⟨(R u88 Z1647 88),Z6658,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R (R Z2461 u16 16) u64 64)⟩,⟨⟨(R Z166 u8 8),Z3875,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1122 88),Z5352,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1850,(R (R Z7075 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2617 113)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4402,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1347,Z5555,Z1347,Z1347⟩,⟨Z2041,(R (R Z7449 u16 16) u80 80),Z2041,Z2041⟩,Z2867⟩,⟨⟨Z573,Z4992,Z573,Z573⟩,⟨(R Z1463 u124 124),(R (R Z5812 u62 62) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2225,Z7705,Z2225,Z2225⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z5218,Z983,Z983⟩,⟨(R Z1737 u42 42),Z6793,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1170 u24 24),(R (R Z5388 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,(R (R Z7299 u16 16) u80 80),Z1866,Z1866⟩,(R u49 Z2682 49)⟩,⟨⟨(R u106 Z492 106),(R (R Z4545 u62 62) u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,Z5638,Z1382,Z1382⟩,⟨(R u103 (R u72 Z2066 72) 103),(R (R Z7469 u16 16) u80 80),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,Z2887⟩,⟨⟨Z607,Z5057,Z607,Z607⟩,⟨(R u93 Z1489 93),Z6126,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2261 60),Z7776,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1016 88),Z5249,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1800,(R Z6847 u64 64),Z1800,Z1800⟩,(R u49 Z2528 49)⟩,⟨⟨(R u72 Z285 72),(R (R Z4246 u62 62) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 Z1240 88),Z5449,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1937,(R (R Z7402 u16 16) u80 80),Z1937,Z1937⟩,Z2773⟩,⟨⟨Z519,(R (R Z4685 u62 62) u126 126),Z519,Z519⟩,⟨Z1411,Z5675,Z1411,Z1411⟩,⟨(R u106 Z2166 106),(R (R Z7486 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z694 u16 16),Z5091,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2303 45),Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1033 88),Z5280,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1830,(R (R Z6938 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2576 49)⟩,⟨⟨(R u72 Z331 72),Z4317,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,(R (R Z5501 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u103 Z2004 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u127 Z2822 127)⟩,⟨⟨Z550,Z4933,Z550,Z550⟩,⟨Z1427,(R (R Z5741 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u106 Z2186 106),Z7532,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5139,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u109 (R u106 Z2356 106) 109),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,Z5199,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2482 u111 111)⟩,⟨⟨Z175,Z4074,Z175,Z175⟩,⟨(R u88 Z1133 88),(R (R Z5361 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1854,Z1854⟩,(R u60 Z2645 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4416 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5579 u62 62) u126 126),Z1353,Z1353⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z7454 u16 16) u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z2872⟩,⟨⟨Z580,Z5007,Z580,Z580⟩,⟨(R u29 Z1471 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2238 u111 111),(R Z7722 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z5230,Z988,Z988⟩,⟨(R u106 Z1755 106),(R Z6805 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2513 113)⟩,⟨⟨Z244,(R (R Z4184 u62 62) u126 126),Z244,Z244⟩,⟨(R u88 Z1181 88),(R (R Z5410 u62 62) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1870,(R (R Z7303 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2720 113)⟩,⟨⟨Z499,Z4553,Z499,Z499⟩,⟨Z1388,(R (R Z5648 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u72 Z2072 72),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z614 u80 80),Z5061,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2272 106),Z7803,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1021 88),Z5258,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1818,(R Z6855 u64 64),Z1818,Z1818⟩,(R u49 Z2532 49)⟩,⟨⟨(R u72 Z289 72),Z4258,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5462 u62 62) u126 126),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1951,(R (R Z7406 u16 16) u80 80),Z1951,Z1951⟩,(R Z2784 u126 126)⟩,⟨⟨Z531,(R (R Z4702 u62 62) u126 126),Z531,Z531⟩,⟨Z1415,(R (R Z5696 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u106 Z2174 106),Z7495,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z720 u80 80),Z5098,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6327 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u45 Z2312 45),Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z5299,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,(R (R Z6942 u16 16) u80 80),Z1834,Z1834⟩,(R u49 Z2588 49)⟩,⟨⟨(R u103 Z341 103),Z4350,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,(R (R Z5519 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u103 Z2010 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z557,Z4942,Z557,Z557⟩,⟨(R u60 Z1431 60),Z5757,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2197,Z7546,Z2197,Z2197⟩,(R u127 Z3242 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5148,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6506,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u109 (R u106 Z2362 106) 109),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5208,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2486 u80 80) u111 111)⟩,⟨⟨Z182,(R (R Z4114 u62 62) u126 126),Z182,Z182⟩,⟨(R u88 Z1137 88),(R (R Z5371 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,(R (R Z7191 u16 16) u80 80),Z1858,Z1858⟩,Z2651⟩,⟨⟨Z459,(R (R Z4463 u62 62) u126 126),Z459,Z459⟩,⟨Z1357,(R (R Z5596 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u103 Z2058 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2878⟩,⟨⟨(R Z590 u16 16),(R (R Z5019 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1475 29),Z6006,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,Z7735,Z2247,Z2247⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z5237,Z993,Z993⟩,⟨Z1765,(R Z6817 u64 64),Z1765,Z1765⟩,(R u113 Z2517 113)⟩,⟨⟨Z264,Z4206,Z264,Z264⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5426,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z1905 109),Z7314,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2737⟩,⟨⟨(R u106 Z503 106),Z4576,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,Z5658,Z1394,Z1394⟩,⟨(R u72 Z2076 72),(R (R Z7477 u16 16) u80 80),(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5067,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2279 106),(R Z7836 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z5264,Z1025,Z1025⟩,⟨Z1822,(R Z6868 u64 64),Z1822,Z1822⟩,(R u113 Z2552 113)⟩,⟨⟨Z300,Z4275,Z300,Z300⟩,⟨Z1254,(R (R Z5471 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1963,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1963,Z1963⟩,Z2791⟩,⟨⟨Z541,(R (R Z4715 u62 62) u126 126),Z541,Z541⟩,⟨Z1419,Z5711,Z1419,Z1419⟩,⟨(R u106 Z2178 106),Z7516,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z745 u16 16),Z5111,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2322 109),Z3467⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨(R u93 Z1082 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z6966,Z1838,Z1838⟩,(R u113 Z2602 113)⟩,⟨⟨(R u103 Z346 103),(R (R Z4362 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,(R (R Z5530 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u103 Z2019 103),(R (R Z7441 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2843⟩,⟨⟨Z561,(R (R Z4964 u62 62) u126 126),Z561,Z561⟩,⟨Z1441,(R (R Z5777 u62 62) u126 126),Z1441,Z1441⟩,⟨Z2209,Z7582,Z2209,Z2209⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z883,Z5161,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z6538,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u45 Z2395 45),Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z959,Z5212,Z959,Z959⟩,⟨(R Z1733 u42 42),(R (R Z6787 u16 16) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u49 Z2505 49)⟩,⟨⟨Z187,Z4126,Z187,Z187⟩,⟨Z1160,Z5378,Z1160,Z1160⟩,⟨Z1862,(R (R Z7293 u16 16) u80 80),Z1862,Z1862⟩,Z2677⟩,⟨⟨(R Z483 u42 42),(R (R Z4508 u62 62) u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,Z5613,Z1368,Z1368⟩,⟨(R u103 Z2062 103),(R (R Z7464 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2883⟩,⟨⟨Z600,(R (R Z5045 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1484 93),Z6070,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z7748,Z2251,Z2251⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z5243,Z1003,Z1003⟩,⟨Z1789,Z6839,Z1789,Z1789⟩,(R u49 Z2523 49)⟩,⟨⟨(R u72 Z275 72),Z4218,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u88 Z1236 88),Z5434,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z1917 109),(R Z7387 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2763⟩,⟨⟨Z512,Z4602,Z512,Z512⟩,⟨Z1407,Z5667,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5077,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2293 u124 124),Z3424⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1029,Z5272,Z1029,Z1029⟩,⟨Z1826,(R (R Z6932 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2556 113)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4306 u62 62) u126 126),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R (R Z7417 u16 16) u80 80),Z1972,Z1972⟩,(R u127 Z2815 127)⟩,⟨⟨Z545,Z4921,Z545,Z545⟩,⟨(R u60 Z1423 60),Z5720,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2182 106),Z7522,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z771 u80 80),(R (R Z5125 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2329,Z3493⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3861,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1114,Z5340,Z1114,Z1114⟩,⟨Z1846,(R Z7030 u64 64),Z1846,Z1846⟩,(R u113 Z2613 113)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4376,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1342,(R (R Z5540 u62 62) u126 126),Z1342,Z1342⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7445 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z565,Z4980,Z565,Z565⟩,⟨Z1451,Z5802,Z1451,Z1451⟩,⟨Z2217,Z7607,Z2217,Z2217⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z906,(R (R Z5185 u62 62) u126 126),Z906,Z906⟩,⟨(R u88 Z1637 88),Z6578,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R Z2457 u16 16),Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25078 ok25078)
