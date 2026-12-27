import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s37651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248936127) (lf 57349) (lf 57349)) (node (lf 221203) (lf 918841538447507508) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 15101239449) (lf 9002686729286012026900) (lf 15101239449) (lf 15101239449))) (node (node (lf 9739988966106397196292) (lf 3408175) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 7822284257551779889168) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 828747553654112278) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 1153051257046138902) (lf 827427) (lf 827427))) (node (node (lf 96216999387271) (lf 3490139) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304812884109) (lf 117658348077086) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027366537) (lf 1044943975603830854) (lf 14027366537) (lf 14027366537)) (node (lf 16040960235) (lf 9076861025044543668262) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 10939990040) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 9297969747952281223198) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 8707691939896383438856) (lf 44535523155985) (lf 44535523155985)) (lf 7852679221))) (node (node (node (lf 1597579) (lf 3326211) (lf 1597579) (lf 1597579)) (node (lf 4362330137) (lf 963886874261880899) (lf 4362330137) (lf 4362330137)) (node (lf 106115288719513) (lf 1062934733338279944) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 9002803822876323872788) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1187977) (lf 3309881) (lf 1187977) (lf 1187977)) (node (lf 15637880997) (lf 123155503644696) (lf 15637880997) (lf 15637880997)) (node (lf 11806208975238779568176) (lf 936838890701586468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 8707655926492527198244) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 3457387) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 1099005862830047336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 9002947953457562779696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 13087653934) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 9298167914032467279916) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 9002677717688710758412) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292))) (node (node (node (lf 13221568645) (lf 3522827) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 95667175669776) (lf 417827) (lf 417827)) (node (lf 417819) (lf 1062934733606715404) (lf 417819) (lf 417819)) (node (lf 8389369941) (lf 6493992586751244533782) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217674757) (lf 3227973) (lf 42334217674757) (lf 42334217674757)) (node (lf 7181033515) (lf 8264925054926368129048) (lf 7181033515) (lf 7181033515)) (node (lf 1630403) (lf 1107976778201088038) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8781532974780047196196) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458745999) (lf 12214452278) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 1108019659154571380) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927759) (lf 9076734934150581715000) (lf 7449927759) (lf 7449927759))) (node (node (lf 100615985488019) (lf 1597518) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 8707691942095406694412) (lf 16443482325) (lf 16443482325)) (lf 7986913337))) (node (node (node (lf 2617434119) (lf 3178789) (lf 2617434119) (lf 2617434119)) (node (lf 125906229502117) (lf 6715389541134645952528) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 1107970730014720014) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1153018271696814102) (lf 1843423) (lf 1843423))) (node (node (lf 918828891648401540) (lf 3539279) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307651620) (lf 8265006119719660945432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 47834057990151) (lf 891813891691561016) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 9003056033251550101540) (lf 15638257863) (lf 15638257863))) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 14227767374) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 1153003977105915912) (lf 61028331806791) (lf 61028331806791)) (node (lf 7047094321) (lf 8707908146763358076998) (lf 7047094321) (lf 7047094321))) (node (node (lf 3825410071) (lf 864780749256523806) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 9298113881832055013440) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 6789140487533087719438) (lf 14430134471) (lf 14430134471)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 135255903944894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 1008911880586788928) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 738675560167014408) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 7305649324896429572116) (lf 778333) (lf 778333))) (node (node (lf 1188963496839159812) (lf 3522863) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11208532105) (lf 963849490866487312) (lf 11208532105) (lf 11208532105)) (node (lf 12953575599) (lf 1044920335768289302) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 7231871364596804927524) (lf 1925349) (lf 1925349))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486540) (lf 98967589650476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1908945) (lf 1107994370387132486) (lf 1908945) (lf 1908945)) (node (lf 16040943787) (lf 9076626843361478115376) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 864774695634100248) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929043885775664726162) (lf 6715398563727063498796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 8781532959386884407304) (lf 6510223437) (lf 6510223437)) (lf 7852433461))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 6510092319) (lf 5829855753602429288464) (lf 6510092319) (lf 6510092319)) (node (lf 12416622745) (lf 140747891343368) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 9002839851673342902292) (lf 1827027) (lf 1827027))) (node (node (lf 2885804043) (lf 3506491) (lf 2885804043) (lf 2885804043)) (node (lf 15637815433) (lf 7084261376612771282968) (lf 15637815433) (lf 15637815433)) (node (lf 141300197695665) (lf 1098968479434702884) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852597349) (lf 1153018272636338212) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 3441009) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140421) (lf 1071986464089030764) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590605) (lf 9076843016143592292400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327047) (lf 12215148598) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702859493557) (lf 7822230230848925761582) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 6493992581253686394892) (lf 16309182611) (lf 16309182611)) (lf 7986896951))) (node (node (node (lf 11074183301) (lf 3162383) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 698139315632504846) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 8560027923010472411158) (lf 16980386013) (lf 16980386013))) (node (node (lf 95117487743115) (lf 3211591) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 7527082313574408159256) (lf 11745452171) (lf 11745452171)) (node (lf 55531042086981) (lf 828759096714264624) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 8781541981979301953572) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 3473785) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651726) (lf 138550679928886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 6493920521460625080328) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 9003083065844430651448) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782210711) (lf 14362632278) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 8265006135112823734324) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416725) (lf 8707800028486463782924) (lf 16443416725) (lf 16443416725)) (lf 206716105818168))) (node (node (node (lf 10134560903) (lf 3309861) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 9297933711458680799248) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107757) (lf 792718756500865044) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 1153022669743390742) (lf 1826975) (lf 1826975))) (node (node (lf 43432789811215) (lf 3391829) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390292621) (lf 963853888912998424) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027736550504384708614) (lf 1071957876786708536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 9076861023945032040484) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 13087408144) (lf 12013723795) (lf 12013723795)) (node (lf 11879702673) (lf 117661971955796) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 6494001586253917896712) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657385142991847472) (lf 8781695128555888640080) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 9298167936022699835476) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430036119) (lf 8781388847497343172622) (lf 14430036119) (lf 14430036119)) (lf 141304224653533)))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 112161125417036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543157) (lf 792708309462679560) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 7674593213570546450452) (lf 778323) (lf 778323))) (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 95667712540696) (lf 15637815463) (lf 15637815463)) (node (lf 12819292319) (lf 1107970730551590934) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8781397866791225835556) (lf 1925351) (lf 1925351))) (node (node (lf 783713206245908614) (lf 3514795) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189349415) (lf 11543363628) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476048404616) (lf 1062963871671484496) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315742797) (lf 7674737344151785357360) (lf 7315742797) (lf 7315742797))) (node (node (lf 954846693886673028) (lf 1134990677303123992) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 29140480991253) (lf 8264925065921484406828) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632502292496) (lf 8707800026287440527368) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 139104664576181))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 6510092305) (lf 6715299469142098378768) (lf 6510092305) (lf 6510092305)) (node (lf 499763) (lf 738675560435449868) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 8707800032884510294036) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 1044931881714614408) (lf 9297870665461944008728) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620231151792) (lf 828753601303609382) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 8560118002699601379364) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288473613) (lf 3539313) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221927) (lf 112162266251316) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 1108015261108060268) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 9076861030542101807152) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859460773) (lf 7896026214343152943150) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 8560027917512914272268) (lf 51132995510293) (lf 51132995510293)) (lf 65428660084791))) (node (node (node (lf 1105927) (lf 3162391) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 123154966773776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564843) (lf 792718756098211854) (lf 1564843) (lf 1564843)) (node (lf 1135030266232471756) (lf 7305658333195195957270) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 112709673787525) (lf 3342663) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 9297969744653746339864) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953940561512599404548) (lf 1044931880975925296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 8560226089090658467876) (lf 7047274535) (lf 7047274535))) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189365777) (lf 117660629778496) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629901) (lf 1153002877594271752) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976913) (lf 8707800059272789360708) (lf 7449976913) (lf 7449976913))) (node (node (lf 7896026202252887867526) (lf 15033720928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 7896161325630509187124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 9003074034455920082956) (lf 1761367) (lf 1761367)) (lf 1024123))) (node (node (node (lf 11208351879) (lf 3227943) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 7084360451406527102992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685058221) (lf 1044920335634071572) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1153030366324899862) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43433863667727) (lf 3424599) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 94568603549726) (lf 97318390243469) (lf 97318390243469)) (node (lf 15637995717) (lf 936856485035114564) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 8781442903887011250214) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 878297594512916496) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 138552827412566) (lf 106114751766673) (lf 106114751766673)) (node (lf 100948774286038799349235726) (lf 6789194527430081380360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 1153051260938453072) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893333) (lf 94568939372588) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322663) (lf 90170356359204) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1153035863346249742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609204256956)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 1135019264605519939) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719541) (lf 936823494652682248) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 7674638249566820237332) (lf 680011) (lf 680011))) (node (node (lf 10268778629) (lf 3473719) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 112160387203096) (lf 12416589989) (lf 12416589989)) (node (lf 1564831) (lf 882795697320525860) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 7231916400593078714404) (lf 1990891) (lf 1990891))) (node (node (lf 1140973581) (lf 3309923) (lf 1140973581) (lf 1140973581)) (node (lf 61026184060943) (lf 138550008840236) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302214667) (lf 1107999867945271376) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 1153030368069730352) (lf 7315693613) (lf 7315693613))) (node (node (lf 954862087250813060) (lf 11544059948) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 7084369473998944649260) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206673) (lf 8781713103371979554824) (lf 15101206673) (lf 15101206673)) (lf 139104664330421))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (node (lf 1297089473536000016) (lf 7895891089861657165840) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 516139) (lf 882790748511567884) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 9076861015148939018260) (lf 6510321749) (lf 6510321749))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 9297933715856727310360) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 1044926383417786406) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1153022670682914852) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435957257) (lf 3178869) (lf 5435957257) (lf 5435957257)) (node (lf 131403384971431) (lf 123157382692916) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 140753327054956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 8707746009480191049784) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615985504407) (lf 13691805772) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 1008901980485697582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 6789194529629104635916) (lf 14295916741) (lf 14295916741)) (lf 16577781943))) (node (node (node (lf 4764803079) (lf 3440927) (lf 4764803079) (lf 4764803079)) (node (lf 15369347237) (lf 7526983229984559317008) (lf 15369347237) (lf 15369347237)) (node (lf 1400987) (lf 936833944174329870) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 7674638250666331865110) (lf 6376054863) (lf 6376054863))) (node (node (lf 918813498284261508) (lf 3359055) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416781) (lf 7527136356769936703512) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931077) (lf 1107982275759226928) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 9076734923155465437220) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248239752) (lf 3441021) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362477613) (lf 116561923440716) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 7305586267904576503816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449747505) (lf 9076861041537218084932) (lf 7449747505) (lf 7449747505))) (node (node (lf 1677910037) (lf 16912449603) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 1008906378532208694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 6051207674188580175886) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 14020088513050675347548))) (node (node (node (lf 13356032135) (lf 3375405) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 7084369458605781860368) (lf 12282290311) (lf 12282290311)) (node (lf 1564735) (lf 747682760361295894) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 1153035863883120662) (lf 17248821457) (lf 17248821457))) (node (node (lf 81605370723245044590043142) (lf 3359067) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304007577741) (lf 105563719991326) (lf 130304007577741) (lf 130304007577741)) (node (lf 1908935) (lf 1098986071620747332) (lf 1908935) (lf 1908935)) (node (lf 1908965) (lf 8781532975879558823974) (lf 1908965) (lf 1908965))) (node (node (lf 46732801155093) (lf 89619861979152) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 9297933719155262193694) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 8560081958509419560968) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 9076870070726705397868) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393365) (lf 864786796906020910) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 114359612170320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843415) (lf 1153055654555844622) (lf 1843415) (lf 1843415)) (lf 17249001711))))) (node (node (node (node (node (lf 90117) (lf 140753999085758) (lf 90117) (lf 90117)) (node (lf 221195) (lf 105564055650368) (lf 221195) (lf 221195)) (node (lf 35737953558581) (lf 698136016694919176) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745049) (lf 1153003977911222292) (lf 1745049) (lf 1745049))) (node (node (lf 1188959098322862084) (lf 3440943) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 882790749182656534) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 1153052356557783062) (lf 843843) (lf 843843))) (node (node (lf 96217938927759) (lf 3539291) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 123155906297886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1908933) (lf 1062958374113345606) (lf 1908933) (lf 1908933)) (node (lf 15906726091) (lf 8707691961886615994416) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 10201096216) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 8265006123018195828766) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 8781478916191355863048) (lf 6510223439) (lf 6510223439)) (lf 64329148440629))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 6509813785) (lf 1135023662652096579) (lf 6509813785) (lf 6509813785)) (node (lf 12416639129) (lf 1071941932593037320) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 1153018271562596372) (lf 1827037) (lf 1827037))) (node (node (lf 1253513) (lf 3359035) (lf 1253513) (lf 1253513)) (node (lf 15637717129) (lf 138548666662936) (lf 15637717129) (lf 15637717129)) (node (lf 141300197744817) (lf 1044925283906158628) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 8781442902787499622436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 91276186993368266130636814) (lf 11677581358) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 1108013062084804712) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1153035865627951152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650327059) (lf 12080930868) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025331) (lf 6715425586424339398702) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 8707538819708075819020) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 98965710602256) (lf 1351843) (lf 1351843)) (node (lf 1007659) (lf 1071941932861472780) (lf 1007659) (lf 1007659)) (node (lf 8389369933) (lf 6789140491931134230550) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 9297942723055982067736) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 140748629696550) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 7674737337554715590692) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3408249) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010555477762724118670) (lf 116560447045686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 140753864188020) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 1153035866164822072) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171532435) (lf 14228414548) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 8264961099116549947444) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832803989) (lf 1153029266142167052) (lf 14832803989) (lf 14832803989)) (lf 7986815033))) (node (node (node (lf 4764917767) (lf 3195173) (lf 4764917767) (lf 4764917767)) (node (lf 125905692565637) (lf 7084324422609508073488) (lf 125905692565637) (lf 125905692565637)) (node (lf 8389140541) (lf 140747891392526) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 7674674279463350894614) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 9298023787849274884120) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736550504854511682) (lf 936849887965347896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 9076843009546522525732) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 9663963152) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 14362001486) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 6493992579054663139336) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657385143260479568) (lf 8781713137456840015942) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 31337759301641) (lf 89620801503262) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 7896161338824648720460) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 7305649321597894688782) (lf 14430134423) (lf 14430134423)) (lf 141304224719085)))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 4362543159) (lf 747682759421771784) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 7674584206371291693076) (lf 761939) (lf 761939))) (node (node (lf 9731907719) (lf 3244337) (lf 9731907719) (lf 9731907719)) (node (lf 15637733541) (lf 9298113855443775946768) (lf 15637733541) (lf 15637733541)) (node (lf 12953575583) (lf 1062934734277804054) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 7305658340891777351716) (lf 1990885) (lf 1990885))) (node (node (lf 711647915559436422) (lf 3440993) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712265) (lf 140750777180230) (lf 1712265) (lf 1712265)) (node (lf 15772246187) (lf 1153022671488221232) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 878307490654584856) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 7084333445201925619756) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 7674737322161552801800) (lf 53331750395921) (lf 53331750395921)) (lf 68727329169461))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 4362280977) (lf 6346364587667236257808) (lf 4362280977) (lf 4362280977)) (node (lf 12953526425) (lf 698136016963354636) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 1153022669609173012) (lf 1827019) (lf 1827019))) (node (node (lf 80396297311661228071944203) (lf 3522875) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 7526983234382605828120) (lf 15637880969) (lf 15637880969)) (node (lf 869299194305118384) (lf 1107975678689460260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 7231952429390097743908) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 91277957943850287122137102) (lf 138550143057966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 1099008061853302892) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1153049059767681072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 7896017207143898185774) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 6789140486433576091660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986798679))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 9664315408) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 698140415144149006) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 8781388851895389683734) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787531) (lf 3227975) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772016811) (lf 810731501045317656) (lf 15772016811) (lf 15772016811)) (node (lf 46734412128261) (lf 882802294390292528) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 9002902910864219226148) (lf 1892455) (lf 1892455))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 112163071557696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 7674512142180183867400) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 9076897063737167347768) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 9298023803242437673012) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 8781587004781436207116) (lf 134705007206549) (lf 134705007206549)) (lf 1693418338862825528))) (node (node (node (lf 11208302727) (lf 3326245) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 7084333429808762830864) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 882790749048438804) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 7674728322658879438870) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3424597) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577771) (lf 1008889885857792024) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575395639430) (lf 1107986673805738040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 9003083054849314373668) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 774708755769425936) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 123159530176596) (lf 106114751783057) (lf 106114751783057)) (node (lf 61029271330887) (lf 7305658325498614562824) (lf 61029271330887) (lf 61029271330887)) (node (lf 1657384043480219696) (lf 8781713142954398154832) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3825410057) (lf 864785697394393132) (lf 3825410057) (lf 3825410057)) (node (lf 135801968418983) (lf 85221278965768) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650839) (lf 9076536752677232869390) (lf 16577650839) (lf 16577650839)) (lf 141304224653501)))) (node (node (node (node (lf 1597573) (lf 141304157438144) (lf 1597573) (lf 1597573)) (node (lf 105014031999119) (lf 112163272900684) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825639449) (lf 828747552714588168) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 6789194534027151147028) (lf 778315) (lf 778315))) (node (node (lf 84122371432581) (lf 3359031) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416508041) (lf 98966247473176) (lf 12416508041) (lf 12416508041)) (node (lf 1564855) (lf 140747555692566) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 9076545771971115532324) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3539297) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34637904994343) (lf 116559775957036) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1071971070926241872) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 8560181059691454447664) (lf 7315742765) (lf 7315742765))) (node (node (lf 954862087250813074) (lf 10940039198) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206733) (lf 8781587002582412951560) (lf 15101206733) (lf 15101206733)) (lf 134706483601589))) (node (node (node (lf 4630618117) (lf 3227913) (lf 4630618117) (lf 4630618117)) (node (lf 1297071879068254224) (lf 7084234350616960499728) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 499755) (lf 747682759690207244) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 8781587009179482718228) (lf 1663131) (lf 1663131))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279761125512) (lf 6420241640352802766872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1153027620231119024) (lf 882796796832153638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 8707691955289546227748) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 12080234548) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 1108015258960576620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 1153051258790969392) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322458773) (lf 8264961095818015064110) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 8781388846397831544844) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279))) (node (node (node (lf 1006706695) (lf 3277079) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 138548129792016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564827) (lf 828747553117241358) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 7674593214670058078230) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 7084369463003828371480) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940565910645915652) (lf 1062946279485440048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 8707800041680603316260) (lf 7449927751) (lf 7449927751))) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288719405) (lf 123158187999296) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 6051207670890045292552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976881) (lf 8781587035567761784900) (lf 7449976881) (lf 7449976881))) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 8265096207105371308084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 9076861010750892507148) (lf 47834326425623) (lf 47834326425623)) (lf 1007731))) (node (node (node (lf 13355835527) (lf 3260711) (lf 13355835527) (lf 13355835527)) (node (lf 12282355879) (lf 7822230214356251344912) (lf 12282355879) (lf 12282355879)) (node (lf 16980091061) (lf 1062934734143586324) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 8560226081394077073430) (lf 17248821471) (lf 17248821471))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 95668115193886) (lf 130304007577765) (lf 130304007577765)) (node (lf 13356277897) (lf 1044942876092203076) (lf 13356277897) (lf 13356277897)) (node (lf 860263) (lf 1153018272770555942) (lf 860263) (lf 860263))) (node (node (lf 29138736029715) (lf 918813493921341456) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460881) (lf 138553498501216) (lf 12953460881) (lf 12953460881)) (node (lf 100949364581849158054887438) (lf 7231916385199915925512) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16443662547) (lf 8781713156148537688168) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893321) (lf 107213927071788) (lf 10268893321) (lf 10268893321)) (node (lf 135801968320663) (lf 91269867986982) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255893) (lf 8781713106670514438158) (lf 15101255893) (lf 15101255893)) (lf 1153060609204125884)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 1135019269370642508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639157) (lf 936833943771676680) (lf 12416639157) (lf 12416639157)) (node (lf 1007699) (lf 8560081965106489327636) (lf 1007699) (lf 1007699))) (node (node (lf 1122437) (lf 3506487) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 10201186328) (lf 11879620745) (lf 11879620745)) (node (lf 1581121) (lf 891802896575283236) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 7305703376888051138596) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3342691) (lf 26939175854093) (lf 26939175854093)) (node (lf 25841409253391) (lf 98967723868206) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 140751448268880) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 8560226095687728234544) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 7896071249239915102252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734800) (lf 9076861008551869251592) (lf 123159329734800) (lf 123159329734800)) (lf 1135041812513980628))) (node (node (node (lf 9463472261) (lf 3358987) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 9297843639466133225488) (lf 303139) (lf 303139)) (node (lf 516123) (lf 891797947766325260) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1153051256911921172) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 7084333434206809341976) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 1062940781927301158) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 7305793448880598712356) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398537) (lf 3195253) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384971407) (lf 138550545711156) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 1099009161364930670) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 8781532985775163473976) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 639011) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 8265096203806836424750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416787) (lf 1153018271025725452) (lf 16443416787) (lf 16443416787)) (lf 16577650871))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 12148056197) (lf 711647911196475408) (lf 12148056197) (lf 12148056197)) (node (lf 855787295240175770) (lf 1044920335231418382) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054815) (lf 8560081966206000955414) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046280383705464964) (lf 3408207) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124849165) (lf 864774696573861912) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 140749299908635) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 1153035864822644772) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 3288702993) (lf 117661435084876) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 7674521149379438624776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726417) (lf 9003083072441500418116) (lf 7315726417) (lf 7315726417))) (node (node (lf 13745439023113) (lf 16913031292) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 9298167919530025418806) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 1153003977508569102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14020088513050675347516))) (node (node (node (lf 7305658333200028598407) (lf 3391789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 7527091316375616405520) (lf 15503646887) (lf 15503646887)) (node (lf 4362592311) (lf 792716001010737174) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 8707908120375079010326) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 112160789856286) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630345) (lf 1107993270875504708) (lf 1630345) (lf 1630345)) (node (lf 1925227) (lf 8560181054193896308774) (lf 1925227) (lf 1925227))) (node (node (lf 10182836929063844724740) (lf 107212048023568) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7717969971) (lf 7895990176750040891422) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 8707655911099364409352) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9076897092324469669996) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 918841538044854318) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 129752774959212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255833) (lf 6493929535256949604372) (lf 15101255833) (lf 15101255833)) (lf 17249001695))))) (node (node (node (node (node (lf 155653) (lf 140753998954686) (lf 155653) (lf 155653)) (node (lf 1302683) (lf 954868679756505152) (lf 1302683) (lf 1302683)) (node (lf 31339772813337) (lf 698139315229851656) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843353) (lf 6493992585651732906004) (lf 1843353) (lf 1843353))) (node (node (lf 1188963496369373188) (lf 3457327) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637157) (lf 918813494055895056) (lf 11879637157) (lf 11879637157)) (node (lf 4228243487) (lf 891797948437413910) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 6494001601647080685604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 138549069316126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1613961) (lf 1071965573368102982) (lf 1613961) (lf 1613961)) (node (lf 15906726059) (lf 8781478938181588418608) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308953267) (lf 9298077834343338311710) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 9002839845076273135624) (lf 53331750412305) (lf 53331750412305)) (lf 8389566549))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362330129) (lf 1135024762163740739) (lf 4362330129) (lf 4362330129)) (node (lf 12953526453) (lf 1098963530357309448) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 7674674278363839266836) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 12416589961) (lf 6420178589958019465240) (lf 12416589961) (lf 12416589961)) (node (lf 141300197728441) (lf 1062939682415673380) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 9002803831672416895012) (lf 1876069) (lf 1876069))) (node (node (lf 3288473615) (lf 3375473) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921925) (lf 140753058881640) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 8707908134668730171440) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371475) (lf 12080144436) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322573477) (lf 7084360467899201519662) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1153003977374351372) (lf 16309215443) (lf 16309215443)) (lf 2023543))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 100065222246416) (lf 1368227) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 1107970729880502284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 7305649325995941199894) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11611234443) (lf 6715425574329711493144) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 828759092217905179) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8560181053094384680996) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 3424633) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 140753998405750) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 9076861034940148318264) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615985488007) (lf 14227767363) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 9297978767246163886132) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 1153030365653811212) (lf 16443416773) (lf 16443416773)) (lf 7852597305))) (node (node (node (lf 4765048839) (lf 3227941) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 7527046280379342618640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074925) (lf 698140415546802196) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 8781478923887937257494) (lf 1827031) (lf 1827031))) (node (node (lf 25839664226315) (lf 3244369) (lf 25839664226315) (lf 25839664226315)) (node (lf 90673421238059478307651596) (lf 918817892102406168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027664488512300269574) (lf 1044936279022436408) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847527) (lf 1153049058962374692) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 15033172046) (lf 97318524526737) (lf 97318524526737)) (node (lf 61028331806735) (lf 7674584199774221926408) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260479536) (lf 9076861042636729712710) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1677893641) (lf 783720904101576748) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 9298167931624653324364) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 7674584203072756809742) (lf 14967038151) (lf 14967038151)) (lf 141304224719069)))) (node (node (node (node (lf 1138821) (lf 17249050817) (lf 1138821) (lf 1138821)) (node (lf 2080563215) (lf 1135012670153392192) (lf 2080563215) (lf 2080563215)) (node (lf 3825655833) (lf 792708304429342728) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 8560027921910960783380) (lf 761931) (lf 761931))) (node (node (lf 9731907719) (lf 3309873) (lf 9731907719) (lf 9731907719)) (node (lf 12416589991) (lf 86871619387416) (lf 12416589991) (lf 12416589991)) (node (lf 1581247) (lf 1071941933532561430) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163))) (node (node (lf 783705509597364358) (lf 3473761) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707709976289488437388) (lf 105564659515436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077577) (lf 140750776918086) (lf 15638077577) (lf 15638077577)) (node (lf 1071986469458493610) (lf 7674728336952530599984) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136283269) (lf 1008913529116033048) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579237) (lf 7527055302971760164908) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 8781541966586139164680) (lf 5436448785) (lf 5436448785)) (lf 112434676543674628493180980))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 6509764625) (lf 6420151563962208682000) (lf 6509764625) (lf 6509764625)) (node (lf 864792845495992472) (lf 698139315498287116) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 9002893894868871446548) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 828759099600830600) (lf 711652309242986520) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 9445602264933595545776) (lf 140748495478820) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 7305739405685070168100) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524510351) (lf 100067638165556) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 1099008059705819244) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 8781713125362212110384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84022336846697872777953286) (lf 13087719478) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025317) (lf 8264952088618760306734) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 7305649320498383061004) (lf 1744981) (lf 1744981)) (lf 7986798647))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 116557896908816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548443) (lf 738675560569667598) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 9076536757075279380502) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835723) (lf 3260743) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 7822230218754297856024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940565911115702338) (lf 891809493645049904) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 9076689887159191650340) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 3539321) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 12885540928) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 8707529810309797806088) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 1153055657374416952) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 9298077846437966217268) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 1153035863212032012) (lf 134704470204565) (lf 134704470204565)) (lf 206716105719864))) (node (node (node (lf 13355786375) (lf 3162407) (lf 13355786375) (lf 13355786375)) (node (lf 10846928735012479320070) (lf 7527055287578597376016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559213) (lf 891797948303196180) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1153029266813255702) (lf 6510338129) (lf 6510338129))) (node (node (lf 43432789794827) (lf 3359063) (lf 43432789794827) (lf 43432789794827)) (node (lf 95119232770189) (lf 1134990677303214104) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382981) (lf 140749837656120) (lf 14027382981) (lf 14027382981)) (node (lf 16577781927) (lf 1153052357497307172) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 878296495001272336) (lf 14161436819) (lf 14161436819)) (node (lf 12953460909) (lf 138552693194836) (lf 12953460909) (lf 12953460909)) (node (lf 52232104501263) (lf 7674593206973476683784) (lf 52232104501263) (lf 52232104501263)) (node (lf 1990771) (lf 9003074071839315427408) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 918828892922937388) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418967) (lf 85221547401228) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 1153011674090078222) (lf 135804116164759) (lf 135804116164759)) (lf 139104664527037)))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 122606218043535) (lf 954875276826345539) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543129) (lf 882790748243132424) (lf 4362543129) (lf 4362543129)) (node (lf 1007711) (lf 7231916391796985692180) (lf 1007711) (lf 1007711))) (node (node (lf 9731907717) (lf 3408183) (lf 9731907717) (lf 9731907717)) (node (lf 15637880999) (lf 100065759117336) (lf 15637880999) (lf 15637880999)) (node (lf 12819226783) (lf 747687708499165220) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1153012775078117412) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1098992666072973339) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 8707755012281399296048) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230218758660702340) (lf 10603749406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 9002947931467330224136) (lf 14027432081) (lf 14027432081)) (lf 139104664461525))) (node (node (node (lf 2483200005) (lf 3260681) (lf 2483200005) (lf 2483200005)) (node (lf 1297089471254298640) (lf 7526956208386795044880) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 499739) (lf 792718755963994124) (lf 499739) (lf 499739)) (node (lf 999920077649821850) (lf 9002947938064399990804) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 1044936280432230536) (lf 7084324427007554584600) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1153027620096901296) (lf 891803996086911014) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 8781478931584518651940) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398541) (lf 3391859) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403519221903) (lf 116560312827956) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 140753326931995) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 1153055656837546032) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 13087801408) (lf 100615582834835) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 8265006131814288850990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 9076536751577721241612) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577880247))) (node (node (node (lf 1543577607) (lf 3359007) (lf 1543577607) (lf 1543577607)) (node (lf 12148121765) (lf 6420178585559972954128) (lf 12148121765) (lf 12148121765)) (node (lf 1466539) (lf 882790748645785614) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1153012774138593302) (lf 6510338127) (lf 6510338127))) (node (node (lf 112711552835717) (lf 3457357) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 819738700300075032) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295867589) (lf 1071953478740197424) (lf 14295867589) (lf 14295867589)) (node (lf 7449927719) (lf 8781587017975575740452) (lf 7449927719) (lf 7449927719))) (node (node (lf 936845489248256140) (lf 3391869) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477615) (lf 138551351017536) (lf 4362477615) (lf 4362477615)) (node (lf 8117504253868195217548) (lf 6124994647185017716744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944145) (lf 1153035866970128452) (lf 7449944145) (lf 7449944145))) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 9298167918430513791028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1153051256375050252) (lf 65426780905495) (lf 65426780905495)) (lf 1007723))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 11745419399) (lf 8264952072126085890064) (lf 11745419399) (lf 11745419399)) (node (lf 16980091053) (lf 1071941933398343700) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 8707800033984021921814) (lf 15101305041) (lf 15101305041))) (node (node (lf 81605370651179753903570950) (lf 3490135) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 98966650126366) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712327) (lf 1062957274601717828) (lf 1712327) (lf 1712327)) (node (lf 860261) (lf 8781478932684030279718) (lf 860261) (lf 860261))) (node (node (lf 46732801122323) (lf 918823943845543952) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 7084324430306089467934) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644900102929465358) (lf 7305703361494888349704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 9076861061328427384936) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393367) (lf 1135001675037114412) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 96767426125872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761493) (lf 9076861011850404134926) (lf 1761493) (lf 1761493)) (lf 1153060608667254972)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 117653516173379) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107974297) (lf 936823497538797576) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007691) (lf 8707655917696434176020) (lf 1007691) (lf 1007691))) (node (node (lf 10268844169) (lf 3522871) (lf 10268844169) (lf 10268844169)) (node (lf 15637815461) (lf 116558433779736) (lf 15637815461) (lf 15637815461)) (node (lf 4362575921) (lf 936838887815544859) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 7674638258362913259556) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 3359083) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1062977065811017832) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 8707800048277673082928) (lf 8389500973) (lf 8389500973))) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1153051256106614792) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980596))) (node (node (node (lf 10000343173) (lf 3440907) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 86871082516496) (lf 319523) (lf 319523)) (node (lf 1007679) (lf 936833944040112140) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 1153055654958497812) (lf 8389402717) (lf 8389402717))) (node (node (lf 42334217674763) (lf 3178821) (lf 42334217674763) (lf 42334217674763)) (node (lf 7181017131) (lf 7527055291976643887128) (lf 7181017131) (lf 7181017131)) (node (lf 680003) (lf 1071947981182058534) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 7674728330355460833316) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219409) (lf 3277173) (lf 5436219409) (lf 5436219409)) (node (lf 131404458746023) (lf 105565330604086) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 1108016360619688046) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960527) (lf 8707800052675719594040) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615582834823) (lf 1335374) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 8265105211006091182126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 7231952416195958210572) (lf 14295916693) (lf 14295916693)) (lf 1112522164304265398))) (node (node (node (lf 2617368583) (lf 3178785) (lf 2617368583) (lf 2617368583)) (node (lf 15369412773) (lf 9297870661063897497616) (lf 15369412773) (lf 15369412773)) (node (lf 1548349) (lf 1062934733740933134) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 8707655918795945803798) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828891648401546) (lf 3457359) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 140749300785200) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8707908128071660404772) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 123158993305676) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898083468) (lf 8707538817509052563464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726385) (lf 1153052359644790852) (lf 7315726385) (lf 7315726385))) (node (node (lf 31337759301653) (lf 774708756708950046) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 918839882334961728) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419007622332438) (lf 6125057700878335901710) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14020088513050675216444))) (node (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 819734302253563920) (lf 15503515783) (lf 15503515783)) (node (lf 4362592303) (lf 792718756635082774) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1153049058022850582) (lf 843877) (lf 843877))) (node (node (lf 96216999387275) (lf 3440987) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 10603839518) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712325) (lf 140750642962500) (lf 1712325) (lf 1712325)) (node (lf 7449976939) (lf 1153035864956862502) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981044251920580612) (lf 1135014318145765392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282405043) (lf 8264925058224903012382) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8781442887394336833544) (lf 53331750412365) (lf 53331750412365)) (node (lf 1108019665060905138) (lf 1153055660864077932) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269787) (lf 95668451000366) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 130852286586990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761433) (lf 7674521155976508391444) (lf 1761433) (lf 1761433)) (lf 17249001663))))) (node (node (node (node (node (lf 90119) (lf 140753462083774) (lf 90119) (lf 90119)) (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 698140414741495816) (lf 3825655861) (lf 3825655861)) (node (lf 123159665344664) (lf 6789140490831622602772) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 1188963496839159814) (lf 3506479) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416508069) (lf 9298077826646756917264) (lf 12416508069) (lf 12416508069)) (node (lf 12953575607) (lf 936833944711200790) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 6789149506826970382372) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15637979273) (lf 1098987171132375110) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 9002839867066505691184) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 783709901133471768) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308920467) (lf 963857187447881758) (lf 16308920467) (lf 16308920467)) (node (lf 5436465169) (lf 7674728314962298044424) (lf 5436465169) (lf 5436465169)) (lf 8389566517))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 6509813777) (lf 83572547584016) (lf 6509813777) (lf 6509813777)) (node (lf 106115288703129) (lf 1107970729612066824) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 8707691946493453205524) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3473723) (lf 1006739467) (lf 1006739467)) (node (lf 15637881009) (lf 6641539518842936737816) (lf 15637881009) (lf 15637881009)) (node (lf 141300197728433) (lf 1071946881670430756) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 9076590807967389319204) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435957263) (lf 3408241) (lf 5435957263) (lf 5435957263)) (node (lf 91277957880799342247591950) (lf 117659421818926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 42336231399437) (lf 1071986461069115419) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 8781695110963702595632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447589) (lf 810743595673223214) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 6125057699778824273932) (lf 14430134419) (lf 14430134419)) (lf 7986896983))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 105562780467216) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 140747891376140) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 7674584207470803320854) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 7084360455804573614104) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 828759098861748272) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 8707755005684329529380) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781442908838841073806) (lf 123157516910646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 8707493781512778776584) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076637231) (lf 1153051259327840312) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118208171532423) (lf 14228676692) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 7822284277342989189172) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 8560226075896518934540) (lf 14295802005) (lf 14295802005)) (lf 206716105818216))) (node (node (node (lf 9597689991) (lf 3260709) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 774698305979777040) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 9002839852772854530070) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603766799) (lf 3375445) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307602444) (lf 9298077831044803428376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736546106338197510) (lf 1062950677531951160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 8781713118765142343716) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 9664225296) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 16912449614) (lf 12953460911) (lf 12953460911)) (node (lf 61028197556295) (lf 8781388844198808289288) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657385143260282928) (lf 8707908152260916215888) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3825410069) (lf 878297596391964716) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 1008923970718318670) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 8560027918612425900046) (lf 16577650887) (lf 16577650887)) (lf 141304224719037)))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 1204357) (lf 1204357)) (node (lf 4228112399) (lf 1135012667535679552) (lf 4228112399) (lf 4228112399)) (node (lf 35737953542169) (lf 792718755695558664) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 9002749779680795328532) (lf 761883) (lf 761883))) (node (node (lf 10268778631) (lf 3391797) (lf 10268778631) (lf 10268778631)) (node (lf 11879637129) (lf 94568200896536) (lf 11879637129) (lf 11879637129)) (node (lf 12819292335) (lf 1098963531296833558) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 8560036937906308562980) (lf 1876131) (lf 1876131))) (node (node (lf 783713206245908618) (lf 3490145) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 1908873) (lf 1044949473161969744) (lf 1908873) (lf 1908873)) (node (lf 1941613) (lf 8781532981377116962864) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 1134990677302861848) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864371) (lf 783720898397323308) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223377) (lf 8560226073697495678984) (lf 6510223377) (lf 6510223377)) (lf 139104664576213))) (node (node (node (lf 4630585349) (lf 3178761) (lf 4630585349) (lf 4630585349)) (node (lf 6510092313) (lf 6641512492847125954576) (lf 6510092313) (lf 6510092313)) (node (lf 516157) (lf 698140415009931276) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 7674737328758622568468) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3375425) (lf 11476770955) (lf 11476770955)) (node (lf 1044936280432230564) (lf 7895918115857467949080) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1153027620231151800) (lf 792724804284579878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 7674674287159932289060) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 3506545) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524477583) (lf 105565196386356) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 1108015258624950299) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 9003074054247129382960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517438318590189256710) (lf 12885426211) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 9297969756748374245422) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 7674584201973245181964) (lf 46734814781461) (lf 46734814781461)) (lf 7986667575))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 117657408552976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564851) (lf 747682759824424974) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1153011674626949142) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743109) (lf 3293511) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 8264952076524132401176) (lf 1417261) (lf 1417261)) (node (lf 11953868503918561476612) (lf 936845489918836784) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 1153030367264423972) (lf 7047274567) (lf 7047274567))) (node (node (lf 792713258540826760) (lf 3187075) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 9002677715489687502856) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 8781541999571487998020) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026205551489900690) (lf 15033172003) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 1008905279020580916) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 8781713105571002810380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 206715971502136))) (node (node (node (lf 10134610055) (lf 3211559) (lf 10134610055) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 783705505234534416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980123837) (lf 936833944576983060) (lf 16980123837) (lf 16980123837)) (node (lf 6510321745) (lf 7674737329858134196246) (lf 6510321745) (lf 6510321745))) (node (node (lf 43433863536651) (lf 3408215) (lf 43433863536651) (lf 43433863536651)) (node (lf 130303739125901) (lf 9298167903037351002136) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630405) (lf 891820488761327684) (lf 1630405) (lf 1630405)) (node (lf 15503777959) (lf 1153055656032239652) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 783715955024183312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 123159664394326) (lf 11879686289) (lf 11879686289)) (node (lf 61028197523471) (lf 8781397851398063046664) (lf 61028197523471) (lf 61028197523471)) (node (lf 111830139851395719213236274) (lf 9076861048134287851600) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101715094462613) (lf 918841537910636588) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 85221681618958) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8707800029585975410702) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609204256988)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 1008918479804039244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11511056563710617616408) (lf 891797947497889800) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778267) (lf 7305703368091958116372) (lf 778267) (lf 778267))) (node (node (lf 9731907717) (lf 3424567) (lf 9731907717) (lf 9731907717)) (node (lf 15637733513) (lf 105563317338136) (lf 15637733513) (lf 15637733513)) (node (lf 1564847) (lf 792723704772952100) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 6789194542823244169252) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060967) (lf 123156845821996) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 1098992668690514000) (lf 7181279307) (lf 7181279307)) (node (lf 7315693645) (lf 8781541988576371720240) (lf 7315693645) (lf 7315693645))) (node (node (lf 954862087049461892) (lf 13087522846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864357) (lf 9297969755648862617644) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 1153035862943596552) (lf 123709085556881) (lf 123709085556881)) (lf 139104664461493))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 10625756967207314849808) (lf 684626313432203280) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 516147) (lf 828747552983023628) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 9003074038853966594068) (lf 1810525) (lf 1810525))) (node (node (lf 13624500363) (lf 3506497) (lf 13624500363) (lf 13624500363)) (node (lf 1044936280432214152) (lf 7527046284777389129752) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 565315) (lf 936839992360697894) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9076626836764408348708) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (node (lf 96218744414351) (lf 117659824472116) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 140753327317100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 7674728341350577111096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301511) (lf 13690830915) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 963865983540903982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1153011673955860492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577781975))) (node (node (node (lf 2617319431) (lf 3408159) (lf 2617319431) (lf 2617319431)) (node (lf 11611185285) (lf 6641539514444890226704) (lf 11611185285) (lf 11611185285)) (node (lf 1466523) (lf 891797947900542990) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 6789194535126662774806) (lf 6510338079) (lf 6510338079))) (node (node (lf 774698310208405636) (lf 3490125) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 8264961083723387158552) (lf 59926672416805) (lf 59926672416805)) (node (lf 15369609413) (lf 1098975076504469552) (lf 15369609413) (lf 15369609413)) (node (lf 7986798663) (lf 9002947946860493013028) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256136) (lf 3416479) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288719377) (lf 13690847308) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 6493929528659879837704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449944113) (lf 8781713136357328388164) (lf 7449944113) (lf 7449944113))) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 93696104703966975552176150) (lf 8265006136212335362102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672326) (lf 1153055654421626892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2072701))) (node (node (node (lf 13355901063) (lf 3326247) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 9297969740255699828752) (lf 15503581351) (lf 15503581351)) (node (lf 1135012671898681516) (lf 738675561106538518) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 8781587010278994346006) (lf 17248821469) (lf 17248821469))) (node (node (lf 81605370723237347941498886) (lf 3539287) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 100066161770526) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077639) (lf 1071964473856475204) (lf 15638077639) (lf 15638077639)) (node (lf 1908967) (lf 9002839861568947552294) (lf 1908967) (lf 1908967))) (node (node (lf 29138736029701) (lf 918841536031588368) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 7674638242969750470664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 1153051262549065832) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876937) (lf 1135014320024813612) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 107762542403652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150809) (lf 1153051256509267982) (lf 14430150809) (lf 14430150809)) (lf 1139544861982818492)))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 1335435) (lf 1335435)) (node (lf 2080579601) (lf 123158389325902) (lf 2080579601) (lf 2080579601)) (node (lf 12953526455) (lf 1044920334828765192) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 8781442893991406600212) (lf 614427) (lf 614427))) (node (node (lf 10268844169) (lf 3277113) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 117657945423896) (lf 12416491657) (lf 12416491657)) (node (lf 4362543153) (lf 936838892849070116) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 8560081973902582349860) (lf 1990851) (lf 1990851))) (node (node (lf 1140973577) (lf 3391851) (lf 1140973577) (lf 1140973577)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 1071984265065775208) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 8781587024572645507120) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836387863) (lf 11678277678) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 8265060173910305767468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1153052355618258952) (lf 14430150867) (lf 14430150867)) (lf 1135041812513849524))) (node (node (node (lf 11074084997) (lf 3490059) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 417835) (lf 1044920335097200652) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 6125057705276382412822) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3195205) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154468875) (lf 783709903281045528) (lf 3154468875) (lf 3154468875)) (node (lf 1614019) (lf 1098969578946330662) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 8560172045895129923620) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 140753461534830) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 8781587028970692018232) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782161559) (lf 639043) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 9298167915131978907694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 7674674273965792755724) (lf 134704470319301) (lf 134704470319301)) (lf 7986913385))) (node (node (node (lf 4764852231) (lf 3244321) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 6420241635954756255760) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 1071941932995690510) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 8781442895090918227990) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891447050372) (lf 3490127) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 7896071238244798824472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 56630687948871) (lf 882806692436803640) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 8781695104366632828964) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 138552156323916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232238784583) (lf 8781325793804024987656) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315529777) (lf 8707800060372300988486) (lf 7315529777) (lf 7315529777))) (node (node (lf 1677910025) (lf 878296495940796446) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091751) (lf 1008911876090347584) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 6493992582353198022670) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 14020088513050138345532))) (node (node (node (lf 9739988966106397196292) (lf 3359023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 864770298527350800) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 792716006044074006) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 9076861016248450646038) (lf 827459) (lf 827459))) (node (node (lf 87420906365063) (lf 3473755) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 116558836432926) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077637) (lf 936857584546742342) (lf 15638077637) (lf 15638077637)) (node (lf 109412288176133265261412394) (lf 8781713119864653971494) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 83418980840614172431630340) (lf 10200834072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 7896017198347805163550) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 7674674271766769500168) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 1153056760375722092) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 107214061289518) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 135250333098102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 8707538824106122330132) (lf 1843413) (lf 1843413)) (lf 17248936159))))))
set_option maxRecDepth 524288 in
private def p37651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a83bc2450dd21a8a77dc05700b23bea83ac80108b541ce1389071917220ba2f1c16b0bc616aa53bc31514dd29ce8388a770f0a29ca838c7870f122a2a836c08310c7218c7ffc9511061222e49f888a91d70bdc475808291c728e44714f938972139c517c083128b231c475c94f105d211e00b801d0215209e1618342903b16d42a8c9590a7b251c47542fd8fa23e4a17bc4b9047a21b446382710f5e13a2129c6bf0fc61cc4399852305ee153c3fc88010a7a0bf42e287a30f361a4c1298c3d0ec2154461a4253889a116412987c30aa20c0c1d68ce30ec2331a2a8c3610e99094e1c582cf1a321d840998cd905e632ac018825310ca207442380c70e9a029c19a8c6085fb153c3f186bf05fa17143d142fd8412081c3f1870f0aa20bf4409850319460bcc81183ad076633446728a2f0c0a127c54b42fd88e2116417e8ffe8aa311c422c8457040e1cec1258303069a1d944948827128a15441b688128aa31dfc2e287cf08020ed402586050321094e11d80310d5a094a17ec46d075a12a418142f78d7e1f8c3988733100215443c982fd05ee0bac22d87750f360db42df42fd8d7e1f8c39885510f26200439982fd05861d34349879b20da1e72837c47d094141b67c685bea0d72564834c7c920cf209c4a2506588c61dca831c63d0fb129d625b84d089c712e42714a39929e231a3c9c6270c66155217ec55110021afc3f1873305fa1e4a3edc23b049d0bf635f82fd08b61dd41d2879c8f270c0c238846d0b7e1e8a3b9c7d10fb515463ff86bf0fc61cc4399870f01a60be406a82ff0a8203342a883010ee618d482e85bb0f351dce10387730d3e1a843c98024904b0d0c3a647938d2620043fc873b15de1e4c04782ad08561814409479388ae081c10287930f4606447c683b51026106c04882b109f217e40e79061104a28e451347d98fa21f6251cc139026e333a412cc1b184e305c6038a750baa28e23c9c793104a0abc28782ac904b209404882b095df09d43a64a2f98e207940ec8c1f00d23222412c4010b92081c102877f0de20aac3e785ff0bea250c4a28813104a209c20f89551252073c517905f15de41866328c0703b23012632c1e503be319282fc7d108ce1f6a577caef1476163c3b14a2f840a28bc3b18a75827a04e46074a2f945e295c1118a748ee7115c3cd879d0b920ed421285bf8bfe204a2a5c4b70d56134229ec7e30d7e14f42a587ff0c6a1dcc2df879aa0bb1dcc31a505b872a1ab401a8250a0b31e643f9505782c6064282ac499043503863348499100d037606e800d01c124562488914a0a7192c26a8554a0a319943dd8804a09f1e543c786a2a09b11a439087dea097243c48888b68437081410d5049891a198440788050dca11bc32487f50e020662821c661208514e61618363069114d629a860d0a71411e31c8670a08b190c38d8f92a087203c820c48d100d40fe7f38858a07b08b41138a8ca0772a841158b52896b193c3fa41998fe61fd43b886bf0d45064e0c9800f033112ce25a8447096540e600e80170cce042a40dc0091036206281bc7070a4117be03b85eea06b0d8c7e545ef898217bc37584eaa067125c4044ffb8d5a093a088cffb0dde130408881c909d540c61f99018a05f0e1422d502d86fa0fda815c04b032940a600e81cca04f11cc23a8264a04b058c0e8489f9246227a811c4bf0486013401250218b3e18d280fc9511099407662f863491872414461501b92a2218a80cc7710f7921ae02483b30329208e411886a8173082405c50178dce1bbc1a250159fba3142809c257004940467f98952a01f0a0c37486ed101140361228282a0171e1c3ce8f06a013058c0e548d991b2258448341898306062401250078d321e72802c6eb20071304275500188563ffe1b684aa9ffb130437784ea9ff7091437782829ff3191c2c985549fef23047fac93f108d3fce4b088d8909f248c4274ff18ee21e6a7f7c6470aa93fb64a888be91db241c46ec96111d920a641488dc90f7255c43d4feb9f2224227f4c8ed12c2254a47ac91111e93f9e41388f09fcb23d4488889a9fc70d9c2564fe1918624144344fdf88da3f127eec2050412042a7edc7cf078e1f1a7ecc78708ce1f727ebc7010e653f561b38fc89fa722444a389589fa3209c44b83d49f9f0b0c1a24fcd85861cb412c8304925720a44954fcb88da12aa7e4c42b09553e2e2138f8a9f8f091c124845a9f8b0b0c1844fc390da253c45e4fc18a3a18d27dfc4750e5e1fda416c82d11260f527dec47b1f393eee7d084a09f73095423883029f6f041c10e4fb582d6086a447c957111d3ece26184c50c693ec62ce85b69f5f1ebc32c8fad8b3a176a7d5c46308fe0d6438e8fa29f531c741724fa786fa3e96161847108b53e8e3e884110f0e12843ed8fa19f2222c27cfc7d108d21c743b38925124e20b441288d912aa1f7c3048f8e9b7336e40958d709f3b0de41ea4915840a06e410d48b9929e21b2087c10f002a0442415c82b117122264158888902f205c48a8684910b24b44424f9b8652249443fc96110fd3e660b180249f2f081410e4f9584b60aca7c9c7670fbe249c7c8c95712a921564b0885490b7244442d4f8f8c1a15d27c6c4251f1711ac2554f8988e20c127c3c6990d22081410d81bb03721ef27c2c3550e8a1da27c1c51b0aa53e0638684590c69) (ReplayFast.packedGroup 6 0x1b6c11e826f061e12e43a346fd9da2262437e5139859e1cd24c4cec313123abc14a8e8d22661b6c11e8059227209bc18784b901063e4c4188839105e2544456894f122e234417b8ed90e8f1b7c89286990eda1a143a3912ca2730164893c86d129e20bc89980829313016425c9133010620c441c8837105e25444568905129e245c468887513123a3411e86db210a09bc17b8ed90dbe44943b686850e8e44724c4c0592266020c41b8905111a228441c88ad11a220c44a888bf09721ae412286e313120f04205828305220c3c74e835f059e140c75e84d10a461cd434c87011daa1b4c2748edb0f5e449c76c4989a26612e435c85031d7a134c26885ad0a46262476c87c11dae3b6c3f190f7a1ee1cc24c4c2911d3a44cc25c91391312075c0f181e91c8e382c2f59024931312e435c85031d7a134c2d68988a27344cc35c85031d7a134c2d682911d3a0fcc72381e313133b6c89b8ed70f12262289bc7710fc61e6a37eced109f21bf289ac2951d5d3ffe165845a931f3ffc45f45cb8b961f943cd47b1847a1b641e782708dfb3b4c7688ec3097201648998083107220dc456890511a221d43d883c1223e3a3437e8eaf07ca0f8c76c90e51c8d1bf637e8ed09313127c20b46fd80b244cc0418837120a21d43d883c1223e3a344508839115a23444188951117e245c25c91371db21b5c3e084e91dae3b6c3d382911d3a44d40f586e304e61bf434289870a063af426883550e362624406898ea26b0a4474e86e30782075c24f8417071609cc89a86bb0e9a1a6489c46fd8df61bf4896c74d1da9447e11e86db04e11ec602c9133010620e445688d109721ec472390e5223e3b623d8c837120a22344188951117e245c417894f22763abc88f87b12259447e89b911f1d1944ee25c913b1db21b5c17b8e8d05223a7424f86e3048a0a4474e8283061e0d7c38f850309a23af289dc4b90dbe44dc2f58e8d0f7a08f436d876d0d0a1bf488e51398c061e82076c1ad0012082c05280ed0226379289bc2911d3a3b6c3fc91358ea63b52899c02f225d1ec676c86db047a12e44188839106e25444568905122e234443a84e904e209bc3d8830f0d0a1bec37e8ed50dba1d32898c4990cd22012897c5031d7941ce11e81e3078a41cc043512d852a3a3288fc6df223d44ae18a826ea2531fe476a512789721ef43fc85d11daa1b4c2745125897208f436d827109d20f042e887bca2470c3c089511f8db608f425c8831107220dc4a888ad120a245c468887509d209bc2e8830f223d4486467910904dd447e3de86990eda1d3434286fd1da9447676a90558ff23b6a17ac2f520aa14146b2511b854a3aba82aced3022a047c09b8de51d3a01bc3a78ed51db60cd43ff9055021d446611e886d04de0c3c087911789324456334821aa19b08f4866510d8b8e064217aced300a23af48868d65023e3794038807300de3a3476191051c8d0ba617a82e908b5444e7f688c8a2230a9474e510f8b920ebc0ca510d9d7a01b4761806b1d1a01a47238ed300a24412885c7bd0dca410a884c90510e9441e3158552a20b12dc3a78ed51db6441c43b88ad11a243948825107a1d644163fc8ed8a2070be406d85230a9e3af401784d08d4f002c00a86a71da61aac17c8ebd0a9e036a199c1150056382c0b1802f1d7a12fc8748027193e04dc08f8e9d1bca02b40128249048e440422d8213066642ca880c2f5218143fe18b826ea1fb08f43688684a1f71f8c87cc73321ef1a643cd50f5896e0d7c3a982cf1da63b6c3f187330e6e1a64291879b0b5a133a879c38b0f4143c63b886c50d45439e25b80630baa439487381b0a1df01540d88005010943b60ef8084a1d70f3c86950e9805a00a46d741af897213a40d790e78f3e2332872c6d70baa13a2871c08507fb241441b43fb87f6113c1fe505b8476416a869c23d21a543862468f8aa1bf08f418a826f01e64376438884b927e212a86dc00f0016072a86cc00b0399435e11e826f21ab41c404250d38da2018413847a3836221cc3cfc92310a50efe12d818d07770efc22483ba83a7124c40241cf83a6005c0e747398f461a2c3cf47378e721a2439b50d18a1619ea867c7d10c8602fc826872105ca2f864ad887d925a21f24aac7870f122f82099c7870ee625544ad8957125a249c43e876702660b92866c86d118e09bc0759084a1970aec19450c98d920992863c3f307ce0aba862c58721870d6c7cf50c1815a035a85fc491092a0a0a85ec48f07e942ee3508024a173058c0e650b791a6255c46d424f847600c416e824ea16b058c0ca50b3815a0422858c669043942be7e3845b0ef20e22856c7710f4142ae78e8f1f0e9e3c6a7dac2051f6a18d2854c245214f1bb41414539891214e2852c10d058a02b418550a3897e191432384daa1430db484ec46d091a12c281ed03d2139427e225845106da12c2455c445117622aa44bc947112d4276550909b843e2c0a81dd03b046208b454b5099a13208ac1128a8ca1332a5c10f8af8a12f02b406c5095841203622d0c5a10ef924ee4a8893aa12702b40855091848e0b14012508f8ff21df2846d083128a021a7c9c0591f25422e1e38270a1130c3c3a6508780321a8a842c6db210712e427350818256020a49ec923127941fe1be845aa0fb07d40e64dc7827204ac6e3507b83f2064283cc44d08b2)) (q (ReplayFast.packedGroup 6 0x3b403a83f1115a20e489ac1eb0665214608b80828667016419943f1850623441f886a7a2660ba603a824507e6429a076c2830de20acc7578d6500b2391c0f180ed00020214017802b21d23af47059135226605f474e86ed05d20faa1f8c32f066237948af8ed485eb04540be8e9d1aca0a0c00a86a722060bd21f5c2830f8a1ef43b88ed685d3045464f827307e20fac17482830f8a3b5c76d87710d8a1e6c406837481db0a0c37882b31aca016425c8e47107222b446890e51db21bb475781e30f8a3b5c76d87710f7a1fe41e0827904e63b5407691350e9e3b4c40cc6bf226d03b66b28059107222b446882830d9e12e4273882f129e2144418895110323abc72381e31c1600ac0ae80ed0e8a07ec4c3511d862e4472199c0010666021287fc23d21fd23c6478894711f945d62778ebca2e71b44895516980e6400a858c06f216145968a3913ea2871dc43629142a27f415c76c51338f863b6282bd16505051bbe705802b09d70794042417d869a0a0c37882b122d2391c03a817d09821bbc2f484ea82fb0d3414186f1056e45a472381f505623594761851102fa44cc2fa81e51c16012c82b513382fa0f8c0fa8075227d213626a860682fb016414186cf09720f8c0fa8075226613a42e881d1039e056c0b1820b1c1600ac04288311066254449f884d10be04dc0be86070cd608d20bec5ad02f945c60fa913f83a2058c89f51699aca077c6b28055069a0a0c37882b122d2130403c86ef09de3af425b86ab005e02144188951117e134429191711db2179c275517185061efc3ae87571db63b5c7698ed522df1afc8b6c70122d71f8c39851699aca01541418ec3097244cc87291679db2459676d87f922c71d5c76a5133918e253c4179132a26b12e42d685c7226a3af401784d3131e02122dec5bd0c6921264a78848a2b3079403f47a380b2076c0ae87a2a19b07d4866512d803a044a3d1c3cf0baa1e8c88f5127823e01fa768c6610cf5228e4b088a308890a0e76884f905063b448ac82ab1da20a0c8ac8d6522c63a3476186db225a449c8b250b18bd642c40e7512780de37940288121224e44aa8b2c2a71d3944ae11e912aa25b359472381df225944ce09b8000a25b35948998051010a20e441b88ad120a234443a80511c8e3b0c25c90e51db21b7c8b18e8d0db608f48ac82a704de449474e830f0d320c5c8965163852a45662878ec31aca3abc028915900ea01bc7468de5226607ac36d84b921ae02141878321107220dc76a88ad120a1b74468887509d2422c88f85d11db20f043a686990f7945668998eaf00a2391c8ac91631d1945660f19158a2c73abc72381e3226612e402880711bca047c0408839115a2344872915f223b447476c51618d7202228afc6d30ade420a8aec0f11f25456e34c874ca2b302148389157878a447a8aac48d1f190a0e1418d650a1e3b428a9c1d91c154546841914f81ee212c4654daf8d121d3237ed0b31bc919fe4a7885085073b4414184f90cfd1a061e282708cff1a040eb86fd03d63abc09581df03ca36bc7238e0b02c644d40218503032a3af41d7867ea26b171c2e4867f1d7943362f583e7039d1a0676186810dfa19f41488e8d2266016408a8085105e253c8668de5229e02b489a508b847a422a8a6c3af032545263bc845a836305740d85135825636ba37ec6fd22691d1e34a869700491bf602c87471db21bf474691471c8e0ccc3a38ed900b21bf474691471c8e08f436b8115193e04dc74e811f025637946d780ad229e02140eb81eb03ca3abc70580432202058c8a4914d119d452625c84e922921744109810d03a20cb41ed845aa29f08f441b914d920a21d4137914b861e04328a4c4b909d21744814810aa28f12e41e790e5223e442688488ce8e8f44d434082a71d5e0a4474680570e8e44cc02b87ec8e8f20c441c883712a222b4482891711a221d43a39084a26b13e4761454d8a9a14fc31a512f810a00ac70550f58bd607423f6c1eb01091bf61488681826e3a72141ced105061bf2175c32d05d602cc166467f8d663b5a141c4f90cfa3b0c02c91491d8644d476c8059228e44cc0418837120a21d41418e8d0d02447c74e83c7054e3aba141d12f05223a7476c80590cfe44cc0418839115a23448728e47052a3abc122867d09d2174441b8905111a20c44a888bf228e1a9464f86b31dae452c141830f093e43d41af8ed5059e1c0419e83390e661fb43f1845b100a05a433481d4a2970a4474e80592266020c41b8905114220c44a888bf228e0a54757913303d60f043598ed70d4a19fc76d87e322761a643988523099e16b439c849f0716105a89dc7e30f3a16fc1c5849b082d44d689a8ec28d031a0433e8837120a21d4137830f227544d602c91470cfe19f48998f93010620c441c8837105e25444568905129e2064468887510a213a42e891351d1a44943b8914ca26b44d4899914b229b3b5c359912ea2971a94340867f0ee21ef41e0827307e6391c0f180ed02ba382c2e491371db5452637186df1d1a3b6489988eaa28f3b4c357912ea28b254448b86848b7f1f8c2df879aa28717341d787a0a2830ebc89fc1e51c1544f6056814102191bf676884f90df944ee18b89891da9422e36c908a81131c0439a4087892e116a000c08700020222812c4b7005e134a4c4c7010e9907be0f790248e8f) (q (ReplayFast.packedGroup 6 0x103426985051d7a1b14746876d223e0fac70545bf835e391c2df9152922f444c84145bf8b7e3a74002876d223516fe72385bf1d1a459476145bf800a16fc14187c50f861d7476b8ed91db63b4c478c5c9103109c61388eae91d3123c7d348bf922222a243bc2cf01850f260b183c890db0e2c0ca44d3800a0a0c35585051d7906be0d780051d86134c746876d1d5e20dc72391471db2415c8884853915a21da41bc00503ee00f4141806902c6443c76b87bf1db20f9c2f581ee8edb0a0c3e287c31dae3b6476d85c9103244a2269c00509a616fe1498eae89a700140d782830f8a1f0c76b8ed91db6172440c8ed30eba0a3c74e43c987e607420d7c1af07923a3476184d30b7e391a340c145021516fe1418005054a451c8b38e9c89a7134c70544e781660432269c19b050600141528e9d09a63b5c3df916689a700141528e9d047a0a0c36784b90a0a3af4355803709ce13a44648951122e22fc26985ad0eba3b6c76990e90d7e1f8c3b6879a89cf00141528e9d047a0a0c36784e7223e09bc3d7911c89cf00142828ebd006e0a0c35586cf1942327443783eb12a21e9c48b88bf21d23b6a1e4c1af04e30a4c002421d8dca1c0435141af9d5e382c1418ec30d9e328464e81af1c8e0f2475e86ab106e3a3411e87c31db217ac1f5868104e21b941e08ed50eae087474e43eb806e12e4437887712a222b445f88d109cd087614187c51dae1dc476d85eb000a07cc0348c9f039e0fac0e887f90d2e1a1c0b484990ff63b5410e874f1da60bac2df84a708b5139e26884d309d2139c2d885af0cb2145431088f10bb520de0d78e470dfb3abc362c2832266001414782830de217ac86386ed07d50f262828004835f3abc7058ec3000a1bf4746806b1c1605740cd8eaf05063b0c3678005193e1b1437e8e8d051e3a741e48de5024a08340d785d51db21bb441b80a1145120de12290bf042d0f260028e0b1d5e1bf4746828f1d3a09140ae82830a0a0f2237ec283097200148a382f50f8a3b644378ed712a2141445f8ebd0d5600dc88284d31da616b440c8eda8ddf206c46443c99d7a1bf437783c921cd1bf61e090e7227d1bbe76c90a7067e458a362c0a300091a9e48483f192ae23a20bed05d0c6a05ac2d540ed80f23ff2002c2831aca03b42e880050bce3b642f48e470f863abc0be8e9d051a3a3487583cf10da21cc4a78923105e214c0ef90ee81db05f474e8d6501da1a9c02b83f08d4f1b1437e8e4701da359414186a71db21efc76b86ef03ea17248a646a78d8a001437e8e4700ee03b46b283e722e21a9a362c0050dfa391c03b80ed1aca0a0c41888370d8a25444828e8d122e22fc43a823d0da209c41e081ef1c1600ac82a8ed905061ea43df8edb1dae45d4874c283096e1aac26886850a461bec3888ed30d7e45aa82ac07703de382c14186eb203213bc76b8ebd0d52231e2d988a1896e134a37ecd650dfa077c35346fd800a0a0c418883712a2241448b88750d8a3a3411e86d121d609bc8698ed907821bac80c87bd1dae1db435490551daa1cfc87e84b722e91b1687d80ed85063abc899817d1d3a3594076805700aa014c7468e471bca0cbc17440ed81da35940f586a7800a3594042802f22e903b60be8e9d1aca0a0c076805700aa014c7468e471bca0cbc35340ed800a0a0c41b890510ea03b489986eb0d030a0c1f5905507820fcc76a8e8d0d9a0cce11e827081db00146b28e4703c603b217ac23d0da21a02076c837120a228414187c50f863b5c76c8edb0dd61dc41f5905507823b543a78ed30d7e44ea002cd651d86016407682830d9e12e419985d109d2231c4a7882f2206233c48288751192254445f817d1d3a00142f586c51db21efc76b8edb09520a34746823d04e20f048a0842c800b391c6b28ec300b203b414186cf09720ccc2e884e9119e241443a90fb1d1a08f413781df00090bae38282ea800b0c3c14186cf0972359402c84e9118e253c41788c912a222fc0008085022a009c00290e9035e0bd410580e70df9440e0eb81f9225d43ee0be828d1d390cce76180ed21f6391c0fa83331db2359402c82830d9e05f474e86f10f7e3b5c1468e8d05ee253c41788bd0d8a079470583af02c617248158510a1f70ccc76c8ec301da359402c817d1d3a451c1f8c28d1d190cce76190fb20aa03b486683e7093207d46b2805905061b3c0be8e9d1daa0a3474683f1066642c46f2806f22e142c611e915f06424482199cc9f21620cca1f8c0ed02fa3a741468e8d047a359402c82830d9e12e441c8837115a2414468887509ce0fc413750fb82fa3a7476180ed051a3a347238d6503be43ec0768d6500b20a0c36784b902fa3a740008085022a009c017802b21d23af470591431dae1aa476d811f1bca4464056894f117a440c894ced30e9e44a287dc23d1aca016414186cf097220e441b88ad120a234443a84e704de41541f846c59aca016425c83330002021400582f521d10fc63a28ed481db3abc6b2805905061b3c25c86f1056603b42e884e9118e253c41783f11c8e01d489a43f185061b3c25c8d6500b213a4466892310a6231c4a7882f1192254445f824502fa3a740f18001010a43bc013802f005643a41e083c91d7a382c17a8ed90b8e429c1b083310f8a3b5476b8edb0e9e1b1487d8ed281db0a0c37882b31d5e359402c817d1d3a) (ReplayFast.packedGroup 6 0x400a02dc50f035e039402d8de71d1e3a7c48b80f980ba3b6202dc0e501f2016c6ee8ddf09f6378c49a8deb1bda1d5c3fc8de880b706bc07280f909f6415c0d7876100b63a6c49a8e8d1b560f1c75140f981ca06bc7e681af01ca0abc27d8edd20ae06bc82e81af0146017436880911b5a0f040f781cf041603e474d8e051bca3a3428288c91d463a647f686ab006e22843ad85b31b6b3aa475082531d4936b67d48ec29b5701747668ed91d4d23c63aa87611d463a9c1e3c7f91d5103960d782a501ca0f1c6f38e8f1d6223c448bc4fb1d8923c62b19044834b069440d43c781ca0a940d788f11bba37841e283c709f6378a478c0e5035e23c41528daa91e3016c15288f109f63ab449a8e8d1d6e3ad43fc8eb891e3016c17a8875119e379427d87c30eaa36b2072c2a5014606bc0728dd91bba379c6f084fb1bc636dc1e3c7c31bd63ea476a87f91bd9039615281af01ca38fc72188f11c8a158c7d48e4b078e1fe472748f1854a02448028e4c81cb0a9404880a30142026c0d7891709f614144788ec51d1e3ac475f84b90ac6017c6f2823d209a3ea446488d10782214c0e8826f02b6058c7068037103603942068a3691e306bc4788dab9d0e1d543e18e911d2a1fe474948f1835e41344788ead1d56158c6f286ab1f5223241e08fed03a200740b1875b1c0e3acc01b82f91b6923c602e81af1c1207441e0833310ea36ac4678de50f861d6c76687c51d9e3b1c4788eca9c1301740d781631b560ccc6dbc3c11b66073a6daca750a46036a6d9c4991b6319a47cb4dad9d9a429c7644dab90de21d47f688cf1bca3aec70486ab006e1f0c3ad88a11d9a1f147678ec70b5a20647654da78c8e154a48bc2a50122028c0d784fb1b6236ac2828da71b5a3a2c48b8e889b5b08f486390bf096e3aea6d3cdad1b4e017c7468db30f8636d43fc8db6a17f029c02e904d218e3aec01990be9b573ab474390c71b5536c67628e8f218e36c2864c701126d431e02e80a7023a158c6f28fa911960f0442581cf041603d285fcfa7117a22e4004833302b642c61e081d09f4f00cc7d350a78ff23b3a84dc6b3114142163b081aea0bb158c76150578ec23a1276ece450ac63b72725ce490eaa392a82ac44707fd4146315867aa09b1b4436d8ec4a09307840938a3681f304a407c4fbf852e3efc6f34edd9c7e01747228edd1c8141161e28fa8a06f19f453a42198cd2086248bc6cf0ac6017c01989171f4d39367248e430f86393281ac6630431409e28e80b8a01f326c31a4ffb88aa0ffa1e3c3c5078e39327ecc52d14e93f363b08dde9f7f1d841478dde9f7b01748b94fb78da209ba07cc05d062a09bc86e80f89dbf1d843ac8ede9f5322fc8848c9e9f4f14b42a54edd8db60c54769ced3117d3b6e3b0875f1db93b666f286db062a3b4a76bc6631f2d3b562b185611bd103de07b90dd04dd3b4e468885304dd3b0e74d87611d8904f6093813d1bbd23ae03291248db31b64475417d9f6605f275ec05d21bd3abe02b90d69d3b1f448224e8d8da642c24b0c469219d094e380825292af0914807495188d23ea21e4c0750791253e0299172928f015c895493f8282440249bc4bf21e124d60329146926712e4872492d80ca455a490c23b1ff5247e116909a923b1f44826491ba092410a3f0c7d10fc1093611d824c84a308ec12844cd896e1332267c4b7099d24462018fbc842307fc108426d847a09b2274c4b909d109be11e826e921f12547db490586c23f3245dc7d11fb11f763e887dc89cb12e427247df8fa21f7a41fc8bb107d227645d889c914f244445348159222205246fc911121d235e48888de915b244446b4821915a208241cc8ad1071207e482881e919f24144674901925a240246ac92d11a924664a389189123251c448490392ae240a47fc95711fd22964ab88a4907b255c41e48d392ae234a3b7c9610edd1bfe4b086fe91532584454483b92c220ea449c9611125239649f88e490bf24fc42f484592a22112004c94f00111dbe499876e923324dc3b74903926a1dba37fc91d0dfd240649086fe91ff247c37f468592361a1247ec9190d091886481862091f723f431048f991fe1882454c8f90c41229e4808620914b23ec310444591521112420c8a7088920f64528444815720f4055483b907602aa41fc8410155205641f80aa80132054004481f903e0022410c8210011391e3f186bf21f1382e34c87329bcb1b6c0328d658ac6420a650c05f22bd327e032911e993b091485f492384864322127c6b1049d178e26285e2917f01948424837898640da3b6c48920691bf6121902682df081c0b742cd848e0b32290c4c30a410996121826489b712fc26d438984920e222d5c4c50b5508661028218842f081410b42eb848e0baa362c49320a116fe3278fbe85ef017c0328ddc84e3115422883f6835f0bdc76181af00ca3a34002827105261bf2269c1c904e6043a268c1b300490c3607d802484e30014723827100c613ec7614307860e112c18643018c42111445f890085ef13ec00242838602116a138c00509f606be0d78eaf000a44442df81af1d5e20dc70584d305063b0c36784b9000a415c76c87bf1db63b5c2828ebd006e09c4746875705ee3b544a788bd09a21d74291916f1da50fae380873084e309c40d7c5bf033606bc1418ec30d9e00146508c9d0f86)))) (q (q (ReplayFast.packedGroup 6 0x1a243d041118222282c6fa4111822208547ba8f790eaa3dbc3ab8f311c9a3a4a088c2a91cfe3de410a8f750eae3cc42758f0100ea1d547b781f71b36014c02c8df51eca0cbc0a4811089d707dc6cd8f7900ae13ac6e98ebf1bea08547ba8e091dd21ab43aa8f6f029200a47bf8e93106220bc80d88b9124209441679030941708547ba84eb1ba63de40fb8d9b10a21d544178f6f1472282a428c02900a62142704cf79042a3dd43ab8f311c120a147804e099ef208547ba87551ede1d5c7988e0909d6374c0fb8d9b00ae3afc7268df49c133de410a8f7503ee366c74980591c123d92749c1f71b3613ac6e9802921010aa60fb8d9b09d6374c014805521da08547ba8e9305523dba749c2151eea3de43ab8f31105e28e47bc8e4d1bea282e6508a0a9c9b20c47f681491c9a08547ba904d09fa3a4a826c1f71b3613ac6e980290b36148c27e8a751eb1179602a802921d917862f285e10c6913ae10a8f7509d63d947048f78a093148c53a50319ef208547ba86cd1f6e0ccc187840706ea12a47a24e8b826e3cc2505c4f51ec915760fb81e51b35151e08f808289d73de410a8f750d9a07dc6cd84eb022a151c2ae8f928a8f15bc2b08df502863dba275c547004e011c02280431eb23ba471c81f71b36016450583fd09d5282e10a8f751ef23dfc3ab8f310d5621d44348eb112423d1416784a906ea0a341878fb71e01151e0fb8d9b1ef208547ba86cd0a8e37d42b78a0b023e3e4a505cf79042a3dd42aed0310ab9151e0fb8d9b1d163dbc2a3802f2091151e7bc81f71b36016410a8f750d9a282c841856b0ace13a47458f6f017634bc69985471c72079404288311fda24fc824cf590a8a425a2a3cf79042a3dd436681f71b36016450584e90ba2420c2b585671d163dbc05d8d2f1a66151c2e484fd1eb224fc4628839010a075c7268606927f1aac7fb45479d163dbc10a8f751ef63de43ab87c51e623dfc7a2893f0cf212a42cd88130a8e1fda505ce8b1ede02b40fb8d9b00b2234441c90310106021409b81eb03be0794115822d1e623d1473f8e3900de058c7bf8679095228245058024a06307dc6cd802f09fa3d62745cf79042a3a2a766c2991d8a3d1210ac1f71b36085479881371d993ff61ca8ed5852a3d12766cf791d9a3d9410a8f311ffa3d6476a8f011bda13fc7b74ed59ffa3d647bc8ecd1eca1b4c0fb8d9b05163ba427f802d1daa3dba7fecf791d9a3d9436981f71b36016410a8f311a5e34cc0178f930106159c2b58561106220bc7f6901b117228e47d484e91e020a2c77486b71d663fde4508a750c7e16747e6c53711aa23e27dfc28b1dd13ea636a90fe9dcb140c7ac4ee18daa251a76dc3971dc13b3610a8f311ef213dc3ac8f6e9d8f07dc0418d9a842b3de41488f01054e3d140fb8d9b1d8e374c0148ecd1db63dbc75f8df5029204ac10a4ee38d6e29d210acf790daa07dc6cd808320e620bc73f88b904de0c3c08782150426202275fc6d50052045c75f4edb853a3b6c7744ee18d6a094276dc1f71b363b1c6e980291d9a3de4097808310623fb476e8edb1eb13b7635b8fd89db713c47b28ed98da600a40978ed58ac23e4a386c51b0e193b3e1be83f89d9b07dc6cd805705223c02765c4f71ec93b1e1538f451d8a3de41488f010daa07dc6cd8057053a3ba41538f451d9609bc756830f064239fc7638df49d9707dc6cd802d21a93b1e037913c9d8b07dc0f58d9a9d870c3c7694ebf86423aee0418eb9a0e209ba463c8c71ef53ade27f8f58928b014c4a24eb583ee077c6cd49459942251404041f78a1e07da724c4871f1907de7ba81f71c913ace01882d50fb53ac601b839504a13ab603083c5066507de0fb87611e613aae462882304a13a567a283951c713a4e3558f589d231adc3ed8fe111413a3e3b08f6e9d171d547ba4e8989523dfa743c2511dd107de0fb84fb1ec907de1478f010a0a3d642878f750a163dbc0fb8df500be1b3c2b1908311922344429901b0d560a9414d8f45193e3ba4203803904a138fe1488f7485531d547bc41f78a0a3d6404d814505520a3c7ba8f011c7e07dc6e9801d00ce142c27d8f6f1eca3e9c38288bc83ef38fc6e9829b1dd200c435682a51e8a142c7b78fa7118a208c82d82511c720e2c1cb8f7b03ee17240ca4e4d8cf23dfa725c335021938fe71f8e498a163dba71fc0671c7d39167068f309c8721841284e3f8ec23cc43aa8f791c1b0cd489e486d8072228412885ad10d9382627a855d8eaa3dba2abc5570c4a1572703c8b90e0a327c00e90b09bdb1b6c03283170ac23b4a382c6db00ca22e48a5826e8b870cfc374900c861b058c18690b88b7b170c2de42ef82ba07740d641278dda40c202dc12700b63efc0d740af85de1c140574deb80be328418c914e9bcf1d843aa8ea29bbb0df41da45a1870a16826d5c2cb0d45049e02d8293024d0f263e18ea6824f06bc0938ddd0ac6016c14b828f0142028c47887611d62379c1e48ee30f8236aa478ce9f1d2e1f0c4784de991c6420a6f3d0491c910f261e48e0d03ce28da6f0c31914dd37760d78ddd0ec237826f1c709015f02bc1664de189f6143c7624ddd80b601ac1478ffd1d3537662d686069b6f1b744c44dad8d5e029c01982d9018e3fdc53a4dab9dc23b9476d82531dbd245e45f88e30b210f6e249845a878f0f6c0e840e58dce) (ReplayFast.packedGroup 6 0x22e4199826f1066217c20588c71ede13d47b2915d0465231e0778f4503ee366c71c802b0a8e3c046fa805303d2128c08a807f0d563dfc4188fed114216cc7bd882f1172406c82d8ee9118e09bc187912b1e6204446988fa71daa374c0228de304ca42c41d89074894738e40fb8d9b01de3d140f485471e0200ac6fa805314e23abc75b8f6f024601fc418882f1fda22e486f912b1e6235947ba82b31f7e3d647d384a31ba535960fb8d9b0056014c0f4812300fe20bc51c883120360a74774839504a21adc6b28f58a1bf151c78090dd8db6431e368905d9eca13e47ba4fbf83ee366c71c802b0a8e3c040778f451bea014c0f48eb71ede048c03f882f14723b2a75bc1f71b3637d408f8fbf1e6238e40fb8d9b01de3d140f4802b1bea014c03f88311fda3adc77484fd1eb2417414e8f74a0bb07dc6cd802b0d5629d47bf852320ad3ade418901b03ee366c015839520b609447ba86b71d6d128e418901b1fda07dc6cd802b09461a9482e44a3808a20c40888d3104ca11ac1b3829d1bc63dd48588f7f0946116a858d01b1fda07dc6cd802b0d56417445082650b660e947bd4eaf94e23abc7b78fbf06da3cc2757c2cf14e2126c71c81f71b3603bc7a281e90a8e3c040158df500a6048c03f883311163abc798831506bd3abe1b68a719c7207dc6cd80ef1e8a07a42a38f01005637d40298a710cfa3abc7b7812300fe20c4417901b117244ac1378f31061e0dd41678ed5049a3ba276ac1f71b3638e401585471e0203bc7a28df500a607a4091807f105e28e44188845059e0bc46e980a7018e14b47ac8ecb9bca13bc7b24eaf94e219f471c81f71b3603bc7a281e90a8e3c040158df500a63efc79880851d5e20c4187884520360dd4167824d1daa3ba2126c395049929c671c81f71b3603bc7a281e9005637d402991270a8e3c047658f7514e23dbc7df8f311c7207dc6cd80ef1e8a00ac6fa8053106220bc422901b1172416c7db8ee9061e0dd41678ed585e2374c053811701853b2e5388f6f1f7e3cc471c81f71b3600ac6fa90b1106220bc80d88b91daa0c3c76550b183ee366c0298ec7823e3b1a765c5471e0207dc6cd8df500a63b2c1374fbf9c7207dc6cd80ef1e8a07a42a38f01005637d4029812121ba01fc7ba882f117244ac765c6db1d9529c60fb8d9b1c7200ac2a38f0101de3d146fa805303d2048c03f882f117229c47ba90b114e23dd40fb8d9b1c7200ac2a38f0101de3d146fa805303d2048c03f882f117220c480d8ed5061e3efc1374fe59bca3b9276ac375053a0b3c3ed8ee894e307dc6cd8e390056151c78080ef1e8a37d402981e9024601fc41788b91062406c368905b21ba3edc1998ee91e620c3c1ba84070816095453840ef81de38e20b0ced51be903be0fb8d9b1bea047c077415f94ea444c45f40efa18e3dd42a38f010da207dc6cd8401005608f46fa805302221cec6998083106220bc7f688b91f6e0ccc18d831f01de3d9427a8f6f02be0f2c0b0876f89de3d620b0c4b70d56228453a85b30b5e14943e489410dfe1dbc40b415f9bea431c7ba81f71b3600ac02985471e02020c41788b91f6e08f420086d106660c7c0778f6502221b9c73f8077141503be0158053010620bc51c883109723e4c274856d01de206c0ae816102be0f547f285daa1bb151c78081f71b3600ac6fa805321af04847498fbca18f07dc6cd802b0a8e3c046fa805309f23d9436d82a71e620484749912aa1633cc48958fbf8db63b9627c8f649dab07dc08f8d9a9d2721d41fe80828a8f3a4c7ba8ed51dca3a4c7ba81f71b3637d42a38f310242014c7df8ee9005a3b1c418901b1db63dec8638e7f03c642c41c583951c7217240c950c783ee366c0f58e931eea07dc6cd85471e623efc774802d1bea014c0908ec71062406c76d8f7b1fda3b94858838b072a38e40b190c71ba60c1c75982d514561adc75b8152a18f431c0218f5910db1adc43650d58cce3e5a7dfce9305163dd2772ce931eea3b940fb8d9b005e37d402985471e6204840eb8e931eea0204418901b05163ba435b8eb31ba63a4c7ba8fbf03ee366c0178df500a6151c798812103ae0204418901b1fda29d42918e931eea151c0fb828b0a123ba43ed90cf859e055c06e47758eea0e22863c043217f17340cb50b183ee366c016812100a601fc418901b105e28e4128867d0d6e3d6427f8f6f1acb07dc6cd805309e235947b24fbf8d6e3efa853c043032d41764638eb11dd1415e33c859a918f1a9436486c7118e3d62749ce931eca13d42a38e8f1e61413647785d6a0631d842768f6e9d2707dc6cd85471e6237d409086cf20623d64826802d00523ba46e98e930a8a3a3a826c1f71b361b3c6fa85471e6204847c9856309fa3dba818c6cf03ee366c2a38f311bea04840298d2f1a6600bc35580831f2620c441785630ad215b47f68a391ede29d42748523127e02ec7bf8f798cf2053c2cd4e9383ee366c71f84fd0b8e3dbc71c856300563e4a726c6ad1d6538fe364804d09b538262438f8a941717a480145cb8e120b322a3ce3f1bea172c0fb8d9b00a60a14774802d0a8d178601780848b97172c1428ee88b97044419881f71b361ba4356802d1062406c128838b051a3d1476d8f7b20b60aa61548e3889d70444801874d0d321a2438386c51a62172c2f042a982221d342e482158d32)) (q (ReplayFast.packedGroup 6 0x2b436484bf048600940b281810306099471f82fb05da034c22d8341021902960fb8d9b1eea1b3c25c82a91dd2000c08882db106220bc41988b9147219fc44584e907be15740cd84451f6e3c04038833f050a0a1c3f38f311e8a0f043e28f7b0d8e02940fd8049076604dc24f8265059e0d7a052c003014a082c17781ad1c72056c31040a5930e044c55280a503491f9e03885c28c4317244354445861e0aa477481f71eea0b6c4178a390d9e157445c84e907be20d444f867f000604442228f0100e2170c142828707823cc47a287c5093e3dec20b86c707163dfc310820b0226043c00680ad0166056413283090cf21f9c23688128c430bbc0d68e3902b601242e48196888b3dd436782a91dd20b6c4178a3909d2157445c83df1066217c64f892d035621da11bc519107e20544708621088a15d4337849d046d15760018f750d9e0aa477482db105e28e427485d11cfe22e42ae8f01193e0f047db830f14e2082c418901f1066217c1ef884b10ef3d1414c88771e6129c6037912d03a921de0fb8d9b026e0d54119484b91723c0464f83c1000601bc0fb8d9b1eea0aa4774811108021f1415a8f7b1c1a1b1c6e9884b03aa082c095840b0465212e001806f003a003c0ad81630e0a38e41b78265071605ea2aec00300de0aa47748f7505b620bc45c86cf147213a41ef8835113e20cc42f8831108a04442e1833f050a0a1c7988f450aba00740e081128abb0aa477481f71b363dd43e28f7b0d8e0f04001806f09ba127c20b838b026e15746e980ad021a408c0a185108abb127c119820b02260034052887704c90f7e2e882a91dd207dc6cd83df14e239fc2ae8287109515761548ee903ee3b3478082b5193e0f040f7855c94e307dc6cd81e303423d1464f82871e010f7e001807100de3c0473f81a1193d0b6e0fb8d9b010602147668e8a85533dd400180e302221cec0fb8d9b1a5e34cc125802d07be3d9402c82a900e23c04158834d09d60b6c04244eb8d5a00b4418882f203622e449082511f6e119415d8a7085b7000c0378eb51cfd0aa60fb8d9b1eea0f7c7b286cf00b200b400184eb1ba639141548f0105b6218443488b914720ff464f84e91bea020c2e881d7034204547038e7e855307dc6cd80591c8a3cc400181110dd20cfc1468f45055207ac6fa42a983ee366c356802d1062406c1288edb20b60e2c1548f7a9c8b00b4096906d1c9913ae0fb824b1eea000c08880ad1c1a3cc4158833f021a050c74743df8496000c08881f70dce01cc80184eb1ba602b470682b70562170c19f8e8707be044c333821a922f000c03981110dce400c48b8e449d0f170c19f81c90225245e0fb8d9b00aa020c48b84f51edd13ae7ba8111000601cc0fb8d9b005a092c275834d025a393415b82b110d2170c1fe83e30106015473f44eb83ee366c0168f3109d621a41fe8df51d0e3d141468f0100ae4202743c00300e60444373900303ee366c0f18e458bd239fa275cf311eea1ab40fb8d9b005a094416d8f01051a3d1476d83951ef613ac71c4df582560002275c003022201cc2e183350dce13aa16dcf7503ee366c016892105a60b6c35682510222000c071873b1a5e34cc02b8a7110ea0ff48404a718da2015c7db833306f21204420c329110a210248bc00300e604440fb8d9b025e04ec7228dd291f311941bc8481057620f444083530651057e2c3858d02bd232e330880490db16cc84d484b83d63d122aec55d1c71151e7f68057047a00bc355881b114229d428c82f58c7e05862ba80ef905223e2001c2f501de07e417a81f71b3637d402980031eb200bc0b08083105e22e42a38f01109644ac1998f31078221b47ba86ab11963a2421648cb85ea07dc6cd8df500a6000c7ac802f02c2020c418901b01de0e2c1d58e8690db151c78081f71b3637d402980031eb200bc0b08083105e22e4425912b1e620a9c17a484b85ea07dc6cd8df500a6000c7ac802f02c2020c418901b1fda03bc2a38f010cfa1b6c3688a751eca3dd429182a11dd21f6c16782a71e623acc6e9804310da007406d84f702ad0bd60fb8d9b1bea014c0018f59005e0584041882f1172151c78082f507820ccc64f90c685eb232c17a891710963e5c334884a922f03bc0f882f59e8a07dc6cd8df500a6000c7ac802f02c2020c41788b90a8e3c0473f892d05ea4172465c11110023dfa425c0ef02c607dc6cd8df500a6000c7ac802f02c2020c4178a390a8e3c040e581cf00ee17447b286db09d115160d1881a863f112c3fb40038a8e3c040fb8d9b1bea014c6978d3314e2140c7ba80031dd200b4763831b8d5a00b43688053106220bc80d88b9124209444a78fb706660de4232831b063e03d6451887905c9000e2a38f0101de140c7ba86d10b8e29c46e981f71b3637d40298e3f09de148c2a28f651ede37942b18123119623447c98917109620e400180f5044600026f1d08904dd35961c581f9032529c62a38f0103ee366c6fa8851105e28e453848c78d26456a251c5631f2503be2a38f0121ba37d40fb8d9b00a6151c7808e39005603bc7a281e90946045403f882f1472231c7ba85091fca3dba463c5471e0203bc7a281f71b3637d40298e39005607a4251811500fe20bc51c88c71eb229c627e8ecb1edd231e2a38f0103ee366c0778f451c7200ac6fa805303d2128c08a807f105e) (q (ReplayFast.packedGroup 6 0x71410b42e385ce10cc171513f948e44f61138af8914f1f44453513b8c821e2c3f085511f6144de3818520a26b022c899c36902ad44be45884a0a25b02741b48273055939fe225844704ea39fa894c2750559449e211827905590d2e3328804868f0d2c2288346923b18ec514891ca24b1674454512184e60fea453c8a70fbd06fe3dd81bea23f1af4132511d892e201a88dc46106b2128288cc6490cc2202c33d511387aa1e944045111891a203c880510f86f22162878c64921e1442631e88baa20b11bc246880d0961258615d835112c13f562448fd4a20711bc3fa510188d6109c25750ff857603c419450fd9ffa25620dfc1bf07f143ee246880d095d43e6244836b095543ce078867f865219fc2ba50c78912431a878c8110fe943be32187dea1db0aec07a500987c601d480450e988d612ba768c80f1da1439e451887905c1439642d88869fa73f4c1ce50df84e60d1286ec44b088e112413983450ff20fda863c36b1f1542c615d835305c9426e321891ca0eb108c15645378a2a14da82ec7850f91197e32f867aa0631afc3d086990e69400633088089ffb14f42db4fe58336176a7dfc27f21793e6640f88fc9f0b25043e64f7f883e12aa7bdc25506fe0ed27bac5890ce13d960678f649edf0b0c1b2849706913d9606480249eb318ac2ac4f458a7a144c2da84c70aa93cc64a988550421229e453895c9e03224c774c7af12213b967dd87dc9dab09e41fa4ecd86f21e2c71c4ecb8f0a19043e486210fb93b1e38d8ec589423e843ef4eb78fbe17342994eb581a60562757c5150a653a5632d81ab0f5e3eb2747c3791c73119c71c48598906196c0d587af04220f5444b88589d173fcc2ba4e898afe3e12743c6430fb9168e2d1816e9cff04041a14e518cba03c41084e39873e22444ac87dc9c0f11b424690009ba709546b58d9b8fc60c126b5c255076d1e0e23683630f05356628a85749aab062c1dc4d3380e2009216dc68b05b534be2c68e9c94e311b44354a2992ba282e46f8670930f034c184492d8c8222ea48cc3af0e71245e3318914917f11bc3e546fb892a1bea456c46d06e221aa444cfd3073d21de7c888ba90d7123440784b0909719043c287dc9077442c372915a902b14f42da47cb86d61e0e24484b08b7716ec31a476f83420f52382c37911451bee0818ed68d9310ac1b984b28cff22244704621a0ce25622e6c8ad12b915764ac90670f9d11162908634879b0c0c180c2c70e610bbe35f879d05b71a6439842d184e60d0a154c487084212ba030c2a900c201940318d5480c30aa46b580611ab10aa602a805700b23942119c6b71d6507b60f690b883ef28dc51680f1145106b6029812100fd06960f48eb110c60002088c137010502960378f9880070294281800281571b6c1374003814a1be408886dd000607dc6cd8f59005e02ac7988335054e0a747a28ee90d6e1d3434c81a510623fb480d88a11db609442d690f31ef506960d281f71b363b1404240ab83ee366c7ac802f096e02940d281110dba000c0718d2f1a6606b47b2823300e201bc7808e7f047a1b6c1778831105e3fb480d88b9147224b464f826f117e13a47a281a707960c3c18885d30542206c3a685091dd2146437d8f6f0d6e451476e88a104a21e0c48c80aa84673d640d68f6503ee366c01781a5000604446978d3304663ba435b82ed1ba602b41548e7f05de20c44178fed203622e451c8a7511421f6c128863f08ca0b4416d81431ede14942228f010db6327c45f84e9079a0de432c859d0601111619f87e702260f7e249911485b7000c16d811085df069405281f71b36020c09d85091edd0aa600181f71b3606947ac802f04663ba435b82ed1ba602b40d68f6502220aa474385d11e021b6c27488c911a2406c42988390fb609bc1a8808285db3acc096906c855308cc77482a91eb10b6e382810d067e3c02154c0bb0d6e06b47b281f71b3600bc0d280a50a123dbc09d8083106220bc80d88b90fb6094416882a905b607441e082ed193e010c7808ffd1c710bb60fb8d9b005e1adc0d280831062406c3ed82cf1fda29d42918003015a037a16dc1f103ea3a52154c0a50a123dbc0fb8d9b005e1adc7f68a750a4a406c128823b096e0694378800301c634bc0ad8163103638e441d839510da25043e542339eb206b47b281f71b3600bc05281a500060a2c15082db1e023d1441788330db622e451c885f1d5a09bc19984e91cfe0c3c1e085d114e2082c0f58137093e08ca0d6c4f90149069605281f71b36016477240a5822207dc6cd80a500a2015402b80591cfe3c047b286e9141502967ba8003022207dc6cd80a51eca01cc0d28e390056245c4188fed09ea3dbc0d68f311c1a374c7d3876e835b02947b28f7509ea3a3a0d2c1a505523ba400180a51eca01cc08886e720063dd40d68f450f8a3dec2fa83b3032506b67ba82a91dd20a6479880a51eca07dc6cd81ad07fa40c47ac802f122d06b67ba82a91dd20a1c78086d1075606940528f6510ea3edc199830f078210b408886e71a621d347bf88010d321c24252845b02ca0e220d2c0a51eca0444373800300e617f480140a583ee366c0528027005e00ac0148f591c72374c0d281f905523ba40d285c70756064a0d2c2a91dd21b247ba8003022207dc6988f450f8a3dec1d985cd04ca0bc40c982b500e2) (ReplayFast.packedGroup 6 0x18cc226862708ae3004020803f007a156c8b1875d187e14348bc809905562adc61b83b508262e4a280c9a113ce26842808c3b09ee45f2280c9a10a02051c8c18c2b004e04843ae8c3f00b2020c418882f203622e48b3828b18661b6c895516798621ac48b35183804e277a8b3d1630fb630c24efc05904120814089833f230e30ca4d0c501028e009c22684590612277c8c189a100b2459c3ae8c5b13e20cfc65c91878db645ea8b3c12d05b2009c053875d22ce33cc0268ca3049e21947fa80c2a2cf04b44f949a1804e26843ae8d0093430b64319862704120814276855b22ce461c089833f134233cc8b78cb2a2cf04b44f99166911b0ff444651878eba316a8c1c9df230614bc3ae8d0ea30718cc3138559025a0b6403e844d08b20c24759516f80ae1b448bd4eb382b229924efc147004e277c358918322de009c3588eb310ca3fd409682d905da001c063852f22f213c467f518393be1ac4759886907fa14040a380270412081427b82ed10a2016402b8c57230632d24efc2d9028e113422c83090c66081c313820913be461c811855b161e14248bc5187804e325402b812d230e462c3af81aea31713fc64c86af231329d44c78082a30f14c42978c9909fe06ba4efc5010516277c8c2c209040a460e19f811293bf04b416c807d028e009c62689df014e460c4188845018e14c427f8c98a307014c6d6c027010527ce2988dac93bf113422c83090c66189c2ac8153035e14bc532450188b2114c4ef8349028e11341848209040a14048b987530c66189c6218c2305b201042ad8cf70a6202545324501828e009c28089f30d621d743a9875f1a3e310c68984f722de34128b9c115021545961f190da93e71d4c65349df828e113422c83090a021d4c4ef41b180aa076c0d849dfa2c6329c6218027049e21a41fe89df0082012c6118c750c6618b43138631041208140f281ad13cb044c80e49df988618cc313855b19ee26862988b0e8a03113422c83090c66081c31382092046156c3a98cf7188614c416c8b0e828f081c10481470a02090c8c1802513e6268416c9172934311642298d2913be0d1465d83171341277e14587571a3914060a3844d08b20c241038453041214048b289df068a09144f28024a2e71d4c62149e5a2c626724efd163040e082410289e5230a277c6948ca5062e0c640188cbb18ba09140848025022a45ca4efc9e5041208140898207041245d41228025097e277a8c2c9e5041208146218319022630aa8b1d18522c631028b2c501028e113422c83090c66081c22986270412156c25f8025048a0d144f8917513ca46148b28c40a30b0b5416c8ca4a2eb45d418c8315197945d6319862d0c4e18c46278317203927c61048205022514060a3844d08b20c24319820708a6189c104820519a630d466a8c970a020b742ad84bf004a09141a28caf13ca0c840898c50828f113422c83090c66081c3138209040a051c6698c352306325c16e85010ab612fc012824513ba32bc8ba824f199a218436d8065117209bc187811313e203c46284501992e0b74103820913da14bc2988ccf199612fc01282450a01460e61a8cd30c66081c31382090486408c012855b199614c44dc518199660c5462a5165986630ac618831505ae2792151c0a10a21051e151844d08b20c248b28207041227cc16b82d91862090c012814722fb1d7c61e414785b2130461d8209040e0b5c6189023187230cc8be80650db6051c600917f805e45ea8bec69b0d2a11642298824a2f7082410281131fba0c3c08a8eba93e7113422c830913e527b6103820913da27bc0125179a2f214bc2958c38a2f330f42988cf093e7081c1048999133a00924efc20513e627bc4ef80f118aa14c46154147828e3f72151c2070412310415180250486329416a844d08b20c244cc450189fe1404158517589e613c415848cf81420ac2151c44d08b20c248b28cbb18821cec1048205097e130467a8d0300661b6c03282a3194a0b5435b87db22ea2182151ccbb0982340c03286db097e33d4019868d0412081413288cf1a3a0a8c610812d010620bc8bac8b92256448e137912318b9233e65d84c11a06019436d84bf19ea00cc5fd845903fa114c355917522f2230c46788a114ea3e9c84184e90c7e149c2ce8659114a236c2ba80e3062a0d0c4d0517980ca1b6c104820510ea3ef4137876118ba0c3c6888147021145d625f8cf50982340c3788cbb00ca00cc61082b5025a0eac1d6808318e634ac4188fed10d945961038209048a00948b28c4122ea3294143828b19ce34743e191779a6e1fe4698517585aa26728b9d1731a3a12fc67a86b700661304681829722de30828b9c96d0982340c490886901420ff4610917180b2020a8b2c6270c6612fc2ad916505ae27bc8b889e70c4e18cc25f855b05ae27bc8b88c390a56142461e51718d62130425f80310a6233bc3ae8cf3052e30548b7c05905d9459625f916505b227bc2988c990516459e3ae8cf2a2cb30c414589e78eba30fa4f2c2070412279c4f28024a2c70b5c61850598c9a11cc82c513d846244f28afc27308460ad28aec8971165456e1178a26838f070c0e38024a2af0b241a45153897e130c2a9514f8c7614da8a6c7910f2e1a8a8a5c4910cce072410d51478d261a1c3d05143892206e410b51418cce06ec10d42e78922))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8461e41898de2081c10491732046144431986270412081c8b990230aaa001c36191630052051c8b784c122fa1c04398818910623fb48b8876119e2346c43687e31a2d460e18789f0a2fb051c8bcc7610eae344a8b9c14722c645bc8b985c322f239343ab886907fa1d840c48d12a2f342140a351738052082410286cf00b23e4c72281af1db2158c6538c4d22f6044c19f8c948b871bc4319862d0c4e18c48078e450eae015c02980551a0a32d462b8c850b860f8c15b5171840e08241219023004a01246378fa718d506260148df510a2020c0eb805700aa062463c9185189545be09d812d187945b6090812d185545ae3ab8146a2c7051c8b18757184537ae3df8c248237029c08d856f1bd5458e0038c2922c630546008147215a1c043788209040a13d460b86cf0ff2309c8b5916d0226262460186e900be24cc2748c070ba2031a8b6d16d00ca017c605833f180545b61038205126613a460385d1039a457c0ea516b80661aac4648fed203629d472687bf0a46302461286c322d5458e0a3800708b2081c226820920460c0c3ab8c230e021b0439a8543215b1d8460d507b98521f8c3994cab8a860222630cc45195639143ab805700a634f4660918518c135166a286e90dca33026a2cd3d0dda32f26a1cc630ff231826a0c05909d133b63fc8cec9a771fe46144819903234ec6a087f91a85206635f88191a7a45b46a248198d7e1dc440c8d3f1986268638090768bcb342468588191a0d062610382050bd207320a3d07b0136051c668907b21b606240138c35000e303c2f29081134242b466350db8d561ab4665804d192d42b6418901b1fda009c86d8cd9224642b46659163009231a44368cd70ee20eb43d05163804e325c0278d6504a142b6013804d0096325c634825107160e648568cd6a247406c7f680270b5a2284665804d192e448c12850db90623fb401387bf19ae337486d85ad0b8a228466550db8fc611642268e470e72402612f8302934320c480d8fed004e268466586ab114216b480487c319b140263e28cd7103233724d0c04d0096325c82d8c688bcb081c102805900ae01546668caf18fa17a40ea83f307c633643e18cc6831341ec01380110026051c61a80070412081435286c10d861afc6658c9719ae436c607804f0bca16b40c488a1118a20e44118edb198e04ac041805700aa26822f2cc0f192e081415b82b103f240240c98c7d0716094443483fd0bc9436e66b8c971996113431384570c6200f463485cf077a16cc1cc8b34a0f7081c104916f004a1a34104820722de00942608ccd21b6051c66884fd1996142c60780590d5630d4019907b0b5a2284462883904120814428808322e6314283dd0db028e334400384fd19960824103916f004a42ec61a916319ae1304666850b181e016401982070256020c4188fed10da1f14634907b198d45be86d8147048609148b3c50b0561458e3cd91598fc6337285dc20704121a7c85d51238b8e1714634839919ad436e00381470412081c86d80250d1e1a74226845904860c0c8918243048a141415851238c66189c7bc50db828e3344003863308b2113431384bf09821a3434d85550a221cd43988cdd06061f8c66b829f0f8a331a0a3cc350c66081c3138209028e436c01284bf1996142466785550a5a143c607812f02b225da86dc509089a116412183030d3a001c35c86330c4e140c7bcc5550e691d1e10382090e8d268663e9009195d051e2818007186a11642268147007a012460783031342143466a49a18d7218cc31387010e6a14242aa41478a06001c35c81470e0214242878793009e219612b8734828f30d466a8147007e303c286c509199e3b6427c8ccc828f140c287804e818f081c2298457040a07340ea81f507ed001e0a382ab19a630d42868ccb009a325c16e8041181e009c127886510d23fd41fe84fd199e14bc09780c7000e020a03fc86300fd14361558c3519a6051c35785310a1a0b7464b802714ea22f446288b910720124634803f181e081c1028df503ae076c0f48c7d198e436c0e68287078217a46578c9f199914363138633098e156c1558c3519a614c4226845906122c3a155c147089a116418486330c4e0aac620850d0ab633d44d08c21007e458c04b89e70a1634424f3c1350a5a29924d0c2ab028e14346208027134234744f38eb39d661d5c6944eb393e20cfc8b78cba93cf0aac0a3850d19ea009c62086270c66156c4d08d1d00fa317442888311fda3e9c6888f791a6d268667a89a1194a279c41788b922b213e46818eb30412081436d89472245456602b8eb3851632ea4f3c12d0106016427c8d02934304b4119886907fa279c68e89a122e2340a4f3c23310d20ff4096885101061d5c62e80571a5227c419f8cba934308cc43488c31dba13dc688450d9882009c02680410096458c6528c2118e604b428689a11916279c68e892110c222e46fa8207040a075c0f490db039a339c1e085e907c6340c64f8cba93cf009c27c8d0300b245624d0c05503b601fa286cc411062406c72685031a391406053811b018d0aae22684590612051c28082ab05b218cc313850d1342156460d852f026a3aca4d0c501089a1164184814705560b6431986271342131c298855b161d268622684590612051c280850d09fa3052286c2ab05b204c404a8a3e8557) (ReplayFast.packedGroup 6 0x18cc22c844d0c4e00a4280824b20fa0c0c422855519de458476c8cf6908b45ac280844d08b2092c1818b0f097e113422c824b0606051c044916f040e082426c802502b225aa280c1470112030c0968865000e18cc22c844d0c5a189c31885010606403c02c802922de3b640418ca7105e458451c8793230645b2280d16b0052051c044916f000e030c09688650c66081c313820920461554517828b054232d46708057010620c44178833108a22e444585011f522802517c0890052051c8b78059145e016431980890c4e082410390230aaa45ac014814722de030c0968865000e32c40418ed9106220cc422888b0a0228061458243040e08244f287010dba45843a6825704aa0c3c0128a0108220d7a658c0291961279631984590c5a114c3138631041208141a289e49963016414582a11962379436d917b18a545b602c918aa2d745ac4178a39117220c40a382d5059e00a4044916f000e030c096886522da45cc76c917d194e45843c99183231732546f286db22f631328c1c4bf040e082412284d9004945f676c8fed059e00a431982070c5a189c3188209204615548b08cf714ea19f47c98563203a45ec1458cbca2e70b541678633040e189c1048c9b204615548b08d051f5245c61458cb4a2db051c04480c3025a45b4432516b828e0b5404480c3025a21948b5916d80b2015c65a828b193545ae0a38029011245bc0414865840e082461f886505aa45aa432cc3f183e343c680916f040e0824432916b9946408c288486590ca01640148209040a3b6404182ed1a3e20c433e88450a02316c8bd8113067e32e2432c0590052081c104852d19e6408c65182ed0cfa15fc7c9412d8112030c0a384f91a1e04b43ac8d1e825b051c04480c309f2343c61f8209040e13040968245004a009c00386330c4e45ac2aa8cf320fa328c38086c310c945ae00387010412081c260812d048a009422c844d0d82408c18184d90e69458e3ac8c22a273012c637412d89f204b2692c0291a4a32dc6598c9520fb08cc7f08edc9a4b00a402b8083106220bc80d88b91f52329c1198cf6825b02240618147040e082461f8c1f1a1e32e483e8057025a00a42968083106220bc7f688b914ea19f44a3826f2306316a4f8c057111b3a4c7d4408989ea030c2848147187e0224003845908a634044f8830f068a0d2427e82451a02307c02c812d0052081c1048cf318c2020c4188fed203608cc65186c31a4a0a1c67281eb093e223416787370e6a1f8c34d8d21004a21b40248c70a11f081c02483ab03f2063a4f8c0c30a12022468f8c3f028e046c4f88c5aa0fb33cc81182b0a0af1b7c4045007986632f465a811b189d37d61a289f094d700a40178c38911b04b46fa888d06bd298e535835506a6298a77dd0070e6529ae52f835914d534fe3698f9299531adc1764c618b2a3f72044c5090111170e01680291861022600385c31952030c0a38c3f183e33cc014812d0112328c11986b710d20ff4176885100ae316c8c28cb88113307c04486cb0dce1ba477d8cb9010620bc8bd8d1681131c04361808918c234fc029918518b534fe36180890a461c043998ca919e618b42298083106220bc7f68a3914ea19f43598d210fc613d46808d410ba21d3440282732031345e45c894718b51e8e84787f28b87001c061814708b2113418185c30a1230fc167812d005213d468080591a2e1b2c3a386e50dd201246918cb918e21e8c0418c89105e031c51c85d11a81345e27a8d01025a00a43808cad1a461b5c02c8207040a020c41788331472222c3a689331a820c3c64485d106be07340fa849f19c932b63fc8d2498c311642298209040a16543a6810b0685170e0618509183d0bd669d8c2683131d5c67b40c3828e081c10491630312170c8118c61005204b40618cad17e61b3c02c8f93010620c44178fed1472350417a8757029e33dc3558a750a46415c69f42f58cb215ec0fe80e30eae2ff467b86ab114229d42ce852705e932b627a81889957044c0a74bf38eae3412061c1890412081c2e19023018603bc8b1814718c204b401480070d862fcc27a8cab0d961ba465a805722f6020c62b882f1172253a655c6ab0e0200a43a687f91a1232ac4188fed14ea148c3df87310fc6341a655c02910a2020c62b8057067e32d25f9c4f51a152fbe291913881df13d467740c3a2c6051c0c485c318c204b40148209040e408c3678059010620bc51c8d410ba2030c103820519fa1fe467d87c31266337c83e8c828187458c0a381890b86318409680290d9e3e4c02c8083105e28e46a08659106221147f680070e021cec361857b0d56228453a863f0b3a148c2938735059e2fcc07780a7018503be0fe857517de03ba5f9c73b03fa082410280e3022645ec2ba833f11b62fcc4524c618412081c8118147000e1c3c61c802f22d6310c27a8d1718c230ec3678059145e3502630c02f0af613d468b8c611875170e0c4857b028e458c003870f08b2113418187570b8630c4621802d09ea30ec36780591a2e020c4178a391a82318461c8ca98d8232aa630c0590d9e2fb40fe8f930106196441889df1fda30ac2b4893e8b87051c3ab844d08b20c0c0c49163000e00a409684f50b8601647228083194e32b44188fed09fa326435588a10b5a391c3fc8ca90f7e318268bc1151fba45b20c4c1470312)) (q (ReplayFast.packedGroup 6 0x309a14bcc0300e2303c60f807300de0ad414b8101053e1d5c69d8c22853f301c6058c170c5a114c22b8631184e0ffc2f885d5079e2ec214bcc0300e2302c0288073182e1b6c137875d184221bc80d8e4d18121b0c0378c0700160a5c167826508520eac60281d9144d0a5e6018071181601440398c170db609bc438888b040a0d7c51f8255147a10041108229144e29442118a430bf629141bc8859149d04960448125182e01dc6038c0f00f2302c18a845301c611641a1829e84f31b9c4c4412581c6030c0448205052e01d46038279024a306c0a9856314b629f40d5819d151217f451b4125852e303c1ca831918461ba41878c01018613f40928c1492d7142415b439581120a5c13a8089052e01d4603829f81c6030c102814f041a295214bc0e3181e11642298c0b06860c54061814f148104964c489f31841030e04480c3186a04ac08c8c0f00ce3142061c137026204946008067185502262268453040a0224051829701860a7c255909881870a5c04480a3040a426404480c3052e028c10283950b2640f21cac007089a114c25884590606203439b42978112028404d820704120a5c4b28024852f02240508968828f44fc54140c38112030c1228041052e001c4b587010c66189c2aa814708b2081c226820905260a24181896f072a00943468734872b06bc671844d08ae00f463783b5072a2c2214bc08901860914020814713be0a5c144876119e6328c4ffc52d00660b544fdc6b713db1f6c7f08a7493bf02240618147052e27fa4b5c14712d6277c61f89e78eae310a4efc1470112030c4b582891402277c31981470112030c3138245008215544b5844d08b20a241818a0113da04d400389fb012a279c53349ed848a081c10484c113d9280668987571a1d279e50089e713fb33bc2b08cf693f7081c10480250d1a1a6c39a49df85aa1d64653496f987a0b540d7496b81860a5c044486582f244ea061c865018504b6319862d0c4e18c461d82d5201d030e226845913be0c0c0618089028e001c229834312de04b48ba8db705ee0b544fd8e4d10d2230c4b58fa7230125ae09a8041014225aa4fdcc5b062a32e217bcc95062a3132096c45308b20d0c4cf80c305ee022431982070c4e08240208555025a27b604d80248083081c10484bf008200924b7c45308b20d0c17b80c30112051c61d8c33185604a418a84c1040e082404d896f00490bde0618089028e11641038453041227ec432834305ee30cc61581290ac60c544fe8a6f012a009217bc45308b221941a1863313f611344ef8303018602240a3862714be155450f852d13da0bdc16a89e7812e279a17bc135192a0bdc62686db0ac6029c18a915093db081c104802513da28bc5084a5f88a611641a18135040e08240208747004a1a744b7874d22e928be16a8563189925be050896e943f326462a8cb305aa158c18a8b8e942f11642298df493ff1d8461f49fb889a11644ef8303000e18cc31384bf0d1a1a6c7bc49df818602240a380070c66116410384530c4e08241219023007e15543a38025025a21941a189df13f626248ba49fb93f627fc296856318a9277e6198c2b12e3158c18a89fe90cb0224280c0a11fb9093624f89b4825b130461d8cef0a5a26e2061cc3d028e04c406180a10111030e7ee8cb7187a02240a38459040e113422982090686316418a897112de009401f8303035e0b5452f4089828e11642298209040a02240968501183633fc8b78a171a26030c1a28cb702260c5c0a98c590ade29ba061c0890a02306c0968cff00b2277c0a3916f187a030c43282070412091450f81af052a338c1268025097e32a4678424d80b20b5404182ed10621adc80d8cf1049a44e250fc1470112030c096828b10c9285e0038701028e030c044812d10ca1b743a68501183633fc02c89df08b2114c50b8343230e32da50bc007028e030c044812d10ca11642268a1705160c0a50bd16123061e4a365ccef00b215842b18cf718aa1c0436e874d067e461c65945018a02285c4ef857f0d9528065008c3a93bf081c10485c3204629aa365ca17025a287c61d8147011245bc2808523000e030c43286b9089a189c7c986cb0da61b6c36b8c431866311438089df048a1fe4398815312f6066250fc1470186022409688650a0214b45178523000e1ae40a38459040e113410487590b1233dc67e870122c21cc4181880b0486287c8094a2f942e00a40a3808922de140429180c3025a21940038459040e11341049023060645843ac8ca71a0a01647c9867d05d9285e2808523028e030c044812d10ca001c22c8207089a0824600852d182a408c181916122c5140600381470186022409688650c66081c31382090a0228bc60490230aaa458c36e82430d7232c4380873108ae18c42c18c290fc61fe4405877d142e1a8a658d1610412081c1218a13202528be2808a2e986310a41564a2f828e458c226845904960c0c0a3800701860224096886522c2140c3c9484598521f8c6124501828e02248b780c3025a21942808845187528062b08c42908b01640a3820704122114618902314d630e404188311fda29d43ac867d18863e4c2b189df1855211602c8007028e1164226824b005a0c0c0418831105e3fb451c8ee318721d646219161230630cc6f286db22f630aa280c147018602240968865000e) (q (ReplayFast.packedGroup 6 0x2fec0fe8c21005a048c0298235041e32ec041831b09e2347211acc211a0603dc62e8563046a048c0458ca5005a3e4c36786db1a3a0a4465d423581ee022c0038c410af61164226830502ae05fa107c2070412091403c802481eb022c6528cf50d6e00e425b857b0c4e18cc2a980f718ba08ec0038c4117f607f41048289022a0a3461080530106093c4188833059e3fb480d885f01be3b8c4508251008614a4292846518e616bc1c8817902ea206c0548157069a03d4172820f10f208d433688a8851b116422682090076052c18280de851315ec31386330aa633d407b8c5d011632940038c4102fe4254167803b1842048c029824f8d6e00e483687da81ef093c0038c4101ee334c0a08fdd00e232ec07b8cd3000e31040a0820505120cd408742899a061b6c03280f719a6001c6208141040a34a42b08ec3021d093e0038c410af603dc669814102fe0824102807306c2042207bc0f700e6022c6528007188215ec22c844d069a0c140bf813f184200b427c8eb31a3903de0458ca5000e31042bd8459089a0d34182817f027e308408a80f7040e0824681824f197609140388025008e010c67a851118e61adc0d2829519cd093e0038c410af61164045844d069a0c140bf813f1842329401686330c4e082403286db22f6002c06f824f0aa505fe31986270412037406b80470aa503de31382090026454c06f408b800e31042bd8633040e189c1048243008a03dc65d808b2046009467a85530982425468180650db605fc09f917f184105fe0038c41041201142bd86270c66081c04590230aa6037c1788cd3048600942608d0301ee32ec22c845318ba0d0c4b8408b81ee32ec0bf8d030116322c0378069051a31746108cd31bca048c4688839053200040f58ce6811705fc68180f71976001c620845908a6066c0458c5d00f6158c2ac8cd3068604a41448a768ab3011410482f10296035a045c00718820114104808b19a6050417880d68117022c127c5030ec23472045c17f00a203dc0038c41008a15ec31986270412154c84a80df022a0bc4669828d0116308412782a10a210a360bf8d0301ee32ec03780f918b90a26071808d00f505fe02880f71976001c62080450af618cc313820900da01cc03b8c2118ba322c091817f19ea154c01780df05e2334c18a87610106347441788b904da0f141508ce682ff01dc039806d1842014462e8123191603dc65d84f11a3a1b448398ce705321d8466940f781ee0144038806b00f201d462e8c211a06322c2b18123050e0a2c6738d1d03c61b3c84640f7800e310402282430af6081c1049023004a1304144828b0a21001e05d80f718ba001c2f48cba800f15941468c21025e03dc62e80bb02fe34742ac829d000d156602b826700e601bc150824e82ff0a34610812f0052015c041882f147222e4418901f1fda099c2b280f718ba15ec319862701761564103844d041208143688fa7066633d48118e3f00e601bc2d68d031916093c274908f0b8a180c0d581a1034e31cc69587f715621e1c0bf4565851a3084014812f01ee2fec0fe8ca50aca34743408cbb00ae1d540418e4509d51a0607b8c5d017617a60388007065e27ca2b2cca50aca140c67a4565851a3084014812f20fa3b7466988c5052220e465d805701050a3607b8c5d0176082410280670d02001a07bc57b0c66189c05d8559040e082408e80f718420a342b18d03098201b42798cf50a5a026c01280a112e90a3607b8c21023a0a340468a4a851b03dc610857b0c66189c05d8559051a33d42968b56851b26f402040f7823a038c2bd80bb00fa03dc146808902a601e45088d02851b0a3467380f70052081c142829110a2329468e88310d5a3fb480d82511dba3b6c82d838b19ea34ac639804b217d0a3614680f790a241c4053811d00a632ec07b8d290aca322c0148851106220bc7f68a3901e6379418a8d0319a617a48698d1d0d060a7465246839dba13c467a45e9879e45da2b2ccbb0052014c4288831105e3fb451c8de51a0617a445c8333078215922f4c67d0da234742788fd919e915964178a39040e08146f28d0300ee17a40ea40f786421b542b280f681e708f442488b904de09b407986830346002250fc31514d928462b18a4a9403002c08949f38412081417ac0710225051e10282f5040a051a4efcccf1a263ea465b496f999e1584666487d863215942b18d0490e321f445a47a38aca310a373c4530c5a201a18cc6330c5a189c3188c59203a158462b42f5947a08a45284297840e4432127ccbb1916340c67386db20e504960448125180601c4605806f180e0a5c12782a118260f146008c0f0632308416c844d08b20c2422b845307ea030c530810117120d542558b98849f02240928c0300e20c646108c010dce01cc60b8c0b00de301c604824f10c222e464f83cf05e91b9e607875318450c6614b8c0f0632308c3ac850918350c6638082970dba1ae40448125180601bc6038071181601cc60b80c30032006c22c844d0c4e0c6415083030e6624d461383958ff2066218cc7010dba1d340378c0700e2302c60983c508ae114c1fa810114890a7e00d80190e021a8c005844d0c4e115c318873304ca45343d142978112049460180711816303c0618c01052e0c5c611830f183e01bc6038073053e1d74610429f982e1c0449a874d0dca) (ReplayFast.packedGroup 6 0xe5663e893319b109f6044806f00e20144187827d1a0232d41ca8fb684fb022402880c304fa30fc65c80290db63aea13ec08900a2030c13e83951f6e13ce3b08cae872b022402880c310ea0ff40418001005213ca13ecc3d196e00a47498fb6823730bc6198935188901ee2b2807b02363402096c3950c5a114c22b86310efa1f8c402411b98ae333461d800710a220bc45c8fbd196a02242e18bf280f7001c09686c30aca022402880c302361b3c03d807504fa00a40418f93106220bc7f68a390d9a3144294875718bd14a603a8c4b18a21cec3b085288d9b022403a80070ac615bc2948c8d0b871c043748aee8a53014449985290b86344c68c87f91a35170e27e8cf70ad333ec3fc8cfc8a53099c00d86ab14ea228429185ad0ad20a1c294456d8ff21c040cc87308ad3001c3e288188a5333a46768cea84fb1b3c0fe8bed185614a4418882f1fda28e484184e90ad215b42b18c3d09fa29ac49f8c3880f701ec5358029186a30ac61980f909fa30f203dc07d011201ec3678051018618cc31686270c620814041882f117228e427485d104fa31446278fa9193e40741e081cf1a86020c41788b9211607d4629427d8d9e022402880c3010620bc51c84e90ba222e44188fed08a611641a1807d00f6001c1028ca104fa33546578701193e0f0401f81cf19b2422c0fa8cc684fb1b3c7c98563000e18b42298fbd200e32dc380874d007e351440287bf197e1f8c27e87311966148c2a5411b811201440618cd1187e316c0148083105e22e408d8c8900ea32e436d89468237334462d8c3f0112046c68f80c300a200a4041882f147224cc6568d22825b159404480510186116422985c3010620c480d812d04fa09d41a1412d9a0233340968921193509f6044807d056209f406180510b861594041882f14721b343e186810cda39144f347c39312001a366c08900fa0ac413e8075018601442e18007010620bc51c8831203600646688ca3187e316c644823305da046c4998cf30d6a347c6918683a1923482340cc4d1942329a336cccd18a2334466a86cd0bd315bc7c943218daa3ea4137832118a11596229808900e6116403c834300ee0144061800704f2159466a8caf18a23afc61a45658aca317c3ab8c5a8acb14a441788b90ab2253c7708d1e8ab332e418ac757197903ce62c8c87187a32dc2948029014e0c540794529800221442794527a00e32ba292c0470a9e037a283c7e318510cc63748331131113ce0ef8c2e85e31ba44c442ab823e04ac615414b8c06052a144c289051b26d411489d484db08141364289840a265a136c997044a26d211ac205227a051a0edc549212906b609f8145011105fe84c8a2682eb1ae439a414b840a40f45134117889a189c39b87350d7e1fca045c20704121a6c34e8024807f1b943a64007800e344411a814b19ea00fc65286b7007208ec25b80071a222fec0fe808b1a06016408b811502fe20c44178fed203628e44508a750c7e142468e86cf1f2613a412782510cb214542ce878911523fdc47380bd0b6e05d440d417f822e04540458d0300b2052c67a803f194a00e404141178116340c02c814b19ea00fc6528039040a045c0428083123e001c68886791a6d045e01f8ca5000e34440a58cf50d6e00e4226862710623fb480d88a114ea09442d6852307161e24695859b0e7219e43fa408b800e13d4688403f800e34440d6817f009231cc01f8c21004e052c67a80071a2201642848d1d0d56045c43688a11a5616b4363808b105e28e40ed89331a621dc412d87a083b72fec0fe817f009231cc0a58cf5000e34442848d1d0d56009c08b88a10b5e29d431f80451882149c01f8c210d9e022c4178a391a8201648418659114a23bc2e8800b040e081464585db039a07d43e18ce68117022c0bf803f184201646d64117800e34442848d1d01161b3c0bf803f184201640248c73004e002c1038205117a231451c88391a82174404081d703b60734645408b82fe00fc610800b008a310408a8117011505fe0038d1102fe142468e417f800e34440bf82358a1630820bfc0071a2205fc0d6c4f51a0505fe02c86cf029633d401786ab000e2fec0fe817f017606b408b88511f2620c4417856d0ad215bc7f688b9147234a44508a751a8218fc2ce88a9124a08d465d826d069a0aac03a8d3719161fe4499800284db001c3b34235928e1d9a0d6c0bb029601643678cf5005e12dc0038d1117f607f462e81ad022a05240418f930112334c418882f00de01c445c8a39191632ec6a0875721a6174c32c81a70a8d06b602c814b19ea00bc0d6882f210106b602c820511723f740878071061e09bc65d417f80b2052c67a802f000e34441048205188205fc62e814301b23184291807114ea043c65d88bd01ef0c3c07b417f9882052c67a800717f607f4104817f022a048406b82f119a505fe02c802f01063e4c418882f0ada15a47f68a391fee35020a5c00709fa344207bc8b904dd03ce079882e81eb0c540f183c5035a41c4136408b9fba3172020c1151f25001e11a80f5000e0244020400781ee31741448d030ac6017c11a80f50a0e3474367908311a2214c0038c410116052c102824512f2278c65d80e704dd022e2bd8235000e31040458459089a0c14050817e851303d42798235800e310407a8047097e03dc62e808b194a)))) (q (q (ReplayFast.packedGroup 6 0x1b348ba856500a6156409080828ab320bc45c8fb70ab11b3607185658eae15922b3c11701ee01ec2b386cd022a01e47ee811f18a11b36428807902421b32428c079230a13d466788498242316240ccc69024231222b3c07b01ee13041078043022e159c27a8c6e8acf03dc260820f00f6011403c811700fa001c2b388311fda406c4248819230a13d40d790cf1241206640c84f5199d20663ab84f51a251b3636685650eae3142366c0e30aca1d5c1778cce8acf079400045658c6618b43138631203a0bbc68941178ec2045a279c17904a1045e27990db00f6011464b80471996045c0058565008631a400381e5000220c47f6901b224621b41288cd70716456439c4565840a045409d85478246424c628452982464052279c07b022e14a42b280f70982083c2a384f28acb001c10481150276035c2b38fe10d9913ce27980828a8f001c4188fed0ec21b32279c05709e514a607b84c1041e01ec03e80070412037c17f82b0822f03dc260807b00fa001c013802f005a00ac10784ef0223326463586c305fe09941d582b481ef01ec03e800701ee1c0408b8111004e00bc016802b0a5215ec2a3854f0a21151e10480df05fe326463386c10b8e136a294c07d000e08242e180df05fe2064002411180fa001c10481110ec214a408a80d903b6035c42482cf05fe23142b280048a531d8408880070a8e016404188311fda14a4424c5230a96170a294c059010620c480d8fed000e02ec10480df059e0bfc4908529035e206627e8c988a8f001c1048cff0a92076c0a180df18ae0b3c17f80531936020c43189208223001c380800b1032151c29180d102223fb42a587610b8520660228047001602ec319862d0c4e18c416780cf02223fb480d8921201e326409b852882232064418811090330824102805900ae014c65a8c57067e04222a3c0450086011c05d820501ba04542a388310106000402c805700aa075c6778c6d193632d464286ab034a45946704547800e406c2a38c6b19321ab4128873507321afc67c45479fda001c2948c6d10da341c35f87348a531aac25b81fd00b21b3c0418f93105e28e4274866d0fa61f545f8823b102d045e0038209199a01642a38529010620c47f6901b0ace1b3406f80470086436c6658c69114221b42d68cd71c8e045a366c5230a9e152c6654567800e0b3c17f8921192d14a610485288a8f01640038209022a151c013802f01b2153c6654547822a001c104854701b2035c291854f059e0bfc665854b192e23142b2c8231241151e08a86cf17ea02ec0fe8047008a436c6658c970a8e0374167892110c221a451c88c3210613a453a85150cb2160449f4547808e332c86d86cf000e148c2a48a75199e22f451c8587210503de03d800701ee04542a38ccd19aa01642b380270ac9159e66a81db0eaa333a2b2c6cf17ea02ec00381fd008e01146658c970eaa333c2a480dd059e248443088691472230c84184e90ad6159c49f4547822a001c319862d0c4e18c4090813b0eae407468981db00163f7207bc07b01ee15945f980bb000e07f410480590d9e3e4c0418831105e3fb480d8a3909d21d5c5fe86cd0cda33dc2a3854f12421f0e16780de8cdb196435587610cda29d2366cbfd0cb202ec0fe8047008a33dc65386ab1dc61d84336c5151fed170e2a4854f19e115960038027005e00b43ab854687fb18cc31686270c62082480783fd19dd151e1048cf707fa329a07bc0f700f6001c1048ccd19aa1b3c08d866d0a53009c294411b999a0914038811b1f2625bc177c1431fb9046e1038209004e00bc01284bf199503de03d800708b2114c104834501ee015c368811b199a33547468c5104fa0bbc7c98529805e00b46658c9707fb153c18ac2ff01bd0bbe102896f0286043a13ec0570016009c8bd411b81ee015c03d80bb03fa1d5c5fe811b0016009c0228083194e0c6c4f2411b8eae2ff402b80bb000e07f410491790a92076c06f814305fe317c653802d0636020a07bc315195d01ee044807b00e203dc08d8559195d046e044807b00e203dc2b2811b04fa00a44f38c3484fb1b4404480510186020c41788b91f6e09f418b8ccd0e8a3e4a13ec08900a21b440618083105e22e41998a39106211642298071068a01bc071807d03fa08146828c8d17fa12e47c984e90cb2174c0d3810f02b215ec27e854719ed046e04480510186334461f8cb91a3e00a444640f780f6001c380808900de01c42b28051018603dc08d8c3b196a32140148083105e22e47db90eb061e00fc684411b81860224028856500f601c403780070e0209f407b82ef02361fe462342ef8d9e001c38080e30c5a114c102802901063e4c418882f117228e41fe8c7d18f239147db8c77061e043c01f8c91100a1efc8458c8f190216543f183ad05dd0ff636784e90cb212e42bd80070e021cec0fe89330ba60a5c7db8c9f061e069c01f8bff0a8e13f467d429799821fe466140f79a0230fc65c8c8900521b6c49a80831a4620bc07b803e84fb001c380808900f601bc038856504fa0a5c6808cb9191224d401f8d22852f0224028800b018614a443a83fd0106000453580290056075c14b8c2c8a53159403d827d000e1c04044806f00e200fc2948cb5190a43ac6844529811201ec037807100a2030c08d8029010620bc51c83950ec232dc64389351a31) (q (ReplayFast.packedGroup 6 0x48406381890cfa1b4c62182ed05161a020c4c6330c5a189c3188f93031240742b185091a2506262b0856f0a123162090c08900e2081422c8453068a043c03e850902b1046e36986db1979031e26e852722ea02aa045c0070412036406b8523059e0bfc4fd8c9680830484667808500f6333403c8503199600bc02086df03d21d1a020c18900f2140c665802f024201ec666845908a60814063808b023631440388caf0db609f466a834512de0104087427d8032006c00386b9089a189c38087f90d4606643b887310e66335c29182cf05fe1acc4f68c968237006400d802f0242333c003807b199a016403c86b9089a189c091856301063e4c418867d0da63fb453a8cd50a4615b2045c079018e06242818ccb005e0484667808500f6333402c845908a642ec045827d010620bc45c8a3911d632bc08d8c511942158c66a84e50e9a174416887bc823701ec666812104fa461466a86d3023509f66678205022a151a063c0790a06332c0178121199e01ec6668cd90dae07a40638cd512de3e4c08a8528818f01ec6668059000e048466780790a06332c01781e9018e336436b81890e0209f47c985630e9a0cfc628427d840a04540918c51067e42ca063ccd90dae081c1028caf126a31f406385d10bfa13a40e588d10782214c64f41e999b207a40918c5100e201bc657893518f907a666c86d700b2020c7c9882f0ac628e4628806f0729062603c8503199600bc0908ccf000e01ec66680590d7218cc22c844d0c4e02240618c350aaa006c00c80830a1a14b4418882f19aa3fb445c87010dba458453a86a306061acc150828b19ae331c657877121163362090c50900f1045e29187c2810b021408b807b1999045e0058089008602146348045192e011c66580270022004c00380790d7201643418cc7052a09f46578cd5142e3a346284085801602240228043008e009c03c807b0312045c1d682950ace016417b85e903d204840428683105e28e4340412199ee315409089448bd3002c0448043004e31d440c8c490da617a217bcce918a61b4c17b468381ee07a487188688acf33bc6368c9b18ae338435b812103491596418882f203628e4841867d0da61f6c65343ad80f2062408b800b0112010c10482050a123f7408980cf01a20eb22acc5611a7d0eb637180070d721cd439b869904e60a5422690f9040e08141d681d7039631921d6c62d08a6202488c87bd0bfa2a8454b8205063708a4546411780f20624371800b0112004c00386b90e02045c83b4189831201ec00580890022004c00380790d7209f40058cb5004e32f450b86d3189e0bde09085e8831301ec00580890022004c00380790d7214240c4827d8e021b74351811784fa045a177c6db1da509f63808011002604b622686270259062613380270016285c09b8c5718b237b462f413780ae099c0908083105e22e451c8fa913be379468241178e62035439941118d6e069207bc6b71d6103be5218179144d01ee27c807980f603bc66880f719e600bc03c8cb90312340408881370db6015c041827d1a2e20ba088c0ef00f232e402b807b19a203dc679802f00fa001c08881170106328c41886c305fe09947f682b507560eb4638886d1a41062607780791972015c03d8cd101ee33cc01780070412062400580730222045c62d8083194620c441782ff1fda22e406f912b04f3148c81b4189898203bc03d8207041206246518243008a00920c4c07900fa092c158407981de01ec66880f719e6081413c84c1041e01e4021804518e2328c35b82f7034a0bbc672805503110bde08a81211fba316a177c0ef00f6334407b8cf304f21304107804519461adc0218c71005e001c041824f10620b3c7f6901b14ea228443682510a4616b4690838b206109e607b807d000e0824680827919460bfc02280df0a92144213cc05901ee33cc08b804318e204dc35b8059005e001c1028083034a20c44178ce51fda406c51c88a110da09442d68d2107161afc3d087711a4624cc0c4cc8903ea459208bc0f719e61adc017800704120444041824f10620b3c7f6904901bd044608a813b03b6343a07bc007040e082425f86c1008e153c26d80df212a0b3c17f8115194600b407b8cb9048a083c0128d0100a201c403a808318b63224418882f203628e43ed8ca112661ad468f8d231a8a1a0a07bc02d022a015c041883120361f6c35a85c51a4103be03d807d000e082407b84c1022e03bc013802f005a00ac10785c30222037c27682ff000903be08b80f700f6001c13c82f703120bbc26084dd041e011c0778cf0831301ec07b827909820c6c10780470312332a18dc07b01ee045c13c82f7063613b46898757199d0c6e6658cb30d9a015c6658c550242020c66591750ab10bde00385c3017607f4104800b00a201e403980df212a214417f811509da32640418bf719660c6c62a4279822e03dc03d800708b2114c10485670aca002c0288073068621442a4827903b6037c08a82cf05fe020c1278c9705ee1562428cccf10ea32da2b2c567022e03dc03d80070aca0bbe1778cb700ae2142177c45908a609e4177834290a31b444284875a1ae3162428c00708b2114c13c917b068515962b3811701ee130403d807d0aca32bc667805710a201141584851800e1524103820903b6009406f811504860b3c1278c968acb) (ReplayFast.packedGroup 6 0x30240208e9110d216cc4618c250d7e30a43f18078805700142878503182a305c6078509000e1ae40288c0b00561c0436e807b0542302401c808510c222f40208bef1dc5021636d80651172378a03dc6dd000e1c04002850f0a06305460781250d72081c22684530412304c042807b04860bfc022829f004a12ac1264085824a1ae415682ff20f50146002850f0a12306c60780511a76458a03dcc13181200e435b8207089a115c1db8c251db621a446188a110da16b48538c0480a30a5428780050a063054003828b18121ae4609805118521f8c03c88c51046010407b82cf180a1724723407980721adc77188a10a4616b487b40519826309c3e08c24808300e435b87da8057305c60d8c231bda302a002c079005613dc0038079010a00ac06384ff000a010435c8cef00f60224061801b003201440418831105e3fb445c80f300e232d47d48d050e021b74351874d03120c3c398827904dd03ce31680050c4e18cc318800700f2021401584ff19de01ec61d8041018e030c0448051010620c480d8233201e20bc45c81211a0a0c848b8407b800e08242a481db0286037c08a8c5705fe014c08b8c9a80570014020807b19fe00ac03d8005000e01e407980f50516326c37182450082021435c8701023633bc25f854f0d4604b4398411b848a33fc09d8207089a114c10486b7022e014402a8025190a0a542558ce1093e07ac0d2898b03e231b207ac041000a01ec67f813b01e602140038079041232d402b80f504960bfc1fe82a101be00bc6708523010620c44178fed1172133c53a908b0b5a1acc2f240f580f6001465a8057008233fc09d80f3010a326c08b80f519dd045e016808310623fb4104824f022e3b8a07ac50300f103ce0028041010a001c03c807d08b2114c04480c3003603cc09b811b041e01cc27880f50686054c83c916122ea349453787a31855046e0428041000a022406180f3026e014400c801b000e01e435c807d187600a4041882f1172069c0388cb51f52341438086dd0235069e061845908a6315c0a981211a0a21f41a48de081eb021402080050112030c079813700a2006c03c807d08b2114c107807700e613c41a1815314d6020c41882a1034e30cc6178c2b01ea30da0d3c45708a60fd410281a7196631e462784b70a5a029c4b98a590a8a29ea0d3c237034e320c0ea8c4a846f337c62981d58a5a287a0d3c45308ae10041e280f507ea31542968a7a81e7014400d8cff041e01dc03980f2826f1e4c0448051018600140208079000e13c461d8029010620bc45c802b024201c40378cb5190a342c3fc87b11a1100ae3ac8d04800b01e4002802b0a0629aa015c079000a00b4017802b0a06326208dc73103121a8a015c00700f20214002802b005e016402082070412090c17f828b0542037c06b854f0b8604546358cb319be1b6c07c907318aa320c037802503d607c44c240c7805a00bc10484ff14d632642a48314800b01640428079000e08240638005023613fc2a481db0286037c08a82cf05fe020c4178a390d02093c62a8ca119ed046e00280c700b21374020808500f2046c1458137052e020c4178a390d02069c18c887d1942344a0d3c059010620c47f6800704123e4c2b286d3059e037c291854f1dc633da09bc28b048a02ec02c82070412081403890bb212600940898115097e020c4178a3903aa069c7c984e50da6174409b41d580b2020c4178a3910623fb40fe8d1317f233c40d786d31dc61adc7c984e90a2a15ac7fb41a780b20454041882f147220c47f68209040e091401284bf217613742b089fd026e17442fa85fd0bf213a40c8867d18ea29d40f2857d131904de1038205026e34f44998c8d04e6075209bc6e304e61ef208dc0bb00b212e422c81fd08a608141a2811b026e038c50b810f00de04540418f93106220bc41988b91472217c4ef84e90ac2157c5fe8cbd191a08f40558c9f03be174c18983110796069c0d58237103504de08d84dd052e3e4c18c887d026e32da002c0c70082001c03c86b90e021b7413e87310e66148c2a4854f059e0bfc00280070a9e152436e87010e9a0c3c144833f052e09d4176429782762122144c0070a9e15242918059051204ec65b85c301563f0c771428980b2020c127882f196622e4055400580b201f40028c990276020c418882f1fda22e453a867d1f26158c3a68c4d061e0cfc0558c9484fb01e436e80070e02031c02c80850d7201f422c8453041204b413e8115010620c44178fed203622e43a6830f01560a5c1a190770512037c14585230a920bdc7718a75189a001433e84a285ef12fc00386b90e021b740f484dd19e21b2c7c986d70ad10a2602c8007010a031c13e8115010620cc4458041059e0d7c24d82f70b320a2217bc07d02ad0bb602c80831062406c26e80070fb6093c33e8cf10d963e4a14bc007010a09f403c8143067e446414b82cf05fe32543ed8cc30d6a1f8c65f42978d721c0436e812d03d2081c229820901be148c2a78cb31dc632541218265004a3e34144427d8412036439780d683d3006c843412d8dba1c0434f86a102590626380812c818f02240038079018e048403780710dba1c0402c80c3010620bc51c88b90e9a0c3c0558c7912660a5a090c6dd0e02116422988250dba1c045778088818f01640618083105e28e445c804100f2))) (q (ReplayFast.packedGroup 6 0xb0c1b083048667015c1994971837a3efa427d13101c219a4372884e92df122c257494f88e21e5c39587f0928f0df41fa49458cd224fe10d806f1f2d24d622a8302926716ac31a492386fe116a487c40d15c1240e1b68f8c9203122c7c648ff838a3b52446c6b70072057a2a2c4970a89222e24a8fa490fb07241fc4875833a0f522e2c66909321712436c4630fb9219e3dd880890cb118458b485f83160eea2a2c74b0e921512428c7a51fc9213e7d98198909b096c1dd484984960eda422c2c10e7e0ca241fc0e3064520ce39d87a507ad20960fa821a903309242a347d58a623cda3e9c6231eb11f0e163845a89a306dc26847b18e3a0aec17047a38e8a2d923c9c49901c636c22b5c20706fe3e92083c1070ad51d1e40991308e433bf473c83c51e851bfe2f58606875b426c2e683ac8d9b102c5a346cb9f2e02b427f46a991ae22da352c66912291a0e7cb80b309fd1a063cd83b88cdb10542058ad6875b190c39083ac8c6311f423f8b7c8bd3071c10d45e58e020c122e4c51d09fd17164ab80711b61170e3438dae8b67059c1dd458188b60b1c3a6456f88aa112c22c85248adb115422583b68ad70414012456984363ed40e8456787021df22b2c71d173d157e3218b5c8a8f0dfc012454588e23e947e383810d45150e24b8db0878f1ee41e345298a3614741664527909a1442292cfc71b56116a286c47d08f62eca1d0c45b07420c0a283c38108b5140634586870f7913fe10d8f9700de043227bc04709b513c600e81d089cb00fc89844d38a92166a229c0b305990ff6898803f01c10f661d0845a87af19a424c880887971d2c35143c78f6a1a8a1d6c0bf0733160429b43958b0e1d9a1afc7490e190c86248845a86331c6c877431584ba0ada189c255056d06960c481a485ff18e42db42f7891604a2177c6531f5901e610f807885db016484141bf892606fa168c46710c90a9e0479126853f040489a42998afa453a14bc23122b50a462388d6a85130524725427d80623b7213cc0391d2109b60b483c684a71f5437f424f8faa2402126c7d511fd08de3e98902846b080c41f417b86c205ea119c66b0469087601c8ee281570194055420f86d239fa0fec46f21f507b603481ec824f17ac09341f180c624ca0edc48b1dad07562318fa283a7081448741ad88de43c2026c04d1245069e2469041043a20120d2c66901c244c448a86e50f790626245914082f7125c3a582771f9d05d6239818b0f320ee20a5c2732179051e33081d2826f204c070412d86aa41ba094c3710961049624782d0824306e424883f48237115422482550609045e1a28349015a34ca07cc463109503de03890a881eb1cbc25a40f389a61f9a063c3d9086e0f5a045cc9d043501ee01c86b7114101e61118a5080d70014003820905f2149202fc7af193d00ae02f8c1f018e308c0158755183500ae0638c23000a001c07c807b05f20bcc0358c01181221844338869203628e442788c31852022c612802b0fc61a6403c879b0b8a3052045c05f183e30a40188005040a1efc3e28c271826433407b80f5180e30140eb839902ba05ea03dc0c71846017c60f8005000e01ec7f6808b0e6e045c61286a90f8a304c27e8c1501e6048208bc507000d022e2a1808a80f7045c602811b182630a402f8c1f000a001c33c84a910261f8c61284fd0d52305401b807b02430a64604411b80be307c00387c5184a30a433c87e30e6e391c0f385950295045e02f8c1f000e03dc60987c5184a17247238c2881ef232407b800481f3017c60f8005000e1a9436086c30d7e30546048c25007201ec60280f311921f1460980f783f230a407ac205095219e484c814709ea052460b8ca1180503ce01c807b180a3fb480d88a11db609442d68d651825031e02f8c1f000e1c0469d8c27018e03cc6f5802b800a001c35f87e30e661cc416782f30a46150c604802b182903ce063805f183e34ec61380070f7e094c61240c79a7618b422988048117305429185490a9600cc600406b80be307c0028007059e0be41798c01181200c4490405f80be001c04586dd0e0213e460b806b1816019484482ee80bf13e460b808b000a001c36e8989066a300c2b18c1b00d6302c032830f015621bc14e8c090e0213fc02f8c148117308c04584f9182e01ac6058065000a082410282a71826142460d856105de41141878c07018701bc089408b984613e460b806b181601947468c0280d70a44002405f80723fb480d8ee30082148c167817480a3019c0d6402b8d6e017a013c26d12d1001600284fb004d00160138005181e13d427c8c1b0ec2307a013c02b040e082401385050a16022c0288cd11a02343c03580c319720914012850118b604a42b180a112f5030e03580f90a02316a035c06b00ce32e407c8c5a8117002c01d808880a3014405080070412022c17f80d680a30144045c0910111014605080510412036429180d7059e022c355805f2109022e3b08cf080bf00e44f64051992e332c01c808a804f00ac0028c0f182e307c85686cf000a049405d8c0f17d6001c0fe820909fa152460a80510286300c02f802701be0b3c17f8c090072010443088691472230c841866d09d1009e00281250d56001c2a48027008601140678c0518121cdc422807b90da0e647554051800e15240ed80dd004e010c02282cf180a) (q (ReplayFast.packedGroup 6 0x19ac1464c89991226c2146c28d132d32ce4e3878513b532c600a800b01ad13de2a784f6995f11cc3fb4447889e111c1db4ca58486329226bc511097e135c3514cad8166116a654c63d14a501e63358078994f18ec5244321840a0c82652c2470609328e3878004994318ec31c8b5880f340f403c866b207a28f203cc079144d327683387cc993711cc8a687f69933193c2a94c9586fe0e04499408b8dda0ba40454c8584863212648c0d10049323e1be849307e9323631e863b16bd322e31e863b150d16ee2e085ba991308a44c94c878c7a18e45b647d58faa3cf2642c2450559320e5a5822915f50c6e18d8c8315f20c6e117831a9907088c54b44f78d8213da640c4930f6a0e12027c187009d31f62308463163131e605f8afa87b30f1c40443a7874e0f621edc37d07b531de33582972076291a038c06f00e2251a63ad13d148e08a451e45479f8e151c22d4c738d261a1c3cd4c3184aa30c2638c657123931be1dc87710d0327ec34045d78ca6175a278c01509e131b634f86950f7931ae32d81ab042131a634f868d0f4112d624c84b498cf02748994129891a11b40944a7794ee22ea632c3791899318639c84391e69317e35c8fd698bb12345cc4be98e961ef221cc43917d22f5221cc7870871316620f8425071107a661e81e90d45311603781cc95c30e5c22d41098212072a537c75b1e4528461f3842c872f0fb41cb482595c231145e4413394de28444e889d518aa40ec24c8669043606cc48a80e11b661f9c89881331f0e317c12b882518b929be5088c5520761264334913101c22ffc5cf4a11a14204ca37ec00d14210cee006800b0215042600e8017021107a60f48021021104ce08a833b18aa31646d980e1207619a448a87e70932450489886e517e6081453781330f7a1a2c3bc845b08e60e4441286fc98bf041c01f46fd98ba1bf404c80451b71317605182ac98b32ffc1ba44b5840a12d219dc133067640f42e5c42b03f90f0e332911c86771234099846f040a44c4070866903fa36cc10d833b17e6116c5cc839782d20f7219dc33b0b9504ce099839718aa081489880e10cd212646d98915043606cc5f98c590852317458b83c316e5317662a84990cd2086c0d9891501c236cc3f38bff18b627544e8810698b710a412d809905590f0e23487d118aa03846d987e701c61cec537811506ea2d4c5948b470a1a0aec66d8f0b1de60f0c4204c5988ee42ba1eec779071104ce1cb848d22022ce45b98b17072e10ac259836716520aec3d18132872f40ec81e8b73162e1c741ad848d17322ce41ee8b2917fe0e5a1eec0e10e760aec099c71d06b611a4099433b87ba0f9c22d833b0431172e1ee83e708b6172c10c4c5783fe2c0a5fbc1b517ed31565a982251605314e7d0906e97a710cc7cd4b99884a43a21cbc787072d17a633385e888731e145e943979e6a10e479942d388ca0b4c1cb838d1731312e38e8c4a988b126c62246d58e3a0752368c6d10daa1d92628c4630fbd222644487e08b9318ac2e44c4f82f23ec2626c2bb08ca20f2625c7870ee521d61bc840510e91f8623387e0989310ac2594c479f221dcc1c9c87b107a0e4c1704be58c1e1f7a2b2c56517ca1c7c5d045658e36159207ac47501e931165708415159d2f5e12b8bd6988711d422d4c418c9613542ad4c3f86061c043618730987b007c00c810898771d0c379876898731ebc3e4484f893208147e3884f0fe930de00e8017021930d640690a0986710141ea484f8e4a213a617c2790a652fa63c48be88e0b12043824c2d84b21cb41834bd781aa0c0a1c8cbd707222f225ebc411080e2f5a1c2c38507ed30ae1b08273091e3f3a2d4c5a90ef930a61ae8d2e984f0e1c22d4c25803a003c06c4c23803a0362610c2570561307e3c5864102f238e260bc36d182b121c7bf4c1382f22daa607c4670631302e12b8099056d30261218245055d2fb621f837717d9301e12b80d5060d301601d80d89807122c7e44c018f5e031a570c41108262b825ffc0e1066a36ca25acfc70969219e249886697fb121c20f84ac97871d142ba439188162f0a16fc39105bd0ce61398125068e115419c4bfb84ce2fe6071834297ef0e0c0a54bf5866a0dd25f9c33b0b952fc678384391e052fbe4ac841320d12fb61fb826706492fae0709131173f3e1c01f4b999156257c3b944398d7e3bea195c38308b50c9e1958439064d2e3e35e8306971306cc1c44b7d803e004406c4aef884e07f2544c46105c10f2e3a483ca85cb11841724a7d80160642024c3b900920eda53dc0210026035a487c4730f3219343fb466d94f619b44874a7b8cda2f5a53bc60b0bb529be1ae835b17391a4634c86910f7929ae35f8732929b22744a643398ff20ce2533c247048a0d12530cbe10ee5297e332880886730ce41fb4a55866e42f2517c6910e6507160e281c10049287e02180450775285e32590209423002c08649fd8cd213fa2e5c0b30b9512d632784b50e46213a3b7c7af0edd21263bf884893f70ed436383b891ff124447f432186fa0c824f9c469109527b6294845a807b00f40c8484d830e21324f3c26b04d23e620e5c06f03951b8e371900c93cb120445149e38cb23fcc46e89df8aea18642ed487d86fa21f24dec7451f3d26363de83d69317122c7cb497b89163e2a4bcc6691f6525d636e905692e7) (ReplayFast.packedGroup 6 0x65e34d868d0e6619444fb8d228223346c40789d5197a173c0a181150d361a344068733091a008c00984bf0b2a027c1b98f8d085609940cb81af029a3cf47188f51022236420a6c99d0e3a276a0a1c48d0b9e1a6c34684c3097e34c47bc880f101a1ccc50d8d1b132e3ecc226800713ee154c2ad814d028612ac6f281f91aa9265e4ea864b133a265c4dc8c7113b5286e2e7869b0d1a1ccc4ea873b14f6332c4fb899d1d22276c23482fd06b625a24fbcd1f13ee1c7c50d4f799a621a6c34a8f79098a1934881870f1a5200127bccd311ef23e842ff89d49997130c25f8cca9f4319ac3e34f799a363de4322860313993de6698869b1b731a547d9874d089a1f2a698c6030cc227543348cbc9a530d9c3a64cb5a26219a476c86fe98b3316422d45cf8b9e1a6c34a8cb506ca1d3265ac5cf0d361a547918cb49a371a6c34a8f22996b346c69489d50d361a543a68497196a0b0c011869f08da116c62c84aa9a531a6c34a874d089a08144ea8cb51faa273268dc5cf0d361a54456874d0df6346630289c19a62265a3e3c48d12d227541168f37130a086c0c489151b721f1a4d3c36d0625173e34d8695002600843a68969134e173c06c8d29136a270411889d49383346468d49a792d2270434d86950e9a269c4ea8f5908da3de27acc66112d226d40138d1b0456340c76c8984934f276c24b863d0caa19c44848f911176269c11889b506c63e32694c2c3092e1a6c34680230d3e11b41b18d290612116c3988c591eb13e6640680f49ef30d8c43545cf8c9e03d44bc880b101a0a32262c4c3097e13142de85bb0b9d3d66237880d0959209e1b188269eab1a6c34684c3097e29ec2aa85571e87193c3994f3792d2089c4cb4f35845a25a2791c74d1dfb040c6d94efb88c60c62779c69b004212c422d837105993b964f189070ce13b8e20887870f4a1e3a770c8d90ce13b7623a87f49db344c476ac9151b713b0e117898492f308144bc48778ce221dc4844ebf893219a401084fe9d67124c334821b22620f9c2594eb1883212ba748c63b13713a36246845a9a2f1a6c34a8669093236cc48a821b02061d3468b4e7f8e8a0bf2726c40b094139163c48fb09beb02ec29bc57f0a6d37b61b991549bd7203482c4de5931627326f1c373084a12ca6f0c373120137663a683d69ba7008c00d83e721e936e634a869f1b5f1ef46d6c499228136ae33486349ad70c6438d895b11aa14d22e7c64d0b9d35963c28d449aab1a6c34684c30d3e12fc262864b0b9e1e7487083711a760534535855a9a8b118c7724d4388ce3eec4964d419eaa14c46e643f586fa106424383f49a7b26e44c289d513b608b44b48d3d133a26b44e08d3f8afa247269ec9cd05ee26144ea822f136934ee34d868d098612fc2a9855505f21cca69bc9090ce134ce0868db29a6326d411089849a5f16344b44d198c92130c2628d189a57192467f4d298036004c84a80889a4b0d8c7ef4d23800e3eca68cc2051a3134866ea81191bed347e38d871d13dd347624590d4904f12244134d1b92d208944cb4d198cc618d24e6ccbd13a90ce62498338938f199431a49ad8caa27023e3c669040a3ecc0cd89d50f8e26b40dc89db139a194c31b83d70e76181c32589b91a321c6c2c48671121224347c8892b20c61efc3b147c793b6273432986370d2a1a7c1e087af0f7a346432589c719660bbc4778fe711ba3e44485894120c619c43ad87c69a33276c34d868d13721cc438d80029a2f1a5434f81bb1319344e1b68f8a9a2312547cb4d0f8b062702685c64722a508fe11f82411079342649587629a0f125410d4d0586de09541834d038cee19cc7d94d0188d612c2509c5830b12284a67fc6611f6533f6355802f14ea263c029812301051e563cc879499f711a438e863d0fbd33963588ce499f300e44504ca78c92329a004c2010406002267bc5d11bb133d681e807914a133ce81d8c7714a133c6355902499df00a40978082927b24f44394ced98ea31545284ceb86362a84674cb0319cf08845a94ca788de329a672c2d70fb5338e0c89101032d338638f871d150d337e36e86e90561336e219832887b3123c1ec4cd98cc6122c10d458188e23e942c04cd7805a020a669c6fb0e99332e325855a888f11ac22384ac94fb005c53e4ca988de1fc22f4c48b0bd1329e40887f290db11bc40884b08f2b0df420e8d548f1f41ac43644b5892a19a46d9821b0366041a0d3ca4b034e332c52341a7998618e4526896512d232a4653860b0c1218dc306846f0f2a2034246910301ea41643f984b50e4628fc521877f0f1e28f40d386651496293c66b88030f4a0f1c52281ab080e334a66bc96512d21cec1e58a4105760d4c07884850cfd335620184a099a71f242ed8ccd91ea252a665c49b1986182c304860d18ea31dc33484991b66245410d914101c629140cd8a4f08161ebc23d85db11e623dc46e8829105622744a0857507aa1f343ab84310941330e2c18a4a8e1b1c8c38647958e521e543fb4cc1925a1e2c87e4c6b890631aa5fbc42317ed2136214884c86bf0b2c1af455f8c7a157a17bc46d05ed16a61c385a888b31164002870f089a0c22533c02d035d045e5338116914f118c4534cbf88e2374a186c06f06191b6603286d8984f081c6134cbd932e088c4c24cbb996e037a65cc4690fb932de00e8190996b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c4fa4c9b849206fa619c379186532462bf8d5898e3041c6d946e18dc245a2636c273205929a66708a650e3629a2634c5830b122b924bbc8df113503661a489770685005600a800b01b106b62458663127e33640ed820508de06b4408886d095e0bac0104a7b8356101c3d784831f39297e1be841d0771286e3e886411149284e33189848e1b0b2c38649f7892a040c10b49ef869e41ba35dc6bb1fe1276e24483671f1927564ce8804939b03c46f949c181f6004a2e0c7b70f661a8a0cbc2c3032e0d941a18fc50b820c0a4dcc661101e123440249b58cc21924402899d100d1de63c384110f1d1b7e36f87790d4526b601780572311268605680430025267637287f50e0206624cbc4991f69261632385970cf523ae0da81bd0b9d021637288bd117228e4042869911d525f61ed87bc814b1c0c05885208027004c05243d980260f6225ac013096917a600985e892f3004c64d4819802620622a3c0130a8d071600981c489a3004c26843cb80260f2a083c013020d151600985448a4b004c292456f802615ba1e3c013078d045e009811692ef004c4d041c78026071a4b6c013229925ae0098f64861b004c18649698026424248dc01320ed200e009904e8fff004c48d419980260662351c0130d45009600980248fe711f444288b50941128e09184a28f8f167439ac64119811bfe37f871d0e362e4a37fcbcd0e3e2e5a34fc6b90e6509f613e898f19dd1a6e02b8cd68d2b006c58b468d80260c2418280ad202519462468a5e8c97115422583b48047008c58b45cf8026032c64845c180261b0c4d04553801e43621c2c77107090a360098c81079509966418b5c80472bc41148b0c80372bc41118a8e8027008c009826500360a32132c6050045065e16183650691009e333810a8047009c01189d4804f009c00982651381009e6818013040a2702011c0131d8626d2009c027002611b40118371091a12ac0cb801b07ae19a46e9821a832f004c011837108da1234255842b032e2732261c6690745008e0cb89d50986008a298c4192059130e0cb89d500363cda260c46d1fa912fe20c81fc8747203482040239e6a2612009c0230af6065c4ea899d135a004c0fc89da802720340cb89d5002632f4132c02701c1036e2bd9046804309b422d401b804e0f5c3348ed48027004c00d819713aa3afc79b401380261424011401386ce1224215868d0026028c15b8f8b04c9006e215809d06e6008c34680130036431c132896a8037008c2ca809d06e6006c00980211a2e036a16cc48d100507e631e8111945233ea06dc0df1955008e06d8111013e17f401180270d361a3400d802106e61b24215815703f21ccc8a9848d1a2e188c25588090226437463641f981b6044404f837302ae006c010846f1faa300c08941119eaa008a06dc19713aa008c65e848b004e19a44bc83d70436192c37f40238d361a342608013097e008408887350aa6144401181af01420a6c06d83a303f21d3c3a98f1a83f3009c6e58f1f05b207e21d1c0271ed6173c7b340238d361a3439a81110746203401141f9804e12fc7a98013004227bc29880a101b6372a011c4bf0982154c34d868d0e6a044401380230036130c34f89f703f2001c7af8f6b1ea23d9c35b86511eda1e6c2d686030b8217d42dd8cf912f21fec45e81cd000628e40f88e748ca31f1479e84a90b9f1d5c78e43a3802612fc0108f7101be35041d18dcc8aa71a6c34687350222009c2a981f92206188c820455b89123f8a0fcc69b0d1a1cd40fc4553802600842a980db0a1e1a6c34687350222065c4ea8027098212fc40689f71ebe3dac7a88dc91b221b4c019812b12ee25b44be8f930caa24722a9c0130042037c28784c586e60562088c19702210e8e16e89ee832f009c821414d81a615520a1c6410b3a05e4660410b82063442013c0270af61a6c34a810b2232050c685814d19a634bc4dc414d8af644640a18d0b0d1a1a7c0a68d0319fe19144dc89db0e361e6c6598f7c829b189c7688d1882871a6c346870f0e62191c69d800519fd046640686c88223284c4ea410b93aa343c013c10b004e34641464027804e042c34d86950222334c7ac4111893219a410d8979040a32d4262864b1db234f2013c0270216173c3ff81110cee275414689b504623b0c68b8968822325e47d98007022227dc405828c822325e426184bf0aa619e414640278b9e1a6c3468733074625e439a810b051a34ac88c8597004d042e2e7869b0d1a050c088810b032e0464399846f0fe6378c6344119832e050c08c810b0222440c0a686650d92181a0cbc5cf032e0e8e34d868d1e861cd20cbc6270c46042c0888143091a053423781fd117e32a477983a318d105360a18119021604442e781970b2a05347b84119821604442e781190ca21a6c3308db882331a6c34a88bf0e99042e0a185cf0d361a3426184bf14f6042c08c81ad1ff21cd208cc1110b9e050c08589d5091a1a7c79b81fd0cd244c410d81a51ba5042e34d868d0e6629ec26184bf0f8e2754330899702163ecc2ad89f7000d042e34d868d0e6629ec00d80210c8e19d44fb8dc9021637bc08c8968932f1a6c34687330d3e25e4323867513ee1e6c6598f6c8f8f3cdc3348fa08ca31a6c34687330c8e19d40fcc9f71ee104462e781430ffe203c4068197022220343ff880f0f8d) (ReplayFast.packedGroup 6 0x44122824302890486015849b0242274464441218056126c25284730cd2126400886330d3a1a5c35089810e9a10b46d78808805725940158120828b267c83a8316803f00443349117122a27a464d83e7130100660a28db2802300441b980110d3a1a5c3478019003e2634501827d13c20b74506836f06d227ac399874d13f2044c38e89cc85bb275c644827d931a280c008869d0d2e090c2528db30ef23bf40a481410e9a27e43a2827d1412160c0d78dcb06de27ac16e88130fd63daa13ec98d00221de44058a0d0fa2445c34e86971dfa1d341eb85ef140627e43a28db3028205140718115069a1a3c122824306de27ac399871d1f3e373c7b18d271b323b9c77f80650d3609f42758f570a063dca4eec71d05f926364c6812113af00444e8c599223126364e88c8900221a7434b86a1222e3bf46d681b90e9a263217ec5830c7a0bf24e8c01113d204844058779062d267e04e831693271c7417e48378c7a28a449642a588e20f6a008c011054a275a40cc5e30c69091e24b89928023004415281e9824226c2008c019003e00446998011048e129c5ff4011854a091c23684a712ca0d9c347869d0e66004400f80d70d2e1a840f48cbd1a41091e12382a50d3a1a3c40c800706da1cca40cc20510321c741b689dc90330d9c10589650d3a1a5c34786a103d2267c073822713a2203c63182468ddf10446a2453b892a310a1f7c25912e50fa632787f684bf097c40c41f187de0fa422d415d82ba1bbc0f8410980de0424086821319590bc619f82f0816302c429d8836989718f43c3906b117530f62e384f697db04e4000400b801e002c0e8499786de3ad2195c46d0f9509fe103896b08b1065e24782c3068609fc23a819712d6081c195419788ea123c1618459205e065a445c669132d1ec6102888a8dbf0d4c3d8424984921b7a298c4870a611e5623987948adf11442b740a58a8202921c9c46507250b4e16e82d293cf08f44f34569927e15a2275c05709d510de21b8bec88af115c64a4c1f88ca312a36ac3590da91dbe206876e8f6311a43d84c09a27a315243ac48310e9213e23a884e96fb19942e0880493ab19944e4c46f091a270e40689d507451b1640986c4938344544e08db2936b202c4da498788ea1cbc4c349a9994a1c3c0028247848e092474649a38d6e26b218bc317136126060508c848ef31a7434b8cb4854b2594015c02b0ef20a92155c36106050a964e88231136100ae01582a506ce0b52152c48906c6328a015c48d101a11bc7e38627022a260461e8b7d220612c425782ab0e1e0a9401549938cc2201a2dcc5b90bc51ff624783fe8ef31ff434e86970cc21de41d18d2913251de63bc8cca9327091c121846f06060b523bcd1191302045467c8679226217ac3bc8cee9303081468147fd822a202c5be47798d2e1a8448b87bd226117ee3a2867e879f106c63643b58cc6086a18bc3b5130104860908981062e0ed61108992862f0ed418b89d70242260420a846309360f3c4af882b094204b4670834d133e18cc4b243cf81f217fc4e143b58242260418b847d133e1bec1158964862f048424d89e8824304844d4847b13ae126c34782450d42102c2fd83b5062e1de44d189c30f3619043c28ef71a8a0f3c1a68e67037632cc66043178bf604844d4840b13ae11ec3478245048e1a844d189c30f3619043c28ef71e9a35143fe87f9069a3d241a28317133d268e2fb83b48ef30ed42fd81211352102c2fb89d70d1e1a844e1879b18110ed609089a9081617ec34b86a10f7a27243d789a30486092460f818b0ef20ed24d1c68f0d421e744d18d0f1e951de62388d11197a000a2fdc9d7024226a420585fb13921ebc3c789c30c02274431e87790852268a3c7c6410f0a1e3a64dc69d0d2e1bec6ec45fb8bf627441148dad13250486211812119362722090c9d7048a092465589930242245c0dc8491083a27441ff89a30c7a3b8a655c423195608a44e84cab88fe275c24d8cff134632ac68586011385342e2088d43069a32ca67fc9d70d1e1a84121860113861e6c320859d01f21e141dd895902e23ff260fc9a91392270c4eb86970d1e1a843cd87bd08161ebc604c7851e9527a667f898093330de460f44a5840a1292319c245048e12544f444a589323f1a16ac48d05aa11bc25284250955129616a8011003e0064123824908de116c04480df0c4e001438787f71a1618cc34786a10f42165426a8c9885ab32f40028fc705aa26642528c8493d3040c1a1499988d61a3c350879d1346343c34e868f0e663df216ac0051f8e11ac4f48c09094a25944d1868f0d421e744cc82d51a1e090c77742d59a1e1a3c350879d0d3a0b543998f2e85ab1a3c350879d048a091c16a8dd7027e0d0c1a9899e9813143c60449e9800a3f1c23589e89a231a74347873293d31a3c350879d0022007c08a80d70d3a1ccc4f48f2f1346343e3c389d693d31a7434787330d421e74098835b13d23742685c0110032007c06b80889947091c124846d194a328c22d4d03891611bc7e34c899912274267fc9d1045e26c267cc6630032007c81a821b092a0432677c98119c308ac4d84ccb822a33066558992997b275c38e8998996b3bf43a680e0939b1d144e64cb3813a32124fac1ff0cba27d25bec011003e035c07a8b7c995726c4112896493eb14547e649e993d2)) (q (ReplayFast.packedGroup 6 0x208247ec1f511f926de0fa91448d0b07d4342481783ea205a40fc1f5103d206e0fa881a85130a241158a4e92fb03ac3a289b285132a7c1448b5092d7164c4b544af86b62c52144c97d149e26dc4df897d149e076c66c806f01c6122c3239043101e26e4768873b0af62d8c8618b1508da4274257828907ce13c24dbca4f16b626dc4dfc21f160126de0ed80e32086203c39d89b3164e1e0c5b183ad162926ce38d858d06ae3a743b38433085e3e6a4d5c0e701d22eda2dac4c70b69269e3a280eb21890e4e7c887d118a241943078392934b11ec5d8499f890230ca4cdc56b11d207424cac65516c525f64be8b6e93231954574498388d227724beca9f045a293a47dc425134d239e2098c4a90fb141c4be41a58932081423784c3101a06945f9914922611bbe3c386ee903b124440180ad1dad205623a85ce8bd311cc38787e30bd11f761618c2b024a1cec0718c908d1f1b9401f858106fa1a422f4c3bd04962a222ecc6eb200617bc2ebc073043115e64d88f968acf1bc404f836922bd13b624987b5101112f62d2856689771d1424290fe8973204c09944b78ff217a2220c4990d1d10d632a8d3e87f712643dd887c8553426c1a78c5283eb07d44e584ed13a612dc25e84b909761994154899503fe195c1fd89b3091a10d422089d9101a268440289c50446260c2bc88fb0a7a16d48808789134915e62f38d0c888307d44e584ed13a60aa44ca865703fe20544e282230bee260a21ac4ed13a618dc31e869d13b10fee15483fb13290aa60fa89cb055226cc27689d3045e36b44c142a983ea272c27689d31a3a445c21a880d13b226fc31e8655055110d62f59130855307d44e582a90bd6194216cc5830ce10aa607184ed13a61cec4df84b9097615e42c18ee083eb13b425e84b91322274c32982a905b226cc2eb8995091619a488b8915033626ac2ec81f511de23dc21d843508823e4444e87af07aa1f7420081fd13b11f7627689d30fba1e1c4d28f8b06da33ec4cd45d785b226cc24681ff055213b44e98653132212f425d81f5033606ac4d5842103fa27643e8881d11521e944a98ecf117626920fac2d913660aa427689d30ca6264447387d113b220340fe81f519250b6627689d30452265427689d30ca612f425c84bb222e36cc4df819b01c6176447988290b0615c2154c4ed13a6194c25e84b9055226cc16c819b0bb223cc4148229132a13b44e984b9097636cc4df80e30cde15c216cc2d9133d0fee276822913a50b6627689d3055208a44d942a989da274c3298991097a12e415485d70bb2066c16c42a989da274c31e89d908de264431d89b711ee2274246880d133a44041548995134a29ec4d542d989da274c31e89d908de18dc3d287af1356123440682d908420fec3fa8331095926d64698d36936303fc07d802493530c5c88b49919322260a173c0ff05cd267e88b8994932326440cf898d132926464c88223133e08bc4d9499f897212f432985d91fce242c4cf86710b0626fa4d0c64d0d39267e4ca863b0c7a26dc4ec899d8cd21a824c8c4ed13a526360cd911693030aec33f481d897a12e440e49798bd626e24b5c6471da1239e25e84b911cd259e069872f1a0920764b5904c8a670d54231857f12cd13b627685990bfe4464299881d13b1259e3a28e9c89db259c4c08593131a26dc32489791302164c25b84b91016213c4cd80dd017e37142768dc2931b26042c989b70a6627642318643131925e64bc8994930326044b386050a6644641158990931b12dc25d858d0e363ada0dfc37d083a06fa4c0c5ff0a66207640e89c491cf25ac47785d88a6714cc4d98979096e12f425c819913721e9476885ff0c6e27142fc8995139633640cd85dd11ba27643c288e70b6906b6408846f0916336425781f50bf206b2299c981136626fc2c989b720861cec2bd8979132a12dc25c84bb03b6276407186430e3615cc85b853280230d94008481d896e12f43c28641103a03e24bcc60512f2260a40ac641102925e61108979130306644d949798bf217fc4bc89cb0cb608844c08637133a288c5028643131a28524cec63703fe12f425d8a1b0c7e283c50c898d8b263b424c0c65b03fe25ac3e889d892f317e447789810c1225e44e549818bfe17e44c0865d0cb628724c0c8ef03fe25e45108815144a06641108a06902b12dc25e84bb0fa21e1440a88fa92f312f425c819f0bb125b6235907e92d712ec25e88a492cb102c2068407158d24de0218c23032123ae1b081249007198c3ffc1c5043501ee01c807a8fd71cec1e146a1891a11bc32786a08ef3125c1b28fce8d47040c1a341979a12256a008c011032d09fe008827e8d4300444e1469d8022272234dc01113a91a5e0088b7c8d1f00444e0468d80222682319c01111d5170600885c08bd300444ce45cf802226d2275c01118e1135e008868c89a300442e7428d80220a32009c01100250f6600883d8896b004425a44a5802217a21e5c01112f10f1e00884d6838b00440e2431780221342186c0110795041e008810685bb00441e341c78022071a16ac01112d909f6008896a848b00441864243802224da0f4c0111005066600887fe828b00440cc412180221a8a012c011004901ee03d86b71d5500ae2ca8158803f165c88c4011803e26c400882d508da26a200fc49b03d200ac24d8121003e) (q (ReplayFast.packedGroup 6 0x19441ce86710e76184c5db8c2e90cf1234433873b176e1a54629c46d06e23dfa422c845044e08b45554c5186a60aec24285150e8a43ca626c22d148131261b99104988302541584c3b8c6e30ea34dc6370d36322a61dc69b191930ce05f8af098473fcc5064c03960a2f8e52b83188e171c2c2904a5788ce2bd21e6c25504fa34141e68a5697c31c6c38f8ab896f31c6c38f8b7896f718ec5bd496986e63e32131c27d13560c2418382c712d2098c090470b8e16116a094c80d0251209e2bf88268a730d7429c4a598ebe296250ac58f14292f762388f7a92db121c4b648038922200a475c2c311d50f3e24783ce87431db4161848906c6116423683a085a71f441694bcb881a30e2532c00914c92e7e5cf8bcb045e2a625e9cae50b0a28d25cfc589173d208641088d097a3160c5a64bcb973e2f1e2c1858917b91fc638d8c508f6f0b141638520874b0dbc184434ba2621ecc3db80e10932081423a8a21109e26ac3f8834b0c9a1c2410a87c3074a0c2a413c745104d288606780c914412f063c98c90904f1c7c41341c7838e086a4f7c46113dd2b363c3878515992e7e5cf822f0cd633ac54d8a9917822a42154c46305512f068a58a95081611f428a86551b66038c1aa8745192219fc4708433105604b25dbc46906a63a725d8c27d1f712e7e5a5831b171718ec58f8b4d1b66195407189d98ce21d144ec482786a61d9a2f2c2bb06a619fa29cc35706b62e2a257c4871d610f761ee84ae850f17943a640cd88da0d8c1618bd7120a122429c8827019a1ba41438c270bca04825cdc09b09b3136428845e5858e17925c7c46d17f90d2e01f834a970f1fe42f844458fd21c9422240cd904e09d40664b7d8d722e3a311c623220d283e4c48a0e90cf1994433464b8c963ee2507ca0f0e992dee59588bb163527a612a89e88e630c24361873095d305e454843cd8d7e0f32562d0ab14b23d9c3ab8f6a94b31d4c3ae8f68879b0f341834a5784aa15b47dc4a258c7a18ec57340e781ce03ac55646c386121b0c1814a23a05e1c9a0f8c96903e11f867e987e09237070c1c44271923609c2510c1c7222d287632783ca9437195428a857d0ae1286631e8b548efb18e45a7453b858614ea066c77d019a0092077c0ef149928562c185891509283e1638308810f0b0c0434a0d8caa3242504cd8f1b261d3c6c84a058e0e259605a852092ab28144b28954940f00fc4034a0592ca10542088ac494070c1c18482871ff52556569841317811cb64aa8bcb0f0a2f1a393c72d0e4e04823bec77d00490aae16182aa93f31e142db477d92d2409a2d2c5a50ef9023e214836104aa023c89449eb8706310a4dac451127e25a24ccc667092a3e5c10d81c3020d258e8828b04801300243358ced1243381c67a4845946a088c52c47358446295a257c96908b512ae32a857d208d0e662c58655095e2364823430185620c0c18386b9060109a6308873483a710144cc40098cce002424a81d322823e5c10d81050386071c3358cf304d208b454d836308da0b0c4ed84d704ae2a4c38783030176035454c863b073223544ad88bb220a2a8a134c66b19e60d8c23682c3149619540d384d704ae1c3c18180bb01aa29242be89b5053100268a58667059e27ac0c4846d1a3a122c1b680e304363e34255819b08020024116897f15222a54549848106f24414551858f06ae18f445d878708ce254c4ac895b1c7221fc449889120ce24ac42283d507a20e7461d87a91fb600d437a892110461a12004c36d059e069c5208963148a289c521848106f2441452987d111761e1c2338c4b12a6256471c87ad0f52224c448906702ee0f441ce87cf04d21bd449088610012205c16088a293d736b463b49e98c96366c1dd49e7938a20340fa49c5938a293c3028b5104562a7a3fec2810ff9277640580f485bf21ec22f847d05760b7c62642378f5208da4ecc8d91921270e3a290ca8eef1ddc0b585aa93571cac392812089831bd438b876a895f195407582898e8a32420faca4f051207d425784c113560d344e149d5891e437a4d5c35b1355130625781f5069a29c44ea44af949e07d425789d503ea0a2452789d906ae13045de49d9949e0a244ea89e1044e2c024eac1f5149e0d745a849ab86ba2e6a0facb7113aa26ac0fa828906ce270e4078c488d171a2c70549ab93aa07d44ec8289149e203c888810f135618044e189dc93b327540fa89d905112786236836d1805277639c8df893b3122c3319043173e26e24eac1f50512293c4ea89d916a127565a88463122e2d1423d89d493b3089458049d78c82190c5f149d5881612844588f9101f2274e3008b68939b20ac4e5c40b025907d60fa8b6e93871e1c3c28bd083eb271424d8a4f0c7a07d4144858f09822d8c4e18655145127164e28b6e939313642ab49c596a208c452749a588fa26924e1ccfb162907d65a881f516dd26ce5f0895083eb293c11389b303ea2d8a4d9cb01149e163c2458b2705121a943348db3168a038c24089b316c61b2c27f8745016a270c5b48c410e1e0bf45e9876693872d8c32a858f106e344c59b49b3964e36cc0718b5b13661d145b148fd8d260e2240fc81f11f926ae4d58b7b01d62e1a0fac1f5164d27061ee86938d261a646ec428996e20a2454f41f5934e2c520aec1f502b900260fa8008937f07d44f3482183ea) (ReplayFast.packedGroup 6 0x2a7c3d287bb0be62a5454e840b20b9253e55089bd129e28ac55c8ab5150a2b6255cca991456118c18c895b11aa1c6c3218be30a6e2a6a4a7caa1137a1bec5158ab915b22ad455d88710df62aec6d9894f15b52ae654c8aa1137a28ac55086fb17fa2a42515ca9915722a8c54b8ac310162ffc5154ac386ea28ae515880b01ba2f8c6dd4ab9957227445734ab9957227445714ab98df6274455c8ac306b211f45768745104e249443f8bc79b66038c86546678cce42c24dec9bd02fd2a163eb8a84937b2a6454b89bd0fae2f845508bc70e6e2a4454783590b320da478e857f15352f1e5fe8ab52136256c4958bc697fb14cc54d49bd82fe0e8c550487186aa0d4c55a466790e227ba2e7c4730b9d0e8e4e88aa280430e8c01041c78cce071a4a7c0e30afe26f2347c57f0cba31420d4cefd19d505760d4815c869712640709131040a253c2a2834b0d1d2b561b28fc4824b0da40924a2b86b20d74515433d858609d419e8c2704f90fbe23a872b07dd27ae161848f13d528de2bf858d146d28ce56a840b15b528b65198abb06ba28b2519c35506ae28ca5f1ca27017e2a3a5e3c82715b52a1e2388a868f972f1c00987ca978f004c1178b4b1bda207a4d0d15d1221220e3d78c4a903f220c009822f16ae207c5a548838026220a40fc013004e2d6c3298669103e2cc46468b5f2212257446f82d8903f009c33589a10c0d138626f84e1103d2e7e3388b7b91da3eb2572c04319752996457887f2195298e1b68bfc93cb0bdc010499f889612b2063c409018d14e629c8a6292af1264102829188ea0df414843cd86de0f32009c22f00251a0e33484990d050a9615284fe8f8706844cf42a5858a0a94278469583421ebc4cf44e588323772009c22d0c76009c335801309ca36cc0718695178e33cc5a88efd0ca62c7c4ec8b4c8d2b1a54013802113ca12644b48efd0ca6009c0108db301c618ec5324695804e008434a8b7089cb0c6c272848d044625a451e44e5804e088c51e8c4909c900863348499127e445c6d9820508de130c0fe8bf30041004e00980270c7619ac679831b16a23bf46d98653169a2c7c071857d13b1004e01387c312ae12341118ded147a19a46d99117127e13c400581d1002610945ee495788da1234111863b12ae293c5218a3d0ca616241028669222e24fc33881d1121205a47c8845b181e294c406909e92af18ec1b8910509ca3bf46d980e312ae194c532cf75120e24247f98f9116f60a245998c0f16cd255e31d8b37164e2d8c4ab8b708f871f0c1b68e488f87088c31d802715ca293c5218a3d0ca61624334867112120fc47c88b9f181e29344d08a5289cb088c31d8a65160a194c2c48a2917c509ee1be849304f506161be8799030a0ef20c6c7c3026e204c2724185831a06140e289b104310a463e1827b88360a4416a87b904f640b2601c27d04fe0e0c0434b9f8f12313a572c49318a52af6372887c956f115422583b8950f095415543f986120c1c22a82c504ae07141fc4a6d83421ebc2ed46a386d209cc3514a6584462c0234acb63086a2c52180c58316ad009e01386951531009e34a83011106009c3e5c22d14911a563e58a650d2a199c18084951f2e2a1c54d8a6d075a19ac6798a69154529b634a8a650f962a6c1808a8718ee199c24a8f9714d229b451d4a8780122a3a542cadb14660eb45714a6d875a289a532c7cb0d2a0c043358db314ca33cc534c4c3066a4412532c7cb001208b44f24a359126031a3e5c6950cce042c180469b8142056234ac6950d362a3234ac3010cd61a5418d846f101a1f2c67a469586361a6c63486570cd62a8c51a891d0d2928d61808aa30e3631a431d8a9b1a6e18ec4698f91053222ec05d83a11525156e212855a8d371a6c03c4a1581fa258e080802490cf02840a7469b86361a6c180836b0446258a34dc3010cd61a6c3eb863b04462bf42c4871b0caa19c448488d31f220a6460180bb074121162c4891c8d37088c34a843515f90c065cf88670602002442283a30d362af451a8ae7156e269c572469b80120e8c1168a6d14ca1a6c543846914d20d4c50a8e7f150930be46f888698471d141a989828603219c5cf8c3b110631241808b2116be2d5c58784690e8a160c1a9899291072a641118afa90cf2e7c43388828bf7162432a85150bf5220e004866b19ea0e8c4418961989a2a42441c66b19ea00244418a8f12c22a8a1d1c48d0cca086c0e18d1d040a11bc40681fd074620145f987b318b125864b08a2691073474071848d0cca086c0cd914b040a00241168a45147e12042068c2308de203488283a3100a0d3439d8bf30f4a432c22d888306ee3f42611c00913cb28fc52984351495219e4f28b9f10ce31241808b2b164610d458349e5973e31245cf886722963474071848d0602308c4b489e498472d245b38b1914af162424086550a2a17963a285e493cb1f442c48a57057611a467d891d086a254c5a08b3306f2185c4f24a578c762c24588895791761d1461189528603347424686650436070c4d8914b127e255c23683711442025412b830090cf219c548822315e5219e5cf8c4910ce2e7c5468589091a25a455186570c7621dc5494867973e31245cf82230cd62c142c4886715ee37b42068b050e36162431d8af514ae300c0e983790f0e312c4ac895b12ba1e9444888d511be)))) (q (q (ReplayFast.packedGroup 6 0x33ac5b7865b02962d1c0d586cd0f5e446c45788b11126237443d8a7b07aa3eb459c843f06ee2dac487818b0bd241620c0c0f10e8a31ac87290ca8297126c1058ceb0c9e124c0c0814b167211cc1be841d068e03f4080864b14be27ec140c791096e0c34816870d05020b521a3c47304e60f3c1b4834682972dbc32d849b041633ac23f8915115e215435e82110336108c0a546bd8822126c675835901c60da421183391e1506065b7865b0936082c675847f06b22ca43748b3908e6107404e86bd16ca1d14865888710b608440cd818103f51ba6594847f06b2219442488af10fe1af43d190ca8d7b2ca40788b648297052c224809d04e60da489082b5055a1af425bc64f096e1c3416e4347896e0d1a36ac0bb01810f2e2f583ce8303124c327818b030210744a38ecf0dda1ed425b85eb0b561fd41e587fb0a363e02333c411159d17ae391872905b915c63948a1c8a6b126c67444c988c2199a260c4b710090a9e15382c50c95110e74a903f18d510de22783ef88aa0e0406c439b8bd607ea19ec0fb013a192c0fd4337857a0aa2171c46308060e4c897407b80f62d72143c2bb0e8a0ca444288b5139509863a28a64811f10a4047818117b9068e1449011181d01ee03d8b52822f11d416183051f8a125c2b58261022e1d2c3a485450c4e0f2a03dc1d500f6068c143871b16e50af64fb8103036606dc13e80c0852302741b782908553204c1314287850e3bf4581836f013a0a444098b7308c6190c18c895312b621547f988d5168e2d9432e8537017603040718c6b19221fac5b74291884609cc8af8c2b0df20a32143cb73165214cc5b241a380f6068c77e88130aca1cdc011835906d23cca0d1c07b0aca1cdc0ea88130345098e334849917d5068e69c8d35034614341488391050e098c5c886d5177d0a4621486cd1e8d0a1e5ea8b9507220aa45d6426388be0d5483788b11f220c645d08c6517b5068e3528b0316522c5c3478b6480f701ec0ea81a31dfa2c0c24b8011099217f424b8b6f04c62ce42b5808e84f723747c2408f86ca0b0c047426380222d1c24b8365058611d41bc8a7b10b2226c07188f51ede0d0c74a874b0e922dac43381e90c9a0fbc19e80d90fed004624b8365058611d4008810104fe27ac817826305021d2c3bc41bd84fa09ea0d1c47503aa2ca41aa81a3168e102c5b28745037a2ce411bc36f013a09542148c311e0a1ba414341bd88be21244578ff3112606f45b78dad160619740f8c0f1051106f632c8a7b05121e4c58141a396520d5423a849316ca068c59c841d06de0a440f88cdc83471d14249835508be104442488af116222d443f888f12563a24378836f013a108c66381bd1e0a0adc0fd8f0b0ff2092c0b88437073501ee0ea8b65162e01ec45340c1813a0da40a7407b9dfa1c7c1ac857f18ae2c0c4e7847f0182068c5a3840b223622c445a887b11a624ac17182e50a6e14d43b384c1007210fc15e860b0c7e22843a0807b117a205c3c0823683470d642bf81a3088624c459c882b1229030677e8b0308fe315c24b871f06b215fc05d80c1167211cc2218b470816446c45a892b0ed61bc404f836908520adc15a8005029e096c19b827501fa151a221c71f06b215fc28a81bf083a1e545b78b6b0c7e068c4928927079a21ec2218a89049644b20d1c71f0ace1daa060c0bd018202ec32e847f139e1c7c1ac857f0a2a245445788b510aa3fcc449892b0ece1dac3a086f1013e0da48af814f168e038c53d85710422018c27481a310412456208911a914f15fc28a88a70cd236b46d9891501c614345b78b17165219641ac87451301229e4538b16915b0a2422f88e110562122453cb290d1e2c0a424c4110259192e0c08187004916de43d83f1151221242db44c986ca0b0c1c8856b011f023c5d841f186de07c213dc36f04f512f62e084bc84f70954214864a84a7145c39f87110582094a0f8c27b06fa0b1c65f41bd836a06f460581f10569075655081d509922a640cc880f15461c6c85088a681cf039c55f80e91549058632c8160914f1cdc06e8be31ba91f7632488110cf51e9e2338a928993075455088ad0991138637d90431372203c37288c70f7a0dcc75944c983aa2a8454c84c9101e1f5c39b8be1153615fc2cc8f708993066455143a38b3a27e207cc65901f23fa47d6420188fa1bba0eaca99152e2a844a781d5074636cc88b80e30336126440a8aa3153628dc1008a9d099217cc4e244c988c60c644a98ff31b66038c88b806f093208142e8865919221cec1eb84630632254c7f98533144e2a441ae899b152628440bd83610fba10443c390191e0d080638d864308c60c644ad88d51d5e14dc01989530fa21e142648201138a452c5138a9506ba11ec2058d44840323747f985150cb20f347d68c910ae2080410187a70e7a25fc27045d3940a0f5a1e6c65922490756550894f0746174c231831912be20ac38d8db30df6126440a911700de07542998a9083ab118c55f835508fa04b40ea840114662b2c0e084710799174e24c881515450e8e0bf8a9707462a64231831912b6235438d86430ba62ab42998537152202ec1b285990d35174e54d853315220d942cc81ff0c861c6c32e8515114e118c18c895b11aa14dc05d8533152215fc23f866112b2419c4a98ff310aa05540718c910ae2084439d85d32066) (ReplayFast.packedGroup 6 0x6f4143833d163a2c8c32a8dad1b66445c59380fb03360c5c3d783470b0613b45928b7b208d0d1e24d866b05510a1e1178a90837b0a5c24c8669068e36b43528db3222e24fc07d81b30c961c940de8286860316241804287a22e066c6d980e306aa0a1c329860b16222c3c2c1863b13b1182e32987790c1616245ab4725868e445c0d98669093224fc2688db301f60c5c35285c50e4910ce3a2840b0f5e278c4578907025a19c4219867f8c1a19fa305c65308c21de45a087af139622bc45b88dd11be176c3058670850f11f45b18b45050e2c52392c0930852013a1a3c347004e1f2c54c8a9f0c7616243298671120e3fcc6d98a9b01c60a221a3c725068e08bc54d870d0ef2259c54747798e8a160c1aa847d057636cc07189c30cfe221c3068a0a868f1c9423e83fb12ce0d541178a9515362a3c20589ef115e21fc1a3476b8b062d82392c49909360814335881301c244c43728725045e2a8c1aa88c70e521ef41be85808e4b126c33588130e960d54392822f0e511d2e069913101c21b943d987271a090cf68a1841d03720b9c19e474195322a6c31d857d0ce11ca654786ed15351c961178aa28e47165407f89b109a22722386c65313210fee20d83fa89cf0df420e84e6852f08c414b8a4089cf0c840dc88ff09ce086229cc7af0f1d0a5e118849b052e069c29c8009138a194c52586a5222e36cc522819b01c6160c3a287af1dc914e614b847d093614e43528db3149628fc52280e3050f118414345b58efe16d2152c2a5222d1bb63a289828dd328a43f846e78e6e3a8208dc205093203848988db30236445a35ec7870f9225044a188dd1f2229da318c4851ca118b653d894d187117a62b78344871b0dcc1c6439393121a1c7eb438d871a2d4a1c8c4670fa2311a1c6cb3900920e345b9438f81e2270a1c6c36f071a3bf41c6834d071e103c201870d168d0e3e58b845f165211f4837838f11610e361a6836f06d20e32169c2bb0e3a1f44169438f8e3a0aec1c9438d8c621f4422f8c57004617a438e8b2905760b4e1c7838d05a60e422f4c63108be1284458871d0bd20e4a2e0c4910ffd0e3e3e890e7071e12f653082e087f30e4c45843bd889241521a5cd8103ca389a0f4c57f176d05060a48db282372fcc570408d80de40a4061400d801a280203dc097011a0092024c04902363e64024811b01a61cbc6828049023616fc069872f0d7a0c1c3638987058e18b4334849908ea2b5403d81d7028207a44ba8c07136a445c0e0842d0b8a028415a4141a28e1e84507877107ad04a60a08db282370fe408d8049069604a208dc04900f6075c1fc812912ae1264334836f04aa11d46d99117127e12f4682811b060a1a3413e87b7077a1f9444544bd9b6603ec334836f04aa1c9439587e30fd214844458569136212f42e080951356337c1eb41298c5a04a402446cd8dca0482316c07b0c4f075c67544c18c4e18b426086e687f3012409483f900f63bf467443f996a62ce4366807b081e117c1fc850d16522c0c1aa820520de22bc44986e90c9a2d1c1bc876f16de12643348db3222e167c4e38a050336444a374c07b081e0d540eb842d0092064c609836f1c250fe65a98b5d00f6075c41286e916522ce41fc835508fa117c25043f9809222d44958b6506de1d142bf83550ece1c3c581847509261bb451081c90f76280c1fc46ed915e3fcc5818b6516de19643a28bc08dd3339c03d46cd844201ea1d2c355064901ee03d83a5009203d44068b528d7b0dbc024407b809204a403d43a58dda1ba435e804908ea1cbc0698ad50a1a16fc3bf86cd15422d1c5b28b290e8a0d546d68b6f1b661ebc07187c9074a2504096887f19b51bb637486bd009211d4069872f15aa2c0c024872f01a61b345b28b2901e21d1437646e98dd21c363528aa08dd3012435e80d30e5e2c0c5b2801116521d1407886ed08221ba2376c355160611fc02483a5025a117c374cd0516710e960248475115e21fc19482b907491af624d807a8ccf205c49c878c8bd7105483745a381fa455a0c1c3830306168a2f4c2bb165114d649e878c896f10940fe43cb879607ac0f08d5e8797360c0ef8e64809331240248b5287230d4c87641a5834a36ca140c37318290986218882c8093012458b414b8936008a024c14b1dfa052c024835910ca36cc5948b6501c611f420a82610259052e29a80498296012477e8b02830b193c20e8185079632ba0c2c473092e1e5c1404049893601ec1ac88650bd236cc07180490a1a0e446d681848723126c03d85eb222e36cc07d831701261264334893f036613442e2850d0336038c1c88667223622bc459887f11ba419c30184b68ccf1004027cf9504b6140c02743918a1a0d6424d8391223622bc43f88930cce270c5de8bb31dd22eb2333cbe717b23ba45e745eb8a1a36cc0718359030b2b04575828715ad01266d980fb01c6445c33482050c9e0d648a586a5038a2b04575847d1386221445a84a10802199c239837d04b60c8402481850a5205f22f4c14b16051686249887f11ba0c941338c8f10a240b21ecc6690e461ca42f583d922620c343f185a089db1e6442644b78a1a12dc5de8bb917663ebc5dd44b786b2270c5f38bd9081630e43bf884c859b1c8c16643cf918e13b21a3c745178d052e105849b029617f4675414b88fe082c24d807b06b2)) (q (ReplayFast.packedGroup 6 0xefe1148b5519f6257446f86570f3106161c58185037f276c0fb4185891a25a40c282270c0629320c2c5ad091a3e2c213846b0302089c52982870f0a254c4ac88dd0a7a0614522837d037e07d47d881711bba31bc14283f6830b0e2c74a89db046d0606335820b0316008c675822907160efc0c28b4f0f2a2cf424186c308660d4c0c046c38416062c114866b19d606145a780d918e906161c58185086619ac105818b004608a432b86c3120e1e665e886708d870d4c242887f0bb30e3c5a6418183022d322d1c68f16990616335820b03160efc1148ceb0cae168c6418185167a2f4474a88ed208d168e1058c750cd633ac11486570b12411c483817511ba3a5459e43bf8416062c11485d8859317f45a8418b871607f4406842703ee22fc03c417586d210a41be827317ee25c462d802501fa0b2409240d986d210a40c58799121e05d41df885f156e113c1c0837f04ba0c3406c85a312c50b566198c7916ed07ce0f99116849311cc334849512ea092416a43ef892e15ac238836501a60fbc22c808687df11c4161836501a61e8c37483090d860fbc01247a3859203f428e80cb01711e4e2ca807b02ae056408084d08f1f165482943ef82020fba3c0c02d04a115c634386890ae11dee38d8536842f085c10d90c10fa5188e3e980470c451de637b86f902411d2e2c48bd28a93055c2a4814e85ab12541028fff05aa0ee213bc2770dee0ad2376c6691315156e235855a8dd30d94161847120111a8603b82cc83ef004c0fb45858b121ba20fbc6a10635039e07381f689cf18f455144af88d612ba25bcb0104462a7a11bc4b7046e139c0098b010446089c527858506e2438454f45858b0a2c545b88c2316c51616580822315de2a7a25bc23709ce12dc376848d084e07f411389690012161225bc23709ce004c6f68009096e1a1457846ed846e004c350cded00f11a165828c2315f9193e15d8353136633ea29cc63d16090bf631c8afe846f139c00984ed0bb208a458085d9046e08a45828afd08c60d5411485330e8a308c64182fd0a722bc211bc5d9045211cc18d85f715fe0c6c1aa822915fa19542c18745208e244c0df882b15ee102c4f7823715e117665a885fd063514e6387864e8a530d541a98b7489db004c63a44e788662c6a015c09f005510ce00984331bda2bcc1138a408867004c5798229163d098e31c8b2483f305c46ee41bd8b062c8a0c4c359156500861ac8b06802700840fc9117037a004c2198ba503122eac3528ba30f5e066c5d3865504c6160c4068baf0c7a19c448388dd1f5a180c5d444c5868e25720fcc1bd0026008458d8b1f13c2122c880818913ce109c0fe865314822c1c0fc8b2a8043004c0de8021163610ce6f08b1e809f11b4531402192c2004e0de80210026013c5978263101a27846d980e30d4a2ccc2198bcd178a295c5cb44338b06195431e8c2313b22e4a1ccc35313850bce3348499127e13442ca84c480270bcc01083991b66038c02780270866004c40689e48867009c31e881f15961c345648c6913b1013e1798399222e066c6d980e30cd20084350804f06e211b40e38b3316762cdc32a87450b0618f43388907182a278c3d78b2c838f034c1b88db301f612640e380950055013e01083990cd21a840274399804206f459742f387320bcc01081bd165e11b4352911703661264334893f1b66081434186fd08b60f7447e439985e600840de8b2f034a013a1c4c65316122cec0fcc58f03f1013e0278b0886a31dec1c4433d8dc60ab2193c8530d090bce010803e809f2cec6118b32807f2a4c1168a4280430084027803e859b176407283d6809f10a419e8db30b8a445c07d83170126316c094804e807f12641668903059a06f401f802081d741640c5847105e500fe23880eb031636b4335803f064e0bce21482f313d10c9e2388813007d03ae6d689c50ca611c4273803f01d629e453f8a810f5e160c823890711ba263417740eb8cd6204c3298b4f169a163c59e835701d60e643a290470f5e0d1c5a5890709da221c4a585bf064e1dfc1e28c38859b00846d68499059a44044f384991f16445c0cd8db301c60d340d286a50c06321c32985850b1e10cc338890711ba1ebc7d685390e8a2d82166c021037a0d4423984e7148e2d340758728804312640de802112d22a5c166852908e219ac01f881312ce1f2a327c0d31a0914a624c89690dd90b3624c8969059a2a5a1edca9b151e308c55142cd893225a43a587cb1b6603ec88b866909320814327835108e614a448782cd07b5193e3a587cb1b6603ec88b8669093208141a884730c9e14a41be83cf038227b449945298c9e11cc49f8205001615a429485468e9737841fd8db301c61ca65a68b0d167a1c961a987450b06195424089c3068e221a376c66b004e259c409874a86a32d545a68c2316190a9621283b8804331dc3348499040a008400482a4804300841a8858594a628fc6118a4a86a308b45518a8f06a21ca229cc8dd13c60bbc5b044ed8b0a03ac4f1403f893208140709131007e1b94163887c88672d245a086ed16150d1e46f88d71f1e19c2179c799121e0bcc42f428794a633ec51f41bd837a2c6c0de847d050e36b43528db3222e038c0cd8b33166e2cb41aa85830caa10ca143c1bd050d0a5e2058538850f08bc5494013979a004c56841bd852e) (q (ReplayFast.packedGroup 6 0x2c7c1b4809d0c061a3c58f84970b121c7c31d865708ca26bc5a787890956241c484890b10aa3fcc44788d320ce286c5068eaf0a6e1cec26580bd02ba2cf4139915f084613141a2415d89060de42038211073e05743e441b5830a024c57c8b0d071e061406080fd036a2cf41b48bf70f2506d60c280c101262be406c8b2f01c60de420388590649060e0da8182830b061429242fd849221220c2c0930452061430182fc830b08a40498afd012619ac011822901b210f420882991216244c833882b223627bc23d8af315ee14a43c481848a53159c3e740c18126030463a4525812631d2262c2cb19021de21c7cb1f057612141a9865717a22d343a282d901e219fa17fc58316210b7e64e89288183180c06042d9890a0d4c14c8c2f071d0a6632a82d881830a6416f8ca1012619ac0118c8315f2195c38f85890ce2242446980c10b462c7a060c0c11bea2d3214cc093045219ac01182df190632842c4829915e60bfc3388653064b17f426242ff84520c9214ccc830452162465082990ce2195457e4299845224244698c830e3e2bf436a829885bf0bfc32b82df0efa1e6417f82df0cd6024c011890710fe149458f8353090a1762292c59518cd0bfe0498af905bf024c1148aff0452024c276866b0126008c1ac80d9087a119411487890822165404e8c6702a22bcc05d906f116222dc1f888df208e184430a861705be0bfa21ec43d165d1316580822916a110f61148af4887706e45c4443584ee2d021f4c1a70ca6290c43b8a5287131bac8b440938c06024a177c65310ee2d2214fcf01115d096e505889a834b19c43538e4483031e2414f40938302096c589809316b229345b083bf075a06945b6425ba22e066c6d686a50302024c650825b034a07d4180838884b736b411b86a504b6271488b819b0f5e0c045cf42638ce225dc1ea418183023bf4352809316b22c4c5928b4316c2098c5a781a5086a2db20c0cefd1b5a1a940498ca1046e06045938b4516b62c545b1857d04c62d440d2891d16e1098e24082bb1b66038c1a785fa830308dc88b819b1b66038c00986a503020bbc1318b4d1682069413b8b6685df1a945a58b3f034a09dc5af4181a22e066c6d980e30302098c588860b1645098e2be85150ce2241c7f988dd0aea20cc17741818026126c5878181116e237c1808670830311945908b4b167e0d3c201906e8127024c31c866f190e2c4c0c081a7034a0efa0c0c639190e182431b860d16c23bf43348db30d3a098c071877d08fa1792049c0931b5a06045268b69077e194c0d28b6d162604462c781108303024c88b819b1b5a1a941f481f503020e22219ca3f148229141a9848121950e2632980d90ce2241c48488dd1f220bbc1438389106e1ebc5a443e9a22e066c06c899d078a2714329825b0f5e0bbc47b8fe7113a242c48886710b1e291a1e2ca4304622cba18bcb550462294a14fc407187106062c78cc28127060488b8db301f60c5c04981b305e509de2038882830f1d142c184c483033bf46d991170d4a36b407180fb0d420c5c04981810e522c7a0c0c2370026117c0c0847d06aa10440c384a10493412c33842378ca626520c3c35508be11f420884a11166419c2bd876b0f121f3c37884d883032c1c5918b1d037a195423d867120962452010c355004103660c0863b01b208dc0c3824904ee139c111853884ef19ac6f58cea849318e417e8223153908de3e58a98830f03640c0863d030e08dc0d3822d133a2a8a11bc38b01b209220c3c38b01b207dc77e8c7681b3060431c863d071603640d38227030e004c63a8b051bd62bfa0c3c9db030e03660c0838b01b2004c11b8603190e062c3be4237830218e411481858c062bfa06cc181218e06143be80d9143106160c08efd0c7218f41148b0501b22bfa0c0c185030208dc63b42499dfa07da11bc38b030207dc0c2866b035106060c08249071607e677e8012830306140c0866b00460e2c13b84330d0a0e2c13b823703020614124829f083a180c57f859d0cd6008c219852903f2320c2ca8653057611cc57e87450b0619c44838909121a16841f8892b087610f43b388a90e1e144c1f485b5193107e620e837d0ca60aec2c4871f108a2be4582867108e61e544848aff10f6167454485b7049607e2192c90d1256209c57e429f849206040c2838b04ee10cc2948af7046e194c335802305761ebc14f8c830b2a10a43018aff0b3a2bf424086530e8a160c338890710fe237419285db04ce0f140cd87211e821fe479f429f8b122be43388461139a244a13bc24902ea19ac0c280230492060424b86030bfa2bfc58086530c46320c57e8583208e24247c88cfb160a15c423985950f46027c214836904ee0a7c3c9864b040e0dfc1dc87910a49188e2c49047122620ac57c8af706b211ec2308e4c89db160c57e43bf84622d3a10bc21b0c46085a12dcb3d04622912124c185071613b40c281878cd631d435284b5092e4504426818710261d1c070877117d1061e25a80990852096c4268187222e19a424b87910f2e0c341eb8f870492049c15941bf8f461e4a0c2c38b037e11ac1c583bf1bda06123dbc469132506160c08af1030a0e2c67d895d11be276c11b86530ce2163c51e418588d60e2c0c283bf9faa004a0c2c427030207f45824181841606140c0866b077e008a361d06b1971) (ReplayFast.packedGroup 6 0x2f60de817101b6099405e8249222e36cc0718187038e070c47387a507ae0e4c3914187964e2d8c11b8187221109260de863d01b6088c884895d11be1112100c22315f906f60b880db04ca02f45b88b2b04b6452c0e38db316ce2d2458c80e30e4905c6124863d0ca605c40de887682e302f41798db301f6036c132824902861234180837101a605c42bd85830ed6080421a41718c7a05c2180c0bd01b60bcc124863d0ca6104c47388770f4a160c1eb8373162210d41c9871d06a6107c78142f381b6092431e8653044613b443b424981b602f4595826504b62d9c2c187450ca636cc0718347113603ec88b8695169207040e2809505e502f606d822d14a618f4124801301b6075c0fb8db301c602f4473830112a61e940fa887f07ae00248a5873b08650c0666183e88493092406d81d703ee08b439a424981b60924116863d2212257446f82230532296a124c249045a036a124c0db0446297206dc30101b60d94124802703f2071c54f4249860200241b280db07b6163c27381f50ca6092400943db86ca036c0098301147600240fa846d04ee305c51843d3a22e06cc334893f1b66081434186fd08b60f74349843a81b70d9454883d306ca139c180822900f2009c1b880d308b244244a9895d1fe6237c1ed84b70cca10dc546910912ba237c03c8657153a036c34d443780f2009c50b8513086e111614c8afc886f195c54d80f10b062f0a1edc0790ca621dc2bd869a87a70bf41b2ce070603024c180431b80d20732189ca050c690c061ed8a9085fb096c55142c9952e2cbc15ec179169d0a2644c889b105223d44ef41f983f20a2431e87d70ca6004454d858304910a261138011154509a644585aa844f0044013899d1dfa2a446d980e30ca62a5c54d85830e8a089c1cd425b84462c12114c1f7152508060ac878f012e18ac3ff4027840208a4013801104ca082c13486571532162412489db152508a6008826503ee2a4c10580270022099432b8a9115462a6460789531fe607c454d420b84022034013820b0022099445f910515322a441b8801b0d1e2a6a013c02706e60806008866b19d63bf412d4027802209940138efd1519009e008802704ca080412d8aab155e18ec329858905124414114428980220c6c12dc0111b66038c1328a9104ca009c54c870d15360a2446c8740849321dc551422990ee2ac2100c1f700262a9a0dac4450fed05c63298876822f1dfc42f40118022381c049411186aa0802008c11700222c7c0888af9036a320c32b85890c7608a2008c1710222045c57c8657036a320c2c4863b002221dc5aa4011812600440b88117036a0444641863b15f2162459e82c90cae096c53d41718222045c57c8657036a320c2c4863b02e22c7c114c671120e3fcc0f88b4c82e3045c597808f0125045e1148111022e17f4580411988c63b1a08bc1b50222320c3298589045218ec0498afd0a2a045c0b8845f05fa21dc2088af30ce22c141b282c3092e0044483890b12262bdc7f9889320ce20ac23d83790f5e05743e683d30eae099c5fc8574822f194c2c482290c76024c33884ab121a2c14495800515e63a24378836f013a10a4189400586ca125c192856b022e2854387872b086e00147d2411181260af40da830102222e2c5a54111812636b488b819b1b66038c35281b506020af40888119046e09245b188ad164d0926208863b08be13041aa824920dd130658e83378f5e096c4884119812604643eb866b066d12ae3218584874b11f41d243a38c820e8a232c6411d99057622f815c8737117c424438f94d236ca1a8c74b03a90c9606786e885ff113426042d9840a14ea134ca2503a907de1c581f682db05b41a8426583ae1f2a08cc0930cd604640b881b504ca2d2c15e845f164236b46d9823716ae0c0407188490e8a089e1a388b6836b024c069836f005505c6088843c8233024c1c581111906259c5aa82291609044615e80128127180c04940bd9176290a049c0bd162602f408881b50126195c05e8b1905fe20da088c0d91611024e0498af1017b024c05e8aff044e046452680bd817a089c0da811901b2024c108863905b224b44ae88df0532292a05ec1b50c72046405e809301b228f410882d90b1e0d6c3db873b022209a421580a30ca605c40fa839b0ca10bbe38e8b8484d309a441b41a58c72194c0d242d9960a089c529421195ea089c52141198bfa04620fdc1570d1a05620c2c78916d9046608c81850a461cdc31d809301b207ec10881ff0cae1c7c16c8589108a19c45b889090b3a1ce43c48d2d114a14545b342d9908a2db2108c2110ca62c02108c845160907ee0fd8657108a2cea0fdcb7f0ca621145c04119823202f20c2c093017a06d406c8211064a195c643818516da1dac43b4185812602f40da80d904220c9432b818516e220dc2c18b62830b024c05e81b501b20844192818505de0a0421083730d92437404e8657190e0b6443b87c70af605c40ac81fb017618cc3278b2085b30a0421083730d9243746438b2b05b22d9a177cc8716920bbc2c18434864b2c0457f8afb160a1f1c13b817115ee10841b9809d005618cc0fd4211990e2cec59a84691096257446f8299166506d62e580bc830b1e24203862c82bb11ec66a40c192ba237c14c40bd8a4a03040c281b51696024c5868b4d01b22cbc0718af90d1e))))) (q (q (q (ReplayFast.packedGroup 6 0xb742d487390bfe33aa0cbc8eb18560054236847105f60d8413981b705620ab40cb842308021bc400481d5037a08ac52941bd8e7611740f88787037a00240ea871b045629220f8ca4318522cc20dec45d0aba1dca0cbc6f10e762d545a58a47165e190c38d858d032e22ea0dbc0ad027e30120dacb5504422c1200ac361185623ac13982c3002a04046014015815a00546129097180a135c12b81b387d61ae415841a9858630fc7e241a781f61a8410283cf038207142d5807b0e46136431a87030ef1069635c83ea83171bec1fe4187892e232a0c1c25508e23ee41538ddc826700245a340eb8012381c6049117036e36cc0bd847104aa0454099881301d61f8c4b990a481d703ac3348db308e2095421485bf109a0edc2b6909713520c2c05a87e908ad06060048b2882f736b460440bd8356215444980bc821700240858605009205b40bd4171801205c20bdc14d001201240b8cb731f562c0a0a6c0091671044603980e4821700240888b6f0222042c5b8810b029a04440bd86fb122e2694593835502e105ee5b8841108be2c54580847f02e20d341aa8b2705222d8c5a28599013a1f443008159132e2da405d8b5b13ae119438d857f13ea16bc6b541718822350c4e941118012042c088860516e504460a6810b0c0a204c0b68009071a2c5c581811102e22dac06d829706aa05ec5a341118012196c2ca855f16ba2d9445d811112a62ca44498a7b05222d1a0bdc291165105c604f800908fe10440ab815901c6033c069910f0abe2d1c377818306aa2854594416d9dfa0aa20a6c0090c0a2ce2092c647029904862cb899682230e6c35481f082170024302804881b7002463040d9801204ca060c009097102f66358bfb07a1024e4d0815c804f15441d1401b853e0572009c00917bd004674589248013009c00d866b01820364008820500261ec477e88e90702002405e80c101b2004401380930025004600d866b01b6004467540db803631d2060c027003603040098efd07890306013801b0879024e1618471092e024a05ec8130e8e2fa40704093840a141c238825502f626ac4b940798a0e11c412a817b0e4e25ca01fc17b0241009e00d8093045e01e401385f516a1009e03c801b012608bc0eb803f0cd633ac63b82650cd2042c58f8b4d0e8a2f4432a8db301c60d1c497894b1136174434a80bd167a1dfc0134079803619ac04981d719d636cc071822f0cd231dc0858b1f007e09945e8911707160af403c8b4f0e5206940e48b50812700fc1c5801b0cd6024c0088ceb0cd2089c08591171b662a7c54880e303922554060845f025a2a6c45b86550b061d141a340c18036024c0088a968127006c3358c7719da1a946d69117138a066c3298093046210440d38a4506f211ec3d7833707aa225c44988b3128205743b087cc8127006c3358ced18ee36b44e28653222e06cc0cd803f012611d46d984990cd21a941c58b3d06f21ebc20380c101b6193442781110b7e1dd416c83d282232cf463b809308ea19ac67682330222041416c877502da06d2088ca4716962c7c2c5863b0902098a06dc3bf149903063d78fad199a0602013c01b004e16fc5868b4d17a2193417382cd01b603041a98b1f02060f6418f812481b71cec3a286a3163d030601387690de2165426a82a2817b174420987cf17961bc459e80a105ce165426a82cd0a2101e623a80d30e5e16fc56a8215228e1d341eb82430ee2155c3d081410d8e0c1a01fc079007e006c33588e70f4a1d1c03c910912ba237c060803e80f300fc117801b16a900fe03c803f0c7a006c3358c7719d607e477e9117153e2a440e481110716255463b866b19d607e454f863d15a61e1c74785f5059100fe00d8011007e002403c89c5003600443358ced0d4a02f41188277148902f613b8b3c80f32a8c00d8011062d00fe00d866b01262a8c01f80790352024c884895f10560e6c5484079807e024c00d866b0352024c551801b156a2aec6118ada807f024c63b801b817a00fc00880271dfa006c1f78079003602f401f836b004e034c161846d06121c3c7cc8efd0022036c17e863d08ce1f7c7f580c081b702f401f80270036034c06d836b08b211b424682c308b60ddc181824b06121c3c7cc801109ce2a8c54a840708ce1e1c3f040db891a036a00dc03f017a0dac882801a80f305c4549401b807e02f477e801100360bf467d895d11be01e4060c63d0532080203cc0bd007e3bf400882fd19f6257446f863d030d00fe01f8009017a01e42368205010e19a42469117127e062c3b6403f8126036401f80bd091a01e41028669222e24fc060846d00121db4043818b93c209b2060c0bd00f20e3c0c5822d14960a1c0d380c08317024c05e8079071e2a8c884895d11be139c0c3c299153501e605e866b00f21db42158cf480f3024c03c40db82f6036a08dc367083e437460a40e784e60a3206dc2c306c611b46928459144502f606d8013017a00440fb8171045102f606d8013017a062c10840db817a203424682ff08de0e2c08d80bd01b6075c882837300f1036e05e910506e602f4406866b01b6061c1a8859b021e039c6f84187812630d405e411b89862674898820b0dca07f488291171b66046c1f383970012406462182eb1951036e05e880d0cd603d40498cf4817b036c0eb81f7017a004c0b8c22315e9) (ReplayFast.packedGroup 6 0x64c0de41c98392246a0e3c1d3026502fe05f8020835319040bc82a282db07a4175816d03463bf40d4831708fa008438e84631b6606cc0718399110222147c888b5055e41bc3018136831b11f415d83f913dd05b60e381a3009206340b681d4831b0bac77e81c703d2075c0c6825b034604dc168855f08c63b1438d81f8831b07a424c81c71dfa0bac0d18049040a1a940ea825708e20df40c6425788c6157c0c081f9029a0d5423e871b081e3b120f4c1a30415071e1b780d3038b165434d41a3891601243348efd222e36cc18b81a30b8a0fcc1e78281083e20244b4837308da170c178879d05d6008438e835300063c0c3e08f2e8347068c1b9848b12d20c5c6d980fb222e012411c814d08ce1e1c0e3802106161c741a982bb097a071420f824b012a0ab20e3c48b12d205340d980490472445c0cd846d063e071c1408401046604cc32c82fa83470dcc2458969062e36cc07d80e3009208e40d9814d03f2157c3a288bb03461c6c2bf81e912b6196449582330ec612943788257188107a611c81b3004207a40fc431f86de3f2a18bcefd03010c2e77e818105d636cc0718de103660c2c240813286171c7423482bb06a60e640a688811f222f941c843079df607e2029c0530607158c6f4828c86030bf43a28af304422c7a092c59702490bfe17e857f058f0b1c57d42fd95fa08845a642fb8f5e1af217bcae3158e1e2c56e42f382d60732177cf391e7a14b46e042c784422d2a162c57f1d390326312905081730b1406480b90a3e1cc2124c66108a20b0c1638a07119506562cf85a7032906a60d4822306aa0922175c04904710b9e21f84310fe60ca2168c355030106a61a9835903510a9e7998a6f1e55098638e846908f60d642048ec483b733644bc84e0829303e440781a701f219140ed86630be619ec0a486fb1d660baa0d3c6fb164a069c13086fb05ce284c07c82f7054e18140ea82d10ba20bac2578b1a85d7410c41d89b885cf203c07c426181f2098424581db0cc621b40a487dc81f317fc07c42618df62caa07cc0f90df62c9207cc0f9034f17e437d8b2681f303e437d8b2281f3098437d91170336166488c81a70e760f5c3d280f91655069e13085992232445c6d986630ba216b437d82e70c8e069c595829716390b9e071865905ce324459042e791b63e445908efb16550b6664890111df50af62488ed70cc6086c8a586fb0b2e069a130c6fb163d062e7658261128100861088021101e0b6410885ff031608440108199163226e43d28b130c82417431088ba83170af457882110826101c54789171615008658682e7151e00841158a3e80430af45788211161a1bec0108b0705ce2a3c20a818b10160bac58c906f11623e4442585ff1625062e15e8af10932084458886fb160e198c7cb8b0d040a03848988a1303161b944638989161e28143448533163219242e787ef0b761e82175c211101e202c63e8b0c857b0af454782e78c0a084216ccc5d16110af61108b0d0422066458c89b90f4a17e42ff8b151626196c0cf8fad11de23741f889410746079c82e42af88d21f7c0f9c64103ed041e102832d1246041a074c36701d20602087c80d01b103a61b380e903322caa074c36706da2c1c407837306da0d9c2ff81f3021e1c743eb9043072637dc5208af301d22c8a0f9c7d7040a336433181db09161b2c27f8c370dfa2e6405a8ce303e61cdc3458647103107ce38e8dd51c762c945208b1b02562ba40f98d9c85531a1c51742a78e3a1c6c5c641cb961e1c745af408996f20bbc5bb4051854e0d9c028844d040a21ac67a405186ce0a9c103844d040a285408080510112305402184d1039641840ea42a7889a3f52151c40506f21e2c444429f8aba1f6214cce1d03ca35ea131c34b03d6079c6a64137826e089a116ccf3045a08de3528cec845b082c2058132826f189c0eb8263082a104c1168299046e012440991310f72012409b820516aa124c1be81eb222e36cc77e85810382262411189b10e3a02546ce429983ae40ea11bc415046d0a362b1824284bf11c422d854704be033c146429194b22b143ac87611ee50a362248934850f118c76240098012304a024c0090091075600481d484fb002421c42778012315a132c0090ac9098e004866c84b70024286424980122e42121c0090b2108e60048b72846f0024541423380122dba118c009160508be0048b82845b00245e44229801208e2113c0091541088e0048b9c8423002458b420b80122d4a100c009139d07e60048b5c83ef00245b541f1801229420d9c00916c906a60048bb480ef01dc0348510832f19e4288418f832e1442073c1b3060d005600a8c2b06c2063c5be81a5060e0a84073418f86c209cc0c79167031e23ac615801506c206a423681f10402166c12c825703f208040fb859a837b29cc0de420182061664675418f802a30ac1b081a908da23ac0c7825904ae1a6c0f88cf303ee07e6082880283ef09cc2fc874905ba211c62283bc83e3028c8af418f802a30ac1b081a908da0b0c7dc88eb04e60c1c15883eb0d7e1b040508273055e108c1588cf3031e041404d8802831f33cc84c88470676063c2ff8a7301de383c6d08e211c5a27fc71a41bd81de38f20cbc5ff1c7d00564758c2b06c209cc00a846d08e20bec0db82b1055a108c0cb810104fa1be40818749061a)) (q (ReplayFast.packedGroup 6 0x943fc8ea70baa39040b586350a82281202fcfa7117a021445c805f1d4d03de1cd83c480c703dc0318e9b07363a7c0d7813d1d4e179c0888de6827b0e6c74f81af0f7e07a43ad8db481ef018c74d84fb1ac606bc6ef81230521018e0d780f71d320e6c26e8511027a016c1cd8e9f014602840f8815307363a7c36781e90b0e420c03180651c823a14149833f1d2e0ba41e441538d5623247f6858d0c0e16b4266413d81ee0e6c26e85111d3206bc74f85d10142024404d81f1027a058c4648fed1f4e36a405680252072054a0b1c6cf0b0e138a0a9c5a707363a7c26e88c91fda07a42c680d90a9600dc7028163170d04f609e81f081ef0e6c28282b707b214146b184ef1d3601641cd8e9f0d9e0f6c2e885f509d223343cf83dd02a60ac419f87e701ee0f041f1841b1d4e39043df81b11d4a381439c804b2056065402490390be1054e6b181af1bbe048c0f883d502a50f761cd8e9f1bce06ba1edc3d90a0a358c277839b0c0e149c2e381d503ca38121ecc5051ac60e6c74f81af0c0604e40f8815907ab13dc3ad8ea0878b23c40d7439b830e143c6b14187830e14240d7418789f23a6c02c85031d3200bc1e28605030e19f436d8e85052a3a5c1cd8a75118a20e43f6439b8a4607ac0ea418789f23a6c1e286f90a063a64017805907aa061c841839b11a1061e01780590ac23a8c2bf818714ea23141cdc8390272020a0c3c6af0d663a8475287011b6e0e6c0c343d589f23a6c1e285ff0df2140c74c802f00b204e40418559106220bc7518fed14720bb41ea857f14e90f5664b86af0d663a8475287011b6e1f8c53585450e710f1609c83c487a73fb453a43c59d5213e474d86f90a063a640178059010615640f88831105e3a8c02483131fda28e43fc8ea70dae13a484185d10afe29d426786af0b5a3a843038e071fad0efe471824286bf38143468e40862701244098ea8845f1bcc3d587cc84470d7c1c740278cd20c4a009c049002608e2011c0271095004e1b7802300261c74111401380460dbc009822386e6088a009c3c5077e19041b783bd0fbe254c43f802306e6004a0a5c69908a5004e0b68013045d008e0b6836f02961c741e2849b06de0ef40b683bf0c821f7c4a9802310fe05b411883cd871e06ca1e2c36903010efe1df81f680270e3c00943bf86e6180c1a543bd88d200821cdc7710d990c4e88b80e1226236cc1c68312872f2af440341198c860462151c2250461049e80b812683d33b7c15141d383d2074a0c1c42903050d9e21283668727190c3bd421184223022146c1230519042e24d810a871f0d4c25d40f981f205b20d3c1a702d90e362f6877683b7076c0b64149829205b21c0c5cf00e10b4e23482d285c711ec1714307860e08e21b8c5770c2615ca1afd0e50c6100fe1af803e86c71c2c31a418990e20622148c15703e1096e1488ac504b62b143aa875b1e590d0e84c8363148d05564e88048816b02d40aa4017803a005c08943218a5e1f52116cd9303ca38ca0bdc29902f61d446bb81b983ca38620bdcd7d03ca387a038c04900e1049e07691690685043e71481e51b0902ce278800b01ad02661778dbd0a5636fa038c1f100e2043c81d407188e60dc404c841d09220c848a181b9016601c4185810c81330dc41c0809901d225ea04cc38102f60dc40c08133024e36cc25a8335065e0264214884d07ae3e5437b9018824f07c41b8820b06ba05ec06c89e7085208b43d79117096a3c24426812718b50e060bd837703e204cc1ab830f01b2279c11687af07021fe41c680eb06e90e360f8822d06ae10a4782874503650e0618781f101d610a41ba8f0886ef043c0f8437195de33b20bdc1f102f636b40fe8cec82f7109c0bd436b8bbe18442ee418d8e3a06320b0c59d02c10d9e1b68255088d0cb660f878717dd02fe52180bf166100261138009029909c63848270820f041c19683210015062e206878503161f221b2c6470b2e3b4203cc2c308e201e21b1c22114790d463b08f76869733cc0b68cea8693125c80043478b3a254c4ac8f4507990cee2158325859e1c741ad8bf08237046c0c04211822a2484108427593ce036211bc23719e502e623584e4800b11c41b78325092e0fbc16180050ad628541a180b904ea097a13fc6430ef6173477d425f84fe097a19bd11700de36ca05bc0b708b50cae0d08ee884cb0994373430d892e0c342f4430b88aa2952081c10306160ca608d831781b207c2185c1030d4a33ca17dc4910642086c0e089b4848f05ec81d420f9c361d6c70e40fd901e02c61b584b3085612241b584b108921bec14080b1041e091c07e86470b2e261432f80c90c52073c2aa816f09a103f6140836b091202c4680832b10da1bec0ea80a10b3217e40ab8159039e17fc07e873901be003c022873706160bec37f8e3a861707640f280211aba355c16b8d52848f12241b584b10502083c058844906561bec05085990bf2055c0ac81cf01fa011c01280df02de18a44c240b189120dac68081930c8a12c4226844b0966091c3308ed1130a0abc502834306920a4c058814e85f7061403d82fa830b1e1c0c242fb9c02077c6a742eb83be3532157c5bd03250a8e6f38e9e8503107c1b58c1521ba12ca12dcf250ea23c9a12bc5a50b5207320f4c1e503be380a0e9cd5103b2358207bc2b1056e0f9407b41bd8e72) (q (ReplayFast.packedGroup 6 0x1e943d687a90cca202439d81b30546058c2c38db30e321c4c07189b706e221bc055403f800a082c0188239009207c44c682a280770f040188005047201240f8820b06b201c40a6815d115e224c2018461059e06041ba82bb044a08c401f8705198a10b44c68ee9007631ea01fc005041605340ae88af1126100c1e08cc9085a2634002820b1dd231fc01dc1bb046500c6002820b08161c74002820b06b21f5c3e8847b08c2080488d8287115e22c4307864303e621fc43d8f910ee600ec01f818109920aec36f83230062228c1d286b5014e0dec39f8743102e210c06080c4807f0014105847b223622bc449830f018207c42fa800501f208c411981ab180100ee10080050416002438e847b223622d44958359050e07cc01d873b0ece06cc2c381f10c0603e4675403b807610fc15c8201000a082c004818108f6446c45787d7000a082c23d80c1102607c407083c3092e004c11880bd046500ee100800504160d6438e847b223622d449586d108c222c47c8877310f622bc143860f0c1a1f4417282e311460b84018837b0d6a00ec35a820104a2218440b873d036500ee368824d102e390a004c3590e3a11ec88d88b512561b4423088b11f221dcc43d82870c1e183445787d10992063415d86df0062228c35a837b04a2218440b873f049d0016004800506da0082002c00500120dcc0f880d9095207f411c813103010026081813322aa053401f8227080a00ec882823908ce0de40028181090205b4118810900a20084236878700120ae416082bf0386417c4a9895912b6224c448892b07a221d41cf8311063a1ea40bb81730eca1bd44df4009820604cc8aa814d007e089c0028181220a08e401d816d021208c413b846706f21f44240883d10ae0022028c03b02da09dc882823922aa0534233810302660de43e880050302120415d88ab12be307a01fc03b22aa053488280050302381c010816d033900ee0f89155029a441411c80050302040c09987870076089c02f8cf4807745540a6910504721e1c0818133080e381c21583250041002631881b2800b00ec0818133001208c424189db029a0de401f8051000a2564833889112a6224c18780e9080e1e1c53d839d0466092c2fe822702121f3c1e886f104ce233a01dc009020604cc4ed814d007e1f5c18780e903e233d410884070f0e0cea004c1b31dfa07c410281030266276c0a68379007e0144002895911220c3c0748db3066e445c2c384070f0e0e741cf824b001211b4703876d0586021c1558305044e05a43ba826d00c6134c0f2803b1b2900264ed814d020604cc01f87d7080e0144002895920ce3bf40f88787061e03a40108085064a00242158233179604f2028c03f08ce046a01fc30f01d2441411c400582a60084161876d1c0e11b418780e9063207e4002814d0f0e24145eb80cd20be014438781c3010e00fc67a838709d500167038489000a0e842b58cf501aa13aa0a9cc1f0237276c0a6405f8236017c0d9897d001207e208dc7af0f8625345e5410382a6040c0c481808207046c081891f03e2121c20f81a3063e00820e1c0130e1e1c6c18480d303f1068e0818487033a25a40a6419d85760d4c11c871d0462121413b839111020f3208dc103047208c413b83c10936089c703842100421c7408d811500260a04704809d03020534242835305760b4c1c88f031ae2220439b85490452038c42e90cb064622e43a18332823708e40f880d9023607c470380210263269c0d941038366068c35281f1044e04c44068239033a040c2098e4902990676074836d134e0082081c131034607c4334841f040a06740818338833b203411c81b303020f3c1ab87451e0a1fe42e1827112da402c0a6413183460c5a084c133033a08c2004c6690932002436581e913b636b40f4899d044e126433480090d960c3c074893f1b66018c01d80d5222e1a348a581f1040a053411c8021038e0d6c38e81f70532150450b40099b5a0d2c6d681f10cd21264102899d04ca04240048a1702621722084d1170386452c6d68db303e2036410280e9094e0c3c08489c1039109964ce81f1093208e40d9890101d2269c4818020826304c40f4cdad19e504c61878dad03e212644ce80e91f1a0c3c07485f500131ce4004819304fa36840988e2083631a842eb82cc832b17fc113418985020ca20b1c35b0729054e0248376811b165c0468156827b089c4b581d4823f1d7c1a840f790e2062455d4085836607e41d6802080ef18141ad835d0416381c0104063815a424c4cc810c80bf09d40f8405b918a20e4040402987363a7c014850b09ea13f46b18e9b1d320164355802f00b6075c30285e110623fb453a85230b360c4c0248e0704c9016e1cd8e9f0052142c6b184fd1d3213d474d805900be00bc367805b010620c44178fed14723aa467884e90cf233da02fc02f0d5617840ea88310a460f4a02dc0290a16358c095811f03ca077c6d4835f1bbd00a602d8d6300c617fc1cd8e9f035e1d6c750805f0a2213dc6d480291d523a6c367813903d2128c6ef87f91d4e0bc436c8e8480bf06bc02d8d6300c60e6c74f81e90bf2181427781111d32377c67e852303aa077c720807701c9016e03185f900b6019c27d8e9b0a0a3a6407b81af07363a7c64b81e90eb63aa475086730cee028404d829313ce3a1402f8da9015a) (ReplayFast.packedGroup 6 0x3c4c6688f290a9a17540388e5a8007153c0358f15000615342ea8e5d00e301bc179406183aa153c06980d10ec21d7c07b806b1ec2000c50a854d0baa05ac73d4057800a07540008597001219cc08f82a6800307540738005001207542cb850f02ae034c068813d00c228540008bf3067e0d0433091190e9226143fc8779184e16a423b83b107520ab2000c00500c23bf418781d50a1e2a6c2fc813d09f2140c2ff80090b2e055c07180d301a2148c08a80810eb21d7c03880cb0542447c1c580e9000220c441788351fda22e444f80571df23bd401784cf093e105c554844315bd015e02b826f015619f44d68f4e81d304f46b78d8d1b06019436d826f093e21cc5548adf15ba227c22184168197032c6b78d891b1a359c03286db043a3f0c13740cb81963d3c7608ef900b2335c36d8eb8819703a4462883917d901c600281d501a6143c54d806101021d7c3ac80090b2e055c0688a15022a0a2c002820703aa04f427c85030bfe191c291829504e6032c0388d991b3e360c2a08e470ce625542d9863480e3000402c88311fda03a47ae8ec11e763d5c0388e471eb503a6017821d14ea3bb477386b31c8e3baa065cf4f1b1a3b245f6898f04390206002830f09f207542fc8597001202042b087511e323c5433986b9223240cc345869f05520c341398690810313e428185230012045478b8d7d1e1e01640178081106220bc7f688b9043a29d40c3867d051609bc7784061800a07542878a9b027a13e428185ff0012165c0ab80cb01a6148c08a80f701d2030c17a8a9100c21d140758ef11e2e35f47878e5f0db600bc4d18081030e20bc15088b91d5a3c12075c0050c8e1b746db8f830e9903a600281d5027a034c07b80090b2e055c06886470a46045407f89b1103a069c37187452232222c551851b014a1bdc6698f2d1de235f478787151359039e00285970012143c0ac40db83aa034c07b406d80da039206cc5ff000902f64658004812b002404a80bc81ab19e40f08d7e81331de404c40cd877e420a060c209040e009205ec04702b102de24c8380813f0d0c0ea409d80e6144204cc51105660f1c71f403b80760d8a047c08f03d6079c6a4408f9ae20794709408b987a1442043c67900090216004815880ff203c0024071805a01fc76d401f9aae07646a44013845a1d4c0bd40098012007c038801306e601de5a882211601004e2fc801280e300241b9808515f2021400f841500ee00241a68b0500e22bfc3208d6508fa0da45794085803e08841b9808506d22c7a042c37306de008400f819f04462d3203bc9d1002501c62ff801280bf17bc07683f6803f004c3028373152e0da45488077003e2a8c038834d15361c743e882bb08c211fc0ff80f1071e1d14420888110fe0b9c7c8892520ca1f143b2401f8026007c02f407786de0082038c0091519017e009860503a900ee05b8634807306bc53380391b0d00c620d83ba803313c400580de8013004c02f81410c0a01c432385ff057a0dbc6d980e3223200640a4834d00122a8c1b7834d152a0084205803a801300c423e8415094222bc43f802105760e641918b67137600245a040718026017c302836f006236cc071814908fa0d340ea8071082a008425088af10fe0e645ab4071802618140ea836f00be00c46d980e302920d34038873b0bd611f4457887f21960082038c1d7002636cc07d91170932198c1eb80e100e20f9c2fc86770ad21a4429040718026198c19b8efd07ae022c0a085ff223204a400c805f06de01c471f8503056501c639b841505de0c8404c40638cc6124476b821b03821c8a02fc14100260dcc1b78149069a017c5aa83bd222e2d340cd8745058a2d2c32386050bf217fc54b8b51169e0af459e84810f5e062a02fd11900250146010871f0395012602481e503b23572024c2eb1bfd00fe1cb88048077118423e84a1116221ec457887f05761b7c4a8823b0176002441f815080631184010402b82f22bd200dcaff04422d3a002c005007633ac015803f003600c4010801300a2060a01fc00500360124015803b04620534362803e8057001400d8049102600ac002820b00360124099803b04620884113840b0026017c7308f0b035610a411985f701b5017e002820b05a20014105801b009208e409981b3007608c432e8221044e0274205801300620084047810b092e19941e188050e761d2402887a50d2e30b412c81f9060e039c16c895304ce083451a402b800a082c01d823103360884113801b013e06cc01d82310cba0014105847f00260124028814f0056038c798830680a306cc00d8049047200c40108005041602ec069827f03f100ee0b6801b83e200146798ced007600140a682470466445c0cd86a5026601dc00d820a807707c40028cf3006203ac0104031806204cc002820b046e017c0c08efd046200ec0028051029a00c4099823700be05d40c0405f80a205340188133083601440a6807102da08c4009800504160d3c4098f0b026e017c43f83cc80bf01440a6807104721c74002820b08c221e44a986df10961dcc125811703ed01460288005041601240b6817080a300140188237026500fe1c580050416042c01dc221044d00c6002820b00620d6411c8071029a057445a892b115e224c7f9840306f201240f8847b040200ec1878497007e3ba448883d10466)))) (q (q (ReplayFast.packedGroup 6 0x39473885631c96376a02ece7d0ec2398400487551d061d6c74082f901ba148c08d8cb1066203947068e551ce2376c36d805d0605014e02980091cc2143c04240539ac200bc0b080091cc21d7c7408053010b1d8473e4053822a13e473885591d0605540d2404b822e141427e804b030a0752025c5031cfa13bc73886cf09fa39e406c81171ac204e40e9804b0392148c065805301da376c08481c7011602144238190838f071c73c41c989b61b040e3c75b1d01070e0388634829b1dc40a641b3938a054c0fa4129821204a200fc1b3003d06ee3ac8d7083570ef463e8b5482df03c404640c98192045c21282af02de046c0e741a786da058a0ccc6ad0f010616065814180e203b2046c0cb029d01d6228899e80c7036427b4047823600a403a8009008e136c0a0853f00c6073c20d82b504e60232031c0f7001204240318157042615a203ac0090d0e097418a82b1083601d40e78efd201905de321863f151505860b0858d02c215fc52541619492161c5ab41298922069c10d408f967605e45b64055830a2cd43c28b3a809b0524026403f8ba636ca01ac071007d00b6004819880530284003401382e606ba003c0d9022e064c08b80d90236001c0168055001203dc0ab80e3000200a46bb8c1d183206bc0098d4b009a05dc3a986b1006a0b5c0888503052a33946c58d871ada218443486db04f2019451c88c30b62420c2748a750a2a0582014c00901ee055c071811b0ebe1d443ad80291a923044606817b1af2023c3588035052a04442818d691aea35cc295821d117a231445c8823193e02ac3ed88f904a1015607b80010326015409481778eba1d7c6c7412981ee00246bb875b1af1015607b8009054201343af808e809b06ac6bf402d822e000400380d901ee00b40c98055009a0a843af8148809b00b407b800902ae04a402685108253046c07b80090222096a02ac02d022e000407b800903ca023c70c82a1041d00b608b8001000e002402a802902521ac4016800901ee055c08d811502f604440bb8059010620c47f6901b0fb61c7c53a81e501ee002470c8e150a06083a0d9c1df03ca37ea02ac00901ee055c04280070236045c08a81b3008609143af875d035e05cc02a80591ce613e473741b3822e0004003811b03ca002407b8157022a1d7c0d7801302e6044402c8e2e82ef079470b4173805a33944318cd6809b03dc026414983ca07ac7124121821e079c6a7404d82ee0484026400781b2045c0508007000203dc00481b30109001e0038129822e02c606c8192800f06fc05080f7010a052405880d902aa1ce405080070236045c07b800902ae098c02480ad085a2844037826d004a0f840b9825702d606ec07481290c6a202438380e5140a1de42a68510837736740f28e3a8163028408d811701ee002403f81db02ae0124058808d015a073c5c780de8293033c050811b022e05240ed81c2829303640aa87390142046c08b81bb1c6e1cb41aa81490387154c02441b39af6077c14c81b31cb906fe08b800083770b241ac80208367010c85a417d822e075408d80d9001235ec6c88007025203a40ab804904c601bc13687591b321b7450287f90c6a05f42f186991e46095a0a2c0db028906b60da8785003506ae0f38d4a834f12440e08578816b002405280b5226d068e31782db04d106761a1817e833719043ec419980fe12ca0cbc0cb04123f0206ac0711011001606a800480c7018c002408d811a00120c7c9dd000906367f7800483130d9400240fd81fa0012058c0b10009061e0d68004819303240024121824200120c1c249000906060cb800482ef063c0024125824a00120bac815000905ce40e800482e326e4002416d942600120b1ca710009057666c800482a7329c0024147828e00120a8d1190009053e7688004829b442c0024141a146001209bd0d1000904ce0cc80048263410c00241298ce6001208fc5f30009046e2fc8004822f1814002410b90160012084c6630009040e408800481ef166400240f18b260012076c67b000903a633b800481cf19d400240db8c920012065c6470009020600484fb0222055a038c661000901ae1a4800480b708744c78cd68023158436980cc800300140ea8597001200040508159027a01ac00880db00ae3c7c54d87451521015e00285970a0603aa008c00500ae1cec00481d50b2e02840ab80e302b2034c03585f9153601c454f86590de2000488c8c5f0a06369c3b485130021015e002805703aa165c00080090142056406980d900d601c47888d7700b2148c08a8661223240cc35d85031e423c34359802f00b629d2038c13d0007000c54b406b800a015c0ea8597001202840ac80d302ae14442a7825b17e601ac0df833f0682081c15882b5074e0132035c00503aa165c00480a102b2015c288854f04b603642fc813d02ae000406d8661118e333c4c2854d100216e42d583b5002d015e00281d50bf200242cb80a102ae1b8400281d50142165c2fc800902ae044412d807302b2034c02b4061800a446462f400386b22a3a000c0050bf200140ea80010142165c004815901a6055c001851100e6044412d8057a00644641544003800a07542cb80090142056429f80d102ae191c001888b1361000e00281d5027a165c00480a102b2153c02b898502ae000412d8111153e1fe403080030eb6) (q (ReplayFast.packedGroup 6 0x1408d80368033003c0198641001a002408d80d3006e01dc0d58005004607940f380210e3a35ec3b0829e802f003c00980f702a200cc06c801b035a0bf405d800d0e1e066c4ad88d507260b1c05080188027003c08b80f70012054403f817102c6062406c8737014212cc866803e801b03dc050800902ae0564056800f0026044c03980410262045c00080f701b2054401484010de20024050815702b202b40078013022601cc002800d0186005c08b8191003606b4019801f0ebe190414f4029801203dc050815702b202b400780130186045c00083cb005a0c02009c00901ee02840ac8157001e045c0808043091e00a408d80310d1a154c0e6838300be004c37c86f704e630ac4ea82ad089615bc88f8385077100c60148043001203dc050815706162752014c0450086002407b80a102ae040408d8049002600a414a80308053010c20d80288027028401c80128093123c8019005024e11543fe404580860f9c035404381fa003c0258af7001e045c00080fd0086012402282fd0df21bdc14a804d00ee196437881a10f5e036400d827b1f590136004806b0f660c32025c1170002046c1108b3d001203dc050815701c6003c03b844301b2006a024c415081a2cf2022c117000202840078009023613e40e78005079606ec0ef87591cad010e08d800901ee02840ab806b0712010601c825a807f01445728048807303dc004815900c6144201bc0f7010100c624786b900120d1422a82cb05ba0ffa00cc00901ee05640528063024a046c04080610a21004e07b800904b5003e0078013025205b40df811b01963bf40848205022e03dc220833700fe445c24c8db3036207440b5856901f200c4069813f0a9a0604075801906a60082018c00f0012071200cc0f7001204fc052817a802703dc004809701a20562007c00f01b603dc00480a102b2004c09480cf0e6e002407b80a102b2004c094804502ae445c34680290062004c00780d901b6002407b80e90142055c0948095023631cc8b485110d76051a009c00901ee003c07480a102ae056488b821301fe03ec08d81171dfa081400c81d102d2004c014818304bd004e0578282801f003c0098028801f00dc4458037001e007400480f70142056406f847106fe0424102862f093200ea01bc0f70236036408b8009006e055419b91171b6600fc0e880fb136225941f387b500f61a243cd8a1f02b100de08d8efd01b204241028117066e445c6d585e3079e0742009c0f70236036405a8155040a068c6d540078db601947694005837e001c01b80a101ee356c00280131afe036408b81d91a96106c0c9400581ee10046cb8005037d004e0df80f71afe036407b8d5b03b2352c009811702a2445c48c8d9514fa03dc0a88071001205640218157015a00940d6816702ca01fc0644037806e028407b8009037e07ec0264037800e00dc02080f70a1e00240ac86f7054203dc28782951ada045c00080f70a1e140c01c81af00ca361c0048d770236055c3468d4b009621bc64f80ab1f520f041878d93039e1d3402b8db704261c243488155017a00a40be8f8900a1012e35b8fed203613cc450404181b2045c07b80090081011e39c8e3480830284288804102b1004e07b8209040e01ec60d4007806e045c07b800900fa019c0df80d902b2001c00985110083018c023401382360a5415080f700fa00240ac81570d1a016c36d823d00de02ec0718059022e0454533808300a620c441783c1117228e40e880ab09d2420c0ad86591036146415f823511c215d44f881b8800f019c025803700b203dc0038503054206bc53382950081001e02580f7037e07946fe80091cb201f40ac8067006e016408a808b000e39d41d5801280a7016408a805280b707947084041822a020c418901b01ee002472c8e6b1ca605cc02d804113e239d429182cf22c239da033c117000207ac07b804b1cc601f407b800902ae0564346814880a73a4c64f404b83be06fa01bc0f70142362c004811702ae056400081df03ca39bc3468e2e8067045c0da8aa2805f045c09e4011822e07540088e790a1635840f58e6909ea39c402c804b1cda00bc0e980d9006639f407b8193126e0e2c1d58da51c9e04ac8368198806700442848e78802300440258e6c802315ec2638033006e148c02981150a1e358401784f91ce20164008805b01063a0c727882f051622e472a80ab061e03aa029c0531ac200cc27c8e7100223a0c02c802f006e046c263857b00ce158c6ed806d1cc21d7c09d8e81149e36dc17884df061e3aec72a406d866a03aa033c0111d06016401b85230066131c2bd80eb00ce393c10e88bd118228e4472908304860a3436d813b1bb639541978e6080cf016401b852300660a2c72a86db053a033409d8e608023016401b852300661584369801105da04ec4648e611fda0a7410e8e4e80a7143c019c033006f014c0b040338af6131c0198115006e36940c6812f026a047428e8d611cc2376c14d84fb00ce04347278e71065e223472a40378066046c73e86ab0eb61d843aa8e811cc23a0c17c80851c0600dc1988e5502be39c4088806d1bb6048c6b04085822a045c06c805d808632dc06b403380ba15ec08d85231cfa131c6d2818d00663e9c3b0851d11821d547308ff511ca3a0c1218085013a376c05380c4813b019c04e40858012) (ReplayFast.packedGroup 6 0x10640eb8a7d03de0574007816f0011004606c802507660024235896f0236075c53e90b9005201740088133003900a6004855b001a23ec027836d06790096004846b12de046c0eb815306ce036453e805d2172004400ec037001a016c04487371b46351c0f18dc0801b046c01b802501b22bfc048809b0182002400e8153000200a40068af502862c12006c46b001a109455b844f00fe00d2014c00901b200740eb802d032600a4235837f076e01fc246829b095900b606c800903ae10940c9401d823603640048033029a121c016846b003a0fd420c807f051e12b200ec009006600b4235814d090e1dc401281d70636154c03483ed03da0f9c00e82070172151c340829b020601d2016d147005900ce0b88008805b1ce410a846f02060512013c009030e1ce439b86ff00c601546e8402580121bb40c3807f01b2010c06581b70027001c0d3802500fe061c0b787370dfe018c6ea400981b200240eb804a801300cc0048027169e004c00a8b4c802700845aa89f312b624ac38e802d0ece20cc5aa87850c820084361840d167a0cb459789f312b214f44a988dd07f601441d181dd1f5a19645a640098066046c0288013001200e62488db108e20814474805300c1004e0138b4f16aa2cf43d781a100250026013803300122cbc0a18b54804f075c02582050072036c08580268073042c01b803315f200e420980b7165d00e601b803301ea00840168af903ae02dc1648193007100460658010806f010401b8117005e2a5a008c0f10281001e0088006800300040d9405d80020172036c071032d01ae000817e80cf00045164065800202ca01dc0710075018e00080be80c301c417d405f8002085a02dc2d5000d01660008c2480af000461b405380021bf2028c0011389013600089fc8097426400340498002425a022cdc7000d010e03881368083087c003403f8256001a01bc225000d00ce1158006805b0d6c003402386ba001a00ac587000f001c06c80250002001c099807f022e06f2003c001148e00040038a45000200cc011835900420d54520802d002900ce00080d90065008e00080d9005a045c0ea84150936292402284631df601044ac847920ce01c4000802d1492058474e873b10121e9482e8008800f000424d8007138a047c000802300671f5c0198a4c80470004016811703aa088451e80710002126c00389c5004600b408b81d5008629240bb804504c2008401f84150f0a0a7c378847b00820d5423181a9006e3b2c3d2834d14822a1c4cc806b0a86341c0db80f31841011600080331515010e000849b000e047c4e24023800200b4524871f00421c3c0118001005a292438d8a528047042c01140378002290a003c037000211ec0038355008200cc3d7802d022e07540d08093082a29243b780c7086209041bd826b139622bc459825320ce2f2c3e686f50ccd00de23d800706aa0104016811703aa105444b88b30442446c01b802080830004016811703aa105408c8a48800f0004016811703aa06843d7847b082a29240038093023200cc003802d022e07540d087af08f6105402084a1115e22cc44988dd20ce1dbc063836b17961f341bd80ab0dea14d2020c02d022e07542308021044200da01fc0011499001e24e80010f5e00b408b81d508f6105452480070c26186430e861f0a2e29b447788f711ba3e4444e89411df60cac3b78bcb0f9a08bc1bd86f5006608fc3334033822e00ca003c001005a045c0ea822100820d6401087af082a292400387570f9a00fc4a14041800200b408b81d503421ebc23d841514921c5c388875d0f9a250444988dd0ede031c1b5824106f61b6c19380aa800f0004016811703aa08841ac802103421ebc5248007018e225401fcf911df600de00080371479005e24c8174800f00b408b81d5044206843d7847b082a01043b788951136224c47a894106d608bc01f8007002e196475e85db040602a430d883c8083000411e802d022e07540d087af082a292421f837b06f201041b588ef11ba3e4412689411df62f2c3e6822f0dea205c49c878d006716b4019404180020de41bd843f047a00b408b81d503421ebc20a8a490db602ac437893b007e010437a8007136e1964127895b11e6252477d8fad0f1a2f2a020c2df0ec500fe000802d149215fc0034033800200cc016849b013d00ce0008033004200de24c817514a500ce000802d03aa0d6416784150936294c000810b016e064c0778038805b0004019849b007e0364004803d14a60004038803308c600fc20a80371b661e14425895912be419c41587cf025a1bc4520811b020a293c0d88297005a1704522403f8002045c513403d81e2054201cc00101c244c47118e2b17ea284410c40378002045c019849b033900ce0b78001148d004e20680128063125c03c402d81e22e6a014c0a30079009603f8c5c8047036c76e401f8aae075200dc0cb068d006624a8106802f19641444013831610bc76540118716045c0c987390022023c5af80550025004600b8b59071601542338e8712b2419c20980110f91005e3c5817907161ce408b819300fe38f2009c58d1c7a021c71a40118f4a05c2007c0110342067c57b400d88d60a92004c001149a08ac5a74005813602440124001822e000400480f70d36003400780f70026054406c81ad0036005c050801905fe))) (q (ReplayFast.packedGroup 4 0x1a443998a9b00be050400a80650ff2007c2828503141200fc0228dcb0e9e3722001c0070002002408b80130006003c00a91310932042c06a8aa30e7636cc0718f9f0041004e0068009000e000408b800f002a036408d80512262126408580d500162a8c88b8db3066e004439c87a7153a1f4400a87850c823c8468a884b1c1a006a008c009022e00e40e8856b00ad003e00081171535003610280088017000400381d500ce000c011818f0062065417b82c90326011a004c0070002045c0354007805e0006007800903ae0004376815d0236002c003800d011a0122006c00701b200240008187001a032c0094007801200040ae800f03ae122c4a2811b03a205a40b584f101b2061c102808701ce03c40038059009a00ec3c1846b004d00360a780088003046c0078001001a00240eb81cf00fe074a007c0d90012003c0c380110e7200040068019003a01540f58120803b1ce4000800d00aa043a00cc41f00110046004800f229605743768187040a00040eb846b083202e41be8e4912da006412a814b0d01003e004800f1c920042007c00f002300dc57f80110236002457a8b010f8e04cc5824011806e00aa007c009000211ac20c80b906fa003c25f8008801f31bc14285308003002403f800103ae02c2000c0d9023600441d780010012) (q (ReplayFast.packedGroup 2 0x40ea400381e200040068009022e000c06c811b000a001c24c8aa3222e36cc19b838d002201b439c8acd009a2a6c00a800b06c23c82003c009002e001601e8009000e0f7c004800d00061ed43dc811b03620364065838d03820f9c1f9806d0386146c0028098800f002400080cb022e126408d80030a02) (ReplayFast.packedGroup 0 0x1170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37651 : (runProg 6 (evenMask 217) (s37651,get4 s37651 0) p37651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h64 h78 h80 h84 h100 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s37651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3246 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4436,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨(R u108 Z2281 108),Z7185,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R Z163 u36 36),Z3538,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z980,Z4852,Z980,Z980⟩,⟨(R u29 Z1564 29),Z6250,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),(R Z7391 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z332,Z3739,Z332,Z332⟩,⟨Z1141,(R (R Z5067 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u100 Z1857 100),Z6578,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2708 113),Z7625,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,(R (R Z4050 u14 14) u78 78),Z488,Z488⟩,⟨(R u93 Z1287 93),Z5245,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2034,Z6834,Z2034,Z2034⟩,(R u60 Z2950 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z783 16),Z4651,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1445,Z6010,Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z7235,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3586,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1030 84),(R (R Z4916 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1628 u64 64),Z6371,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),Z7507,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,Z3806,Z359,Z359⟩,⟨Z1167,(R (R Z5106 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z6662,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z7664,Z2754,Z2754⟩⟩,⟨⟨Z522,(R (R Z4136 u14 14) u78 78),Z522,Z522⟩,⟨Z1335,Z5501,Z1335,Z1335⟩,⟨(R u109 Z2115 109),Z6914,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4754 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1478 29),Z6082,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2335 45),Z7308,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z266,Z3635,Z266,Z266⟩,⟨(R u29 Z1057 29),Z4974,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6442,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z7527,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨Z1194,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1194,Z1194⟩,⟨Z1960,Z6702,Z1960,Z1960⟩,⟨(R u56 Z2793 56),Z7710,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z550,(R (R (R Z4160 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨Z1360,Z5587,Z1360,Z1360⟩,⟨(R u108 Z2174 108),Z6987,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z927,Z4801,Z927,Z927⟩,⟨(R u29 Z1502 29),Z6162,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7342 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z299 u78 78),Z3688,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1117,Z5007,Z1117,Z1117⟩,⟨Z1783,Z6498,Z1783,Z1783⟩,⟨(R u113 Z2604 113),Z7554,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1228 84),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1983,(R Z6778 u64 64),Z1983,Z1983⟩,⟨(R u56 Z2859 56),Z7782,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z571 16),Z4210,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1392,Z5736,Z1392,Z1392⟩,⟨(R u108 Z2217 108),Z7084,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4534,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,Z5974,Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z7206,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3543,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1018 84),(R Z4877 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z7491,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z347,Z3759,Z347,Z347⟩,⟨Z1145,(R (R Z5089 u14 14) u78 78),Z1145,Z1145⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6594,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2720 113),Z7641,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,⟨Z1304,Z5419,Z1304,Z1304⟩,⟨(R u56 Z2044 56),Z6844,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 Z787 16),Z4734,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u84 Z1453 84),(R Z6026 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2318 109),Z7245,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3595,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1034 84),Z4926,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1650,Z6390,Z1650,Z1650⟩,⟨(R u49 Z2524 49),(R Z7511 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,Z3828,Z363,Z363⟩,⟨Z1172,(R (R Z5110 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1935,Z6674,Z1935,Z1935⟩,⟨Z2777,Z7676,Z2777,Z2777⟩⟩,⟨⟨Z529,(R (R Z4142 u14 14) u78 78),Z529,Z529⟩,⟨Z1346,Z5514,Z1346,Z1346⟩,⟨(R u109 Z2128 109),Z6947,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4759 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z6102,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z7314,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z276,Z3644,Z276,Z276⟩,⟨(R u93 Z1082 93),Z4982,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1729,Z6451,Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z7535,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,Z3862,Z389,Z389⟩,⟨Z1198,(R (R Z5136 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1966,Z6752,Z1966,Z1966⟩,⟨(R u127 Z2828 127),Z7727,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z557,(R (R Z4166 u14 14) u78 78),Z557,Z557⟩,⟨Z1370,Z5603,Z1370,Z1370⟩,⟨(R u108 Z2178 108),Z7011,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z953,Z4811,Z953,Z953⟩,⟨(R u29 Z1509 29),Z6186,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7352 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z309,Z3708,Z309,Z309⟩,⟨Z1124,(R Z5030 u103 103),Z1124,Z1124⟩,⟨(R Z1789 u36 36),Z6518,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2614 113),Z7559,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3980 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1233 84),(R (R Z5172 u14 14) u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1990,Z6806,Z1990,Z1990⟩,⟨(R (R u56 Z2865 56) u64 64),Z7804,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z579,Z4318,Z579,Z579⟩,⟨Z1400,Z5845,Z1400,Z1400⟩,⟨(R u108 Z2224 108),Z7091,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,(R Z4590 u103 103),Z750,Z750⟩,⟨(R u60 Z1426 60),Z5983,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),Z7219,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3566,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1022 84),(R (R Z4907 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1591 93),Z6286,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z7497,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3763,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1149,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1149,Z1149⟩,⟨(R u100 Z1867 100),Z6610,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2737 56),Z7652,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4115,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1315,Z5426,Z1315,Z1315⟩,⟨(R Z2052 u36 36),Z6858,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u16 Z797 16),Z4739,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1469 29),Z6046,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z7267,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1038 84),Z4935,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1656 u80 80),Z6406,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),Z7516,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3832,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1181,(R (R Z5118 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1943,Z6682,Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z7680,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z536,(R (R Z4146 u14 14) u78 78),Z536,Z536⟩,⟨Z1351,Z5526,Z1351,Z1351⟩,⟨Z2154,Z6953,Z2154,Z2154⟩,Z3015⟩⟩,⟨⟨⟨Z88,Z3422,Z88,Z88⟩,⟨(R Z907 u20 20),(R (R Z4763 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1490 93),Z6122,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u78 78),Z7323,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z286,Z3651,Z286,Z286⟩,⟨Z1096,Z4989,Z1096,Z1096⟩,⟨(R Z1735 u36 36),Z6470,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z7540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3868,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1204,(R (R Z5142 u14 14) u78 78),Z1204,Z1204⟩,⟨Z1970,(R Z6763 u64 64),Z1970,Z1970⟩,⟨(R u56 Z2843 56),Z7743,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z562,(R (R Z4170 u14 14) u78 78),Z562,Z562⟩,⟨Z1381,Z5632,Z1381,Z1381⟩,⟨Z2189,Z7028,Z2189,Z2189⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u20 20),Z4827,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1531 93),Z6210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7369 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z320,Z3719,Z320,Z320⟩,⟨Z1133,(R (R Z5058 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u100 Z1847 100),Z6538,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2628,Z7574,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,⟨Z1241,(R (R Z5181 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1999,Z6818,Z1999,Z1999⟩,⟨(R u113 Z2921 113),(R Z7811 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4338 u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1404,Z5899,Z1404,Z1404⟩,⟨Z2241,(R Z7151 u64 64),Z2241,Z2241⟩,(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z4615,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1440,Z5997,Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z7230,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3577,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1026 84),(R (R Z4912 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6362,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2515 113),Z7502,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3773,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1158,(R (R Z5100 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u45 Z1886 45),Z6622,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2747 56),(R Z7659 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4130 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,Z5443,Z1327,Z1327⟩,⟨(R u100 Z2074 100),Z6874,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 (R Z803 u14 14) 16),Z4745,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u29 Z1474 29),Z6062,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z7285,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z244,Z3619,Z244,Z244⟩,⟨Z1042,Z4964,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6426,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7521 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3842,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1187,(R (R Z5122 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1950,(R Z6687 u64 64),Z1950,Z1950⟩,⟨(R Z2786 u120 120),Z7692,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z544,(R (R Z4156 u14 14) u78 78),Z544,Z544⟩,⟨Z1356,(R Z5561 u103 103),Z1356,Z1356⟩,⟨(R u108 Z2164 108),Z6971,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z922 84),Z4775,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1496 93),Z6138,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z7335,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3680,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1111,Z5003,Z1111,Z1111⟩,⟨(R u100 Z1751 100),Z6486,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2590 49),Z7544,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3876,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1216 56),(R (R Z5158 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1974,Z6770,Z1974,Z1974⟩,⟨(R u56 Z2850 56),Z7761,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4183 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1385,(R Z5682 u103 103),Z1385,Z1385⟩,⟨(R Z2211 u44 44),Z7054,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3527,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z970 84),Z4838,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1553,Z6242,Z1553,Z1553⟩,⟨(R u108 Z2478 108),(R Z7376 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z325,Z3733,Z325,Z325⟩,⟨Z1137,(R (R Z5062 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6558,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 (R u84 Z2670 84) 100),Z7593,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨Z475,(R Z4018 u103 103),Z475,Z475⟩,⟨(R u29 Z1255 29),Z5220,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z6823,Z2003,Z2003⟩,⟨(R u113 Z2934 113),Z7844,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u108 Z607 108),Z4378,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1409,Z5923,Z1409,Z1409⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7171 u64 64),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4522 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1414,Z5958,Z1414,Z1414⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7187 u64 64),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3539,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z988,Z4854,Z988,Z988⟩,⟨(R u29 Z1565 29),Z6254,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R Z7394 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z334,Z3741,Z334,Z334⟩,⟨Z1142,(R (R Z5068 u14 14) u78 78),Z1142,Z1142⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6582,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2713 113),Z7638,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R Z4051 u14 14) u78 78),Z489,Z489⟩,⟨(R u93 Z1292 93),Z5263,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2038 56),Z6835,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2956⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z784 16),Z4667,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u84 Z1447 84),Z6014,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2313 109),(R Z7237 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3589,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1031 84),(R (R Z4919 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1641,Z6378,Z1641,Z1641⟩,⟨(R u113 Z2521 113),Z7508,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨Z1169,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1169,Z1169⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,⟨Z2768,(R Z7666 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z524,(R (R Z4138 u14 14) u78 78),Z524,Z524⟩,⟨Z1337,Z5509,Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z6927,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4755 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1481 29),Z6086,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2337 45),Z7309,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3639,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1070 93),Z4977,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6446 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z7531,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3859,Z383,Z383⟩,⟨Z1195,(R (R Z5131 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1962,(R Z6706 u64 64),Z1962,Z1962⟩,⟨(R u56 Z2794 56),(R Z7711 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z551,(R (R Z4162 u14 14) u78 78),Z551,Z551⟩,⟨Z1362,Z5593,Z1362,Z1362⟩,⟨(R u108 Z2175 108),(R Z7000 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z928,Z4802,Z928,Z928⟩,⟨(R u29 Z1504 29),(R Z6166 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z7345,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨(R Z1786 u36 36),Z6502,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2605 113),Z7555,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3977 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1229,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1229,Z1229⟩,⟨Z1984,Z6794,Z1984,Z1984⟩,⟨(R (R u56 Z2861 56) u64 64),Z7787,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z573,(R Z4222 u103 103),Z573,Z573⟩,⟨Z1394,Z5796,Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z7086,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4536,Z724,Z724⟩,⟨(R u60 Z1420 60),Z5978,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z7207,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3547,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1019 84),Z4887,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1582 93),Z6274,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3760,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1146,(R (R Z5090 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6598 u64 64),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2726 113),(R Z7642 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,Z4080,Z501,Z501⟩,⟨Z1307,Z5420,Z1307,Z1307⟩,⟨Z2045,Z6848,Z2045,Z2045⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 Z794 16),Z4736,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u84 Z1456 84),Z6030,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2319 109),(R Z7247 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z218,Z3596,Z218,Z218⟩,⟨(R u84 Z1035 84),Z4928,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1653 u80 80),Z6394,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2525 49),Z7512,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3829,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1173,(R (R Z5113 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1936,Z6678,Z1936,Z1936⟩,⟨Z2778,(R Z7677 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z531,(R (R Z4143 u14 14) u78 78),Z531,Z531⟩,⟨Z1347,Z5515,Z1347,Z1347⟩,⟨Z2133,Z6948,Z2133,Z2133⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,(R (R (R Z4760 u14 14) u78 78) u103 103),Z883,Z883⟩,⟨(R u93 Z1486 93),Z6106,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z7316,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z277,Z3645,Z277,Z277⟩,⟨(R u93 Z1083 93),(R Z4983 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1730,Z6454,Z1730,Z1730⟩,⟨Z2575,Z7536,Z2575,Z2575⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨Z1199,(R (R Z5139 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1967,Z6756,Z1967,Z1967⟩,⟨(R u127 Z2831 127),Z7730,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z559,(R (R Z4167 u14 14) u78 78),Z559,Z559⟩,⟨Z1374,Z5606,Z1374,Z1374⟩,⟨Z2181,Z7012,Z2181,Z2181⟩,(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z954,Z4815,Z954,Z954⟩,⟨(R u93 Z1527 93),Z6194,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z7354,Z2435,Z2435⟩⟩,⟨⟨Z310,Z3710,Z310,Z310⟩,⟨Z1125,(R Z5031 u103 103),Z1125,Z1125⟩,⟨(R Z1817 u103 103),Z6526,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z7561,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,(R (R Z5173 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1994,Z6809,Z1994,Z1994⟩,⟨(R (R u56 Z2866 56) u64 64),Z7808,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4326,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1401,Z5875,Z1401,Z1401⟩,⟨(R u108 Z2225 108),Z7093,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3316 u120 120) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z767,(R Z4592 u103 103),Z767,Z767⟩,⟨(R u60 Z1429 60),Z5986,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),Z7227,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z178,Z3572,Z178,Z178⟩,⟨(R u84 Z1023 84),(R (R Z4908 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6291 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2512 113),Z7499,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3764,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1153,(R (R Z5095 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,⟨(R u56 Z2738 56),Z7654,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4122 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨(R u100 Z2067 100),Z6859,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u16 (R Z798 u14 14) 16),Z4740,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u29 Z1470 29),Z6050,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z7268,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1039 84),Z4952,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1657 u80 80),Z6410,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),Z7517,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3833,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1182,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1182,Z1182⟩,⟨Z1945,Z6683,Z1945,Z1945⟩,⟨(R Z2782 u120 120),(R Z7681 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z539,(R (R Z4147 u14 14) u78 78),Z539,Z539⟩,⟨Z1353,Z5527,Z1353,Z1353⟩,⟨Z2156,Z6955,Z2156,Z2156⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,(R (R Z4766 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1491 93),Z6126,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z7324,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z289,Z3672,Z289,Z289⟩,⟨Z1101,Z4991,Z1101,Z1101⟩,⟨(R Z1736 u36 36),Z6474,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2587 49),Z7541,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z402,Z3873,Z402,Z402⟩,⟨(R u56 Z1205 56),(R (R Z5143 u14 14) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1971,Z6765,Z1971,Z1971⟩,⟨(R u56 Z2844 56),Z7744,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z563,(R (R Z4171 u14 14) u78 78),Z563,Z563⟩,⟨Z1382,Z5633,Z1382,Z1382⟩,⟨Z2204,Z7029,Z2204,Z2204⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z967 84),Z4831,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1533 93),Z6214,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2467 108),Z7371,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z321,Z3721,Z321,Z321⟩,⟨Z1134,(R (R Z5059 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u100 Z1848 100),Z6546,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7577 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z462,Z4013,Z462,Z462⟩,⟨(R u84 Z1244 84),(R (R Z5185 u14 14) u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2000,Z6819,Z2000,Z2000⟩,⟨(R u113 Z2927 113),Z7833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4340 u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1406,Z5903,Z1406,Z1406⟩,⟨(R u108 Z2269 108),Z7163,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),Z4616,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u84 Z1441 84),Z5998,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2307 45),Z7232,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3578,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1027 84),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1606,Z6366,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z7503,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3774,Z356,Z356⟩,⟨Z1160,(R (R Z5102 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 Z1905 109),(R Z6626 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),Z7661,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z512,(R (R Z4131 u14 14) u78 78),Z512,Z512⟩,⟨Z1328,Z5458,Z1328,Z1328⟩,⟨(R (R Z2080 u103 103) u120 120),Z6876,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3361,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4749,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1475 29),Z6066,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z7286 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨(R u29 Z1044 29),Z4968,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z7522,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z372,Z3843,Z372,Z372⟩,⟨Z1190,(R (R Z5125 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1954,Z6690,Z1954,Z1954⟩,⟨Z2787,Z7693,Z2787,Z2787⟩⟩,⟨⟨Z545,(R (R (R Z4157 u14 14) u78 78) u103 103),Z545,Z545⟩,⟨Z1357,Z5567,Z1357,Z1357⟩,⟨(R u108 Z2165 108),(R Z6981 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z923 84),(R Z4776 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6146,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2395 45),Z7337,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z296,Z3682,Z296,Z296⟩,⟨Z1112,(R Z5004 u103 103),Z1112,Z1112⟩,⟨Z1763,(R Z6489 u64 64),Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R Z7545 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,⟨(R u56 Z1217 56),(R (R Z5159 u14 14) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1975,Z6771,Z1975,Z1975⟩,⟨(R u56 Z2852 56),Z7763,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z567,(R (R Z4184 u14 14) u78 78),Z567,Z567⟩,⟨Z1389,Z5700,Z1389,Z1389⟩,⟨(R Z2212 u44 44),(R Z7067 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z139,Z3528,Z139,Z139⟩,⟨(R u84 Z971 84),Z4840,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1554 29),Z6245,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z7383,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨Z1138,(R (R Z5064 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6562,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2681,Z7599,Z2681,Z2681⟩⟩,⟨⟨(R Z480 u14 14),(R Z4020 u103 103),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 Z1267 29),Z5229,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,Z6824,Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4388,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,Z5935,Z1410,Z1410⟩,⟨(R u108 Z2275 108),Z7176,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3260 u125 125) 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4527,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,Z5962,Z1416,Z1416⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7203,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3540,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R Z4868 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u29 Z1567 29),Z6258,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z7489,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨Z1143,(R (R Z5071 u14 14) u78 78),Z1143,Z1143⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6586,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2714 113),Z7639,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,(R (R Z4052 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1293 93),Z5283,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2039,Z6836,Z2039,Z2039⟩,(R u60 Z2958 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3331,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u16 Z785 16),Z4687,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u84 Z1450 84),Z6018,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2315 109),Z7240,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨(R u84 Z1032 84),Z4923,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1645,Z6382,Z1645,Z1645⟩,⟨Z2522,Z7509,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z361 16),Z3826,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1170,(R (R Z5108 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1925,(R Z6670 u64 64),Z1925,Z1925⟩,⟨Z2769,Z7673,Z2769,Z2769⟩⟩,⟨⟨Z525,(R (R Z4139 u14 14) u78 78),Z525,Z525⟩,⟨Z1342,Z5510,Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R Z6931 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4756 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z6094,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z7311,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3641,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1076 93),Z4979,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z7533,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,Z3860,Z385,Z385⟩,⟨Z1196,(R (R Z5132 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1963,(R Z6710 u64 64),Z1963,Z1963⟩,⟨(R u56 Z2797 56),Z7725,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z555,(R (R Z4163 u14 14) u78 78),Z555,Z555⟩,⟨Z1368,Z5596,Z1368,Z1368⟩,⟨(R u108 Z2176 108),(R Z7008 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z4804,Z934,Z934⟩,⟨(R u29 Z1505 29),Z6170,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7349,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z303,Z3691,Z303,Z303⟩,⟨Z1119,(R Z5021 u103 103),Z1119,Z1119⟩,⟨(R Z1787 u36 36),Z6510,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2612 113),(R Z7556 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3978 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1230,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1230,Z1230⟩,⟨Z1987,Z6798,Z1987,Z1987⟩,⟨(R (R u56 Z2862 56) u64 64),Z7789,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4314,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1395,Z5809,Z1395,Z1395⟩,⟨(R u108 Z2220 108),Z7087,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3294 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z729 16),Z4546,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u60 Z1423 60),Z5981,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),Z7209,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3550,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u84 Z1020 84),(R (R Z4904 u14 14) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6278,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2509 113),Z7493,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3761,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1147,(R (R Z5091 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u100 Z1863 100),(R Z6599 u64 64),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2731 u125 125),Z7644,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z505,Z4104,Z505,Z505⟩,⟨Z1309,Z5422,Z1309,Z1309⟩,⟨(R u56 Z2046 56),Z6852,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z795 16),Z4737,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1462 u124 124),Z6034,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z7254,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1036 84),(R Z4929 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1654,(R Z6398 u64 64),Z1654,Z1654⟩,⟨(R u49 Z2526 49),Z7513,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1177,(R (R Z5115 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1937,Z6679,Z1937,Z1937⟩,⟨Z2779,Z7678,Z2779,Z2779⟩⟩,⟨⟨Z533,(R (R Z4144 u14 14) u78 78),Z533,Z533⟩,⟨Z1348,Z5516,Z1348,Z1348⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z904 u20 20),(R (R Z4761 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1487 93),Z6114,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z7318,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z283,Z3647,Z283,Z283⟩,⟨Z1091,Z4984,Z1091,Z1091⟩,⟨(R Z1733 u36 36),Z6458,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2576 49),Z7537,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,Z3864,Z395,Z395⟩,⟨Z1201,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1201,Z1201⟩,⟨Z1968,Z6759,Z1968,Z1968⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7731 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z560,(R (R Z4168 u14 14) u78 78),Z560,Z560⟩,⟨Z1377,Z5623,Z1377,Z1377⟩,⟨Z2182,(R Z7015 u64 64),Z2182,Z2182⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z957 u20 20),Z4817,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1528 93),Z6198,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2444 16),(R Z7361 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨Z1127,(R Z5034 u103 103),Z1127,Z1127⟩,⟨(R u100 Z1845 100),(R Z6530 u64 64),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2616 113),(R Z7563 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1238 84),(R (R Z5176 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1995,Z6810,Z1995,Z1995⟩,⟨Z2893,Z7809,Z2893,Z2893⟩⟩,⟨⟨Z593,Z4334,Z593,Z593⟩,⟨Z1402,Z5879,Z1402,Z1402⟩,⟨Z2231,(R Z7094 u64 64),Z2231,Z2231⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z768,Z4595,Z768,Z768⟩,⟨(R u60 Z1432 60),Z5990,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2304 45),Z7228,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3574,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1024 84),(R (R Z4909 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u93 Z1593 93),Z6350,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z7500 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1154,(R (R Z5096 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u45 Z1873 45),Z6617,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2745 56),Z7655,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z509,(R (R Z4123 u14 14) u78 78),Z509,Z509⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨(R u100 Z2069 100),Z6860,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 (R Z799 u14 14) 16),Z4742,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u29 Z1471 29),Z6054,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7269,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1040 84),Z4955,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1658 u80 80),Z6414,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2531 49),Z7518,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z369,Z3835,Z369,Z369⟩,⟨Z1184,(R (R Z5120 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1947,(R Z6685 u64 64),Z1947,Z1947⟩,⟨(R Z2783 u120 120),(R Z7686 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z541,(R (R Z4148 u14 14) u78 78),Z541,Z541⟩,⟨Z1354,Z5537,Z1354,Z1354⟩,⟨(R Z2157 u44 44),Z6957,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z920 84),Z4770,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1493 93),Z6130,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),(R Z7331 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z292,Z3675,Z292,Z292⟩,⟨Z1107,(R Z4994 u103 103),Z1107,Z1107⟩,⟨(R u100 Z1749 100),Z6478,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2588 49),Z7542,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3874,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1210 56),(R (R Z5146 u14 14) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1972,Z6766,Z1972,Z1972⟩,⟨(R u56 Z2846 56),(R Z7747 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z564,(R (R Z4172 u14 14) u78 78),Z564,Z564⟩,⟨Z1383,Z5645,Z1383,Z1383⟩,⟨Z2209,(R Z7030 u64 64),Z2209,Z2209⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z968 84),Z4833,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1535 93),Z6218,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2472 108),Z7372,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z322,Z3722,Z322,Z322⟩,⟨Z1135,(R (R Z5060 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6550,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7584,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z469,Z4014,Z469,Z469⟩,⟨(R Z1251 u120 120),Z5211,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2001,Z6820,Z2001,Z2001⟩,⟨(R u113 Z2928 113),Z7835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4362,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1407,Z5907,Z1407,Z1407⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7165,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R Z4627 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1442,Z5999,Z1442,Z1442⟩,⟨(R u45 Z2309 45),Z7233,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3579,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1028 84),(R (R Z4914 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1620 16),Z6369,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2517 113),Z7504,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,Z3801,Z357,Z357⟩,⟨Z1161,(R (R Z5103 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z6654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),Z7662,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z518,(R (R Z4132 u14 14) u78 78),Z518,Z518⟩,⟨Z1329,Z5459,Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R Z6877 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3365,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4751 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),Z6070,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R Z7291 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z257,Z3632,Z257,Z257⟩,⟨(R u29 Z1051 29),Z4970,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z7523,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3847,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1192,(R (R Z5127 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1956,Z6694,Z1956,Z1956⟩,⟨(R u56 Z2790 56),Z7707,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z546,(R (R (R Z4158 u14 14) u78 78) u103 103),Z546,Z546⟩,⟨Z1358,Z5572,Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z6982,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3469,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z924 84),Z4782,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1500,Z6150,Z1500,Z1500⟩,⟨(R u45 Z2397 45),Z7338,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3684,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨Z1765,(R Z6490 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z7552,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1221 56),(R (R Z5160 u14 14) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1976,Z6774,Z1976,Z1976⟩,⟨(R u56 Z2853 56),(R Z7765 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z568,Z4194,Z568,Z568⟩,⟨Z1390,(R Z5717 u103 103),Z1390,Z1390⟩,⟨(R Z2213 u44 44),Z7082,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z141,Z3531,Z141,Z141⟩,⟨(R u84 Z972 84),(R Z4841 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1555 29),Z6246,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R Z7387 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z329,Z3737,Z329,Z329⟩,⟨Z1139,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6566 u64 64),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u49 Z2682 49),(R Z7611 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z481 u14 14),Z4044,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1281 93),Z5230,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z6825,Z2032,Z2032⟩,⟨(R Z2942 u125 125),(R Z7847 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z618,(R Z4390 u103 103),Z618,Z618⟩,⟨Z1411,Z5939,Z1411,Z1411⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7180,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1417 60),Z5966,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u108 Z2291 108) u124 124),Z7204,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3542,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1017 84),Z4874,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1580 93),Z6262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z7490,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3758,Z343,Z343⟩,⟨Z1144,(R (R Z5088 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u100 Z1860 100),Z6590,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2719 113),Z7640,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4065,Z499,Z499⟩,⟨(R u93 Z1299 93),(R Z5286 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2040 56),Z6840,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨(R u16 Z786 16),(R (R Z4733 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1451,Z6022,Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z7243,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3594,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1033 84),Z4924,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1647,Z6386,Z1647,Z1647⟩,⟨(R u49 Z2523 49),Z7510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3827,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1171,(R (R Z5109 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1931,Z6673,Z1931,Z1931⟩,⟨Z2770,Z7674,Z2770,Z2770⟩⟩,⟨⟨Z528,(R (R Z4140 u14 14) u78 78),Z528,Z528⟩,⟨Z1344,(R Z5513 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6946,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4757 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R Z6098 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z7312,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z270,Z3642,Z270,Z270⟩,⟨(R u93 Z1077 93),Z4980,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z6450,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7534,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨Z1197,(R (R Z5133 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1965,Z6726,Z1965,Z1965⟩,⟨Z2803,(R Z7726 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z556,(R (R Z4164 u14 14) u78 78),Z556,Z556⟩,⟨Z1369,Z5601,Z1369,Z1369⟩,⟨(R u108 Z2177 108),Z7010,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z4805 u103 103),Z936,Z936⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z7350,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z308,Z3707,Z308,Z308⟩,⟨Z1121,Z5027,Z1121,Z1121⟩,⟨(R Z1788 u36 36),Z6514,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2613 113),Z7557,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3979 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1232 84),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1989,Z6802,Z1989,Z1989⟩,⟨(R (R u56 Z2864 56) u64 64),Z7803,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4316,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1396,(R Z5823 u103 103),Z1396,Z1396⟩,⟨(R u108 Z2223 108),Z7089,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3300 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z732 16),Z4547,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1425,Z5982,Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z7212,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3564,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1021 84),(R (R Z4906 u14 14) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1590 93),Z6282,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z7495,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3762,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1148,(R (R Z5093 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6606,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2734,Z7648,Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),Z4113,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1311,(R Z5423 u103 103),Z1311,Z1311⟩,⟨(R u56 Z2050 56),Z6857,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z796 16),Z4738,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1468 29),Z6038,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z7257,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1037 84),Z4931,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1655 u80 80),Z6402,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z7514,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3831,Z366,Z366⟩,⟨Z1180,(R (R Z5116 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1940,Z6681,Z1940,Z1940⟩,⟨Z2780,Z7679,Z2780,Z2780⟩⟩,⟨⟨Z534,(R (R Z4145 u14 14) u78 78),Z534,Z534⟩,⟨Z1349,Z5519,Z1349,Z1349⟩,⟨Z2145,Z6951,Z2145,Z2145⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨Z87,Z3417,Z87,Z87⟩,⟨(R Z906 u20 20),(R (R Z4762 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1489 93),Z6118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7319 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z285,Z3649,Z285,Z285⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨(R Z1734 u36 36),Z6462,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),(R Z7538 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3866,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1203,(R (R Z5141 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1969,Z6761,Z1969,Z1969⟩,⟨(R u56 Z2841 56),Z7737,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z561,(R (R Z4169 u14 14) u78 78),Z561,Z561⟩,⟨Z1380,(R Z5627 u103 103),Z1380,Z1380⟩,⟨Z2187,Z7027,Z2187,Z2187⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z959 u20 20),(R Z4818 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1530 93),Z6202,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u16 Z2450 16),Z7362,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z316,Z3718,Z316,Z316⟩,⟨Z1131,Z5049,Z1131,Z1131⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6534,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2617 113),(R Z7565 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,⟨(R u84 Z1239 84),(R (R Z5178 u14 14) u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1996,Z6814,Z1996,Z1996⟩,⟨Z2916,Z7810,Z2916,Z2916⟩⟩,⟨⟨Z594,Z4336,Z594,Z594⟩,⟨Z1403,Z5883,Z1403,Z1403⟩,⟨Z2235,Z7147,Z2235,Z2235⟩,(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),Z4604,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1434 u20 20),Z5994,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2305 45),Z7229,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3575,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u84 Z1025 84),(R (R Z4910 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6354,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2514 113),Z7501,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1155,(R (R Z5097 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u45 Z1879 45),Z6618,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2746 56),Z7656,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4124 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨Z2071,(R Z6862 u64 64),Z2071,Z2071⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 Z802 16),(R Z4743 u103 103),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1473 29),Z6058,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z7284,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1041 84),Z4957,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z7520,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3837,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1186,(R (R Z5121 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1948,(R Z6686 u64 64),Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z7689,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z543,(R (R Z4155 u14 14) u78 78),Z543,Z543⟩,⟨Z1355,(R Z5560 u103 103),Z1355,Z1355⟩,⟨(R Z2159 u44 44),(R Z6958 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z921 84),Z4771,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1494 93),Z6134,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z7332,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3677,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1108,Z4997,Z1108,Z1108⟩,⟨(R u100 Z1750 100),Z6482,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2589 49),Z7543,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3875,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1211 56),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1973,Z6767,Z1973,Z1973⟩,⟨(R u56 Z2847 56),Z7759,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z565,(R (R Z4182 u14 14) u78 78),Z565,Z565⟩,⟨Z1384,Z5658,Z1384,Z1384⟩,⟨(R Z2210 u44 44),(R Z7035 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z969 84),Z4836,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1552 u78 78),Z6238,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u108 Z2473 108),Z7373,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z323,Z3724,Z323,Z323⟩,⟨Z1136,(R (R Z5061 u14 14) u78 78),Z1136,Z1136⟩,⟨(R u100 Z1850 100),Z6554,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z7585,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨Z473,Z4016,Z473,Z473⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z2002,Z6821,Z2002,Z2002⟩,⟨(R u113 Z2933 113),(R Z7836 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 Z606 108),Z4364,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1408,Z5915,Z1408,Z1408⟩,⟨(R u108 Z2272 108),(R Z7166 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z782 16),(R Z4632 u103 103),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u84 Z1444 84),Z6006,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2310 45),Z7234,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3585,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1029 84),(R (R Z4915 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u16 Z1623 16),Z6370,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),Z7506,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3803,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1165,(R (R Z5104 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z1917 109),Z6658,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),Z7663,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z519,(R (R Z4134 u14 14) u78 78),Z519,Z519⟩,⟨Z1330,Z5476,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R Z6880 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4753 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),Z6078,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z7307,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z263,Z3633,Z263,Z263⟩,⟨(R u29 Z1056 29),(R Z4971 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z7525,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨Z1193,(R (R Z5129 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1957,(R Z6698 u64 64),Z1957,Z1957⟩,⟨(R u56 Z2791 56),Z7708,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z548,(R (R (R Z4159 u14 14) u78 78) u103 103),Z548,Z548⟩,⟨Z1359,Z5579,Z1359,Z1359⟩,⟨Z2170,Z6984,Z2170,Z2170⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3471,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,Z4799,Z926,Z926⟩,⟨(R u29 Z1501 29),Z6154,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z7339,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3686,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1116,Z5006,Z1116,Z1116⟩,⟨Z1782,Z6494,Z1782,Z1782⟩,⟨(R u113 Z2603 113),Z7553,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1222 u20 20),(R (R Z5163 u14 14) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1982,Z6775,Z1982,Z1982⟩,⟨(R u56 Z2856 56),Z7771,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4196,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1391,(R Z5727 u103 103),Z1391,Z1391⟩,⟨(R Z2214 u44 44),Z7083,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3536,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z979,(R Z4851 u103 103),Z979,Z979⟩,⟨(R u29 Z1556 29),Z6247,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z7390,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z331,Z3738,Z331,Z331⟩,⟨Z1140,(R (R Z5066 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u100 Z1856 100),Z6570,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2705,Z7623,Z2705,Z2705⟩⟩,⟨⟨Z483,(R (R Z4049 u14 14) u78 78),Z483,Z483⟩,⟨(R u93 Z1286 93),Z5241,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2033 56),Z6831,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2946,(R Z7848 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4392 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5947,Z1412,Z1412⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7183,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u127 Z3245 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37651 ok37651)
