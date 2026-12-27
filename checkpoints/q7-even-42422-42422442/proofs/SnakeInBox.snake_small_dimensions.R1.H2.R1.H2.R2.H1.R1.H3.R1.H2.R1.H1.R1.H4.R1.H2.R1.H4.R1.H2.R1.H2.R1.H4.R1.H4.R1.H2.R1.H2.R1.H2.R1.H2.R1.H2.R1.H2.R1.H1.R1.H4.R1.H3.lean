import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s20180 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 7084333436405832597532) (lf 548883) (lf 548883)) (node (lf 128105521160329) (lf 8560118002699601379364) (lf 128105521160329) (lf 128105521160329)) (lf 44535120437257) (lf 3391789)) (node (node (lf 95117487743115) (lf 7896017206044386557996) (lf 95117487743115) (lf 95117487743115)) (lf 12953460909) (lf 15101272279) (lf 3187075)) (node (node (lf 47830836387863) (lf 1044926383417786406) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 15638257831) (lf 864783498371137576)) (node (node (lf 1351843) (lf 101166076067876) (lf 1351843) (lf 1351843)) (lf 12953559197) (lf 7986815065) (lf 8264916043329066860560))) (node (node (node (lf 2483200005) (lf 6420223629252828135454) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1108013063494090856) (lf 15772016811) (lf 15772016811)) (lf 1044953874296242312) (lf 3440961)) (node (node (lf 11745239179) (lf 7896071250339426730030) (lf 11745239179) (lf 11745239179)) (lf 1482805) (lf 6510321693) (lf 864780748316999696)) (node (node (lf 31337759301653) (lf 9127706632) (lf 31337759301653) (lf 31337759301653)) (lf 4362543145) (lf 7315742763) (lf 1008901980485607470)) (node (node (lf 99517413499013) (lf 135251071254566) (lf 99517413499013) (lf 99517413499013)) (lf 12819292335) (lf 2097342) (lf 6715317487938654404632))) (node (node (node (lf 13745036271621) (lf 7895990176750040891422) (lf 13745036271621) (lf 13745036271621)) (lf 97318390243469) (lf 16443449555) (lf 3440987)) (node (node (lf 11879456905) (lf 8265105225299742343240) (lf 11879456905) (lf 11879456905)) (lf 134702859460757) (lf 1990885) (lf 734173611149213724)) (node (node (lf 101715094446217) (lf 8560117987306438590472) (lf 101715094446217) (lf 101715094446217)) (lf 864792845495894168) (lf 201218077802542) (lf 963875884313002048)) (node (node (lf 127005338443943) (lf 12348932152) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 3408145) (lf 8264916047727113371672))) (node (node (node (lf 900803498022609028) (lf 7084333443002902364200) (lf 900803498022609028) (lf 900803498022609028)) (lf 11879702699) (lf 12618104422856315822102) (lf 3211625)) (node (node (lf 99516339626131) (lf 13153894427) (lf 99516339626131) (lf 99516339626131)) (lf 93696104703966975552176150) (lf 6778560549) (lf 756694358199435294)) (node (node (lf 10478164998020038606860) (lf 127552744914956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1466539) (lf 958517) (lf 8264825971336519286800)) (node (node (lf 57728185999369) (lf 134155988795496) (lf 57728185999369) (lf 57728185999369)) (lf 1459221259480481796) (lf 3408159) (lf 8265105198911463276568)))) (node (node (node (node (lf 1335429) (lf 7896017197248293535772) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 828759099599945766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57730333810761) (lf 3309875)) (node (node (lf 86321394720901) (lf 8265006130714777223212) (lf 86321394720901) (lf 86321394720901)) (lf 12953460881) (lf 15101272265) (lf 3416479)) (node (node (lf 100615582834835) (lf 1098979474550980664) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558553) (lf 1908841) (lf 810742501865848876)) (node (node (lf 1351717) (lf 11006754852) (lf 1351717) (lf 1351717)) (lf 864795044384964764) (lf 7047159865) (lf 7084360451406527102992))) (node (node (node (lf 10000343173) (lf 7379454321087469649950) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 1044953867785797712) (lf 59926403964965) (lf 59926403964965)) (lf 1933452) (lf 3547567)) (node (node (lf 1433745) (lf 7084369478396991160372) (lf 1433745) (lf 1433745)) (lf 64325255864357) (lf 6376054815) (lf 734173610880778264)) (node (node (lf 48932092846103) (lf 6125057697579801018376) (lf 48932092846103) (lf 48932092846103)) (lf 101717107974313) (lf 7315742765) (lf 900818892459933748)) (node (node (lf 8412526040113757855906) (lf 1441872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1564847) (lf 17248821441) (lf 8264843990133075312664))) (node (node (node (lf 79791760605864921497911300) (lf 7379508364282998194206) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739076749) (lf 16443449541) (lf 3375457)) (node (node (lf 3422724115) (lf 96767426232328) (lf 3422724115) (lf 3422724115)) (lf 9002839869819446395028) (lf 1892515) (lf 810737553593761820)) (node (node (lf 972878684850667668) (lf 972852292208951304) (lf 972878684850667668) (lf 972878684850667668)) (lf 516147) (lf 17248886961) (lf 1008911876090257472)) (node (node (lf 1035927981128999074) (lf 134153572876356) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 9445602264933595545776) (lf 3293461) (lf 7895990173451506008088))) (node (node (node (lf 2885787659) (lf 7084369471799921393704) (lf 2885787659) (lf 2885787659)) (lf 855780697969082534) (lf 16577650839) (lf 3195245)) (node (node (lf 99516339658901) (lf 15570526312) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 15638241445) (lf 819741998096760862)) (node (node (lf 103364630364300) (lf 17181016076) (lf 103364630364300) (lf 103364630364300)) (lf 4362575925) (lf 2023543) (lf 8264843985735028801552)) (node (node (lf 101716168335525) (lf 135255768875116) (lf 101716168335525) (lf 101716168335525)) (lf 15369576645) (lf 3178789) (lf 6715326497336932417564)))) (node (node (node (node (lf 89070240874628) (lf 8264961085922410414108) (lf 89070240874628) (lf 89070240874628)) (node (lf 3154485291) (lf 8707691956389057855526) (lf 3154485291) (lf 3154485291)) (lf 14564270277) (lf 3408183)) (node (node (lf 10537279629) (lf 7084360467899201519662) (lf 10537279629) (lf 10537279629)) (lf 7717969971) (lf 1008925627905540248) (lf 3383707)) (node (node (lf 100615985488019) (lf 91268592222216) (lf 100615985488019) (lf 100615985488019)) (lf 3825655833) (lf 13282128667113555558440) (lf 963864884029186092)) (node (node (lf 88253503491431971867082756) (lf 11812519974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592287) (lf 208914994790460) (lf 8264961079325340647440))) (node (node (node (lf 11074117765) (lf 6715389548831227346974) (lf 11074117765) (lf 11074117765)) (lf 11068532865973856059404) (lf 184724396580936) (lf 3178833)) (node (node (lf 1433759) (lf 8265042163909842763828) (lf 1433759) (lf 1433759)) (lf 93091568025198314593337364) (lf 1585320401323098192) (lf 783715955561054232)) (node (node (lf 10330573028832560988180) (lf 9002749773083725561864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 101717107875993) (lf 15906726061) (lf 1008905279020490804)) (node (node (lf 1368103) (lf 1441902) (lf 1368103) (lf 1368103)) (lf 1441187619047702584) (lf 3449251) (lf 7084261376612771282968))) (node (node (node (lf 110510650499205) (lf 7896026205547059920926) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488486540) (lf 134154915823812) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 747682759690207244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 1089999768121016482) (lf 864780749122306076)) (node (node (lf 253979) (lf 7231790286609372577804) (lf 253979) (lf 253979)) (lf 11584834534455200006170) (lf 140753327947952) (lf 1008923970718318659)) (node (node (lf 22542605918217) (lf 16375513168) (lf 22542605918217) (lf 22542605918217)) (lf 1153027620096901296) (lf 3522841) (lf 7896017195049270280216))) (node (node (node (lf 1155085) (lf 8265006128515753967656) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 6510288983) (lf 3211631)) (node (node (lf 12147957909) (lf 16509747227) (lf 12147957909) (lf 12147957909)) (lf 135802102669463) (lf 16443547813) (lf 963859941058854942)) (node (node (lf 1288081172555055126) (lf 118757188632596) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 4094074925) (lf 16577880247) (lf 6715326490739862650896)) (node (node (lf 101716168335497) (lf 135256305746036) (lf 101716168335497) (lf 101716168335497)) (lf 1761481) (lf 3309861) (lf 8264852999531353325596)))) (node (node (node (node (lf 4630585349) (lf 7896107269240841109532) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 101166881816632) (lf 11745468587) (lf 11745468587)) (lf 14564270217) (lf 3506491)) (node (node (lf 11610988677) (lf 7084369475098456277038) (lf 11610988677) (lf 11610988677)) (lf 16308936883) (lf 12765570287955020955674) (lf 774708755769425936)) (node (node (lf 963870386017198226) (lf 9127460872) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339638497305) (lf 15638241449) (lf 819750800632234030)) (node (node (lf 88255274414894044026257412) (lf 127554489745446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575607) (lf 17249001663) (lf 8265105194513416765456))) (node (node (node (lf 2617319431) (lf 6641611579735509680158) (lf 2617319431) (lf 2617319431)) (lf 95119232770189) (lf 1728659) (lf 3424599)) (node (node (lf 149534722326536) (lf 8265105215404137693238) (lf 149534722326536) (lf 149534722326536)) (lf 103916265447589) (lf 876647) (lf 864780748853870616)) (node (node (lf 101715094462613) (lf 882802293115224072) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 1941677) (lf 1008906383028650038)) (node (node (lf 56628540203047) (lf 12348686392) (lf 56628540203047) (lf 56628540203047)) (lf 175926223011896) (lf 3211529) (lf 7379454317788934766616))) (node (node (node (lf 110511187435657) (lf 8265006123018195828766) (lf 110511187435657) (lf 110511187435657)) (lf 61026049810471) (lf 134154915709076) (lf 3228003)) (node (node (lf 10182836929063844724740) (lf 1441819) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 65424633159703) (lf 7852630117) (lf 963859940924637212)) (node (node (lf 1269899) (lf 11812306956) (lf 1269899) (lf 1269899)) (lf 1548443) (lf 1108019665060905138) (lf 6641512492847125954576)) (node (node (lf 57727112241161) (lf 134154915053656) (lf 57727112241161) (lf 57727112241161)) (lf 1613893) (lf 3473693) (lf 8264961083723387158552))) (node (node (node (lf 24740957921293) (lf 7895990184446622285868) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 6510288969) (lf 3482023)) (node (node (lf 12147925125) (lf 747687708499165220) (lf 12147925125) (lf 12147925125)) (lf 9076653869361651925142) (lf 7047274535) (lf 774711505823563816)) (node (node (lf 303139) (lf 101165136543766) (lf 303139) (lf 303139)) (lf 499757) (lf 1112522164304265398) (lf 7895963147455695224848)) (node (node (lf 128104447385737) (lf 6789149506826970382372) (lf 128104447385737) (lf 128104447385737)) (lf 15436792008) (lf 3375401) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7895990175650529263644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 9002839860469435924516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 57730333745221) (lf 3457325)) (node (node (lf 9731940491) (lf 8264952087519248678956) (lf 9731940491) (lf 9731940491)) (lf 11879686289) (lf 14564384969) (lf 3219847)) (node (node (lf 47832447000599) (lf 101166881374235) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 2023655) (lf 963862690173468712)) (node (node (lf 1368227) (lf 11006509092) (lf 1368227) (lf 1368227)) (lf 12685058221) (lf 7852597337) (lf 6641611572038928285712))) (node (node (node (lf 4630683653) (lf 6641584558137745408030) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 972885277557784644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15906414733) (lf 3473729)) (node (node (lf 1187979) (lf 8265006131814288850990) (lf 1187979) (lf 1187979)) (lf 29140480991253) (lf 761885) (lf 963849490866397200)) (node (node (lf 48929945346069) (lf 134149546344456) (lf 48929945346069) (lf 48929945346069)) (lf 4362543129) (lf 15906726059) (lf 819754099167117364)) (node (node (lf 125906229502117) (lf 17181229094) (lf 125906229502117) (lf 125906229502117)) (lf 12819292319) (lf 2015422) (lf 7084252369413516525592))) (node (node (node (lf 22541666230281) (lf 8264925058224903012382) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577765) (lf 14564352149) (lf 3490139)) (node (node (lf 97316510998665) (lf 10402988040) (lf 97316510998665) (lf 97316510998665)) (lf 6936804533563976614036) (lf 1876131) (lf 711654507528044572)) (node (node (lf 119309428007061) (lf 882780299124572168) (lf 119309428007061) (lf 119309428007061)) (lf 864792845361676440) (lf 17248919785) (lf 963875879145463872)) (node (node (lf 819750800968704162) (lf 134152767569976) (lf 819750800968704162) (lf 819750800968704162)) (lf 141300197728433) (lf 3457297) (lf 6641611576436974796824))) (node (node (node (lf 900812294115631236) (lf 8264925063722461151272) (lf 900812294115631236) (lf 900812294115631236)) (lf 105015240155303) (lf 12618104422856248672278) (lf 3228009)) (node (node (lf 10537312403) (lf 13154607172) (lf 10537312403) (lf 10537312403)) (lf 93696104730989123407757334) (lf 15906709733) (lf 774708756708950046)) (node (node (lf 103914386137229) (lf 129751768203276) (lf 103914386137229) (lf 103914386137229)) (lf 1400987) (lf 16443662517) (lf 6641530507245635469328)) (node (node (lf 10920940896786378440740) (lf 135255500439656) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1646789) (lf 3440927) (lf 6346391615862070296604)))) (node (node (node (node (lf 1204363) (lf 8264952078723155656732) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123400) (lf 972874287676063782) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 48933703852041) (lf 3391797)) (node (node (lf 95117487743109) (lf 8265042159511796252716) (lf 95117487743109) (lf 95117487743109)) (lf 7084346957107568115856) (lf 15101272217) (lf 3441021)) (node (node (lf 100615985504407) (lf 76974940848136) (lf 100615985504407) (lf 100615985504407)) (lf 4362543159) (lf 7047274537) (lf 819749701120606252)) (node (node (lf 29140078370853) (lf 134151425392676) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 1693418338862825528) (lf 7896017190651223769104))) (node (node (node (lf 11074084997) (lf 8264898036627138740254) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1099005860212703312) (lf 59926403915789) (lf 59926403915789)) (lf 15839297676) (lf 3178821)) (node (node (lf 11745353867) (lf 8264961099116549947444) (lf 11745353867) (lf 11745353867)) (lf 64325255864341) (lf 1585320401457348696) (lf 711652308504789016)) (node (node (lf 48929945329673) (lf 792723703497785352) (lf 48929945329673) (lf 48929945329673)) (lf 101717107974297) (lf 7315693613) (lf 963869287243235380)) (node (node (lf 8412490009117514285188) (lf 14496956504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564831) (lf 3162371) (lf 6346391613663047041048))) (node (node (node (lf 79791760605869319544422404) (lf 7896017198347805163550) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 6936768500368374268044) (lf 14564237461) (lf 3408225)) (node (node (lf 3422740499) (lf 828747552714588168) (lf 3422740499) (lf 3422740499)) (lf 9002857884217955877012) (lf 1990891) (lf 810733699330375708)) (node (node (lf 972878684850667656) (lf 1044909887320621064) (lf 972878684850667656) (lf 972878684850667656)) (lf 516139) (lf 17181802728) (lf 963880277192015939)) (node (node (lf 1035927981531652258) (lf 135253084520516) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1153027620231151800) (lf 3408153) (lf 8264925054926368129048))) (node (node (node (lf 1155211) (lf 8264961092519480180776) (lf 1155211) (lf 1155211)) (lf 106114751783085) (lf 1108004270019068054) (lf 3244397)) (node (node (lf 10537345173) (lf 15838961772) (lf 10537345173) (lf 10537345173)) (lf 135802505339063) (lf 15906676933) (lf 864780749256523806)) (node (node (lf 846763051944411276) (lf 82473304375316) (lf 846763051944411276) (lf 846763051944411276)) (lf 4362575917) (lf 7986896951) (lf 6198817656675055681552)) (node (node (lf 101716705222823) (lf 17181802604) (lf 101716705222823) (lf 101716705222823)) (lf 13490495621) (lf 3195173) (lf 7084261378811794538524)))) (node (node (node (node (lf 872488965) (lf 7379562406379015110684) (lf 872488965) (lf 872488965)) (node (lf 3154468875) (lf 828753598283710502) (lf 3154468875) (lf 3154468875)) (lf 15638012101) (lf 3424567)) (node (node (lf 11611021453) (lf 7379508373079091216430) (lf 11611021453) (lf 11611021453)) (lf 92487031301390908245950482) (lf 778333) (lf 734170311808974864)) (node (node (lf 118209782210711) (lf 11812274184) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542185) (lf 15638257865) (lf 1008900885470511148)) (node (node (lf 88255274414894044227608610) (lf 101166210285606) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 4228309039) (lf 208914994659388) (lf 7896071233846752313360))) (node (node (node (lf 13221601413) (lf 7379472335485979164702) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 184723389874192) (lf 3293521)) (node (node (lf 95668115996810) (lf 8265105214304626065460) (lf 95668115996810) (lf 95668115996810)) (lf 101716973740197) (lf 1843416) (lf 810737553325326360)) (node (node (lf 10330573028832560988168) (lf 792724803009429512) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115288703145) (lf 15906726061) (lf 864791194952532022)) (node (node (lf 30239724216359) (lf 16376004724) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047702584) (lf 3514795) (lf 7895918115857467949080))) (node (node (node (lf 92919001325701) (lf 8264961087021922041886) (lf 92919001325701) (lf 92919001325701)) (lf 8707709974640019669132) (lf 118761350267028) (lf 3514795)) (node (node (lf 1220629) (lf 9932333076) (lf 1220629) (lf 1220629)) (lf 31339772698647) (lf 7315726437) (lf 864776894858919964)) (node (node (lf 1286299) (lf 792716007184711692) (lf 1286299) (lf 1286299)) (lf 1564861) (lf 16577896691) (lf 5829855753602429288464)) (node (node (lf 57727112241189) (lf 16509747280) (lf 57727112241189) (lf 57727112241189)) (lf 565315) (lf 3375389) (lf 8264952076524132401176))) (node (node (node (lf 15944059559947) (lf 8265042157312772997160) (lf 15944059559947) (lf 15944059559947)) (lf 11879702697) (lf 53332287348761) (lf 3244399)) (node (node (lf 99516339626117) (lf 16510050422) (lf 99516339626117) (lf 99516339626117)) (lf 135801968320663) (lf 15369543845) (lf 963857187447791646)) (node (node (lf 10551960982613777399830) (lf 134150351650836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4094074909) (lf 16577781975) (lf 7379409277394614468624)) (node (node (lf 101716705222821) (lf 17181868148) (lf 101716705222821) (lf 101716705222821)) (lf 1892553) (lf 3162407) (lf 7084306414808068325404)))) (node (node (node (node (lf 1409392645) (lf 8265042150715703230492) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 107763951337540) (lf 11611234443) (lf 11611234443)) (lf 15638012041) (lf 3350935)) (node (node (lf 11611119757) (lf 7896026214343152943150) (lf 11611119757) (lf 11611119757)) (lf 12282388627) (lf 1728667) (lf 783715955024183312)) (node (node (lf 963870386419859607) (lf 118756383326216) (lf 963870386419859607) (lf 963870386419859607)) (lf 3825639465) (lf 15638012073) (lf 864786796906020910)) (node (node (lf 99517413531813) (lf 129753513033766) (lf 99517413531813) (lf 99517413531813)) (lf 12953575599) (lf 2097398) (lf 5829873772398985314328))) (node (node (node (lf 2617434119) (lf 6715398556030482104350) (lf 2617434119) (lf 2617434119)) (lf 130303739125925) (lf 16309215443) (lf 3539287)) (node (node (lf 149538950225932) (lf 7896107289032050409536) (lf 149538950225932) (lf 149538950225932)) (lf 103916265447573) (lf 106994141370981130044981282) (lf 963853888912908312)) (node (node (lf 101715094462601) (lf 96766150705160) (lf 101715094462601) (lf 101715094462601)) (lf 864792845495992488) (lf 201218077835366) (lf 1008906378532118582)) (node (node (lf 88859811084653856798556166) (lf 118759604551736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389105) (lf 3293449) (lf 7895963151853741735960))) (node (node (node (lf 110512261177481) (lf 8265042151815214858270) (lf 110512261177481) (lf 110512261177481)) (lf 1360121175480811558) (lf 1761367) (lf 3260771)) (node (node (lf 10182836931262867980292) (lf 1441947) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 93694038668630720082395158) (lf 7315693637) (lf 963856087936163868)) (node (node (lf 1286173) (lf 101164465455116) (lf 1286173) (lf 1286173)) (lf 1564851) (lf 2007157) (lf 6715299469142098378768)) (node (node (lf 31338833158153) (lf 135254426697816) (lf 31338833158153) (lf 31338833158153)) (lf 1459221259681833026) (lf 3490077) (lf 7896071238244798824472))) (node (node (node (lf 24740957888517) (lf 8264925065921484406828) (lf 24740957888517) (lf 24740957888517)) (lf 97318390276241) (lf 53332287234073) (lf 3252619)) (node (node (lf 6641530511650192507012) (lf 1044925283906158628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 7449927719) (lf 783718705078321192)) (node (node (lf 319523) (lf 118757322850326) (lf 319523) (lf 319523)) (lf 499741) (lf 7986913385) (lf 8264898028930557345808)) (node (node (lf 101716705222793) (lf 8560036937906308562980) (lf 101716705222793) (lf 101716705222793)) (lf 1646665) (lf 3457321) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 1138821) (lf 8264925057125391384604) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123428) (lf 1153022670682914852) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933166948361) (lf 3359023)) (node (node (lf 95118293049483) (lf 8264961094718503436332) (lf 95118293049483) (lf 95118293049483)) (lf 12953460905) (lf 14564384921) (lf 3375485)) (node (node (lf 47832447049751) (lf 11812429904) (lf 47832447049751) (lf 47832447049751)) (lf 3825655861) (lf 16577781927) (lf 1008898686447255592)) (node (node (lf 1400995) (lf 118758262374436) (lf 1400995) (lf 1400995)) (lf 12685058205) (lf 7852597305) (lf 7895990169053459496976))) (node (node (node (lf 4630814725) (lf 6715371534432717832222) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1044942872669454404) (lf 1417261) (lf 1417261)) (lf 1933508) (lf 3506497)) (node (node (lf 11745353873) (lf 8265042160611307880494) (lf 11745353873) (lf 11745353873)) (lf 64324987412517) (lf 6510338135) (lf 1008885487811190800)) (node (node (lf 31337759301641) (lf 135249057988616) (lf 31337759301641) (lf 31337759301641)) (lf 3825541145) (lf 15839617194) (lf 864790095440904244)) (node (node (lf 125906229436549) (lf 12349472824) (lf 125906229436549) (lf 125906229436549)) (lf 1564855) (lf 2105569) (lf 7379400274593406222360))) (node (node (node (lf 40133852274697) (lf 6715425577628246376478) (lf 40133852274697) (lf 40133852274697)) (lf 103915728511117) (lf 16443400389) (lf 3539291)) (node (node (lf 96766755176584) (lf 738675560167014408) (lf 96766755176584) (lf 96766755176584)) (lf 9002857885867424759972) (lf 1925351) (lf 756694358065217564)) (node (node (lf 119309428007049) (lf 7969876220142187741192) (lf 119309428007049) (lf 119309428007049)) (lf 516157) (lf 15906709681) (lf 1008911876090232867)) (node (node (lf 8486322024707362447522) (lf 135252279214136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 141300197695665) (lf 3195157) (lf 7084333434206809341976))) (node (node (node (lf 900812294652502148) (lf 7084360464600666636328) (lf 900812294652502148) (lf 900812294652502148)) (lf 11879702695) (lf 16577667287) (lf 3342697)) (node (node (lf 12147925139) (lf 14496235547) (lf 12147925139) (lf 12147925139)) (lf 101717107957927) (lf 16443580645) (lf 783715955963707422)) (node (node (lf 86321998758028) (lf 134149814779916) (lf 86321998758028) (lf 86321998758028)) (lf 855787295240175770) (lf 16443547829) (lf 7084252365015470014480)) (node (node (lf 10920940896786378440712) (lf 17181769832) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 15369576645) (lf 3473695) (lf 6420178592157042720796)))) (node (node (node (node (lf 1335435) (lf 7084369465202851627036) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034107016) (lf 1044931881714122790) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729796874249) (lf 3424565)) (node (node (lf 9731940485) (lf 8265105209906579554348) (lf 9731940485) (lf 9731940485)) (lf 1466419) (lf 14564270233) (lf 3506557)) (node (node (lf 118208171548823) (lf 81372987424776) (lf 118208171548823) (lf 118208171548823)) (lf 31339772715033) (lf 7047258153) (lf 864785697394393132)) (node (node (lf 55528357437477) (lf 135250937036836) (lf 55528357437477) (lf 55528357437477)) (lf 4362592311) (lf 1693418338862694456) (lf 8264952072126085890064))) (node (node (node (lf 13221568645) (lf 6420241643651337650206) (lf 13221568645) (lf 13221568645)) (lf 11068316684945203691532) (lf 15839297676) (lf 3195205)) (node (node (lf 1302667) (lf 7896071253637961613364) (lf 1302667) (lf 1302667)) (lf 64324987297813) (lf 1585320401457348688) (lf 756694357796782104)) (node (node (lf 48932092846101) (lf 6789140484234552836104) (lf 48932092846101) (lf 48932092846101)) (lf 106115288719529) (lf 1639370194860933164) (lf 963869282075697204)) (node (node (lf 8412526037914533249156) (lf 15570698344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581121) (lf 3293443) (lf 6420178589958019465240))) (node (node (node (lf 84122371432581) (lf 8264952079822667284510) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486564) (lf 16443449493) (lf 3440993)) (node (node (lf 10134659219) (lf 1044920334828765192) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424645268) (lf 1925283) (lf 819744752848519196)) (node (node (lf 972878684850651272) (lf 8560262102494514708488) (lf 972878684850651272) (lf 972878684850651272)) (lf 516123) (lf 15839592624) (lf 1008916274136809539)) (node (node (lf 1384489) (lf 14496235600) (lf 1384489) (lf 1384489)) (lf 1153027620231151792) (lf 3424537) (lf 6715425574329711493144))) (node (node (node (lf 11476770955) (lf 7379562412976084877352) (lf 11476770955) (lf 11476770955)) (lf 97318524526737) (lf 1777753) (lf 3342701)) (node (node (lf 99516071190661) (lf 16375513115) (lf 99516071190661) (lf 99516071190661)) (lf 101717107859607) (lf 15906676901) (lf 864777994370547742)) (node (node (lf 1302559) (lf 11812372500) (lf 1302559) (lf 1302559)) (lf 4362575901) (lf 7986667575) (lf 6346391609265000529936)) (node (node (lf 97318121824393) (lf 16509747310) (lf 97318121824393) (lf 97318121824393)) (lf 1876165) (lf 3227941) (lf 7379409283991684235292)))) (node (node (node (node (lf 1409359877) (lf 7896071240443822080028) (lf 1409359877) (lf 1409359877)) (node (lf 7181033515) (lf 1098969576328790054) (lf 7181033515) (lf 7181033515)) (lf 13490495625) (lf 3359035)) (node (node (lf 95118293049477) (lf 7896017207143898185774) (lf 95118293049477) (lf 95118293049477)) (lf 12282405043) (lf 761883) (lf 734173610343907344)) (node (node (lf 819742003801809042) (lf 101164197019656) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737953542169) (lf 15638257833) (lf 1008900880973979692)) (node (node (lf 88255274378863047984037892) (lf 11140726822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228309023) (lf 208914457788476) (lf 8265006115321614434320))) (node (node (node (lf 11074183301) (lf 7895981169550786134046) (lf 11074183301) (lf 11074183301)) (lf 97318390292621) (lf 1761491) (lf 3359063)) (node (node (lf 1187857) (lf 8265006136212335362102) (lf 1187857) (lf 1187857)) (lf 101716973740181) (lf 17181712600) (lf 819744752580083736)) (node (node (lf 10330573028832560971784) (lf 6789149491433807593480) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 106115288703129) (lf 1941733) (lf 864791188510081078)) (node (node (lf 56628003282983) (lf 16510222454) (lf 56628003282983) (lf 56628003282983)) (lf 175926223028284) (lf 3547567) (lf 8264852997332330070040))) (node (node (node (lf 110511187370117) (lf 7379562407478526738462) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488437388) (lf 134154915823764) (lf 3539297)) (node (node (lf 15944596496403) (lf 11007123492) (lf 15944596496403) (lf 15944596496403)) (lf 65424767508503) (lf 7047258181) (lf 900809546141335580)) (node (node (lf 1302683) (lf 90169349013516) (lf 1302683) (lf 1302683)) (lf 1548467) (lf 16577880275) (lf 6346364587667236257808)) (node (node (lf 31338833174537) (lf 2097232) (lf 31338833174537) (lf 31338833174537)) (lf 614467) (lf 3391773) (lf 7084369463003828371480))) (node (node (node (lf 24740957888523) (lf 8265105207707556298792) (lf 24740957888523) (lf 24740957888523)) (lf 12953460911) (lf 5973401673) (lf 3285391)) (node (node (lf 10537312389) (lf 2097179) (lf 10537312389) (lf 10537312389)) (lf 7010591510958326464662) (lf 9003074085041038983332) (lf 1008895937332641822)) (node (node (lf 1288081174635470874) (lf 135249863294996) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 499765) (lf 16577781943) (lf 7895918111459421437968)) (node (node (lf 97318121808009) (lf 17181884534) (lf 97318121808009) (lf 97318121808009)) (lf 15503909065) (lf 3211559) (lf 8264898035527627112476)))) (node (node (node (node (lf 2483134469) (lf 8265105201110486532124) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 118759067680848) (lf 15772000427) (lf 15772000427)) (lf 128106595131529) (lf 3375425)) (node (node (lf 6346382602072256233604) (lf 8264961095818015064110) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16308953267) (lf 1720474) (lf 810737552788455440)) (node (node (lf 963870386419851410) (lf 127552476479496) (lf 963870386419851410) (lf 963870386419851410)) (lf 3825639449) (lf 1049465172316979368) (lf 963865983540813870)) (node (node (lf 95119098552453) (lf 11140972582) (lf 95119098552453) (lf 95119098552453)) (lf 12953575583) (lf 17181884606) (lf 6346382606463792283672))) (node (node (node (lf 1122313) (lf 7084333437505344225310) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 14430134419) (lf 3359067)) (node (node (lf 9731940489) (lf 8265042170506912530496) (lf 9731940489) (lf 9731940489)) (lf 101716973625493) (lf 1892581) (lf 1008895936929988632)) (node (node (lf 119307280507017) (lf 972874285662797832) (lf 119307280507017) (lf 119307280507017)) (lf 864792845495992472) (lf 1648378493627318318) (lf 900825489529700416)) (node (node (lf 88859811120682653817520134) (lf 127555697705016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 141300197744817) (lf 3326217) (lf 8264898033328603856920))) (node (node (node (lf 110512261243017) (lf 8265105202209998159902) (lf 110512261243017) (lf 110512261243017)) (lf 1360147564766552102) (lf 12618104422856315822162) (lf 3309923)) (node (node (lf 99516071190675) (lf 12348489755) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730989123407855654) (lf 7315693605) (lf 1008895937198424092)) (node (node (lf 10478020865789331144716) (lf 107761535320076) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1564843) (lf 958579) (lf 7084234350616960499728)) (node (node (lf 57728185999397) (lf 17181638744) (lf 57728185999397) (lf 57728185999397)) (lf 11953940559313576148996) (lf 3522845) (lf 8265006119719660945432))) (node (node (node (lf 9887652997286160605188) (lf 7084360466799689891884) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11879686313) (lf 6510288921) (lf 3424633)) (node (node (lf 1237015) (lf 140748495478820) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 16577798375) (lf 810740302842593320)) (node (node (lf 352291) (lf 91270471270436) (lf 352291) (lf 352291)) (lf 12953559221) (lf 7986913369) (lf 6641602564839673528336)) (node (node (lf 128105521225897) (lf 9002758795676143108132) (lf 128105521225897) (lf 128105521225897)) (lf 48933703852101) (lf 3326251) (lf 8264916049926136627228))))) (node (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 9003056033251550101540) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729259970569) (lf 3277107)) (node (node (lf 10537246859) (lf 7896071249239915102252) (lf 10537246859) (lf 10537246859)) (lf 11879653521) (lf 123709622509721) (lf 3391869)) (node (node (lf 87421443301523) (lf 1044936279022436408) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558569) (lf 1892519) (lf 1008898681950724136)) (node (node (lf 1466531) (lf 127554355527716) (lf 1466531) (lf 1466531)) (lf 12684992669) (lf 7852466233) (lf 8264925050528321617936))) (node (node (node (lf 9463472261) (lf 7084306415907579953182) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8560262135479863541828) (lf 24741897609229) (lf 24741897609229)) (lf 1605772) (lf 3522881)) (node (node (lf 1302673) (lf 8265105211006091182126) (lf 1302673) (lf 1302673)) (lf 31339638464533) (lf 6510338079) (lf 734172511369134104)) (node (node (lf 48929945346057) (lf 17180983304) (lf 48929945346057) (lf 48929945346057)) (lf 106115288719541) (lf 1941613) (lf 864790088998453300)) (node (node (lf 6641602578041397330052) (lf 13154779204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819226783) (lf 2105537) (lf 7895909108658213191704))) (node (node (node (lf 40134926016521) (lf 7084360459103108497438) (lf 40134926016521) (lf 40134926016521)) (lf 130304812884133) (lf 14161584277) (lf 3318163)) (node (node (lf 1543675923) (lf 747682759421771784) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424759956) (lf 1990887) (lf 774708756574732316)) (node (node (lf 972861642219094152) (lf 8560172030501967134728) (lf 972861642219094152) (lf 972861642219094152)) (lf 499739) (lf 17248919729) (lf 1008911880586788928)) (node (node (lf 1035923583082487970) (lf 17181376568) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 869299194305118384) (lf 3277077) (lf 7379481339386699038744))) (node (node (node (lf 900812294652559497) (lf 8264952085320225423400) (lf 900812294652559497) (lf 900812294652559497)) (lf 11745452199) (lf 16577650899) (lf 3178861)) (node (node (lf 86321931657349) (lf 14496784472) (lf 86321931657349) (lf 86321931657349)) (lf 135802102669491) (lf 15638241477) (lf 810737553727979550)) (node (node (lf 103364630364308) (lf 135249326424076) (lf 103364630364308) (lf 103364630364308)) (lf 1548349) (lf 134706416615604) (lf 7895909104260166680592)) (node (node (lf 10920940896786378424328) (lf 134156257230956) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 13490495621) (lf 3522847) (lf 6641539521041959993372)))) (node (node (node (node (lf 1335443) (lf 7896026204447548293148) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8560118003799113007142) (lf 1400875) (lf 1400875)) (lf 57730333745161) (lf 3359031)) (node (node (lf 95118293082253) (lf 6715425586424339398702) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 123709622395033) (lf 3539325)) (node (node (lf 118209782161559) (lf 90169080578056) (lf 118209782161559) (lf 118209782161559)) (lf 3825655849) (lf 7047028777) (lf 963864889196724268)) (node (node (lf 55528894341157) (lf 17181212708) (lf 55528894341157) (lf 55528894341157)) (lf 4362592303) (lf 1693418338057388088) (lf 7896026197850478526480))) (node (node (node (lf 10000375941) (lf 6641602572536254922782) (lf 10000375941) (lf 10000375941)) (lf 11068532865973856059428) (lf 53331750363153) (lf 3293509)) (node (node (lf 1433739) (lf 8265006135112823734324) (lf 1433739) (lf 1433739)) (lf 93091568025198314593337380) (lf 1585320401457315920) (lf 774708756306296856)) (node (node (lf 48932092846089) (lf 8560027915313891016712) (lf 48932092846089) (lf 48932092846089)) (lf 106115288719513) (lf 1941739) (lf 1008905283517022260)) (node (node (lf 8412526040113556504708) (lf 15839133804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047702584) (lf 3318163) (lf 6641539518842936737816))) (node (node (node (lf 92918464454789) (lf 7084369466302363254814) (lf 92918464454789) (lf 92918464454789)) (lf 8707655931444491223180) (lf 16443285653) (lf 3473761)) (node (node (lf 12013723795) (lf 10403020812) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 1990819) (lf 819740898585133084)) (node (node (lf 237595) (lf 81373255860236) (lf 237595) (lf 237595)) (lf 417835) (lf 17181769904) (lf 1008923975214694486)) (node (node (lf 31338833174565) (lf 15570108496) (lf 31338833174565) (lf 31338833174565)) (lf 1153027620231119024) (lf 3490073) (lf 7084360455804573614104))) (node (node (node (lf 1400971) (lf 7896071247040891846696) (lf 1400971) (lf 1400971)) (lf 11879702701) (lf 53332287348809) (lf 3162479)) (node (node (lf 10268876933) (lf 16375832692) (lf 10268876933) (lf 10268876933)) (lf 135802102669479) (lf 16443547845) (lf 900806791725080606)) (node (node (lf 1288063580369010710) (lf 101165002326036) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 532541) (lf 16577880279) (lf 6641539514444890226704)) (node (node (lf 128104984289447) (lf 2097262) (lf 128104984289447) (lf 128104984289447)) (lf 1613957) (lf 3260709) (lf 7895918118056491204636)))) (node (node (node (node (lf 2483101701) (lf 8265006121918684200988) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 882806693846089784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15638143177) (lf 3391803)) (node (node (lf 10537246853) (lf 8264952088618760306734) (lf 10537246853) (lf 10537246853)) (lf 12148170899) (lf 778267) (lf 756694357259911184)) (node (node (lf 963857191877664914) (lf 107761266884616) (lf 963857191877664914) (lf 963857191877664914)) (lf 4362543157) (lf 15638241481) (lf 810743601377476654)) (node (node (lf 88255274414891845003001860) (lf 118758396592166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 4228243487) (lf 1711431637323710524) (lf 8265042144118633463824))) (node (node (node (lf 13221798021) (lf 8264916051025648255006) (lf 13221798021) (lf 13221798021)) (lf 130304007577771) (lf 1990867) (lf 3408215)) (node (node (lf 44531361882121) (lf 8265042165009354391606) (lf 44531361882121) (lf 44531361882121)) (lf 134702591025331) (lf 2097377) (lf 819738699561877528)) (node (node (lf 84122774184073) (lf 8560036922513145774088) (lf 84122774184073) (lf 84122774184073)) (lf 101716973658265) (lf 15906676909) (lf 1008906378532012067)) (node (node (lf 30239724199943) (lf 2097328) (lf 30239724199943) (lf 30239724199943)) (lf 175926223028280) (lf 3178761) (lf 7084306412609045069848))) (node (node (node (lf 92919001391241) (lf 7896071241543333707806) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 134154513055892) (lf 3195235)) (node (node (lf 29139004497941) (lf 11141341222) (lf 29139004497941) (lf 29139004497941)) (lf 30239992635415) (lf 7047258149) (lf 900805692213452828)) (node (node (lf 1269907) (lf 91268860657676) (lf 1269907) (lf 1269907)) (lf 1548459) (lf 16577880243) (lf 6420151563962208682000)) (node (node (lf 57728185999399) (lf 127557845188696) (lf 57728185999399) (lf 57728185999399)) (lf 680003) (lf 3440925) (lf 7379517368183718068248))) (node (node (node (lf 15944059559941) (lf 6641611587432091074604) (lf 15944059559941) (lf 15944059559941)) (lf 11879702673) (lf 5973401625) (lf 3309935)) (node (node (lf 12147990677) (lf 2097307) (lf 12147990677) (lf 12147990677)) (lf 9076653869361651925158) (lf 7449944167) (lf 1008893184392585246)) (node (node (lf 104464276209814) (lf 17181081620) (lf 104464276209814) (lf 104464276209814)) (lf 4094009373) (lf 16577650871) (lf 8264852992934283558928)) (node (node (lf 101716168319113) (lf 792724804888477732) (lf 101716168319113) (lf 101716168319113)) (lf 1892567) (lf 3309863) (lf 6641602571436743295004)))) (node (node (node (node (lf 4630618117) (lf 6346436652957855711262) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 1044953872617767000) (lf 11745452171) (lf 11745452171)) (lf 128107668906121) (lf 3408193)) (node (node (lf 10671497355) (lf 7379562416274619760686) (lf 10671497355) (lf 10671497355)) (lf 8929043885775664726162) (lf 794717) (lf 819744752043212816)) (node (node (lf 1253401) (lf 129751499767816) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 7449976939) (lf 1008901984982138926)) (node (node (lf 125905692598437) (lf 134151559610406) (lf 125905692598437) (lf 125905692598437)) (lf 1581247) (lf 17181884606) (lf 6420169582758764707864))) (node (node (node (lf 13745036271623) (lf 7379481342685233922078) (lf 13745036271623) (lf 13745036271623)) (lf 103915728511141) (lf 14564352197) (lf 3391835)) (node (node (lf 11879456909) (lf 8265105220901695832128) (lf 11879456909) (lf 11879456909)) (lf 134702591025317) (lf 1925349) (lf 1008889885857701912)) (node (node (lf 119309428007063) (lf 1044931879700856840) (lf 119309428007063) (lf 119309428007063)) (lf 833265998702641304) (lf 201218077835310) (lf 900825483422752832)) (node (node (lf 100617059377319) (lf 129754720993336) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 3244301) (lf 7084324427007554584600))) (node (node (node (lf 756688309946753156) (lf 8264916056523206393896) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318524510375) (lf 12617996333166656897046) (lf 3178857)) (node (node (lf 10268876947) (lf 12349300792) (lf 10268876947) (lf 10268876947)) (lf 93696104730989123407855638) (lf 7852564517) (lf 1008892084880957468)) (node (node (lf 10478164998020038606868) (lf 118756651761676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1564827) (lf 958565) (lf 7895891089861657165840)) (node (node (lf 57727112224777) (lf 15570157672) (lf 57727112224777) (lf 57727112224777)) (lf 11953940559313576148996) (lf 3359007) (lf 8265042148516679974936))) (node (node (node (lf 86321394720907) (lf 7379508371979579588652) (lf 86321394720907) (lf 86321394720907)) (lf 106114751766673) (lf 5973286937) (lf 3449251)) (node (node (lf 30238650343447) (lf 828753601303609382) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 1908967) (lf 819747502097350696)) (node (node (lf 417827) (lf 11812503588) (lf 417827) (lf 417827)) (lf 12953559213) (lf 7986913337) (lf 7895981161854204739600)) (node (node (lf 128104984289417) (lf 1044931881579905060) (lf 128104984289417) (lf 128104984289417)) (lf 57729796874309) (lf 3375405) (lf 6641611578635998052380))))))
set_option maxRecDepth 524288 in
private def p20180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5e40c9419982f206620c8c1790321065e0bc819682c3053c0b0415d829e05721edc3d307b50f861e983e08c530bfc536417382a205ca0b8c15102e106ee0bd81ba8bcf18a42f345dd8c5217722e8c6290ba1181e32986068c37194c32845cf8ca6173a10bc61b042d16b632385ac8bf719e42fd45c38cf2170a306c67f0c1917f634485fc86a31a241a846098d221822307c6910c1d16ae33a85aa80071a0400144bb8cba12ea30bc65b0975126632284988c1318f424c46078c8612622fec63f09310d4630b83508527182414945ab8c0e0a4a10bc5fd042d000e2d580028b5b16b40014b21890212ca57cc18115f1065626e819492a300844a84a79873629e2068c15701a1088e0c28222838f060c0e3416582a605920b5c15302d506be0c081ae835b06040d641a9830206a20d5c1810355070e0c181c2853f061c14f41a78302069a527c37b149d19ee281867a963f041c0084b1d83f62c6e061805e953311a454c4255830607b413281c6849f093c1ab8254963307ec060805e9617106452fc465160d18661d08a5e8bb7176c1a886530c310b96172836495bf02cc1458aeb00de151c1294a9f95be1442179c18305e62a7a0e2c18305de14140e241c9830607240e382e504bd19960c186648d0729ac1d741bd82f606f2095c0150256012a320c0af002118e624c86390cfe1902332c505161516f62de86650a21110e221849c8cf711a41fc46698d0619a232cc4bb0cb214ec339c67b0ce512de2d284b68c2b1a4430a8350962f0e7c58ac5a707992c4e1c182ca9523060c54844e786fe092a15dc41d09cd002e00580b2856b0aec15a836485d7147c29642e785ce0bac122417782ee2baa588c4c900212a8e27e84171545195e341865709752c3e0c181c8961b13fc20984e789ce1472585c2ef03910f7e1e983de95c317542f0462d95c218b21efc01907bd2c261d58ab2848b091411a8364954b121455245bb8c8e16ea583c50307f10b36272851c85930b341aa82c8960b03ac22a4b0387521682580c36f06f221f257fcaff1602261c0ed89bc9603077c0f0898095ff247448a81dd121d25de4f9898f055a25da57ec1810062069a4b5c391094e2ada094c12912e226ec090897a82532bf44b7812912d52bf6096812312f12bee06680fa8c0719e43014af989e606ba223c44709392bde035809c95eb154c2b344ef8aa613bc2b34af3815a0042067c111019e0b2c19e4af185d60b9c1b24aef87420bd2576c0cd022d199630d8664832b05e400e822b03292bae03580b295d30a3c569c35115a61a12573c0e3076d072e0c185050395184e33f861282d3054c0b44ae5830a086c0084a3d947a0ce407d4559886e1562571c43909392b8634185b895bf17cc32f46338c8e18ca56ec43f09392b6e2bd89b495b3134456bc55509392b561a8861d15a71a4430a4ad1871e0ec2567c64b09552b361b683b295971a2c33ec58d0b6316c433e4ac986de16421eec3d307b9254600e802512a12b1e4bf89ad03a62642562c17903291106220849c95870dd42c848e791e6239c2c088e88b7f0f4c26a83ff07b901f603e85bf0bd92b0610c806f01652afe1d585a094970e8c5254ab7956e12aa55ec3e3084d2aee0a8839501fe05ca55cc38f0cdd2ade1da8ab58ca2194c3124ab382aa05da558c5a9155f0e7c2d04aad9516178a555c5a106ba14921e8c181005613c415f81f703590f3e1e88353079d29e61358a788b9b19fc2e64aa98752168a553c265133917261d2859c8b5f16bc2e44aa5886a11aa551c46507f11116222849c83df060c28081ef038d099e037826701652a66281855305e215e2337c36f076918be21a849c8b8b1a0c2e245eb8d0219ba2dac6470c5d098e34185ea84bf098c12f8364823b179c25685b50ca9002e005811c8bbf2a642ef4aa1839614142d14a9f8a0a072208ac0cf02292a76066811495370e1c0b34a998d22192207ac0f501c60042077c0df01de004254bc1830a0e072a22bc43508ad16fe33d85be952b03ac22c4a8982a62a222e3c6750b8d19ae33d866a95271a0c3164a918a0e072231ac6910c692a3e2ea864a8c031a243004a8d8d0e192a545c5b10c712a261c08168950f18b43418660950b15841ba8592950708641344a819502160c2c289ba950326f42c389d694ff270c4ec858913c129f62d9868c94f71a1c5374a7986fe0f1a537c37314dd29de0c2818706c929d62bf857d137529ce4ed8587138929c62be857b13ad29be25185610b2529b61c68a5094d7187c2eac6890ba929a652b83b094cf066c1c1824a94cb187c305c6890c15298e0698a618ab6115252fc29514bb08641c1836494b7053c251815e94b30c5c2b083b10b22295e343861e94ab0e1407483b694a706cc4c84a51851e0b7a527c4a30b252936078814c949705540858176949317a42f9c6810be5189e2da86268c0b1a443024a47819a0042522c43508a91a1e3448686948705441c883b502ea290630e8a3f8d22177a51ec33314770df41e34a398706093251bc15301360e1c0b44a35871e28ce1b6814f076a01e431281610b6716cc2ed45c1829e01e40b080bb0773175434485c082cf054c0758166876f054c0b3434587720d141db4a31829e12841b6815e89630544253839102e512be2588493095d28be184838d076d28b629283630939) (ReplayFast.packedGroup 6 0x301e28d82730a9930162548174980728fc1c8817498030e1c04d825097ff03fc0b74bfd84fa066c1aa82c297f70c8c1d94bf987c610925a4c38516912fde08284a902e52fd61c1819b04fa0d5416540f7870603dc5f9c09b02d52fc62518ba297df2cac0d5802b08412fb61f284f497d70f8c22c4be986c2094a5f3c27d00ba066c1064bbb870609bc0d1821904992ed61b78bb4825f00e40974bb38a0e07222dfc3ff0b7d233626f88cc97130e945c44b5b89522eea5acc38516b52d461b98b5085270e0c5ac412b881e04aa0bfc17f052516ae0bf85aa842f05f410b490786f6241a52cc36f14b106be27681ae965700dc5954b3f83f22cfa57cc03715f12dfe5bf822c951f12841b9847d09562a3c5d94be5876e05a403580f496af0dec25185d50d0e057c5ab8a4e97c706fc5774be186d60eba5efc49d17b7140c23383f889d713ac21341c18382134414c8a5c838307045414bd9894a12842554bb986460d125a6c4a9020205ca59cc3ab0b3d2c6608583a305e90d561b083550336093254fc383169a0b12483c4a302c12406575842885c704740ba4249805607d45c241af806209240d741e983d21992170c2e306920b82123c4ed048e06aa47dc62f0c8923e623f847d11d711dc46048cd855a065a0ddca9f0375232e2b784d0918f0ce4101402389c2008a235c46b11b5138e0188b1888d723ac2a288eb08d613b40e68243118e2ee42718b85006e00d422c446b88d623e2463c46b118e07345e948c791f6233446381d71195138e23581cd120223e42718b38920307345c28031006e109a47cc1cd17a6231647c88c5119923fe2bb82fa91f72f6447f48f991f224040e888fa91f307640ef88f891ff241c0ec88fe918b231c0e988c497b307840ea8900967b05640aa826501652c662768249035511ae23588e78a8a236a33fc4fd057511ae23581cd11be23a40ee88d517b2236a235c1cd1632051433f866511ce051409d849b0cca11ac59e467f963204ec0a281cd09362f6c271841b0cfe2cf25eec0c111b52f6e0e688db17ae23545ecc02b17092c6658c8027005a109a58ccb1911b52f5e46b81d311d12e161218b84809313c4024454189be0ab42a04bd582a6056404e803308492f4e1328b3697a313ec1ff81d30b7d2f3e2148bcd91b6151c47b4bcb83a6260a5e4c4a306f616525e3ca410765004e20684d703be004a5e2c6030c450d8e1b1835f02b2055413480b28cff19fc23543e187c217c2097c1d5025e012a5e1c4130c892f06016802908a52efe2538ba487c316d41f04bbd87220eca5ddc10102e12ee615f81a8976f14bc29a84d0976b127c5b14bb389422d425d8c4350906114a5d7c3a302262aca5d6c10d15652eae2508ba2975312845d18a8f09552e9e2508ba3151e12b25d2c1750bbf177c2554ba386ee01e40b04b7586d62dd25d0c09117352e7e02b828701892e760388b9b81d605925c3c385170d2e662d28b02971315dc5c44b9781d6114a5cac09102c92e4e302825a9723127c5424b8f8702059a0a1c381076e0e7c2d4814307952e361be833507952e2e33d864705ed2e2608782f8970f03a40b54b8589da06aa5abc0d316ad17fe30a85ff045d2e0e27681a8970306cc12d4b7f869e0aba5bec1bf04d12dee1478305055d2de61c083ca96ef02445444b75842208c22d6cb4f0c3d12ee2d684ba96e715c42ba8b718a6e14c42684b6f8ab6293a5b6c31315a12a861cc8aa096d70a0458b4b69874a1682040c08b01012d9e0cd82c2810302040084b6594d2164a5b1c3b1096b295c2ca4143828612d2158c37505612d861ca84a9020a15b40b982df0c27184c2f14b4b83122d2a506c1d114190ac6158860d0d16164a5afc37b09462d76293859496b703a41634b5983360b125a3c37f04d62d1a5abc55b058d2d560d982dc890f121c2594b5381e20b1a245c48b09652d4606b815e969f1a1c5424b4d86c209325a5c071049d0f361cf85a907992d2607b83b6968f0e6c1e64b4582060b7a5a1c28f0c2928ee1cc832714752d062e185e4967f13a401581aa967b106c3224b2d8c2a17fc11843bd877a0d92592c4e1164916f631b845c809307cc15f81ac8027004c27b80b70b7a01222a0cb2d032d14fe1548b3c897314fc25c8540967b137c0cb4b3b852a0be259cc4ff082e147259bc507038d2cd61198364966704f4030402380460a9c0cb4b3182122b92597c4e90355197601284e10cb9034621c80d0965b17bc2e380d889e713cc0d64b2b89e606aa0d3c02b034d2ca61318305032d07b60f6805e964f106c031441d805a10740314b25804a0f72591c5b90b6e098c2f98197158a06ec0de8371054608441c98351163b184416f412b807207640954b1b8a72153233ac011022202ca2dfc6750b7d2a8619783c6950f12ac2fe864a950314140e3429d853a156253fc22109a101b603682228f7711c43dd4a75874a0d92539c027163529b623e84710ebd1a462aa85788d13039406845bf803e16fa340ca8707b519fe27e851c8cf30e041db44eb89d610a233aca870ca5197654983dc8cb728fc0b9465389aa1442328c2f312f901fe03f80108c8f141c1fc464589fe0fe2067c0cd019d07260f581c88b830ddc2e0464383062a8231fca7514e518f65408a7e8327009c58e415f829e057a0b7c15102dd05d60a8817482f3)) (q (ReplayFast.packedGroup 6 0x31761c78ab904222e4e5c9861c98af315c62dcaeb157931660ac80b298af0e940aa8a950aea15dc2b88c4d18ae2acc05680fd18b219d438f80f30db919d633a8bb707ce109262cc87b0f8222343fe8ab9064611dc30f8621137217542e68907016e04ca62bc155070a29dc5db8bf8989b0e942e2c295070629dc1b28251043a1a4428b81a307d103ce2518a3481c30384079801084c30adc10583fb04ae0ea41308b031552313461f85c50a8e315656f8bce98a7054c5e74c4d84ae0fec61e84b9938212e44dc4c41876a187c343898907c6156c2c88527084930fe1378219150614146108be78a362f9a61ec32306161f6256dc30b10d5098612b836f056e082c1fd8c3715522b6c0588c4d188217141308c3f06de30f44c445c5936226a425cc5c5097131461c88bf1189f29ac1da4c4d81622aa42bb836f106e2234625c3910952311661a83b495b72aa42bb8c3716060dbc0588c45169230fc56d8c498a8e2fe2623ca410769311641b888d0f82310e1c88323178e2d3261ec55b187a293c36e4c0f8a3609cc6074c41852a054c1c28b5901d20b0c2788aaa987f1a3434785b30c4e2fc41da83910fe12b6e4d28adb06420c8c2c287bd0a3626b261ec55b0b22149c29285650d2130ee1f1842c97db145c2a64adb86de16445278527180e153456d851717d930e628b8690986f0a541d4826f11b6297261aca4102e930ce19083230f7930c61c78391108530be2b284d0985b0c8c3e54c298336190c1024c25874a168a35ec6f50e9e2d3435e4c1386c20d5c16240ab8156004206ec0dd00212b6e3fa87a9063e269201ac2c5058e00d40d545cf8b9e1892318c29700210ade1058001056e18c2553c25b05ae05ba318c88917f2149c21885eb86f2128c5f88a7d0b2910c65a48816856f082c00082fd056e149c21885eb0a8e0a2c55f8329066e2d244ce45eb8862149c1b782fd0a5e14d44db8543068a187c30086870b2a128c2f58631100a1ff40e68b7507c6269c4d489b1135a13dc2df45eb91b60e142f58aeb02d117ae1d58a950a0617aa53fc5d517e117ae1c28a7715b110c62f584310a6a14bc29382fd169218c41948337016226761b7899b0766187430f8a3f0d0e165424984a3133a20424efc55b059518c61b782fd068a187c34385950b22128c2ad86dd13120d043488630931303c460b46918aea304a318cadb135917ae2a38b028863150c58142b78416000415b8adf08620a2c19483f307e210a424e8aeb07561a442d144318a9a104c21242b785fa0fec12b83a916062aa46038adf0cca0fcc611854904c2149415b82b9070a196453f84310c6217ac25c89df154e074c4c44c21961e09a25f6c38502a60a5455542b794ee0adc1b24bd58a0615e25e7caa90aab1274281855508ce15e256fcbd508512aae1d485750ae2299a53fc9cf1306074c4ca4a6794ee29fc1b2499d8f522aec3f8499b87220e3442942b7856e0acc14c8bed09a10afe1c782be8cb3217c3fa861397e215ae5358344800314e40004251874a2dcc2d1413f90e2228c45a81c314a5000600082fd03d2228c128827d10e204fc42c82e10a9209f443881e911461d243a28bcf074a166445a81b3038626744cc89a11336147c27b850d0ad61962170c3970e8e2aac2cd85a10a9615a41d285170a2622d426881b30ade22fc254810502ea184c170413f84fa1d1c0aa83ab027e2afa128c1e90706153428d825107563092000c539000119de5608aeb14cd18ce347862706890afe1c6889c80170a641b240018002002c2a481e904fa166c0e283fb134627ac4ea8c2113dd0af631986768017152c614827d03d230b41d283410706123456f82bd057e002c20a84588017051c1f8800a985b152c61481e9179d13d607882ca87d30fa42b284f4979f09f41c18bcf15bd30ae26084bd0af12f3e1208bcf183d30a613e838302aa0eac55f8a77027f307c2d1854907062acc17880ad068204e409f8107027610840088a9900662fa41654c278cd617b2000c1e907061534284851b00020946612835d15d60942612c5a3038a308e1fd89b1135226bc4c88c218a3e13ec29d85c58cee18cc218411f86ca29dc10e84d080030eac2d181c50ad20bf41a286210b6226c455989af1322147c178817b09f60d0429d811f027204ec2c5867112da244c2af855d0b8a195c00a800101b12f2e5e38aba83d30e0c1d4826f04322a0c12681e90b4528ae2f5853a942b28545e58a2a983f0e0c1598b34983b070c4c84c1b870a05a260cc06f0445305e1f1848d08b130460388428952b0eac2d1421f8566094a105c8af043e2fe429385391106082c44b8ab90c3e18045ba8a1780e22af2105c8af142e1a3c313834506420c8c60888670fa6146c02e82730415285e12b8527115e0dbc1fd85950b22128c2af83e310162a543e98323138e151c50b8a1907b618ac60ac5eb09712a562c8855b091a0f8c54a4c138ae21342608c321061622ac0df8866981f06fc02e820a84630874292421f915e2fe4293821f112e2ae430f86010a720f8c4418b7500e2109a10fc527115e0bf41b7872f07520d1430f86010d0e16542c884a30ab6202c29c83e31106087c2468a94843f0d0c19e8273037e09a41078357043e08c403880f502d530361c68a689817189c1d94c0985e22aca524c197149206f25cbc48d172d) (q (ReplayFast.packedGroup 6 0x187451f82130b2a218c3fa882b0006085a10fc38315d62b0410f83648c7f19945414069857e22dc452898910e500ee5a4803b054202d4130867500d20a541d08be3021e2e2a10ac0f1052e0852034c03b0cea01a41b7863f0bb217542ee86030c3e1a3c1da834b071a204444280f1149e01e42ad8a5d845a0624164463f84e618fc12c407386de22dc039838d189d19d605a82a104c201a401d8675052a2e240588a5d14fa175430f8321068929f61b78a9f07220ed430e8a3f180a2d5440e4a5d86de217c3fa8c51105519d61b780b113360ed430f85d500e62c0c33a8adb134919d62a48adb137a143c32c466d830e18c231fc30b13490a4653e890680d32d2405a82a104c200ec13783a91506060c0d8829104320e0c12b806907220e3411c885302aa2a540558a5d0a0a068414c8b71049908e646d861880d30dbc1da80690c3e188c40d86870bf603c411c87f5008e0c8428781e485c308741b2421782a228fc3028aa70c2901a62518383044a187c33a85d50d0e241c527859500d2136410b4239870609f40cd8ad6822b19b440240f387060d9416181a115c900ee01d8115052a2e2452580f318620dbc1da861f0396175450841cb8c3a187c51f85d516b1045601d82951712045411c8c3107060a540e58843100a229c2548c5f02e9072e618838306de0ed430e861f147e2d5c336411587060a5454a8575022a0b8201dc0b50542098403b803b01e70e1407480b518c100ee01d81cb113a22140798810839702d41508261007601dc15f836f03960ed41b7861d0c3e28fc2ea868704262a7c0ba84a90b460d6c1a9859316ae18fc242881c83970afc1b780b5160a21ec421880500f22fc42e985d5147e187c0b783af05a62bac0e58956960b0afc1b78b0507692d6654f866d0a1a2d565f8888c960b0afc1b7861d0c3e28fc2ea8a9f02a205bc185860f0ad227040e5867313260b5c30a4a9f906e2fc43f84a1190f62fc4402425998d2221210ac10701a101ce40d8bf1111500ee05a82a104c201dc15f836f04b2187451f8073016a0dbc150826100ee00ec12c861d147e0afc10a88530a1a05bc45c80fd1549096615f83b4842b0e0c10a861d147e187c34382bf06de084c12c85950b2609f40cd85270ab62a7a12ccadb057e31b44d289c10b36151c12c8a1095af0b0c16483550ab6149c2c84aab820a12a4509c3af148205ca4c4c60f0c0a06cc1838988920720ac28688748cdb1fc4286881c807702d4150826100ee0afc1b783b50c3a28fc01d8073908605d430f8687092612a42ca8593114e01cc2ad82dd890a10d4582403b870600ec10ac0e917e500ee15f836f076a187c34385d50c3a28fc2b481cb0076084e24984a302ea1fc203bc077152900ee2ca8527007620440becc11120d01de0aa8bde8077149c1b783b50c3a183c3028a11069e000c1858c6704fa240a001c213042a0d3c0be85270c3e1a1c2ea861d0c1e08941b784a3149e057c483855b09b2034c03b8bf50a5a2b6c33382df16aa0b7401d80c70e0e000a290c4a30b2901ce30f86870baa0e0c1128805149e241c33a855f00e6085e29082170cda14b2508c36f076a1874302838304b606cc33a87f501e22ff233ac61f0c3a053c5ab828d0c2919ce1a7825905b917161cb817489732d5c40b429182ae0a5c52e420b89460dec620815e822b066c33440ad84c20adc10583fb05221f7408a88890b8a02b462d82571692205c2f584b90a4e0c946038870815b02c41d28747152a02b42ba85710cea2aca2e2c26104160adc148811511121f741fd88b50b8a19cc12b8311097119ce45a8859072a1f745ff85e10baa2fc45758c1b102d17160aa8a9507e60fc456b8578822b04541d28c370ce631642e2467382aa313454a41158fba22d433983a9062202c442c80ff11be25e408a8a5c8ce71f743398745141309f433b474591461d1445a4673916a228c3ee86730e8b21c418681b318d919ce1d5851b04fa30a232bc29502a60e140748b59058613c45558aa885230984148888904162d2440b8bf10bba1a3c339429184c20adc105838317ce0a4414a83a5186e2e2411c88a3117e205c2d1857516ae178417088590a1b0e5c60242e1838e2c62148c261056e082c1708be710e20a4462b885885c30ea461f8aa8852322d45f38871061e228c0d981c314120a442a4854505c10a465f38871061e284c50784f70a1a0a4428f8a110a8e16841ad8c6a85231d243a2853b0ce2195c1488b6107e222fa636c1c31325315e45a830f075602c432188a30366264a620ca7d149d098615b820b04c2315c620866298d70e0c2a7854b048619a607882c289a726944e085470a9226fc4de84d30a3e13dc29d86710cd214b2634cbf11021310615f836f18812b6e1908ada98cf20443fa81b313132d541a7825a8ce7293c2ad89888cc7098410582b718ae0fec61e89c118ce26942a38549137e26f428f84d309ee14ec33886730cd2198c6348511039a0a2a634c9bd09a608942964c67987a271a632c2bf06de0ecc30f838316ae204440281b30fea09f44d24a198ab6164a481ca191206282412c861498c70f8c5d8425384a6151c12548dd8c1e2acc4e088dd132603f430a82df04b2227262bcc571496316a630caeb02d517162e285a298bf2d5c2f0423987060e9414a815301d20d94161823902d5) (ReplayFast.packedGroup 6 0xccc19381c28003033417e80cf054202d40e388a3000221641cb821f05270cdc19487dd116a03fc5ff85e3056e173445e8245808a11fc09942378bc6011423f85cd0265087e00080cf038e0664107c383016a04fc46d82951205000606781c703320334451820f054202d400088bd008e073405a8a531566244c45a810b00cd083e06781c710e2033c0e380cd066e1f7405a82a1000222f423f804505fa1f7455980fd0266172c2ea86871692066c1c18817041e0dec1a741ef8d1e165a0e3c199038d07b64898959016e26a20e3c383162906c6013805e81e713f42d140cd819e066407980cd016a19dc0cd8383052a0b0c14980cf078e2ebc45f8a4b0fba113423b89aa819b2a5c06640f3819a0e0c1e380b510e2236c079829506ca07bc4d280f3052a071c28089ad03ba07844bf891303422cc417c40f383623072066c383078e228c3a380f30336080c10281ed116a0a5417b82f505260b0c27e80cd0aa61394014801109a2056417041ed87060f1c0f687dd062226920f6c383078e228c079819b040602d402986770e8e041a079c383078e02d44388a53134a236c4c888b503aa0a5417a891305f20424079419983da06640f58b368333033c0f6821f06520c9c438832b0fba010c14a8383044a0a8433588c3048a307c1b2890b121e08dc00e891f09ba066449085ed0a3e126a335c1ed043e0c9c19480b506560a840568066843f09f433581ed019e0a0445188b50366235c60f897d043e24440ef8745933215244d1421f8682228c45a81b311ae02d409d8ab30a72087a335c1ed019e21c432cc3c50b41190e03185e5800a02ca25cc907077202e2186c30d03b607544be430d9222073c48741ed850207b210dcaf3052e0d920f6c27d070602d40f6821b03860a5459e80b51339086e067827d03da086c4518859072e21c418688b5052a0bd407e810902de17842f285c309720a5406782a1016a02b445e8047118603ca25cc295019e0e0c01e80b900e22e1c25c430d819e09f443888a3036623a210dc871016a1f7402187dd07061d1414a82f91186086a17cc3830cb2017a0f6c27d03da0be414a810b03de2c6217cc643019e09f445181ed019e22d443881b30e8e268c2a482f90342041e0838ab285f3264c4cc81dd12f907b6067827d10e202d418681ed0c8507be54082f883db0a540f68155070607bc59a8afe83db0e0c0f68659834219aa186c0cf04fa055445180cf10e21f74021874707060a8405a80ad117a019c18688b5052a0bdc5b982e106ca09142bb86910466304c32c844d11f2143c272894c861b06cc186893493bf011445e49c186221f724cec26706c903ce1c1836501e603b4572490395820d92474c30f132514c613c83ce838323a429881c0819f0eb406748e98a6e2eea16fc0ff05bd239e07e8ab291ab011423f813490e70e94120409b813610a2067cb49019d214e021804510e51af61c6830907650d3e52d8a4f01a6277a16dc25b069e0b6a335c029058507a60f4831f061221aa0f4c7d9060e1ef20d1c043008e1f7a067c0cf034614e40f441a3819e000c1378239031330f44d241798c3e2ae2066c297019a0b0a08ac7a906122042067c0b50006214c30e8605031209f44db80cf022a0ca417e827d1362066c4bf81cd044a0a840d189af0a3e13740bc44d386de164a0bcc1790bda126e335852c8347149c4ce4115934a30f414a83a5022a0a4a067c27d03360e0c1d58ab303460ca454a8a99019e0d562348118841f09f429c835483470eac46d89a5187a30b414a838f06ca0b0c107825b0362080c10280290a86308c03041898006214c05a8383044a30cc0c484d306820a541d281a311b6086e1b2821b0165068e30e8a3f0c3e17540018341034604562ad8115048315dc2d141158c3e1a1c30e8a3f149e04520d1c5a100060d0414a8c310706151c2a481a3183e0b2c06985a30aee04541b68a5a8347126c51685a30aee15c40e2857504821af45eb88d503461342269c4d3138d06260018189068223761d1828d95660bc42d1418982aa000c619885307060894150828d134a271c46e854707460d941228233138e26044df895b0a92137400e89bd1382066427b851f031123760018c3d03c631944c94853868a2ae4616428d8c3a000c146835b052a0afc61e81e3152a0dbc2b488dc8ceb14bc292465987062fa4161463f833609f41274107820e2bca2f4c539049d163e27682ca85b308842924261978a2dd2120c90310c5084e2b48aa883c70eac3214189945617a2039c3af17c20db43fe4069920e00ee29c8c108007295405a82a104c200ec195833705fa000c32c834500e6187c311850f008e17542fd81e504b206cc5088bcf11d2239c56f400380760cdc001826f075218fc5544003816a0a84130803b0b1e0d6c1c1807706de0bf419582bf066e0ebc30f80f10c4617ec343861d147e02d40e182130b26156c16581890342078c0b7817501fa12a433a846d028a000c03482d9090a22e2034c991122209044ca80b712ad000e1b782bf075e187400180688ceb018c0a341e39086214c42d882b0366143c0f1458f80ee0dbc17e832b057e0ebc30f86870c3a28fc05a82130b2a149c0598159043d000e1b782bf075e18842d880030b1e21aa001c36f057e0ebc31085b10006163e287858e8007187c343836f057e)))) (q (q (ReplayFast.packedGroup 6 0x165e1ba85968b231644152c60106a20a94117493f94820902279c37309e524de542868d0b6605f2122c24514b524d613e853902aa153428d850092670034059424f8a4e093a495c393168524a634885a292070bfc120466b920619ac4574903862e0c1445a42af851e0aba475c4a30fb123a61b683b490a716b455c41b9851e0bfc0dc47d9862a1a0c5a8467d8302060c10241898946062233bc577155119d606b896c8ce7146c1f1848d084119ae18588aa8cc723dc31746598b4e2c0a32bc3910471173e2d383ce89e729ec30f84bd862e0eca24dc28f116909661bd825888630a6c5f143c787220ed215bc10f0aee2a92155c07107c6149c2164189831229ba12cc5d50d0e296c1558a4e848b0ab45274241871a0eca110c39517ed087e2b082f883df12f42b341c7806e13ca0dcc3af14ca0aba0d1c1a311560c4c45a41a386020c1c45741898d1a16cc5a840ed800e017a067c4a3056102b6251837b03de241a039c21f1379000603980b10001000e0c486628003091403980cf07420a8405a800106560ca415b865900ce244c49385490482246448e84911236102447587de8003091403980cf07420a5415080b5000202b400181bf17c609cc17b826906ba15dc1ab822115da06e43484003816a019c10781a28003091403980cf07420a540018747000206fc5f1827305ee09a408485710aea0d5c110864109a203b40dc400180060a840398001111221c432b81c70526205a122c0cf00e609d451d40cf96920f1c06782fd0002091444288b50b9e0962122c0cf078e10c417e8001054202d415b849b048a216454f85cf933629ac5f042458cd60e545f0861f0c4217542e68bf10f52206c07f8244893722243e088371116126c1b7899b01fe11fc1d985cf026510c6001866a878f0df40398275162d033e21883c7054202d40568b49019d062661e89c0819f01cc0678273031219ae3358816819f02d406780670347068c48a4431878e000c218866b80e6000444480b50bd6149c62a43c780e60ea41be8275078d198e61e88b48af708a42c844e589d21394164449b89361f02265c4cb098a15e21aec185030609a2018c03115ed0d5621a848307c61142018c02f00620b2209fc57b135901ce0008073016a04fc193832905160cac150865912260adc033413f846e04fc1d58ab3016a01cc15082b70a4904fe09f835506ba151c214435d80e602d40008237027e0a2c0fe85a106ba166c03982a1016a0adc33a854b0a6a140c05983f9001a232a09fc237027e0d5403982a1016a256415b8077016a26a405b80b3122600140304643923a24440e9890e86ab2d240008643027e02d457b800715d60eac55983550b45196605a82b70347068c42987bc8c8701cc1cf865906fa2c5a09fc073000202d40018337051604fa130c261047114065ef8a9489e315b45a2434f887a127211cc36b0769072e2f185cd026106e616184f1058d01ce5a48072822b2d0405c4073816a08e40dc88170006000415080ad00ee201440b838f0ffa0de43f88073076a21cc0e54073871e1ff41088811022a085c30e80728373128c0dc834f146a06e41d680030a01154e03884bb8a4e10a21a7c3ad00060004150887b142201e42ec85c30f960eb405a80ad114a011405c41b980020a841a78239111201e45f885d90b8602d405c80ad0aa506de0dc81b7097508de1cf82368b9708441164033885210940198af6869f0d3c0008643114622241bc8bf100f208442ec86030b95190e1cf85ed8b4e2e322e5c0f114b90d3e11c834f102e02d400187a9054202b440d8045064611fc4d289c7122a26ec2a3844900c2009c21644b994ae0ed21a7c23909720d3c280455393be1f72280c001054202d4444866300ee1402292c67b152914063e0888b008a02d43e080b3000a0184191891489fb295c52744b98ab6000400182f91111126e022888a87930e7411b4325864a04ca1a7c55b05f10cce14a8b8885f331045f842e1873e169c1e441ef8bba07ba149c079097108e61be839f0471097660c836484b724d449481dd126d08e62d383ca846f169c2d041e98cfa18820f1c1e313fe283449f41e383c607640ef89f6819f07a40678870843f074c4c9420f986621c419287dc83c724ac0e98932819f0c3c19287d8800300041d480010716033c15080b5073e0eac1d28859116a078c17e82b7117a083c19b87dd17fe03fc11b420f816a00041cf82a103c60adc06788a3074a22d443881c70366083c03381c31221083e0678001073e228c1d288b503660a840e380b503c60adc45e82fd075621641c5850f03ca17e451f86050c1e05bc286825d04b603f445f86730ad22a920f1c0cf00020e7c1d58859074a22d41ad838303c6070c0cd82c301e21f7407f8a9d062225e20f1c001075602d450480cf00020e7c45183a5116a21c40d982a1038e0eac05a80ad0c8624420e0c37b14b506665b8852509a1000610780010472083c00082190332033c10f87470382078a10fc0011506083e1378000838f02d402380ad11790666000826b03320c9c19981c70432078a0e0c2190706066c12688db0381078e55485051841071e000826b150600020ccca790001033614a82f48003033c15080b50332033417e8001038e228c0f18859072e0a4c10741e3819a000410f832903c5087e0e28a94838f) (ReplayFast.packedGroup 6 0x3ce2a380bf08510146028800b166203cc0548b37014e169c2a681a5017a138c07c412582520fe207cc54d0a4e127c0928a4d05fa127c4148ac701f20dbc43641a58016236c02880a3034318bc213849d07f20fbc094c43916210496563823281f3078c43684b5068903ce028800b014613fc586851d0986159422c80f907d5014600580a9166e028c1f981250182016405e805117ba106c20a854d01e62c5426185650c8d03ce2d383830c5a0d04079825306c22b9407282c281e70604079856316e1049603785be81e7151c46d818103422dc41ad85990ab101be00580b501522cdc1fd85490a8601ba076c36f153901be4d489b1135e264428f84fb0a760af42194035894e177c0b8401986de0f1a005c00b0032151c55480350a0611941fc841108490066005854700322402005c0350032002c0378b0b155101be2f2841900c5002e01a800b07522aa41ae806f0a9a03b42828b0f0ae22eda076c8db06ba09a41b083570a46110c220858f13bd01be5518aa8801703cc46d8b370032179401a844115d602cc03780ed0a9a236c123800b027d03ce59b803509fe0d8c20b80dd8c5e0fe201acb4903562aa40578125006a151c2a4826f05b20372039c0731301037606e850301e604a40318b07001200b42b78c2f08b104a628180dd082a0fa422c856309a2002457b842881e71ee45f784c1034900d60d5812501ba2aa42d38019006a150c07986650a0a0bcc5878149025221cc2ab89ab134a1eec4d681dd12fd03ce1d4835d15522a0c134836106ae148c46d84f5042a277a06ec0f101f2017a01ac3a906ba02bc554854d05b203cc01a8665161e2bb434880dd09c900d61d4854d01e60b641ae80af150609a459f836106ae099428b803504362bf2132c51d01ba08562b282ca824b06ac0578aa90b4e0854133854704de099416c85030b7e2cc433d83f90ade04940d2c181165613442b281a50c8f11641f5c0e50021099e00c81ab042a02bc55483a906ba236c3eb82670a0a0bcc61082950c8e10841f5844701a200423ebc5a7003206ac10a854d07522a0c13485230b7e2aa427a8b310cf6049609280f10fad16fe1f1842089eb13b45f78b34842b0ea42d385490a8603cc10a8b0f10e62bb4322421b8ac613d210ac3a901e60d7416c8a83042a09a41ab83611552086c0788a4d028e2a64165421b875209a40798035166214741a08565182500d61d4826906ae0d8454182d906ba03cc28b8aed09a20d042b18034842b13a45978b2b09a203e42b18458835700642f2821515d62af427584290c8e018c2a38539035603b64d4897f135a26444d8895901da244a10ac0190a86240200cc01900ed03b601c8012803302c459b8a950756169c00c821b01da08545d68a4b00aa2bcc14cc4cf099215e2076c05f01f20fac5d88ab30aae017c0d880ed01f20a5460482c307060a2c2df421b8836006600c8a950756086c2468a4b084221bc1f584cf020d086e1f8801907562d245598a950b4e086c4378c2b0682046414c8563000e039416482c7070606aa10dca950a0602c41d581550b4e0a542b8891b0a8e0a2c10d83e9023d246e2a6862d157a2edc0048af68c5b0e0c48d401981622cdc2a4854307562acc1fd8a9507e22c3420b801910de158c22c80f101ca046200cc3ab181226bc48989ab1322269c4d284db003204be1ed862d025d047e1c1811e9053226450f8a0b143a24f42068828925f2cc454b492d8306080a318c38f131108ee4c0822b137d08ce1a082331376226418741a1870608ec0d0863092370e9453b82509053076441440dd80520374032482585fa0eca187c30f06420c2c41246478c8e2a42005c25b0b32119400547d7828e04923dcc02b00c5191e439864685a7129c2ef817284b70a5453a412580ce0d0457f823313ae27344bd8997123626ec20682d3024a1f5a0eac1d5125a1ee40e981df04b524b60ea81e103ae096a3dcc92d03b227e20eac1d50f72073c0ed825a8f73283c0e8894083ab28044fd81d5125d08ce23e84790f71086e0aa838314ee08cc0d0821a967b0e3c25c4b358b32140c57e856f07f12cc64398b17874a0fe42ba85a2962b06ac2dfc9911352269c5638959135a13e42df4b058a6a2fb209fc9b5027e26ca233c50311b6119c1fc4afd89a20d7452d4af986c61272233c46709392bb61d2835d0b46153416c8c3895b7073c4bf4ad9893e134a56bcbcf15d5002e2d1800b17a907a60f4834495830e140a98aa794ee18c63188364954b156c25cc36f0972134a44ccbbf15020e5c1ca8898953f02440b44497871e0dac1088239092e2ada54ec391178e05d2427c397177d0c3e413830f109d125e30e84970c2921be1f88bd490db11e4436486990d221bc41384a9072a2e92540c4a707222e9253ec4a508b929ee1cb8a6494d7024c214461194f61842290c32f079d093e1bd85d50d0e241c2908071049d299651f816e8137149c04d4a5d873e167a52dc93309a1068e0d1886b10ce0bfc43840e7812a039c0b54a5385e20cf2076c0ed0231155e015805e853f155c14f4531831621c219cc3390a6127fe07389fe886304242184a3b873a2aca516cb8314232bf457c842a941b062c4c7462981fa18a2504c61d047127fe04b816493ef0dbc2ca49df8a062b624e0c21106e20d424cec53918010b7e147830305bd)) (q (ReplayFast.packedGroup 6 0x172620d8b9d140201e40c086c90b92017436a8a0b026e043c09e86d908ea2614153897094170bf44dfc183030e01ba2e4c2fd0306061c037841b173a280403c818305fa078c0c38b190d8203f408786d9095201e436080b5001a05c40598a3f04e2187432b86d08837287420d444587320e0453b441b816a288c50781830302106c4c08073045615144df441b839a01c405a85c906560cbc14583a11416111405b81830302106c4ca4a0b816a06140c3814114160d945e68ade941705941c445c9839a02d4004805f141629141cc83bf0b92010c4618a768b9301c454485c8888b060c0c08643121e15142224a0f839a02d40048a3114761b8c5078a4100be1abc02188c3148e282c5224a4787320efc53b4a45839a0d0a520c0b506560cbc384828b0e1a0e441b483af0c3a28fc0ba84a7160616943894a3b839a02d40c18009030e060412384651632017a123c3a302aa073405a8a77077e091a518c0b51447060c4c8818112fe060c56381cd001207445938912943b073405a80090302060c1868a1d039a02d4004818103060c340e781dd164e266250fc18303022b6c4c84a1d92fa075c5938986941f073405a8183001206040398b2708c9282e50781cd016a002402f8a0b124d283e0388183030200f4021830d08ca0cac60d85c89417060c0c089130a92190a500c6f900f21b12309c00d0012061456080b5013a060c0c0895b12aa255c194832b00be242c0e886f90c261b122e4c6a700f21aba0cec6910b91014e029819d040527ee0008796939b00043bd40ab86ba02aa4c4c105060a15b41ca8a5092f70e4462385c487e70fcc32a4441885e11024a6c1530c5d251607e816e867f11cc25542b5856a0cfa466c38102d223341db48cb8ae6232a4a0c47317b123364668a3a927f129c2e244b586de12d41da493d8b522972497c0d30baa0702475c36911d524b6191836f0bc9246e2ea86870382298c2c948e98ac20c5c208405580aa0042328c1cd03ae1942466c06b005e291a2b5c56b1745057606b83150ad605721dcc0b90772058244cc5d30d0a16ea437c4a304c2154c20345f787ce025c21345bb920e154c5e4404b89f200e40ed80170b7606f42fb8311009517de26b8b290b7116ee01c84d703b6005c2fa85f704c616ec0cb831d009521b627c84da81bb105406e41ad805606b2434c9c10c3d1a06340851090c32aa46298575105315dc1fc41ab87220db42508c4f02c1022618a85e48107020c0d5407f811201fa413c31306892086250836d156d1f5e1b683028f7718745de46f186d20c541d9468387321a0a344c8db06c9092e047824a8d070c9c59d45058a0a263a336c07912d119961d18ab28c8f175413243cd86fe0f3231cc39111d118b617f8369127e08822f2c25314822ef22efc473156d170655a83b28b7f002c2d04599871e0ed22c7c49f06c1156618583448aaf2d3c32545558942170220dc1d113050d261cb841a8263035c09842b1862e15841b78a8505621a3c1a48c0a8a7f159c2b089b28a77024460d452d94ae2ef2291c3ab17591486147830516c1145e1b78b648a0b249c0e889a28a0327644dd82a9130907e61868464835b07e40d644fb86fe2daa27ac2890a41139614a838316cd138e038829185222f22172c2e905c9136e26b8510897b0e045f2401f89b6007a203c37b14d22f220ddc1d9007206ea00fc01f07b90f7e54984d5080e0f7a24bc51f045614b20ddc4f90375120632181df03b225f2233c39106d20ebc53d861c86070c2c12041cb81fe2aec18181ca88c718e423144659302264c0e88914888b08ac48f4443989e28c21f0c3e10a7d110623e84ae886703fc1ca82d288631204522441b96a22b845a64417852a0cac5a944119596134a1f9c62704710fae0aa862e87d311e425743c7945a062c4c1436386d212f21b0c4a508e212aa1adc331181d0c3e1988430858f008446642bd80422c8a14cc37116fd0a5e37884730d5109861b6826084cf25141ff894c84cb0ddc0b042618d060582129c391169908761c88acc8333134410e8198848f02c4145423d895e08ce55a8344827f060409f40f9887203e2099c0450265086e2038a2283430db40b0413f830a0932092ca41047103861c2866d058e0b140c080e080670dbc5de403181fa0b4a005c00b169200c42a3828704fa00ca046c18103060822018c00b0062028c09f808d017a2f740d0408d827e031404688db0c5e049424e413f80b6146c1f9854d11b6127421b8bb70302060c103403180162d2409f8031043608cc52f8aa884672bac4978427087e2be210dc51b157a2c142a68aeb0a5e0ea4554835d11b6277a018c155152a1404220855515462af458d83290061078e0c0892c827f078c598813f00ee236c56b413f83c610a4213846711b6150c222813e842b0eac083ca95175a292c14c810683c7002c5a4851b16362af457b80f3804e16fa028c4791175002e00580f30016028c02888db0c5e12741fc81a1087213240d5c08d002104a614a806f874a0bd2028c051083201ba07cc2970d1101be00580a70b4e0144241846d01522cdc05180c500de153427188db158e127c293807101f20e0c316808b047a22644348aa7061e0e2c5da40f981f20d240948a81034b0e5c4304129903e209c24b882081f32efc40f882704c22082028c00b00a2) (q (ReplayFast.packedGroup 6 0x1c943738391047212e430e84930cb5031e006800901c206440c0898b138623bc0c18185030e0e8c58c836502c625cc153872506461aca020c10b039a130c0c184cf059e0ca40208567133e26cc0fe81fb13c2248c27c8039037a17cc32f81cd0306267c27c81811316135c288840d13a101060858329066204f42ad80b500120034167804b065a010404e815302b60bf40e681850ac21c941a286210c4a173430d80c701a6058c46a872907c6036c099848909061cbc2c7872a826726ac0fe8af114e2276a06dc46d08ee114421a872a818f156c05a80090302063c394804508fe04cc030890f121a008416380c70bde171c06d418f87c62ec422c872b0912163c39741298ac21c22020c4c3099e159c4b2813d031e04a4020895903f6242a0c7c18312ae06044aa81cd055a253c4ac81fd03f6258448584f90b0600e402281bd12be17d4225865d12b904f62b086b28253060c4ab818112aa07344ac81fd03f6258448584d709f200e4524410b809602d40c180090302003408586f902520bf409e809d12aa255c51881d1048e242c3718a4100bd04f605a804b021604a417e86f90012061400681911446091c14586e3074229045608a4482531be40c18181031e04a4039846503762692094c009001a027437c818303020c340c881b10e1a295418987088217012c0c28187027a042c46781290e020e641b2837d032504a602581290216256c09e80b50306061c1d6895905160e8417b81dd0d8a2fc425185d50c9615dc381836112d20a8e2d2870483bb00240c2800d15821bf418a8b9b0d59042e09e8129016a132426181830012061426781870302003404e8153021626044d2819105160e8453382f71582058c37e896f055a1b1a085c0b50012003404e8153027a04a426484c3030a133c0c3818103221c040ee897f0546042c48b83a114ce2b040b186fd054e25b2085c009030a00341d1810b15821ab418a86fc854702d40c1818705ea2bbc26f41dd8012003404e81910e020a2c0a981dd070a0c5c37e41dd874229da09ec129009602d4004800d031e02740a981cf088a04f20e7ca1f134904f60c1818703020a2c1d08aef05ee04f44c0830d0ca2261c0ddc41d0a8a109209ec009001a02742618183030206ec18681cf03ba29cc09e899914aa265c2a48af50b0e27ca0ddc183030201cc2a489c6831f060c0c0895512ae073c4ad4129809602d40c180090302063c4aa89570252074c0e88961164e242a094c1290df60e8402582fd03760c9c30987008377012c0c781938dfa130c26785670ac225920c7c12905fa012c05a84c3030600242678181001a02740c882a302c60e140c987010dfa106c0c785670ac2267c4d98977068a152431189d113c2170c05c840d0375106e37e84c3099e06042b385611315064e05a8009001a0274151838502c6130c26781811446106c230890f0326018c247c567182d11860c0818312fa07644c38549131d106e05a8009001a02740c88a2305460e140b1818308c2106c0e8874488c3130c0c184cf030214240e98481032605144cb85670b06267a20dc343016a13242618009099e159c60b80630a3a2472151c0b50012003404e819102a6132426184cf030e106c51182a30515106e0a981290992130c26781870df60a8e1d08a668323054c2224129809602d40048185030e003412b8129013a054c0c8839907020d92146c5610df9064605a8009001a012c12b8129013a054c10882fd030a061c1458a2311b21c041b5838f17c2187430a8a75030225fc0b1838512da0a8c37e4129919e2564523828a8097012c0948191016a0e940c0828d047626941e1c5470b410a361d2800d051a02ca094c3a10322012c20d8183030a2c0c33b826908c209c41e1812888c32aa42b480b100f201c423086390d52123c5cd86c0891f03b425384a90e9e1b64430848f09651aa65cd86d08c7302c435486390d721b5625485e386d6290a230c6390daa2d6c2f18a8b08ee040425484608dab02c413986e08c7309cc38141918096106c37c819106520cc419687090d5e1c341b4863901621b8c3dd8a3f04a619dc387463983220e941468916832302d431c819109bf0e8c49941918306012c4c981811302106c37c84c3030e0bdc17a819104c6198433d83fb0a3621b44de4191803a064456282a109be1b1e57a89c28c73106c37c83a1030606141398268841719f42a183ce8097012c17e8183030e082c58c86e308361be403881810daa1c3c25488c300ba080c1d282f501fa245c138870d07220c5c0b98709147e2e1c30e86390d8d245e05a893292230e4462381729187132417e820b07f21b560c38b888417012c35782fd00e2061c0c086d5063a1c241be82c3058a034c2ad816904161b1a36ac6af06461c32025c2fd0306061c36a82f705ea012c33d8071187504964d7808d845625fa025c125009602d40048a1700c1012e20d812505fa060c02580b700e206044878911118607b42a28921011a24745008bd102ca111c48b404b85fa01c40c18181141e24640f689951306151404689cf0d5a01140254a0f816a0024030805f05fa146c33e854713a9282e46d8a768dab02d41d185c9874224ca094c07102d22802092c2fd03062e742e4812900f2060c0c38b190d82060407e810f0db212a4334807906fa1b441c8812502e5) (ReplayFast.packedGroup 6 0xc361f7842685ef08644ce42f58b8212aa0d2c3910349092e04985e883a306140c3839f06c904e619b8138817f0e1c12540138306268c0c0898f136e0a0c14380c1017e249c4b489d503a200e400986f913ca08ac2a289ea8217042c08a42cb86da0b261c884a7188904f60c18185027909ae1cd826b02150b1e1b684428587089c1a242c18d9a01e438542bb8e660e4c38d429786da0ed430e861f147e17540b0849309421bd42e2871e84d30dec24f8443055a12e2119c0310e4905360c18185030e235c1de89a2827b0ea4134412d866a04e2089c46f17b100c625b872f01ba128401882270e460aec3eb81550c3e1894343861b06c218bc0a6403181ba12dc3978297006204b4089872b08e208cc5ec412d8306061c17e8323163204f2018c0dd096e1cbc14b84a1025a0e4415d82fd0b0e00c44df42bb896e1cbc06e8297025a129c076429789420db456c86850d1a1a3c51f861b0c4e0d84181872b0e46044c3738391094e05d2132c32306161ad2123c36d0325089e18b830b0e45078e251836d076a078c25c420b80c2187a104c18703022c4a0f1c55b0c3e24bc16441cf829e187430f86150baa089c1324139830e060433440dd82721b6459080dc82730334353836f0272310c360413981ba043e2d28abe81bb033435383230dba127c06e86d9021b08cc1b040dd819a1b74353832306de060c0c380dd0d9a044c1d285770d820bec1c880fd021d037606686a70dba11f424f843307d61b02066c10d086a037406686cd0616130c26781390ace1b242b08909093904e608680dd030e060407882c306b218ba086c0cd0d9a0c2c06e84c9099e15e436c856d1389037606686cd06de132426780dd0db215e4181861d147e088454a86c081bb0334366830b071a0dbc06e80fd021a1b0409c8493142504e61b780cd0d9a0e3418580dd01fa0434360810f0dba04e41b783030c3e10c43438a18821f129c50940dd819a121c36e849f039e1b340c38181021e156c07882cb06b21214264845901ba051a087c36f021e2b620e7c0cd0d9a0dbc3648a85021f1a3c3138302819b073c36c810f03c61b0406686c903fe121c36e40cd8306061c0c0832b019a0d4c33441ff893e07e61b783170a5a2a120f1c1cf175e1b620e7c1cf14961b020e7c1cf06561b242b081e309161b720f1c49f15b207765468360839f12a41b789bf01fa2442012c9b7004a0bf40c081cf12fe0d1430f85d50d0e07744838bc90456002c38941dd80161b720e7c5a5136d00964db81810592009422589a51366161c4d540258cfa150c0c081cd12fe26944d989af134e137401283e0824b04944b1808d811a25620d8c2290c29064e27e83b28267055409941138746060c0c3811311fd063e3438b9082e3129c23e8163893e12aa0a6c74f0e56127c2b084d2826f127c25c4133875629da097c21115a504561cf8114825b158437341158986133c08a812d0b9e282c1be83810782159c09785270aa2132426182010a3a0aec20f8458825f0024007814101f504b64db8185030e1a241c0812d0012003405a809d03d904b61e0812d0302060c0fc412d8782078c1c0837d06ce1b1437e86970946031453780710d1a16cc0b0411591b629dc08a812d0302060c56389af0a8626da096c37d0986133c096812f0a7e1bf2097c12f0cfa0f3c2a189ae825f0f04100854e825b0e041be84c30306002400784cf030204cc101812d078228f42b38137052204bc34e86750d2504de0c089770d9104ce1c0837d06ce1a5c36286fd094604cc2ee868f0ac2165a099c4a302c204be03880c4822b236c08a8a76825b060c0c088c6822b26bc08a83c1136d04561c08009001a02d404e820b12b2073c500410b830a061c1bf868881c3158439740c78ac21a72037c4810c8626640e8898680af015c0f140618baa1a1c2dd404b871a0e3c38c404186e61f62011c0b500120034025810b0082008c2ad806f00c2038404e895b12b207fc2c2896080c3060c0208187074a031c037803d0216012c05a80090e12045458c80610d6604b438b80b90b86188c28d867d050a1c941b5838f17f504b602080c7074a012c037803d016204560c1818705ea03f417b86e7022a05c425485770e55031e011855b025a0d5405a818100960104011812f00de042c096855b00ba003c20c80c702da045c4df40c78012003404e8153030214042598beb02c629dc1d180c6825f2554154895a825b02d40208183030e01bc0048061163204b459989170082060c1d0806f0046156c085818504d207fc31e412d808226fa037c0410306061c037810b008206040c182090a3606040c18203016a061c139867b09be0bda011c3a50045036e004800d076e0272063c2970de9008e06380410216073402580b5030600240c38181001a0bdc17a80db013a25544ad812d089a11244a7895d12a2138401185f10b6a0f741fd867a825b012c05a8009001a031c06d809d119e06140858041030e060c17a836512b6255c0c0895512be04bc4a7812d026605342c4896103fe2562099c6a705f21aba097c2c1089e2bec4ae8137004a13844858405025d036e0c18041030e0bdc2618009030a00345608af4818f00340048041016a012c4b2809d018e1724063800d001203840c881811316270c4778183030a061c17a836501fa058c4b982a70e12))))) (q (q (q (ReplayFast.packedGroup 6 0x1c04016c0170182060c0c0802c80df054c1c38a7680c728fc44c4031894e25ea00fc5610971005e00b8275099a132426184cf14b60f2400bc01700c6060c0c089a3131e007c380850503a606ec4f2401f80c6005c037849f003e09cc13e871b0e1a008c1088733072600c4039807101b62d2439240db87260de410888f511ee127c0c0828f0c2a2cb434285270b26156c212844712ed01ce1bc8181131e23d44b4816904560e142ca8ae90e4900c63868009001a036c368401780de127c031818106de263c00b827d04de28dc06e80730df60e3c25c82690886156c01880d3041101ce00b827d00c606044c781831346002428281d3164e279200bc063002e2c0c1454017803e008c031818100de263c0c189a30012003403980dd013a25a4160838d04d200c400b82fd03c501ce139801f0046018c0c0806f131e060c4d188f511ee0dbc24f80730252005c17e816d0e2e1c8c1c7821115720b4456a416d801206140c38181001a0e1455382c507162a9200bc1cd068a271c31281fb03fa186c49389e5002e13e426b819704c6198426d814d885e0fa2094cb490e1101ce139801f0046018c0c0806f131e127c03980e18b5a0d12039c2ff05522cf438c406f80c612dc00f874700de1c4c00080230e5e1ce41c682ff051e2f8430f80730e0a09cc38f88f5138101ce0c08a0c80df12dc3a38063003e09f4137871f071e0004397836f0e0a0c4c1d7861f0d0e17540c180090302263c282824500be2a6c06e4063896e007c26181830012133c0c0854902521d1c070827d0e0a0004037872f00c6017c18980730282123a070c4b70252007c2a3874706de1d1c38984c3099e0004011872f01c2159c161873903720a3c47689e70c3a0e340d841298a8e007c0a6816d0046127c00582270586187c3438ad9025215ac06e8c53009224ca0b6c49f0a92133426484c303060024267818104fa09bc005816d00de017c10a8a5a82db1bec1468b3c829b151c2a4801f029a09f438084c30306133c0c0800b0ace1c942b08a15085e2fe439e414d893e151c00f84c3099e0604386800b0ace1c942b08a850d0a1a3451f85b317561b440b6871b029a262a0b6c93f00921baa0a6c009030a003413983a90e022b040c58724825b0e0c12d40e982a60e040e840db813a19b200fc01f050a0a0434b869901b603a434e818b0d3a130c26781810ace031c18d8a0281d3036c00f82850d2e060c004818106fa03a42a4812d00be0752074c01f06fa036c142869704ea1a6c1e583990d3e06cc0a640db803e0a04004800d01b6027434c82850d2e09d434d818307760efc1e280e903161a74193869f036629dc235822b11a103a60c088fd14ed036e00f81530702036c1dd8a7681b7007c1408699050a1a5c13a869b16921a740c580db03221a7a06dc183030206cc18089f8806f0e1407480db170d007e01b869b04de09cc34b86990d42060c0048181001a0c841a2861f0baa1a1c0b68b4901ba02744838bc90456149c4c78c3b0a92007a0b6c4c3099e060434e8567018e062c4c54139870a04e201bc0370d4104ae1c38132806f00dc34a8b0907560f0c061cbf90a4901265fc8076806f095c0b6803715d60e3c0b483850976296434e4039893e12d201bc16d071e095c06e84b709460a5c2a984b4805b01bc2a4850480570dbc24f847d12d5007e031806e802b00544e5803713c6007c1ff89d2803f007c00a89cb006e278c26a802d0d01007e01c89e90056007c492402b809226840e6803713c623cc0f081df136a2714015898c803f007c01b89e3018626d2024c03713c607640e9892500922632061c419076d00e600a89cb006e278c4f683c113a500ae2768243170a06a400282b90566072412f84c504460b940e1401f803e249400a89cb006e278c1ef801f124a00dc4f18671136a00ac0e681e103b2077c28589c5134226344798b371766095c11f82b913da2e0c29e851f13d100b601b83bd13c500ae3308015139600dc4f184d5077a144200fc9b504aa00dc4f18039131a00ac00f81cd03ae27141e889f100ca0514016401f8072263400f89e9009309244da401f8072263401b89e309f200544e584d50a221984549801f12ce07d43dc80c3136900e601b89e309f200544e581d3007219843294039952600541e7403787c226d200ac01511e6111a016c58313b500561ee89b507b6278c4ed8049138a00dc1ed89e3136a01244e283bd13b600b44928975002a23c426b81df0826268401c812b057a16e42db80fd04c617cc0a38197037a0a84167833d078a27d2209c9b5009227140f58bd2877b13dc4f6404987b60ef44f14037931a00dc0248412805b276c1ed89e3136a00b420a8589138a07ec06080628827160c4f843e18a9227d21eec43f11e612721edc8f3082623ea1e7cb25139507d60fa89b4878313dc1ff84d507b6147c515862a877b16244ed43b793b616242c189c513e20f444c681d304ab26842838254873710dc24e4365893e15845658a848233001c08c41c789ba0654613849682bf071c216412386da187430f8a3f0baa12c4091815e83730da40dc435d87420d72044c3690111092e141824a835b13a40d642a58a6608c20dbc371054905ee0bd81b6842f0e4c10b41b9871a06e2122c37304890d761ae864086b30e94494432d862213c216fc39505bd) (ReplayFast.packedGroup 6 0xdbc08d405780ae2aca08dc49f07ae0f54543834d156d040e1eb8132819b12dc09586f7019a12dc1eb8b8f15361d2438a836f072225ec11c87210c3a18d4109845c819b12dc254812b0ded01ce03984b70d7e127c25b86bf07ae03342b48a7d1516193425284aa819b116c61286b7019a2a5408d40cd896e1afc25283d70206117c08280cc82070f5c1ea86370bfa0544066cb090d5501ce066810100e61b0c08186cf0746239a063c3d707aa12ac09f8649068e1822039c0cd0206040406384a500e6060c1e983d707aa127c1b78a87027e238447281210896234a0c1c0fd0dda199439a4181893e0774542417382a601dc2fb8125824a127209fc3d707aa0bd41a68a86819b03340634125887200b2071c627177103361eb84a508be2a2c3268162818f12dc36f8b490e6204fc37b8125095203343a4863b151219e42f385d1005e034c0718b770d4a031c0e5850d0e0e1cec390827106b904fe25b8b490e6202043a48315027b158409e409f813e004e0098164827b07a42b48a948273034c5ca40ab87ae02aa08ac3d702290076317843502b2055c00e800d07de114a09ac3ef001904ce0828221155a117a095c9ff042902ae05585bc824b12a40668aad04a5048e537811f862e18ca08bcbf90a4e138c55e4115815618dc22f410b82a20f5c1ea84990bce05ca07ac15107ae0f5425484770bfa18dc06640ef86de05441eb83d50c1218743428bbd0b0e134a074c36f09a615fc5de40cd87ae040422f40c780860c6409a40bf88fa08f2055c3d507ae17f202ac3e3091a2e5c5fc8427087210dc00b808700aa144c210409d86160c4418287ce811f0dbc60684d2811b27ec45840098012067202ac00900a9020e00488ca81030024466407f801201fa03ec009010501ce00484bc80df00240cc405b8012277a02bc009163d012e0048358806f0024320402d80122bca012c0090d21008e0048250804300245b8401d801203ba00bc009176d004e00480f480230024040400f80121342006c0110013002426484c3039a003428e808f0a862fe2006c0130012060c0c08ac68013003c053800f002e03a400984c3099e0024095800d02660e142b389b3018e008c19e82651349003601b800e8013005c00780e90026130c0048185099e00341d58ac100dd003e00b8021005a009400e8a9f001e0d4c2a185a0803b005c0128091002626bc0c0897f002e009405a815b12b2012c00e807d0329012e00981810249003e009867d004a03a4007853b0679003e01281810026060c103805b0992061c1d2800f10520bea007c00f10e6045a016c021002e004c26484c3099e04e42b3816705ba0d4c0128057066215e42d14025802604f449940178026065c0398017004200b40258009001e009407d823306da004c0c0897f12da0a9c1568192804b0db40098181076a187c127836d076a187c343801316de009200bc04b004200b404686b9096e1d1c3688013002e01c4062805b0e7a11ec2508bbf0155005e00988db0da212dc48385d50c9618bc00b408d8da2004c004818503020034350808d00e2027448385390bba28e43478a6f0e4902360098181017e1c3404685ea817f004c0c085e8809712dc025406f8a7e1c92025c0370042012c36887470dd6129c03783370e4a004c26184cf0a7d01be3a3801303060604101805700ba1a8439e842f08f22e9c257870d049e192a025c037005a008400981830302012c10280cd12fe26dc2a1813d136226bc0e38296809703341b6833705fa0ecc30f868714de08ca01bc4c9099e148c5258579152900b60108037005a004c08a806f00960aea016c013022a008c01686a1027a1c6c1cb80ab814e1baa016c013015604f401640ab871e04cc525806f0d620c8c009811507120ca44d2406f802604f201bc03700260e2c26484c3099e061c46d811f0a7e08ca01bc0130716042a010c013034a1c0401086c5027e0e3c09e86fa8043069438080bf0d2e00841c5838d00de048a010c021146e1be2010c1a50e020dbc1da861d002623640108009001e089401b861504221bec1d380aa806f02fc34b80230dfe004c0c181a513220a3c16886fd134a00dc1a040bf834a1c040108013030a060405281910df60e3c0d886c5017e1be4108823911b2187c3438a9f01220e1404685910df906c60d287010042029437d838f027f069438080130302128c25b813f0e0a1be411c897f0072187c11586468353002c55f4191802606140c0836b06da1be405f86c4811f004c4db40218dc2004c0c28181096e1c1424f80210e0204540c8837f00e2093429382910d8a09ac04789170d2d00860a88013030606041c8836f027e1be401086c512fe264425a83b5011a08a430e861f06a228fc04884b10d2e0b5c091c0230dfd00861c8813f0df20dbc1c884a7002606044bf84b9076a2adc22181cf024600840648540827f0dbc0098181096a0ed4293861f027e093c1c386c4834b004c0c28181022a06441bf8a37049a01c436285270521065e27d81148323004c0c2818109ce04520b6c47d156d05a62a48abe82530bc419d40dd86be168206dc091085101ce06e86d0805b0e3c1c886e4802f1b4435c874112821d1a009c017005a004c4f7402d80e6005c053828905060a1c13b802d0df21b840d282390c3a28fc0ba84a7054501ce00b8289050e)) (q (ReplayFast.packedGroup 6 0x202408dc47d063a0d92018c019046e00c43f088bf10ba000445983910de2187430f8a3f0d0e2a1404dc49302e900c611b80310136050c08d414986122f2a0a1c3a9005616fc0ff87d0826b129c0b6411b803208dc018809b0fb6046c44384a7075216fc51b88ad151e205208dc7db094e046c40a8171093e192c3438a85169222b204dc3a910ae1ecc5548569013504561c688508137127c2df884b08fa23a2031c117102900c60a1813501360dbc01880630596045204dc49f013622820a3c42f1175050e24f885710820e3c25a813f8a4e240209ac7db0f9204861b78030823701e45d481ab08f6045c45d4115902a00c440140f5950a2022031c49f02e2192c3438b4900c502ae23e843281370e5c23e8bbe8103127c2ab817080c72a1444a401980c61e6400c810f0ee9018e031879300321dd41d5849f0b7e168c3c585690ac20c5c208808f0135018e00c87750102018a04dc78f149629b2031c0190eea0eac3b380630b4e1e4c2df81230f15018e00c8abf0ee9006607a8063094e1e6400c80ab0ecd006611b879300c2187c00c406381ea026c3cc80630157054c0558793073e2a2433c85a9127a050c5bc83cd04f208d417382b480c71d9c0318793072205d41bd8c4680c703d42d48063168e1e12031c76700c6046c3af85a90229046e2d480f506fe0ce4090411595762da43c7409b81ea026c51b876681ef0dbc07b409b81361e4c1c8837b01ed026e2d38115023603d41cb8aaf0f26026c01c40f782ea28fc07b411b82360452090c39f0b3e1de412b83cb038a268c0d9878f065e0c9c3af81890f15046e1cb876706f6127c07a84fb0f260b1c09b803912d6034c2ad852708da11645e1854a822b2c0c3c240f58efe08dc3c9836b01ea129c3cc85a5173216843c283a504222ae43c782170c3903d607a8799046e1e4c5cc80ef0f0903d63bf82370f260dac07a849f03fe1e2c1c2896b02ce29b207bc61d0c921a141d981630b0e2b6207ac7670efe08dc3c985e3094e1e645cc806102f21e12077c391186a2ae2055c0ab01ee1e2a055c36f062e2ef430f86870ac2026c56140738c1e18141c681b305b5015e03980ab00ae11c423c874b046e1d0c0778155016203d409280991579015e07783ab046e02ac2d18569022a129402b87430aee1cd42df8727060a0d9202bc0ab022a129407783ab0b4615a402b84a111d201cc2df872c822b015c05584a1029e0f5c1ea8a86817f0c8c05f40f581de015c05584a10e3a1c440538a350d4503be07780ab01ea045423886f2822b03bc055811501eb015c07782370dda0db405584a10236187c2ea868701ea068208dc0ef00ae046c37982370dda1f5c43986e88237015c05584a1029e0f5c1ea84a5150d045623c83f10ddd042e48380f58aa61652077c05706f6015c0a783d507ae02ac25084a70c0e1a345af80570156128425383d507ae053c24c85dd18220582074c36d155503361d285710b4502ae25b80ab01621c840668749071e055402b84a3157212d430f85270baa0684038842b01c30fbc09240ab896e0f4c37b80ab0952040c3a840ab80ae128c1ea83d7029e1824342861d096e03343a4837b01de2ef407480e101561d42066c4b700ae128c0398751019a1afc07a86f7014e1a9400081890e61033625b80730ea20e7c1e9810b0e7615b406686f71612029c00a86a51856000457a87310ac2041c4e483e70cf5033625481050199042e25b80730ea2292c37b83d507ae015c0a784a3095217f42f086090ba60cbc25b810b0d4a2e8c286871514f21c82085c32f00ae128c0a784b707ae0f543048685019a03f40858569015611b423a814b00b21d32085c057094612dc3418a850e61033602b84a307aa0f5c0a786090d0a0dec06681150afa164a066c0570946053c1eb83d508c50076242801c80e70f4c0814057896e015c36f8073019a1d4423b86bf08ea01543a640cd896e015c4a686de805b054c24e85f7087a00b202bc05700e611e423886d707e21b6a043c087012e003202bc07300ae11f4238894d0d75015e0398b8f00ae25343a1846f00aa1cfa02bc16706ce03ac24f846d07ae0f5402b8151094e0e44085860901fa1874412814880af25340b38353173627fc043847100ae1bca063c2ff011d01ae0358147004e0032039c0c700e60332070c4b705fa0c2c18b83230e761cc419986be819b12dc4a6875101c21d0c06680810de5038625b875101c22d2439640e1893e0c5c07041038c5e05640ab813511c5031e25b86df018e1b0c066c4a70241031e03986db018e1b4c1d584b70dbe03342df861f031e1b2a066c8730ab21b3a063c0730db62c242d38469167101ce25b83d700e6033436f84a50236031c369813f0d860e7458480fd08be040c31b83470d0e164c2b085ed0d9504fe06680c70da60e7c0a8811b096e1b7c252807307ae0f5408180fd020a1b3c19780ab0c1215a43428b3b150a1b2a081c0cd023612dc36f84a50229031e06684b70dbe12940c181030d9e046c1d2839107ae0b4c25580c701fa192417e863514fa15a409f4183819a1b0c066811b096e1b7c1d584a507ae031c25582fd0c9218d453e845f0ad203f416a86cf027f2cec18b86ca82670c5c1a2411b819a12dc24f86de819b01cc06684a5023604860a883d507ae127c543411b971e0334252812b0dda) (q (ReplayFast.packedGroup 6 0x13c0624049822203e2016c17f0352127c1b7802d10ee059c1b086550c4e0c0c4478a4b02fe06a424f802d10ee059c25280e30f8500b60bf81a90f0600b43e181690bd6149c024402d835205fc3c1849f0646038c05f856b094a10bc3ff8031005a224a0bfc17f03520eb458085990c4a186c2c783eb006106e62388162836f0fc401841a3804e2bda0cac64b0225062e238882082ff059c1c7849f094a0dbc2388ab682d304ac3ff415f812614e40af824a82c30a3c1c989c1163904a62ba8571019b005c214406d851e0dc430f806d0c160aba036c61d0c3e1854343857a80130a24143800910ce04a400488af04ee225c1c782831602220c143884d00da05fc439861d116628fc602406d842222bc1c78867034622ac09b81b3172500260538287001221c413b8863071e0a0c42f882b02a201b44398875003e022425187bd17421fd2036c871071e068c0dd8194801309dc14382830252058444488a310b2062c1088151072e002450881690a9206e42b080c1039e0d0c1d280cd0b460bbc46281d10ace2e8421484bf071201b4578416996d20a1c0d181d880130dc429385470a6a14bc2ff8009093504a614382831612030454a81cb02d20bcc508812903a90586143828303ae284413b8161037221cc0db887b106e22341c78089003e1f042518ba10ff906de439831306de062c0db81370c3e180460885ca8373152413b8287067603040e4416196d205820dbc31304ee210c453839101120ec43e5861f17421a1c537880482c3075c189828304ee0a1c0ec818b036e22140b081b90f810766143828314220cec50241d784ee14d42a3852f00120afc0e9c52714b107464988a0703b227f20e7c28704ee07220e2c11f0389072e2a38abe83932cdc0ea411f8392047c0c941c987fa10242058946838b099c4a441b7836e20da06fc27f1541034614d80df01a106ee433828f10d506e6316801d111906de0c5882a8363028c006807d0619066618b8198835701f4214419d814e21320b0c87b110a03fc0b04073860e01cc0ce41a5852a19a20cec61d15a1014e13681bf061e0cc4029417f82fe219a029c0a100a60032074c30b01d10666190886682ff0c841d840d986f6246a064c0c902fe16bc06c419783161eda0cac869026d064e5128a29080a252a0c8c49f13ed038e23e80e2831f129419f40e381c612aa086c3230219038e0718654830f010c1924149872205220c1c6570fed05f60a78ba306ee176a0bdc37b06ea1f9a0b6c47d08f21f1a098c31d026101ce183807281d30e5407441078a6e041a070c15501c1059e010803082c30bfc233412d893e04b20a3c309027f0db4120413786d62b42096c36f05e9017e5e0805e823f103c2018942822b002c33140f181e2318a04cc3ef013210b2010c3eb004214e4480402190e6086455483a904de15bc2b98c2100de0084083c27d0a32153207ac157069d027625382e28137026c04e8323062e1f3204dc09d0faa0c74454409586d2240a042c085012a0032031c3a116f900e610583b4806300c4245801900c600e409f885d000222cc1c8836f076a187451f809b003d00e609f80630032127c083811f007203d41c888350fde15ac18b817b109503d624f836f076a187c34381151606002c07a4115893e28cc16588348073086413788db136200e41c881150fde04b4091884a8073089412b8039026e13641758c150ccd047e09f8063020e051c1c8811e827f02c4083411f893e2c0c005813f1096047c4fb4147807204fe2938aa905b2314c2ba8025084a0f941fc41078032018c08388a7027e217400088b3071e0dbc4bd8493003d04fe08380630062229c1c78019000222cc52588b905fe04ac437881c820f018c018813f1496041c0958146820f0e3c0b340e78756041c1c380e6827f060c09f8038828f0dbc01c83b50a4e051c30f85d502f9051e1b781610769018e031865900c600c400c88bf093e05b444380b110ae129c0bd88ad0ac22a1417c868d102a186c02a8147095905b603188bf093e05b429c881502f624dc456417b875216fa031c23700c5030e1bf80c280c700c445f88a1093e05ec42b8397177e11e445d805500c505ee0188019030e221c09588150bd6149c0bd41878a7205ee1d585a30a062fe41fc411d894e047449f41158722045202bc05702f5061602b861683070e441c7884081870a041704031896e00c204bc5a50b4100c601880b101861f8411b88bf00320004459831506de229c1c783af0c3e175404b881d09462d4204bc0c3046e00644538031117e0dbc3f0838f000222cc18a83af0c3e055451b888d042205e42938429012e04920bcc68713ee2b2424a81b68187030c0b9803082db09bc17b4167871a226a05dc527182202ea0aec0970025050e0128a94818708dc01880c30fb61e9c0a1849f071e2ae40b38038828702c43e440c3846e0064018815d028602c4584816d03120eac2df8895071e00e429380c282db0eac2df81891159050e0aa881502c228bc55c880f100618645548569028505861d5849f02c1059e30f85270baa30440d0415d82ce02c41bd83ab093e05b403c8293008a17ac2938179146a05742df889482f32fe445d416d893e221c43c838f008216fc4404167902a059c058880282cf0eac24f8ab902c3187c34385bf01e9052e1c782388287) (ReplayFast.packedGroup 6 0x37605980b1016608dc054801d023a03740ff856105f21d4a06ec21f0eb902ce05980a7022a02ce11b801d01d6053c24f83750542044c19e809b01ea047407080dd01661654203868501e71f1407987d48167149c0598287134902ce15080b304762604130819681eb00740a780f5043e0472075c0eb0f45044e0818112823b007408e87aa822721cc089411d803a07fc3df410982a60422010c0210225045e238884e822b0554084c62f022503d63a987570eaa1d6c1ba8b91072e0452079c211125503ae0ff879a81c31eb442987b0805b002c01687ae81bf215c1c780cd86c6295c5c840c786d22db2042c393010902ee236811e8167057c516409d8056225a00ec2370039015606881b080a32534018401d80a200740a980e1013a015402880ea80ab014400e815301c2015404ec0bb093901563248a3f00a200740a98031094a027424e81750716168c02a8bda813b0274070800b0302211a04ec01d0166031c04e80df00aa07fc06640df87221954313866e819b002c0a6887e818f02cc02880e100161db40ff877c816700740a9862f013a129c028803101ea06e204ec051003a054c070800b093a02740598031017721cc21d8c53019902ce25280b3085e01540c088488167127c256864b0c9e1a1c2e180bb032102763b7849f062e06042b0808f021200c2028cba1003b027425080c701c2040c06f801d01e62bac0598abd085213ac0ac852f00b6168c1c5805081e703dc5818aa9006e140c1f783f9084e1094246854301e5037e08b816280a301445df409d818e002c40380df0eca0274217881307e2044e0c08030813b038406387eb093e002c04e8157023a0e54400880d01e30d6c59840df81c2031c3f581b1003a034407840c781be0b2c063410990e61dc206fc0c706da038406f8109105a082c2cc410981be031c105814b026600aa06fc0c70416042407081030eda002c41780951062037c217883306b6209c40f40df81c20424063800b105e025441880df094205fc25640df8cee037a084c103018e128407081090c3e18942ea861b03422e8c0388abd0ee6007408980308213038408180c70942002c0848095104e05a42ee868f150905a625081a1174601c43b8876b04e60c3c21383ef06b904261b684a10ede01e45d182390ad60ee42ec834b071a1554301822d108a10bc0ed884906b6208a068c10901a1031e06384a7072205d451f861d00160d8c0c140c781c2002c063416390aa0074030819510ad031e24f87e70ac2060406387ef056e1fa20abc7f9100e0f1c3f9412f81be2102070c2370256055431783ab02aa002c05880e1093a0e6c21c83890b4604bc2128575002d04be265829f04b904b6058802c822b0a3c0974103836203de0ab8ae281e32034078881481eb0e441f940eb8b1e00c2041caa90ade15cc00b82d9010615941f6845681bf1294054803081bb0e441ca87d481b301f421640cd95d60fdc06640cb809a0032061c10301ea0f6403e84268017045400540bf830a032c2d5400b8b7e002c06e859b074a0e6c5ea408584222e02015c02d017e20e4015808501d603dc1bf80df111e030c3ff80d9112a03c623880f081ef02fc0168839094e22441c880f681d7021405f802d107200ac06187ff094203ac44880d9112a0d843248a3f0442223c2d384f481b3128401680bf1072129c0158117090a10d444980d908f22b3a075c0bf10ee030c3ff8377005a0b2441c40c380562e84042c0bf005a20e4015878302c621dc0b38085112205a43ff84a106c2192451f8221111e0cbc0614085817e1e0c0b1887702ce11c40168839094e00ac1c882cb0ffe0e1c24f812d05a60c2c07e80eb111e05ac068808482c702fc0168839094e00ac0b18891171e1ffc5d48479022e224a0b4cb8f0055058e01680bf1072129c32b82cb0c4a1ffc30d81530c5e06e444a40f1872a127c5df40bf846e00b401580f1017e042e1b782c8817f00ac0858479017d042e016802b01e2129c24f84ab0c9617543438a5510020dec08540f1907a05b43f2816901e205cc0b140f181e20d4c2df416d893e0e140788361129a2102078c36f0c961954343862715b20c0c2ad8417107502fe05f80f1113d05a623c8117107d038e0cd81a4817f11c4450402b846e02fc3e1802d107200ac44840bf846e00b405f816901c61eb425383910a761e7c410811702d9038e015849f01c605ce2528115108105a641e87c502e2192c29d8061100102fe01680bf0b7e002c575835f13ba2b7421340bf82da02fc01883e306aa0fd42b18017084902fe22d80be81cf131c0f7402d814e061c27d81a9030e05cc0738167005a201c250816906c1061e0c381a9005a07220c3c1a902e6061c016823710fa201c5d584a10baa192c1b0801d1159061e0958173835205cc51b81870eb2127c3b1816702d2063a0c3c1a9005a061c0dd41698c9617543438168830f08dc0b981a9005a28dc0b38473100e2504584864d01fa17340c3893510c905ce0d4802d02e6072611b878882e706a40168173037708dc3e7417382e600b40d4823702aa21f4403847d1752129431788ac82d3241c5e480710a4e05a20bfc0610c9504961f581199612055408c812482d30384215405188e2014204fcbf90c8a1532016c0a700590246048809e8223024c5cf815e817f11f423887c8809f)))) (q (q (ReplayFast.packedGroup 6 0x237402b8341015e05a40078161017601d430e8523003215b4318807a80eb058409f816880af237402b83370249015e11b88dd01760cf4291816102d2045c3eb861d0c1e026400c40338506037409780330c3a28fc1298057027100ce06e831f006604ba02bc1cd01522cdc4c8887300ad01c6439813880af05740d9809a803700040b08169071a02ac184836f0036048407f8bbd14ca187200dc00102c205a41c680ab06120dbc58480fd0762187c2ea8b490176101c48381c1048e149c038801b01a603542af855d0106059c03980af0c7e0424294807500ae3172041c0830231038e071811106da031a071c36906e6037202ec05d0ce5037e30e860f013103661bc818d0a5608ba064c0e7059902960c4816a813f042c02a8315023901ee058816680db0ca427240498d0e2d745354037872213ca016c02d0fc60eac04b80de805b00b43ce848b01bd00b601b802d0ff100de49687fb1642037a016cab101bd00960aa8c588007003c06c811f062e045429d8175001e036408f8317022a0434001802502d60a1c1c884a3096a149c439809e804b128c01284b50a4e01240d54025871e02940b1400f81b2003c0c8811e801f05ec16780d905fa01b400782a1000206540a7836d0642128c0bf80f102ce0e3c0718109042228240a584b90c2a187c2ae85d5120e070403d80c8801f05ec036803703020084078818b031e0db41c785990c3e29fc0c982a5062e060413e818b005a128c25c819f0ab615fc2c28025053a288428a800e832b000401080ba83270c5c08d406d82f6292c0364187843e0412036c17b056e05ec0c3802102560374088806d026a12a407880910b8a09642f0417b82f6061c0bd830b000205a20c8c0ab062e000408a418f862e02720c5c317018d038e1c180e2830f00040b040d986460c74088800102060c8c0b04017802e03620c2c09103660542062c0f5016603bc07580e901c1024e1418093018a028c07b80ca83070dbc5b1400b801630c20c0c00b033100260058008811b002c046417f801627320bdc00b0cd5000e005800282eb002c10741738016266a0b8c00b057d05b6005873682d7002c3da416980161e420b3c00b0f0d058e00587ca82c3002c3ca415f801622720aec00b1021056600588aa82af002c45b4151801622d20a6c00b118104e6005881c826b002c45f41338016216a097c00b0fe104b6005884c8257002c42c412180161dda08fc00b0fb9047600588bc8237002c441411780161e3208ac00b0fa5044e00588b28223002c457410d80161ea2085c00b0fbd04260058780820f002c442410580162222080c00b0f7903d6005887481e7002c43340ef801620aa075c00b10d50386005887081bf002c3fe40dd8016205a066c00b1035031e005880a8177002c3b440b380161fd2057c00b0ef502ae00587608137002c40240918016228a037c00b0f2d015600588b080a7002c452404f8016222a026c27b009d00b6005824f1015007e0058011102e029c00f8889114621640a788bf115e015445a866b00a5007e0058859115e22fc00f88b50c22262200fc00b115e1584537868b0b62002c1d285a30ae215d42b48009004601bc2a681070a1201b42c540118016004400f848b1166207418b8a6f0d1e189c10e813710ba0294453401f8022122c053801f009a00b4005899b09e500b6005899b062e20442b0802c809b007c091800b01a21fc41c8804c80a715b40828160809b2964025c5270355007e00586d51099004602980910916029c005831714de1a3c313821d094620dc008800b1336007a008c00b01a2004442180c7004620ac083804a80230284006804d00210266584856d0c510246005848b02221ff2029c0530016122c45940538016122c405819d0016220c25480e901de22ac04e805300da0e4461a821c80230a0c00880c4802b26b42c08014811f071405d808f03261004513408f881a086a040c00b111214c4457406d80160664457831b10e100de005878d062e1e5201ac38d0059008601b8020805b0dd41d88517092a01b2015c00b116a148442c400180160002010c12b15d62e6a00ec38f178e1432005c00b004204b40818237003a00ac01680310cee026c048402d804200d424f801d0f5e04340164035821600b6015801d004208dc42387cf093e00b44568677015622a2016c10108e600d2015c01d004208dc0158081011e2c0404c85990c3a189451f861b127e00b424f8441031e06dc4244099804208dc0478b01005602041c7801d0eb21dbc24f8134811f00840158081071e00740b384a5146e127c090817b0bbe00b2040c01d004208dc42387cf010228fc3248170803b00740478021005600740b38099071e1294057812103161f9a057ca37003902660108237093e045c4234081804208dc49f8846809708c402540218042046c2b48a95093e008423e8b910d1a186c2558081030202640a982370c5e037c097403781ee02bc0ae80368133008411b81810312020408d8569013203341c585a2813320541f587ea812308dc439862f067a237a047c0f70a72026401b402182060084059849f011e024409c82b081232e443428181011e02cc1ba801d046e1efc3ed80a9046e037404887b081bb054443980f281670424047c01d046e127c05980dd0f4606043d38561062e2aa42bb808f0f41) (ReplayFast.packedGroup 6 0x142011c00f138d008611b8003152a03dc0438128803b000c19d40198032019c0108914802300b4006400b862e2ef40fc861d0926300a001c003056e0e9458b848d17f22af42d0802300f600aa001c00b016200440018073001a015c08f81890221004600580a90035002e00e800d094600cc008800b02d607e408a400b8066003400e80110016128c4398041025a24b40894011894604ac43980108067029c023800d003200cc0298b09175e175c07e80310b9a0152019c1c1008e00b606b80528023047c0488111069204d2006c035014e0044016803501260434006812f046e03740ae830906de09040a4861f09260122006c035002200b402c803301460134006812f10e600d4008802d009e031c072806c806700440168035012608dc02c810d006602ca02cc0a7006b00d40ae807100b204bc00c823701ba00040718c4a80b300d40ae8011005a0a940a180190002031c11b80dd0162026c1c78a590a4e0fb42124035846e037400c8001018e0bfc01a812f01da124c0fc4035846e037400c8001018e02541f580df0271004600880c7003b040c00d4011806a057411b80dd06d6004404d8677027202c4625812e802308dc06e8011021a0c5401a815d003a04bc5d7813908ee04f2008c23701ba00d40ae836b002204bc6258070802300d40ae823701ba0e3c008821106d6003c1d9861f0c4216c44398a95027215a40bc85610a4e16345fc808a80230a8411b80dd056e004200ec23701ba00d40ae836b003a01c2027c2a1046e037409c80110112043201ac0350097040c00c4035846e037400080c705fe08dc06e85610069011e1d580b1046e025c54a811f07d6058c0538503071e00641fc8001022a074c5fc403d807a06f2015c4230a86018200bc02b022100260c380dc800f13fc023851d161a13040038059011a013c50d40078012019c0038016808f0804023804a80b324e4032893a8097232447d4047811a241447d403d8be6197c04c4037922a26ec09389788043011c0228100803f03d42f280ee801300240a284b28013051409d8009003e0504068806b1579007e00482b700120cbc00f80310656008409d8145028200dc07080830222022c4b889d7035a261415680c913b100de0458b09007a03cc059803701dd00f61d2808313ae26ac064854908b219fc2ce401f801221cc004832b065e050406880cb007a028400f403d80fe0592004c09f003200240a0814508aa10e40d84009813a00f427d8335034e027c00c80e7161e002402c80c9158d00f604f80190126027c00c80a9013e006402c809d05fa00f40258151020a02440c2808303ca17e43028084809704ec04e809f0032016419d82fd007a0304052804b015601f2025c075030603e402540ab836602941b783b10c4617ec04181e480fb0a840b6810702be0dbc10880830762187430f862314aa03e430086870bf6057403e80d9149e2f240f381e5029e15741158529036a185405f8952813f08dc04f40a5961205ca04fc0010675027611b833b14aa051411b833b05fa0384075838d02fe029c0a080b3018a10d4530824681330fec288404f880a013a023c047009d023e23f804e811b102c027408b88ea013a041c50f009d00461d68010809b022c026407b817a068a037c0b500410096012817680cb0ff40274045808a013a003c00700c901860478421009d015623b813080a708dc0ad800101c601540968061016a044400785e502260fc4027862f00a6236c137811a80c302d40008111001e0e4404e801d177a044c30e8a3f02de03fc439815880ab00040888055009e128c5dc861f0baa1a1c48382ab13ed01561fd807680a700041bb8079008a02d40968237001e04445de86230b8602e200dc001003300645a4801a8033006451b801a8033006411b8161022e006c01080ab062a0da4029812101122ef4018861d0c1e006c01080ab022e2aa433b856905be05a2029c0b10033042411b8161022e006c01080ab062a059c09b861d147e0e3c0a98a590a4e2fe4317801904a601dc090404f809e08dc25b811c809f12dc030804f011a0154041828f071a008408583690d7a1874307832d029a0fac307804f011a015404180610042042c09982df01fe15a453d805280ab21cc027806f00c20eb4000802100aa027c085849111f226ea029caa900a50186030838f0722014c058813280c3026402784f30119013e02780a900a5013e052804f00f6052c30f8ba100c20262052c09300f7042c1b780a70266029443980a7021602bc04c8083028e187451f807b01860532057c10b01060c241b780a7026609040a4861f09261a1c4fb852701b50296621814c80ab0eb45a4802102160cf402a80a5026621cc0448030814b0eb45a480211612294c54a40998132204c55880cc813303345908819019a02943d2892d0131029624580cc8133043c3f64083896e055a03dc221026501d62518ba1013501ce09680a5025d006e11b80730036048405d8161001e01d400c836d0722271c2f280e9015605a419584f3022d01d633180738036048405d85a702c2003c02bc39110dd006e00d8057046e003c03980ab175e006423b89bb092226940e58bf880e7292c00dc237017601cc055816102d20e34475801b022d01ce05d8237161203f40b4816106da02c40b38073015e01742924057846e)) (q (ReplayFast.packedGroup 4 0x146c0088015067a07ac0f982cf131e268c4f284d709f200f200ac0b500450046003800b001a3124022400d816a002413981cd001e24540f9890f124e151c490891f038e2bac4854003800e0004006800306790036003800b002202d4007896f001a00bc014895b122a02dc4dc400d816a003c0038001001600444b780f701f5002654a802107d630ac265815500b5001e00080b5001e01bc006801b003a0444004802d04fa26941988151002e158414780311366033c21a848501a6114c4d584ef002a146c003402d803a0024095806f022204140068079016a003c251856117e202b42ec85d70006180c306815105320a3c1ca822902f9002600e8111004215840a8801b00de038c0068a4f00121a2c346827d0a7218342d98b7b1696241a00ec01b003a017403b401d80de038c00680b5001e000c0b983af0c3e17540348034803700b400e806f001a0084058817100350076016801d00de02d4071800d001e000c0b984a3075e187c2ea803b034100b600e80b5001e00cc19d802c806701bc001401d80de0074019403597e200d2019c06f001a02d40078033094615ac01ac123023500ce05a800f010228b44c0402d81c2269413781c3030a264a00dc36f0071002e005804702d5002e000811506ea02d411b811f0036002c08a402b88b6) (q (ReplayFast.packedGroup 3 0x44005833d001a07ec00781f1040207dc0a989a915d605942238959135a25fc4c889b117a2269a007c35d15ce0d5c031400b816a003c00180070016005404789bb0056124200ac00d016a001c005800f07e20052008c00d016a001c000800f0686006400880b5001e001c005800d00020d0c00c8015806211dc20c89ba802310d4241805e801b02d400380090002002c007800d0686006448a804301e60384077836907222ef400f861d090628fc4a28036801b001c0058011008a00344894011801a02d400380010a3607b400881af0a9900461068207067a0ba40df82ed004900360e680070002002c006803f008a) (ReplayFast.packedGroup 0 0x25b804b046e00340018001000a009c0094001800e000405a80090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20180 : (runProg 6 (evenMask 217) (s20180,get4 s20180 0) p20180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u102 Z2059 102) 103) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u99 := (R (R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111) u119 119)
  have u71 := (R (R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111) u119 119)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u7 := (R u71 Z300 71)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s20180 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5104,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1035,Z7516,Z1035,Z1035⟩,Z1831,Z3528⟩,⟨⟨Z276,Z5437,Z276,Z276⟩,(R u120 Z1242 120),(R u106 Z2269 106),Z3866⟩,⟨⟨Z519,Z6426,Z519,Z519⟩,Z1415,(R u113 Z2605 113),Z4270⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7400 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u93 Z1529 93),(R u60 Z3060 60),Z4808⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z7676 u24 24),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z1870 u104 104),Z3616⟩,⟨⟨(R u71 Z329 71),Z5536,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1307,(R u45 Z2333 45),Z4006⟩,⟨⟨Z568,(R (R (R Z6789 u16 16) u80 80) u119 119),Z568,Z568⟩,(R u60 Z1431 60),(R u49 Z2688 49),Z4403⟩,⟨⟨Z926,(R (R Z7421 u16 16) u80 80),Z926,Z926⟩,(R u93 Z1590 93),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),Z4909⟩⟩,⟨⟨⟨Z152,Z5229,Z152,Z152⟩,Z1133,(R u106 Z2165 106),Z3737⟩,⟨⟨(R u71 Z385 71),Z5774,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1352,(R u113 Z2508 113),Z4122⟩,⟨⟨Z605,Z6833,Z605,Z605⟩,(R Z1464 u124 124),(R (R (R Z2812 u39 39) u56 56) u63 63),Z4530⟩,⟨⟨Z969,(R (R (R Z7440 u16 16) u80 80) u119 119),Z969,Z969⟩,Z1645,Z3393,Z4961⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5329,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u71 Z1177 71),(R Z2214 u35 35),Z3794⟩,⟨⟨Z491,(R (R Z6309 u16 16) u80 80),Z491,Z491⟩,Z1384,(R u49 Z2532 49),Z4190⟩,⟨⟨(R Z695 u16 16),(R (R Z6940 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u93 Z1493 93),(R u62 (R u60 Z2959 60) 62),Z4746⟩,⟨⟨Z1009,(R (R Z7476 u16 16) u80 80),Z1009,Z1009⟩,(R (R Z1737 u38 38) u42 42),Z3462,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5121,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,(R Z7567 u24 24),Z1039,Z1039⟩,Z1835,Z3560⟩,⟨⟨Z284,Z5459,Z284,Z284⟩,(R u120 Z1247 120),(R u106 Z2279 106),Z3875⟩,⟨⟨Z541,Z6522,Z541,Z541⟩,Z1419,Z2628,Z4318⟩,⟨⟨Z883,(R (R (R Z7407 u16 16) u80 80) u119 119),Z883,Z883⟩,(R Z1552 u126 126),(R u60 Z3072 60),Z4827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5198,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R Z7797 u104 104),Z1102,Z1102⟩,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z3620⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z5587,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,Z1322,(R u45 Z2395 45),Z4054⟩,⟨⟨Z575,Z6793,Z575,Z575⟩,Z1441,(R u62 Z2743 62),Z4430⟩,⟨⟨Z931,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),Z931,Z931⟩,(R u127 (R u93 Z1594 93) 127),(R u127 Z3300 127),Z4916⟩⟩,⟨⟨⟨Z164,Z5237,Z164,Z164⟩,Z1140,(R u106 Z2176 106),Z3758⟩,⟨⟨(R u1 Z414 1),(R Z5982 u24 24),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1357,(R u113 Z2514 113),Z4138⟩,⟨⟨(R Z614 u80 80),(R Z6856 u104 104),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u29 Z1473 29),(R u120 Z2884 120),Z4535⟩,⟨⟨(R Z986 u67 67),(R (R Z7450 u16 16) u80 80),(R Z986 u67 67),(R Z986 u67 67)⟩,Z1654,Z3418,Z4973⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5352,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1196 u119 119),(R u99 Z2235 99),Z3811⟩,⟨⟨Z497,(R (R Z6326 u16 16) u80 80),Z497,Z497⟩,Z1391,(R u113 Z2552 113),Z4207⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u29 Z1501 29),Z2999,Z4763⟩,⟨⟨Z1017,(R (R Z7481 u16 16) u80 80),Z1017,Z1017⟩,(R u106 Z1752 106),Z3488,Z5061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z5133,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u29 Z1044 29),Z7583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u99 Z1846 99),Z3574⟩,⟨⟨(R u102 Z288 102),Z5510,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u29 Z1267 29),(R Z2293 u124 124),Z3881⟩,⟨⟨Z550,(R (R Z6780 u16 16) u80 80),Z550,Z550⟩,(R u60 Z1423 60),(R Z2651 u56 56),Z4347⟩,⟨⟨Z904,(R (R (R Z7411 u16 16) u24 24) u80 80),Z904,Z904⟩,(R u29 Z1556 29),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4844⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5210,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1119 u24 24),(R (R (R Z2051 u38 38) u39 39) u56 56),Z3689⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z5612,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,Z1330,(R (R Z2461 u16 16) u64 64),Z4066⟩,⟨⟨(R Z588 u16 16),Z6803,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1447,(R u120 Z2764 120),Z4451⟩,⟨⟨Z936,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u119 119),Z936,Z936⟩,(R (R Z1628 u24 24) u64 64),Z3333,Z4926⟩⟩,⟨⟨⟨Z180,Z5252,Z180,Z180⟩,Z1145,(R (R u106 Z2183 106) u110 110),Z3762⟩,⟨⟨Z455,Z6050,Z455,Z455⟩,Z1362,(R u113 (R Z2521 u97 97) 113),Z4146⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6907,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R u29 Z1483 29) u61 61),(R u120 (R Z2892 u104 104) 120),Z4675⟩,⟨⟨Z992,(R (R (R Z7465 u16 16) u80 80) u104 104),Z992,Z992⟩,(R Z1658 u80 80),Z3439,Z4985⟩⟩,⟨⟨⟨Z247,Z5368,Z247,Z247⟩,Z1232,(R u60 Z2248 60),Z3820⟩,⟨⟨(R u106 Z501 106),(R (R Z6341 u16 16) u80 80),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1396,(R u113 Z2557 113),Z4230⟩,⟨⟨(R (R Z746 u7 7) u16 16),(R (R Z7195 u16 16) u80 80),(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,(R u29 Z1505 29),(R u127 Z3038 127),Z4772⟩,⟨⟨Z1023,(R (R Z7486 u16 16) u80 80),Z1023,Z1023⟩,(R u103 (R u99 Z1796 99) 103),Z3495,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5151,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z7639 u24 24) u119 119),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u99 Z1853 99),Z3595⟩,⟨⟨(R u102 Z292 102),Z5521,(R u102 Z292 102),(R u102 Z292 102)⟩,(R u93 Z1287 93),(R (R u45 Z2312 45) u61 61),Z3990⟩,⟨⟨(R Z562 u67 67),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1427,(R u120 Z2667 120),Z4374⟩,⟨⟨Z908,(R (R Z7417 u16 16) u80 80),Z908,Z908⟩,(R u93 Z1580 93),(R u127 Z3244 127),Z4889⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5222,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1127,(R u109 (R u106 Z2116 106) 109),Z3719⟩,⟨⟨(R (R (R Z374 u7 7) u16 16) u24 24),Z5693,(R (R (R Z374 u7 7) u16 16) u24 24),(R (R (R Z374 u7 7) u16 16) u24 24)⟩,Z1344,(R u49 Z2495 49),Z4078⟩,⟨⟨Z594,(R Z6819 u24 24),Z594,Z594⟩,Z1456,(R u120 (R u102 Z2776 102) 120),Z4494⟩,⟨⟨Z954,(R (R (R Z7436 u16 16) u80 80) u104 104),Z954,Z954⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z3352,Z4942⟩⟩,⟨⟨⟨Z185,Z5263,Z185,Z185⟩,Z1161,(R (R u106 Z2188 106) u110 110),Z3769⟩,⟨⟨(R Z483 u42 42),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1380,(R u49 Z2527 49),Z4166⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1487 93),(R Z2942 u125 125),Z4738⟩,⟨⟨Z999,(R (R Z7471 u16 16) u80 80),Z999,Z999⟩,Z1712,Z3455,Z4997⟩⟩,⟨⟨⟨Z261,Z5425,Z261,Z261⟩,Z1238,(R u60 Z2259 60),Z3830⟩,⟨⟨(R u106 Z505 106),Z6350,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1409,(R u49 Z2579 49),Z4254⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7296 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u62 (R u29 Z1509 29) 62),(R Z3049 u124 124),Z4793⟩,⟨⟨Z1031,Z7490,Z1031,Z1031⟩,(R u99 (R (R Z1815 u67 67) u97 97) 99),Z3508,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5109,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1036,Z7519,Z1036,Z1036⟩,Z1832,Z3531⟩,⟨⟨(R u102 Z277 102),Z5438,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u120 Z1243 120),(R u106 Z2270 106),Z3868⟩,⟨⟨Z522,(R Z6449 u24 24),Z522,Z522⟩,Z1416,(R u113 (R u99 Z2615 99) 113),Z4290⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u93 Z1531 93),(R u60 Z3066 60),Z4813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5195,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z7741 u104 104),Z1091,Z1091⟩,(R u102 Z1969 102),Z3617⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z5537,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,Z1315,(R u62 (R u45 Z2339 45) 62),Z4027⟩,⟨⟨Z569,(R (R Z6790 u16 16) u80 80),Z569,Z569⟩,(R u60 Z1432 60),(R u113 Z2714 113),Z4422⟩,⟨⟨Z927,(R (R (R Z7422 u16 16) u64 64) u80 80),Z927,Z927⟩,(R u93 Z1591 93),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),Z4910⟩⟩,⟨⟨⟨Z158,Z5230,Z158,Z158⟩,Z1134,(R u106 Z2166 106),Z3739⟩,⟨⟨Z391,(R (R Z5970 u16 16) u80 80),Z391,Z391⟩,Z1354,(R u113 Z2510 113),Z4123⟩,⟨⟨Z607,(R Z6840 u104 104),Z607,Z607⟩,(R Z1465 u124 124),(R u120 Z2877 120),Z4531⟩,⟨⟨(R Z983 u67 67),(R (R Z7441 u16 16) u80 80),(R Z983 u67 67),(R Z983 u67 67)⟩,Z1647,Z3395,Z4966⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5335,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1179,(R Z2215 u35 35),Z3795⟩,⟨⟨(R u106 Z492 106),(R (R Z6310 u16 16) u80 80),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1385,(R u113 Z2549 113),Z4194⟩,⟨⟨Z714,(R (R Z6941 u16 16) u80 80),Z714,Z714⟩,(R u93 Z1496 93),(R u106 Z2982 106),Z4755⟩,⟨⟨(R Z1011 u24 24),(R (R Z7477 u16 16) u80 80),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u106 (R u102 Z1749 102) 106),Z3463,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1040,(R Z7571 u24 24),Z1040,Z1040⟩,Z1836,Z3564⟩,⟨⟨Z285,Z5468,Z285,Z285⟩,Z1248,(R u106 Z2281 106),Z3876⟩,⟨⟨Z544,(R (R Z6716 u16 16) u80 80),Z544,Z544⟩,(R u60 Z1420 60),(R u60 Z2637 60),Z4322⟩,⟨⟨Z894,(R (R Z7408 u16 16) u80 80),Z894,Z894⟩,Z1553,(R (R u60 Z3074 60) u64 64),Z4832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5203,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z7805 u104 104),Z1114,Z1114⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3632⟩,⟨⟨(R u71 Z340 71),Z5593,(R u71 Z340 71),(R u71 Z340 71)⟩,Z1323,(R (R Z2458 u16 16) u64 64),Z4055⟩,⟨⟨Z580,(R Z6794 u24 24),Z580,Z580⟩,Z1442,(R u62 Z2752 62),Z4446⟩,⟨⟨Z932,(R (R (R Z7427 u16 16) u24 24) u80 80),Z932,Z932⟩,(R u127 (R u93 Z1595 93) 127),Z3317,Z4922⟩⟩,⟨⟨⟨Z165,Z5241,Z165,Z165⟩,Z1142,(R u106 Z2177 106),Z3759⟩,⟨⟨(R u1 Z420 1),Z5986,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1358,(R u113 Z2515 113),Z4139⟩,⟨⟨(R Z616 u80 80),(R Z6857 u104 104),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u29 Z1474 29),(R u120 (R (R Z2887 u104 104) u119 119) 120),Z4567⟩,⟨⟨(R Z988 u67 67),(R (R Z7451 u16 16) u80 80),(R Z988 u67 67),(R Z988 u67 67)⟩,(R Z1655 u80 80),Z3433,Z4974⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5358,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1229,(R Z2238 u111 111),Z3813⟩,⟨⟨(R u106 Z498 106),(R (R Z6330 u16 16) u80 80),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1393,(R u113 Z2554 113),Z4210⟩,⟨⟨(R Z722 u110 110),(R (R Z7173 u16 16) u80 80),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u29 Z1502 29),(R u60 Z3003 60),Z4768⟩,⟨⟨Z1020,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1020,Z1020⟩,(R u106 Z1753 106),Z3489,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5138,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),(R Z7584 u119 119),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u99 Z1847 99),Z3575⟩,⟨⟨(R u102 Z289 102),Z5511,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1278,(R u45 Z2297 45),Z3974⟩,⟨⟨Z557,(R (R (R Z6781 u16 16) u24 24) u80 80),Z557,Z557⟩,Z1424,(R u120 Z2660 120),Z4350⟩,⟨⟨Z905,(R (R Z7412 u16 16) u80 80),Z905,Z905⟩,(R u29 Z1564 29),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4853⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5212,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1122,(R (R (R Z2053 u38 38) u39 39) u56 56),Z3694⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z5638,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,Z1335,(R (R (R (R Z2483 u80 80) u104 104) u110 110) u111 111),Z4070⟩,⟨⟨(R Z590 u16 16),(R Z6806 u24 24),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1450,(R u102 Z2770 102),Z4470⟩,⟨⟨Z941,(R (R (R Z7431 u16 16) u24 24) u80 80),Z941,Z941⟩,(R (R Z1629 u16 16) u64 64),Z3337,Z4931⟩⟩,⟨⟨⟨Z181,Z5253,Z181,Z181⟩,Z1146,(R (R u106 Z2184 106) u110 110),Z3763⟩,⟨⟨Z459,(R (R Z6173 u16 16) u80 80),Z459,Z459⟩,Z1368,(R u49 Z2523 49),Z4147⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6920 u24 24),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1484 93),(R u113 Z2921 113),Z4734⟩,⟨⟨Z993,(R (R (R Z7466 u16 16) u80 80) u104 104),Z993,Z993⟩,(R u49 (R u1 Z1669 1) 49),Z3451,Z4986⟩⟩,⟨⟨⟨Z249,Z5377,Z249,Z249⟩,(R u120 Z1234 120),Z2249,Z3821⟩,⟨⟨Z502,(R (R Z6342 u16 16) u80 80),Z502,Z502⟩,Z1406,(R u113 Z2558 113),Z4231⟩,⟨⟨(R Z747 u16 16),(R (R Z7199 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u29 Z1506 29),(R u127 Z3042 127),Z4774⟩,⟨⟨Z1026,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1026,Z1026⟩,(R u103 (R u99 Z1797 99) 103),Z3498,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R (R Z7644 u24 24) u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u99 Z1854 99),Z3613⟩,⟨⟨(R u102 Z293 102),Z5526,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u93 Z1292 93),(R u109 Z2324 109),Z3994⟩,⟨⟨(R Z563 u67 67),(R (R Z6786 u16 16) u80 80),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u60 Z1428 60),(R u120 Z2673 120),Z4378⟩,⟨⟨Z920,(R (R Z7418 u16 16) u80 80),Z920,Z920⟩,(R u93 Z1581 93),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),Z4904⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5223,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u109 Z2121 109),Z3724⟩,⟨⟨(R (R (R Z377 u7 7) u16 16) u24 24),Z5711,(R (R (R Z377 u7 7) u16 16) u24 24),(R (R (R Z377 u7 7) u16 16) u24 24)⟩,Z1345,(R u49 Z2505 49),Z4099⟩,⟨⟨Z599,(R (R Z6821 u24 24) u104 104),Z599,Z599⟩,(R Z1461 u124 124),(R (R (R Z2808 u39 39) u56 56) u63 63),Z4495⟩,⟨⟨Z959,(R (R Z7437 u16 16) u80 80),Z959,Z959⟩,Z1637,Z3357,Z4946⟩⟩,⟨⟨⟨Z186,Z5272,Z186,Z186⟩,(R (R Z1169 u7 7) u24 24),Z2189,Z3771⟩,⟨⟨(R Z484 u42 42),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1381,(R u49 Z2528 49),Z4167⟩,⟨⟨Z671,(R (R Z6935 u16 16) u80 80),Z671,Z671⟩,(R u93 Z1489 93),Z2946,Z4739⟩,⟨⟨Z1003,(R (R Z7472 u16 16) u80 80),Z1003,Z1003⟩,(R (R Z1733 u38 38) u42 42),Z3456,Z5006⟩⟩,⟨⟨⟨Z264,Z5426,Z264,Z264⟩,Z1239,Z2260,Z3854⟩,⟨⟨Z506,Z6378,Z506,Z506⟩,Z1412,(R u49 Z2588 49),Z4258⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7300 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u62 (R u29 Z1510 29) 62),(R u60 Z3054 60),Z4794⟩,⟨⟨Z1032,Z7495,Z1032,Z1032⟩,Z1818,Z3512,Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5110,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,(R Z7521 u64 64),Z1037,Z1037⟩,Z1833,Z3536⟩,⟨⟨Z281,Z5449,Z281,Z281⟩,(R u120 Z1245 120),(R u106 Z2272 106),Z3873⟩,⟨⟨Z531,(R (R Z6462 u24 24) u104 104),Z531,Z531⟩,(R u60 Z1417 60),(R u113 Z2616 113),Z4294⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7404 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u93 Z1532 93),(R u60 Z3067 60),Z4820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z7742 u104 104),Z1095,Z1095⟩,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z3618⟩,⟨⟨(R u71 Z334 71),Z5546,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1316,(R u45 Z2383 45),Z4031⟩,⟨⟨Z573,(R (R Z6791 u16 16) u80 80),Z573,Z573⟩,(R u60 Z1433 60),(R (R (R Z2731 u101 101) u119 119) u125 125),Z4426⟩,⟨⟨Z929,(R (R (R Z7423 u16 16) u24 24) u80 80),Z929,Z929⟩,(R u127 (R u93 Z1592 93) 127),(R u127 (R u120 Z3298 120) 127),Z4911⟩⟩,⟨⟨⟨Z159,Z5235,Z159,Z159⟩,Z1135,(R u106 Z2170 106),Z3741⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5974,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1355,(R u113 Z2511 113),Z4126⟩,⟨⟨Z611,Z6841,Z611,Z611⟩,(R u29 Z1468 29),(R u120 Z2879 120),Z4533⟩,⟨⟨Z984,(R (R Z7442 u16 16) u80 80),Z984,Z984⟩,Z1650,Z3413,Z4968⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5341,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u71 Z1180 71),(R u99 Z2223 99),Z3800⟩,⟨⟨(R u106 Z495 106),(R (R Z6321 u16 16) u80 80),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1388,(R u113 Z2550 113),Z4198⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z6943 u16 16) u80 80),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R (R u93 Z1499 93) u125 125),(R u106 Z2992 106),Z4757⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u102 Z1750 102),Z3464,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5127,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,(R Z7572 u24 24),Z1041,Z1041⟩,Z1837,Z3566⟩,⟨⟨(R u102 Z286 102),Z5494,(R u102 Z286 102),(R u102 Z286 102)⟩,Z1254,(R u106 Z2283 106),Z3878⟩,⟨⟨Z545,(R (R Z6749 u16 16) u80 80),Z545,Z545⟩,Z1421,(R u60 Z2643 60),Z4326⟩,⟨⟨Z896,(R (R Z7409 u16 16) u80 80),Z896,Z896⟩,(R u29 Z1554 29),(R (R u60 Z3075 60) u64 64),Z4833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5208,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1116 u24 24),(R (R (R u102 Z1976 102) u104 104) u110 110),Z3633⟩,⟨⟨(R u103 (R u71 Z341 71) 103),Z5602,(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,Z1327,(R (R Z2459 u16 16) u64 64),Z4058⟩,⟨⟨Z581,Z6795,Z581,Z581⟩,Z1444,(R (R Z2757 u38 38) u56 56),Z4447⟩,⟨⟨Z933,(R (R (R Z7428 u16 16) u24 24) u80 80),Z933,Z933⟩,Z1606,Z3325,Z4923⟩⟩,⟨⟨⟨Z178,Z5242,Z178,Z178⟩,Z1143,(R u106 Z2178 106),Z3760⟩,⟨⟨(R u65 Z434 65),Z6006,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1359,(R u113 Z2517 113),Z4142⟩,⟨⟨(R Z617 u80 80),Z6863,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u29 Z1475 29),(R u120 (R (R Z2889 u104 104) u119 119) 120),Z4571⟩,⟨⟨Z989,(R (R (R Z7461 u16 16) u80 80) u104 104),Z989,Z989⟩,(R Z1656 u80 80),Z3434,Z4979⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5363,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1230,Z2242,Z3817⟩,⟨⟨Z499,(R (R Z6337 u16 16) u80 80),Z499,Z499⟩,Z1394,(R u113 Z2555 113),Z4211⟩,⟨⟨Z724,(R (R (R Z7190 u16 16) u24 24) u80 80),Z724,Z724⟩,(R u29 Z1503 29),(R u60 Z3009 60),Z4769⟩,⟨⟨Z1021,(R (R (R Z7484 u16 16) u80 80) u119 119),Z1021,Z1021⟩,(R u106 (R u102 Z1755 102) 106),Z3491,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5142,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),(R Z7609 u104 104),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u99 Z1848 99),Z3589⟩,⟨⟨Z290,Z5515,Z290,Z290⟩,(R u93 Z1281 93),(R u45 Z2301 45),Z3982⟩,⟨⟨(R Z559 u67 67),(R (R Z6782 u16 16) u80 80),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1425,(R u120 Z2661 120),Z4351⟩,⟨⟨Z906,(R (R (R Z7415 u16 16) u80 80) u104 104),Z906,Z906⟩,(R u29 Z1565 29),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5216,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1124,(R u109 (R u106 Z2110 106) 109),Z3716⟩,⟨⟨Z353,Z5658,Z353,Z353⟩,Z1336,(R (R (R Z2484 u80 80) u110 110) u111 111),Z4074⟩,⟨⟨(R Z591 u16 16),Z6807,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1451,(R u120 (R u102 Z2772 102) 120),Z4471⟩,⟨⟨Z943,(R (R (R Z7432 u16 16) u24 24) u80 80),Z943,Z943⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z3339,Z4932⟩⟩,⟨⟨⟨Z182,Z5258,Z182,Z182⟩,Z1147,(R (R u106 Z2185 106) u110 110),Z3764⟩,⟨⟨Z460,(R (R Z6294 u16 16) u80 80),Z460,Z460⟩,Z1370,(R u49 Z2525 49),Z4150⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1485 93),(R u113 Z2933 113),Z4736⟩,⟨⟨Z997,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z997,Z997⟩,(R u49 (R u1 Z1678 1) 49),Z3452,Z4991⟩⟩,⟨⟨⟨Z255,Z5403,Z255,Z255⟩,(R u120 Z1236 120),(R u60 Z2250 60),Z3823⟩,⟨⟨(R u106 Z503 106),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1407,Z2574,Z4234⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R (R Z7200 u16 16) u80 80),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,(R u62 (R u29 Z1507 29) 62),(R u127 Z3043 127),Z4778⟩,⟨⟨Z1027,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1027,Z1027⟩,(R u99 Z1799 99),Z3500,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5178,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z7660 u24 24) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1860,Z3614⟩,⟨⟨Z294,Z5527,Z294,Z294⟩,(R u93 Z1293 93),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),Z3998⟩,⟨⟨(R Z564 u67 67),(R (R Z6787 u16 16) u80 80),(R Z564 u67 67),(R Z564 u67 67)⟩,(R u60 Z1429 60),(R Z2678 u124 124),Z4399⟩,⟨⟨Z921,(R (R (R Z7419 u16 16) u80 80) u119 119),Z921,Z921⟩,(R u93 Z1582 93),(R u127 (R (R Z3259 u119 119) u125 125) 127),Z4906⟩⟩,⟨⟨⟨Z141,Z5224,Z141,Z141⟩,Z1131,(R u109 Z2122 109),Z3733⟩,⟨⟨(R u71 Z380 71),Z5712,(R u71 Z380 71),(R u71 Z380 71)⟩,Z1347,(R u113 Z2506 113),Z4102⟩,⟨⟨Z600,(R Z6822 u24 24),Z600,Z600⟩,(R Z1462 u124 124),(R (R Z2810 u39 39) u56 56),Z4514⟩,⟨⟨Z960,(R (R Z7438 u16 16) u80 80),Z960,Z960⟩,Z1641,Z3359,Z4947⟩⟩,⟨⟨⟨Z187,Z5298,Z187,Z187⟩,(R (R Z1173 u7 7) u24 24),(R Z2210 u35 35),Z3773⟩,⟨⟨Z488,(R (R Z6305 u16 16) u80 80),Z488,Z488⟩,Z1382,(R u49 Z2529 49),Z4170⟩,⟨⟨(R Z692 u16 16),(R (R Z6936 u16 16) u80 80),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u93 Z1490 93),(R u62 (R u60 Z2947 60) 62),Z4740⟩,⟨⟨Z1004,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1004,Z1004⟩,(R Z1735 u38 38),Z3458,Z5007⟩⟩,⟨⟨⟨(R Z273 u38 38),Z5432,(R Z273 u38 38),(R Z273 u38 38)⟩,(R u120 Z1240 120),(R u60 Z2261 60),Z3860⟩,⟨⟨Z512,(R Z6398 u64 64),Z512,Z512⟩,Z1413,(R u113 Z2603 113),Z4262⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7398 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u93 Z1527 93),(R u60 Z3055 60),Z4800⟩,⟨⟨Z1033,Z7498,Z1033,Z1033⟩,Z1829,Z3525,Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z7554,Z1038,Z1038⟩,Z1834,Z3559⟩,⟨⟨(R u102 Z282 102),Z5458,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u120 Z1246 120),Z2275,Z3874⟩,⟨⟨Z539,Z6510,Z539,Z539⟩,Z1418,(R u113 (R u99 Z2617 99) 113),Z4295⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7405 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u93 Z1534 93),(R u60 Z3068 60),Z4821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5197,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z7748,Z1101,Z1101⟩,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z3619⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z5572,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,Z1321,(R u45 Z2386 45),Z4050⟩,⟨⟨Z574,(R (R (R Z6792 u16 16) u64 64) u80 80),Z574,Z574⟩,Z1440,Z2734,Z4427⟩,⟨⟨Z930,(R (R (R Z7424 u16 16) u24 24) u80 80),Z930,Z930⟩,(R u93 Z1593 93),(R u127 (R u120 Z3299 120) 127),Z4915⟩⟩,⟨⟨⟨Z160,Z5236,Z160,Z160⟩,Z1139,(R u106 Z2171 106),Z3756⟩,⟨⟨(R u1 Z408 1),Z5978,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1356,(R u113 Z2512 113),Z4130⟩,⟨⟨(R Z613 u80 80),Z6842,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1471 29),(R u120 Z2881 120),Z4534⟩,⟨⟨(R Z985 u67 67),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z985 u67 67),(R Z985 u67 67)⟩,(R Z1653 u80 80),Z3417,Z4969⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5347,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u71 Z1186 71),(R u99 Z2229 99),Z3810⟩,⟨⟨Z496,(R (R Z6322 u16 16) u80 80),Z496,Z496⟩,Z1390,(R u113 Z2551 113),Z4202⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6944 u16 16) u80 80),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,Z1500,(R (R Z2994 u124 124) u126 126),Z4762⟩,⟨⟨(R Z1015 u24 24),(R (R Z7480 u16 16) u80 80),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u102 Z1751 102),Z3467,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5132,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z7582,Z1042,Z1042⟩,Z1838,Z3572⟩,⟨⟨Z287,Z5509,Z287,Z287⟩,(R u29 Z1255 29),Z2286,Z3879⟩,⟨⟨Z548,(R (R Z6779 u16 16) u80 80),Z548,Z548⟩,(R u60 Z1422 60),(R u60 Z2648 60),Z4346⟩,⟨⟨Z901,(R (R (R Z7410 u16 16) u64 64) u80 80),Z901,Z901⟩,(R u29 Z1555 29),(R (R u60 Z3077 60) u64 64),Z4843⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5209,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1117 u24 24),Z2048,Z3639⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z5603,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,Z1329,(R (R Z2460 u16 16) u64 64),Z4062⟩,⟨⟨Z585,Z6800,Z585,Z585⟩,Z1445,(R u120 (R u102 Z2763 102) 120),Z4450⟩,⟨⟨Z934,(R (R (R Z7429 u16 16) u24 24) u80 80),Z934,Z934⟩,(R (R Z1627 u16 16) u24 24),Z3326,Z4924⟩⟩,⟨⟨⟨Z179,Z5247,Z179,Z179⟩,Z1144,(R u106 Z2182 106),Z3761⟩,⟨⟨(R u65 Z446 65),(R (R Z6042 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1360,(R u113 Z2519 113),Z4143⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6902 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1477 29),(R u120 (R (R Z2891 u104 104) u119 119) 120),Z4674⟩,⟨⟨Z991,(R (R (R Z7462 u16 16) u80 80) u104 104),Z991,Z991⟩,(R Z1657 u80 80),Z3437,Z4980⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5367,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u120 Z1231 120),Z2247,Z3818⟩,⟨⟨(R u106 Z500 106),(R (R Z6338 u16 16) u80 80),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1395,(R u113 Z2556 113),Z4215⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R (R Z7191 u16 16) u80 80),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,(R u62 (R u29 Z1504 29) 62),(R u127 Z3037 127),Z4771⟩,⟨⟨Z1022,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),Z1022,Z1022⟩,(R u106 (R u102 Z1756 102) 106),Z3493,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5143,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,(R Z7633 u24 24),Z1065,Z1065⟩,(R u99 Z1852 99),Z3591⟩,⟨⟨(R u102 Z291 102),Z5516,(R u102 Z291 102),(R u102 Z291 102)⟩,(R u93 Z1286 93),(R u45 Z2305 45),Z3986⟩,⟨⟨(R Z560 u67 67),(R (R Z6783 u16 16) u80 80),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u60 Z1426 60),(R u120 Z2666 120),Z4370⟩,⟨⟨Z907,(R (R Z7416 u16 16) u80 80),Z907,Z907⟩,(R u29 Z1567 29),(R u62 (R Z3183 u61 61) 62),Z4863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5217,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,(R u109 (R u106 Z2115 106) 109),Z3718⟩,⟨⟨Z366,Z5667,Z366,Z366⟩,Z1337,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111),Z4075⟩,⟨⟨Z593,Z6812,Z593,Z593⟩,Z1453,(R u120 Z2773 120),Z4493⟩,⟨⟨Z953,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z953,Z953⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z3351,Z4941⟩⟩,⟨⟨⟨Z184,Z5262,Z184,Z184⟩,Z1148,(R (R u106 Z2187 106) u110 110),Z3767⟩,⟨⟨Z471,(R (R Z6298 u16 16) u80 80),Z471,Z471⟩,Z1374,(R u49 Z2526 49),Z4151⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1486 93),(R u113 Z2934 113),Z4737⟩,⟨⟨Z998,(R (R Z7468 u16 16) u80 80),Z998,Z998⟩,(R u49 (R u1 Z1679 1) 49),Z3454,Z4992⟩⟩,⟨⟨⟨Z258,Z5418,Z258,Z258⟩,(R u120 Z1237 120),(R u60 Z2252 60),Z3824⟩,⟨⟨(R u106 Z504 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1408,(R u49 Z2576 49),Z4235⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u29 Z1508 29),(R u127 Z3044 127),Z4779⟩,⟨⟨Z1029,(R Z7489 u24 24),Z1029,Z1029⟩,(R u103 (R u99 Z1808 99) 103),Z3505,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5193,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z7667 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1864,Z3615⟩,⟨⟨(R u71 Z328 71),Z5532,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1304,(R u62 (R u45 Z2332 45) 62),Z4002⟩,⟨⟨Z565,(R (R Z6788 u16 16) u80 80),Z565,Z565⟩,Z1430,(R u49 Z2682 49),Z4402⟩,⟨⟨Z922,(R (R Z7420 u16 16) u80 80),Z922,Z922⟩,(R u127 (R u93 Z1583 93) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z4907⟩⟩,⟨⟨⟨Z146,Z5225,Z146,Z146⟩,Z1132,(R u106 Z2164 106),Z3735⟩,⟨⟨(R u71 Z382 71),Z5738,(R u71 Z382 71),(R u71 Z382 71)⟩,Z1348,(R u113 Z2507 113),Z4103⟩,⟨⟨Z601,(R Z6823 u24 24),Z601,Z601⟩,(R Z1463 u124 124),(R (R (R Z2811 u39 39) u56 56) u63 63),Z4515⟩,⟨⟨Z967,(R (R Z7439 u16 16) u80 80),Z967,Z967⟩,Z1643,Z3375,Z4955⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5322,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1175,(R Z2211 u35 35),Z3793⟩,⟨⟨(R u106 Z489 106),(R (R Z6306 u16 16) u80 80),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1383,(R u49 Z2531 49),Z4171⟩,⟨⟨(R Z694 u16 16),(R (R Z6939 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u93 Z1491 93),(R u62 (R u60 Z2957 60) 62),Z4745⟩,⟨⟨Z1005,(R (R (R Z7475 u16 16) u80 80) u119 119),Z1005,Z1005⟩,(R Z1736 u42 42),Z3460,Z5016⟩⟩,⟨⟨⟨Z275,Z5433,Z275,Z275⟩,Z1241,(R u60 Z2262 60),Z3861⟩,⟨⟨Z518,Z6406,Z518,Z518⟩,Z1414,(R u113 (R u99 Z2604 99) 113),Z4266⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u93 Z1528 93),(R u60 Z3056 60),Z4807⟩,⟨⟨Z1034,(R Z7506 u24 24),Z1034,Z1034⟩,Z1830,Z3527,Z5102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20180 ok20180)
