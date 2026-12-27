import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25299 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 120958896808076) (lf 112160655638556) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592287) (lf 118758396592166) (lf 4362592287) (lf 4362592287)) (lf 7852630117)) (node (node (lf 92919001325703) (lf 864780749122306076) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 6715425585324827770924) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 8707908129171172032550) (lf 128106595147973) (lf 128106595147973)) (lf 59930162339885)) (node (node (lf 87420906365067) (lf 13423370312) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071952929991475342) (lf 112162400469046) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15101141137) (lf 7986667575)) (node (node (lf 47830836371463) (lf 7379409281792660979736) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515577) (lf 129751499767816) (lf 1515577) (lf 1515577)) (lf 123709622509769) (lf 3522845))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 783713202218582046) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 127555697705016) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167)) (node (node (lf 1006739467) (lf 918841536971112478) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 117659287601196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7181279307) (lf 127557845188696) (lf 7181279307) (lf 7181279307)) (lf 1648379043718709294)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 918844280784126024) (lf 31339638579237) (lf 31339638579237)) (lf 102762974726248130400632900) (lf 7852466233)) (node (node (lf 118209782145171) (lf 7084360455804573614104) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543145) (lf 9003074032256896827400) (lf 4362543145) (lf 4362543145)) (lf 1728715) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 109961766567966) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 134154915053656) (lf 46734412161093) (lf 46734412161093)) (lf 15503777959)) (node (node (lf 42333143965709) (lf 810742501865848876) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 9076843020541638803512) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 14161207443) (lf 7084261372214724771856) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 14362001492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804250415315) (lf 3187075)) (node (node (lf 48932092846101) (lf 963853888913047576) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495894168) (lf 1163278) (lf 864792845495894168) (lf 864792845495894168)) (lf 1843297) (lf 3408193))) (node (node (node (lf 10134610055) (lf 756694357796782104) (lf 10134610055) (lf 10134610055)) (node (lf 127005875314855) (lf 8264961092519480180776) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430036103) (lf 8560118002699601379364) (lf 14430036103) (lf 14430036103)) (lf 1049465172316979368)) (node (node (lf 112710479093893) (lf 11678277678) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 8265006135112823734324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 9076897081329353392216) (lf 130855441318030) (lf 130855441318030)) (lf 16577880243)) (node (node (lf 99516339658901) (lf 100065222246416) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 118756383326216) (lf 101717107957911) (lf 101717107957911)) (lf 5973401685) (lf 3375377)) (node (node (lf 972878684850667668) (lf 783712102706954268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 134150351650836) (lf 1548349) (lf 1548349)) (lf 1876163) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1288081172555022350) (lf 123155772080156) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575607) (lf 1507384) (lf 12953575607) (lf 12953575607)) (lf 6778560549)) (node (node (lf 110511187370117) (lf 963859940924637212) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 100067101294636) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 108864805060676) (lf 13490512009) (lf 13490512009)) (lf 132507057823917)) (node (node (lf 9731956871) (lf 13690830915) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (lf 1728595) (lf 16577781975)) (node (node (lf 84023517546404981246148614) (lf 7379454317788934766616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 8560117987306438590472) (lf 3825655861) (lf 3825655861)) (lf 123159866687640) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 8264952079822667284510) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223011896) (lf 108864805060676) (lf 175926223011896) (lf 175926223011896)) (lf 7449927719)) (node (node (lf 13624254603) (lf 963877533244899358) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 810743596075876398) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 135254426697816) (lf 15772262603) (lf 15772262603)) (lf 132507192090799)) (node (node (lf 149534722342920) (lf 16107044931) (lf 149534722342920) (lf 149534722342920)) (node (lf 64324987297813) (lf 1080973869248577608) (lf 64324987297813) (lf 64324987297813)) (lf 102762974726248130400518164) (lf 1693418338862694456)) (node (node (lf 118209782145159) (lf 7084369463003828371480) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974313) (lf 101164465455116) (lf 101717107974313) (lf 101717107974313)) (lf 6510321741) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 8265105202209998159902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649893058) (lf 134156257230956) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7584161893)) (node (node (lf 42334217805837) (lf 963864889196724268) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 1008901980485746734) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14832738445) (lf 7969885260326791331908) (lf 14832738445) (lf 14832738445)) (lf 202317723697256)) (node (node (lf 46731190509587) (lf 6715389541134645952528) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 131955757547606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135804116164807) (lf 3293443)) (node (node (lf 10330573028832560971784) (lf 117657945423896) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499755) (lf 134149948997646) (lf 499755) (lf 499755)) (lf 193520556818524) (lf 3522881))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 13356032135) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 900812290088566824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 8707908128071660404772) (lf 57729259987013) (lf 57729259987013)) (lf 13355938164705535279146)) (node (node (lf 7526974222789667537028) (lf 98966985932852) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (lf 1679505) (lf 7852679253)) (node (node (lf 810733705035423890) (lf 109960827043856) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 100617327796375) (lf 90169080578056) (lf 100617327796375) (lf 100617327796375)) (lf 5973401673) (lf 3522833)) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 108861718052886) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 104464276177038) (lf 8264898036627138740254) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 1900648) (lf 12819292335) (lf 12819292335)) (lf 15638241445)) (node (node (lf 110512261177481) (lf 774708756708950046) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 105564659515436) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 130855037943876) (lf 13490495625) (lf 13490495625)) (lf 1080994218402152620)) (node (node (lf 96217938911371) (lf 123158389325908) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (lf 16309215443) (lf 7986913385)) (node (node (lf 87421443301511) (lf 6641611576436974796824) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655849) (lf 7969876220142187741192) (lf 3825655849) (lf 3825655849)) (lf 761939) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 100066161770526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 134153572876356) (lf 565315) (lf 565315)) (lf 16040927463)) (node (node (lf 15944059559947) (lf 10603749406) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020251147) (lf 819750795330633774) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 134156257230956) (lf 1679437) (lf 1679437)) (lf 16175194287)) (node (node (lf 9731956873) (lf 6715299469142098378768) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 123158724870216) (lf 101716973740197) (lf 101716973740197)) (lf 65426915254295) (lf 2023615)) (node (node (lf 7896026202252887867526) (lf 8265006119719660945432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 129751768203276) (lf 101717107875993) (lf 101717107875993)) (lf 6241755165) (lf 3359031))) (node (node (node (lf 2617368583) (lf 79170474631184) (lf 2617368583) (lf 2617368583)) (node (lf 30239724216359) (lf 94569274638376) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878448541828) (lf 8707610890496253411364) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 108807456308923179341512744)) (node (node (lf 95118293049483) (lf 810743601377476654) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 131953073193006) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663175) (lf 9002983993249698086980) (lf 1663175) (lf 1663175)) (lf 16175177961)) (node (node (lf 46732801155093) (lf 783705505637187600) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 78074452492296) (lf 65424767508503) (lf 65424767508503)) (lf 1108004270019068102) (lf 3514795)) (node (node (lf 119307280507017) (lf 711654508668895260) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371881738282) (lf 134149948997646) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15101305049) (lf 3162439))) (node (node (node (lf 22541129293829) (lf 10200834072) (lf 22541129293829) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 112161460944936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 108862791794726) (lf 57729259986953) (lf 57729259986953)) (lf 16040943787)) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 123157382692916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1974497) (lf 16443654372)) (node (node (lf 1237015) (lf 1008885487811330064) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 91268592222216) (lf 135802505322663) (lf 135802505322663)) (lf 53332287332377) (lf 3375385)) (node (node (lf 1279072875734867988) (lf 8264961085922410414108) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953559213) (lf 91270471270436) (lf 12953559213) (lf 12953559213)) (lf 1925283) (lf 3408215)))) (node (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 7084324430306089467934) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 2015350) (lf 1564847) (lf 1564847)) (lf 16443547845)) (node (node (lf 7379454313395251101828) (lf 864780749256523806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 112161729380396) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012041) (lf 129755660517446) (lf 15638012041) (lf 15638012041)) (lf 1957999)) (node (node (lf 10671480967) (lf 14362632278) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 8265105220901695832128) (lf 16308953267) (lf 16308953267)) (lf 64327403610181) (lf 7986815033)) (node (node (lf 118207768879239) (lf 7895990173451506008088) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 8560181037701221892104) (lf 4362543157) (lf 4362543157)) (lf 680011) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 8265006123018195828766) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 135253218738246) (lf 1614019) (lf 1614019)) (lf 16040911047)) (node (node (lf 42333143932939) (lf 11274616867) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234443) (lf 7379562416274619760686) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 9002983986652628320312) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1958119)) (node (node (lf 10134659219) (lf 6641530507245635469328) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (lf 103366625961301253300994070) (lf 1974465)) (node (node (lf 48929945346069) (lf 8265042148516679974936) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288604825) (lf 129751768203276) (lf 106115288604825) (lf 106115288604825)) (lf 123160135041180) (lf 3522871))) (node (node (node (lf 9597689991) (lf 9664225296) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 95668786282536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 127554355527716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132506789159081)) (node (node (lf 95117487743109) (lf 918829992434565166) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 8264961099116549947444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1630351) (lf 9003074066341757288518) (lf 1630351) (lf 1630351)) (lf 13651122103080490516530)) (node (node (lf 86321931657363) (lf 98965710602256) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 1114120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1108003719927611542) (lf 3211529)) (node (node (lf 119309428007061) (lf 8264898035527627112476) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 107762072190996) (lf 1564851) (lf 1564851)) (lf 106994141370981130044981282) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 734173611149213724) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 8855446054063609479208) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 134151559610406) (lf 57730333745161) (lf 57730333745161)) (lf 59930564993069)) (node (node (lf 25839664226311) (lf 12885450816) (lf 25839664226311) (lf 25839664226311)) (node (lf 131404458746023) (lf 8265006136212335362102) (lf 131404458746023) (lf 131404458746023)) (lf 13758963857) (lf 16443539636)) (node (node (lf 30238650327059) (lf 131951059927056) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 107761266884616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510288969) (lf 3391773)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 127554355527716) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 990895282651824268) (lf 1008892084881096732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 127554489745446) (lf 4228309039) (lf 4228309039)) (lf 7315693637)) (node (node (lf 110511187370119) (lf 900809546141335580) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 7527082324569524437036) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 118759604551736) (lf 110514274869385) (lf 110514274869385)) (lf 13429734148749317144620)) (node (node (lf 96216999387275) (lf 112155823800387) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 12214501430) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16174882961) (lf 16577880279)) (node (node (lf 47832447049751) (lf 711652309645639704) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 130851011411976) (lf 35737953558581) (lf 35737953558581)) (lf 123709622509721) (lf 3359007))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 8264925058224903012382) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 129754720993336) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567)) (node (node (lf 9814001136676590682123) (lf 89620801552414) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1044936279962468516) (lf 123156845821996) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167996939) (lf 129756868477016) (lf 5167996939) (lf 5167996939)) (lf 1648379043718676526)) (node (node (lf 9346855575561) (lf 15033172035) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 112163608428616) (lf 31339638464533) (lf 31339638464533)) (lf 102762089264516544363790356) (lf 7047159865)) (node (node (lf 100615985488007) (lf 7379508360984463310872) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 81373255860236) (lf 4362543129) (lf 4362543129)) (lf 14765670602) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 112160789856286) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 135254426697816) (lf 46734412128261) (lf 46734412128261)) (lf 1908841)) (node (node (lf 42334217707533) (lf 864785690750451747) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 918829987132964910) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 9003074058645175894072) (lf 15906480325) (lf 15906480325)) (lf 62129856946281)) (node (node (lf 945853788350218387) (lf 8264852992934283558928) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 15033172052) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804250415303) (lf 3195139)) (node (node (lf 48932092846089) (lf 1008889885857841176) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845361676440) (lf 101164599672846) (lf 864792845361676440) (lf 864792845361676440)) (lf 1585320401457348696) (lf 3440961))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 11208351879) (lf 11208351879)) (node (lf 127004935774343) (lf 100066832859176) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 8707691955289546227748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080992019110232232)) (node (node (lf 112711552835717) (lf 11677491246) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 105565196386356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679561) (lf 9076897090125446414440) (lf 1679561) (lf 1679561)) (lf 16309182643)) (node (node (lf 99516071190661) (lf 8265006115321614434320) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 127552476479496) (lf 101717107859607) (lf 101717107859607)) (lf 48934106603545) (lf 3408145)) (node (node (lf 7969822186296669536392) (lf 8264925057125391384604) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 9002983966861419020308) (lf 4362575925) (lf 4362575925)) (lf 1876131) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1288081174635470870) (lf 131951865233436) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575599) (lf 1605700) (lf 12953575599) (lf 12953575599)) (lf 15906709733)) (node (node (lf 110512261111941) (lf 10940022812) (lf 110512261111941) (lf 110512261111941)) (node (lf 10920940896786378440740) (lf 7527136367765052981292) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107668906183) (lf 118760409858116) (lf 128107668906183) (lf 128107668906183)) (lf 132507057627309)) (node (node (lf 96217938927759) (lf 13691805772) (lf 96217938927759) (lf 96217938927759)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (lf 5839167571) (lf 16577781943)) (node (node (lf 87421443301523) (lf 8264898033328603856920) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558569) (lf 8707691939896383438856) (lf 35737953558569) (lf 35737953558569)) (lf 1008925627905540248) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 24741763391493) (lf 98966650126366) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575609) (lf 118760409858116) (lf 12953575609) (lf 12953575609)) (lf 7986798663)) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962452104) (lf 98967723868206) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 129757942218856) (lf 13758980235) (lf 13758980235)) (lf 16175194343)) (node (node (lf 149534722326536) (lf 16107724912) (lf 149534722326536) (lf 149534722326536)) (node (lf 93091568025198314593337380) (lf 13422461000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1761367) (lf 1693418338057388088)) (node (node (lf 6715326495144419672198) (lf 8264961083723387158552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 107761535320076) (lf 101717107974297) (lf 101717107974297)) (lf 6510321693) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 91270471270436) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584161865)) (node (node (lf 81000834017446539126980612) (lf 11544059948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 11677630510) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15906480269) (lf 8560181070686570725444) (lf 15906480269) (lf 15906480269)) (lf 16175194349)) (node (node (lf 46732801122323) (lf 774698306382430224) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 118211661586583) (lf 3326211)) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 101164599672846) (lf 516147) (lf 516147)) (lf 193520556818520) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 89620398899224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 7896107275837910876200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 9003074047650059616292) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142112669538808283150) (lf 1008905279020630068) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1843401) (lf 7852679221)) (node (node (lf 810731505810817156) (lf 918813494458548240) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418983) (lf 6789140484234552836104) (lf 135801968418983) (lf 135801968418983)) (lf 5973401625) (lf 3277077)) (node (node (lf 33537050976269) (lf 8264952078723155656732) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 118757322850326) (lf 4094074909) (lf 4094074909)) (lf 1892515) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 10671538318) (lf 8855193846986918133790) (lf 10671538318) (lf 10671538318)) (node (lf 12819292319) (lf 1933420) (lf 12819292319) (lf 12819292319)) (lf 16443613413)) (node (node (lf 110512261243017) (lf 878297595452440606) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 109962706092076) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 134153572876356) (lf 128106595131529) (lf 128106595131529)) (lf 1080994218401956012)) (node (node (lf 10671480971) (lf 1335380) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 112163071557696) (lf 12148170899) (lf 12148170899)) (lf 14430134419) (lf 7986913369)) (node (node (lf 100615985504407) (lf 6715398552731947221016) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 8560172030501967134728) (lf 3825655833) (lf 3825655833)) (lf 761931) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 7379562407478526738462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 118760544075846) (lf 581699) (lf 581699)) (lf 16577798375)) (node (node (lf 24740152582155) (lf 13087522846) (lf 24740152582155) (lf 24740152582155)) (node (lf 3154468875) (lf 8264961095818015064110) (lf 3154468875) (lf 3154468875)) (node (lf 59928551710789) (lf 135256305746036) (lf 59928551710789) (lf 59928551710789)) (lf 16175194287)) (node (node (lf 9731940489) (lf 684626313834856464) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 131954818023496) (lf 101716973740181) (lf 101716973740181)) (lf 65426781003847) (lf 1958079)) (node (node (lf 7896026205551489900678) (lf 105563317338136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703145) (lf 134149814779916) (lf 106115288703145) (lf 106115288703145)) (lf 15101305037) (lf 3408183))) (node (node (node (lf 4764852231) (lf 963877532305375248) (lf 4764852231) (lf 4764852231)) (node (lf 30239724199943) (lf 7084333443002902364200) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 101166076067876) (lf 1630279) (lf 1630279)) (lf 132506789404841)) (node (node (lf 112710479093899) (lf 878301994572759086) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125901) (lf 7084369478396991160372) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958091) (lf 9003074065242245660740) (lf 1958091) (lf 1958091)) (lf 16175177961)) (node (node (lf 46731190509573) (lf 95667175669776) (lf 46731190509573) (lf 46731190509573)) (node (lf 30239992635415) (lf 81372987424776) (lf 30239992635415) (lf 30239992635415)) (lf 972895731106496662) (lf 3547567)) (node (node (lf 119309428007063) (lf 8264852999531353325596) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 9003074035555431710734) (lf 1564861) (lf 1564861)) (lf 1843421) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 10939990040) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 1008898681950863400) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 118758396592166) (lf 57730333745221) (lf 57730333745221)) (lf 1071986469458493610)) (node (node (lf 17043571204107) (lf 12214362166) (lf 17043571204107) (lf 17043571204107)) (node (lf 96218744414351) (lf 131953475846196) (lf 96218744414351) (lf 96218744414351)) (lf 1843345) (lf 134706416615604)) (node (node (lf 30238650343447) (lf 9664364560) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 6789149491433807593480) (lf 135801968320663) (lf 135801968320663)) (lf 5973385289) (lf 3424537)) (node (node (lf 1279072875734867980) (lf 100066027552796) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559197) (lf 1343524) (lf 12953559197) (lf 12953559197)) (lf 1990851) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 94568603549726) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 107764488110136) (lf 1564831) (lf 1564831)) (lf 16443547813)) (node (node (lf 7379454317793297612932) (lf 900809546275553310) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 963864884029325356) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 130855172161606) (lf 128107668906121) (lf 128107668906121)) (lf 62129856929839)) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 117660629778496) (lf 16308920467) (lf 16308920467)) (lf 48933972254741) (lf 7986683961)) (node (node (lf 118209782161559) (lf 8264925054926368129048) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 9002902895471056437256) (lf 31339638497305) (lf 31339638497305)) (lf 1558297154291384394) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 105563719991326) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 127557845188696) (lf 1630403) (lf 1630403)) (lf 16040911015)) (node (node (lf 15944059559941) (lf 11275624488) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 9076770962947600744504) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040911023)) (node (node (lf 12013707411) (lf 6715317483540607893520) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 123158993305676) (lf 134702591025317) (lf 134702591025317)) (lf 103367511432038939215151126) (lf 1843393)) (node (node (lf 48932092846103) (lf 109961363914776) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992488) (lf 134149814779916) (lf 864792845495992488) (lf 864792845495992488)) (lf 6510338135) (lf 3359035))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 810740297540993064) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430052551) (lf 129753378816036) (lf 14430052551) (lf 14430052551)) (lf 1080992019110461640)) (node (node (lf 95118293082253) (lf 95668451049518) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 100067638165556) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958031) (lf 9003056061838852423768) (lf 1958031) (lf 1958031)) (lf 16577896691)) (node (node (lf 99516071190675) (lf 7084369458605781860368) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 101164197019656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1777753) (lf 3293449)) (node (node (lf 119309428007049) (lf 92369446043676) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 118757188632596) (lf 1564843) (lf 1564843)) (lf 1892581) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 756694358065217564) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 123156577386536) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123534404) (lf 8560118003799113007142) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 62129722662989)) (node (node (lf 25840603766799) (lf 13087801408) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (lf 16175079629) (lf 2023543)) (node (node (lf 47830836371475) (lf 7379400274593406222360) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 108860778528776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288921) (lf 3440925)) (node (node (lf 103364630315148) (lf 900805693018800156) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564735) (lf 134151425392676) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3391835))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 10469670940) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 134151559610406) (lf 4228309023) (lf 4228309023)) (lf 7315693605)) (node (node (lf 84122371432581) (lf 900827138327379996) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270279) (lf 127555697705016) (lf 14564270279) (lf 14564270279)) (lf 132507057873069)) (node (node (lf 9731956875) (lf 112163272949836) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 8265105215404137693238) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16175079569) (lf 16577880247)) (node (node (lf 47832446984199) (lf 8264852997332330070040) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772813353) (lf 134149546344456) (lf 31339772813353) (lf 31339772813353)) (lf 119311441666201) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 95668115193886) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 134152767569976) (lf 175926223028284) (lf 175926223028284)) (lf 7047274535)) (node (node (lf 9597722763) (lf 107212987596830) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 131952938975276) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12175328511995280900106) (lf 130856380121176) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1648378493627318318)) (node (node (lf 1224988445433233416) (lf 15033983072) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 963880277192114248) (lf 64325255864357) (lf 64325255864357)) (lf 102762974726248130400632852) (lf 1693418338862825560)) (node (node (lf 118208171532423) (lf 8264952076524132401176) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 90169349013516) (lf 3825541145) (lf 3825541145)) (lf 1810525) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 1008893184392724510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 129757942218856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584161895)) (node (node (lf 24740957888517) (lf 864785697394393132) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403915789) (lf 112161863598126) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 9003083065844430651448) (lf 13758931085) (lf 13758931085)) (lf 202317723713644)) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 16107044948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441649815) (lf 3219847)) (node (node (lf 10330573028832560988180) (lf 10201235480) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516157) (lf 118756785979406) (lf 516157) (lf 516157)) (lf 1585320401457348696) (lf 3473729))) (node (node (node (lf 11208417415) (lf 878297595049787416) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 8265006128515753967656) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 9002839860469435924516) (lf 1646665) (lf 1646665)) (lf 1080992018976014504)) (node (node (lf 112711552966797) (lf 13087653934) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 900818887158333492) (lf 25841409253391) (lf 25841409253391)) (lf 1843405) (lf 1108019665060905138)) (node (node (lf 99516339626117) (lf 105562780467216) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 134149546344456) (lf 135802102669479) (lf 135802102669479)) (lf 6510288983) (lf 3457297)) (node (node (lf 972878684850667656) (lf 95667980976156) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 1228822) (lf 4362575917) (lf 4362575917)) (lf 1925351) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 1288081174635470862) (lf 7084306415907579953182) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575583) (lf 1622086) (lf 12953575583) (lf 12953575583)) (lf 16443580645)) (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920940896786378440712) (lf 864785692092792876) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595147913) (lf 127556503011396) (lf 128106595147913) (lf 128106595147913)) (lf 130307497500845)) (node (node (lf 10671497359) (lf 117653516222531) (lf 10671497359) (lf 10671497359)) (node (lf 3691405331) (lf 900825484228100160) (lf 3691405331) (lf 3691405331)) (lf 7718215763) (lf 16577650871)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 9002839845076273135624) (lf 35737953558553) (lf 35737953558553)) (lf 123159866572952) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 55528088969221) (lf 8264961087021922041886) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953559225) (lf 127556503011396) (lf 12953559225) (lf 12953559225)) (lf 7986798631)) (node (node (lf 909820592747806859) (lf 10603487262) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1400875) (lf 7084369475098456277038) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 134155988795496) (lf 1925323) (lf 1925323)) (lf 132507192058031)) (node (node (lf 79724190736521) (lf 5756068777307456864272) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 117661166649416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426915254343) (lf 1693417238545760312)) (node (node (lf 7895918115861830975622) (lf 100065759117336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 118756651761676) (lf 106115288719529) (lf 106115288719529)) (lf 6241820749) (lf 3506485))) (node (node (node (lf 2617319431) (lf 878287698908119056) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 6789149506826970382372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584161833)) (node (node (lf 86321394720907) (lf 11543273516) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856059404) (lf 117659421818926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 9002902928456405270596) (lf 121509793800333) (lf 121509793800333)) (lf 16175194345)) (node (node (lf 29139004497941) (lf 94567664025616) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 76974940848136) (lf 1499191) (lf 1499191)) (lf 135804116164759) (lf 3449251)) (node (node (lf 101715094462613) (lf 131951596797976) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 107761669537806) (lf 516139) (lf 516139)) (lf 193520556802136) (lf 3178821))) (node (node (node (lf 1122313) (lf 83568521404440) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 8265042157312772997160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 101166210285606) (lf 57730333745223) (lf 57730333745223)) (lf 15906726091)) (node (node (lf 7527046286980976582794) (lf 12080144436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567594852390) (lf 12080283700) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1974473) (lf 7852564533)) (node (node (lf 810733704834072708) (lf 112159850332176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 8560027915313891016712) (lf 135801968418967) (lf 135801968418967)) (lf 53332287332425) (lf 3162391)) (node (node (lf 1279055281468375052) (lf 8855247889082935050268) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094009373) (lf 127553416003606) (lf 4094009373) (lf 4094009373)) (lf 1990891) (lf 3539285)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 12751986838) (lf 92369580261406) (lf 12751986838) (lf 12751986838)) (node (lf 1564855) (lf 1949806) (lf 1564855) (lf 1564855)) (lf 15906676933)) (node (node (lf 6198790635083801870468) (lf 810737553727979550) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 918828887621337132) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638143177) (lf 135253084520516) (lf 15638143177) (lf 15638143177)) (lf 1067481769849749676)) (node (node (lf 11745222795) (lf 688195) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 1008911876090396736) (lf 16308936883) (lf 16308936883)) (lf 16309182611) (lf 7986913337)) (node (node (lf 118208171548823) (lf 7379481339386699038744) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 9002893888271801679880) (lf 35737953542185) (lf 35737953542185)) (lf 778323) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 7527136360068471586846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 127556637229126) (lf 614467) (lf 614467)) (lf 15638257863)) (node (node (lf 42332338626571) (lf 774711505823563816) (lf 42332338626571) (lf 42332338626571)) (node (lf 7181033515) (lf 8855256906177794457646) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153092) (lf 9002902921859335503928) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1958123)) (node (node (lf 79724123619464) (lf 83572547584016) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 1008918473160163404) (lf 103916265447589) (lf 103916265447589)) (lf 65426780905495) (lf 16510730430)) (node (node (lf 1253401) (lf 900803493995544600) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 107761535320076) (lf 106115288703129) (lf 106115288703129)) (lf 15101304989) (lf 3424567))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 7379481348182792060968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 108862657576996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132506789388457)) (node (node (lf 112711552835723) (lf 864786796906020910) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 7379517383576880857140) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663119) (lf 8560262136579375169606) (lf 1663119) (lf 1663119)) (lf 1974509)) (node (node (lf 46732801187861) (lf 7084360451406527102992) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 90169080578056) (lf 65424633159703) (lf 65424633159703)) (lf 1108004270019068054) (lf 3383707)) (node (node (lf 101715094446217) (lf 86871887822876) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 1212436) (lf 1548467) (lf 1548467)) (lf 1843417) (lf 3293511))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 11274977320) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 127554489745446) (lf 48933166948361) (lf 48933166948361)) (lf 1941613)) (node (node (lf 25839664226315) (lf 13087719478) (lf 25839664226315) (lf 25839664226315)) (node (lf 131403384971431) (lf 7379562420672666271798) (lf 131403384971431) (lf 131403384971431)) (lf 1974417) (lf 16443654324)) (node (node (lf 47830836387863) (lf 117657408552976) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8560036922513145774088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 48933972287513) (lf 3490073)) (node (node (lf 10478164998020038557708) (lf 864776895999770652) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058221) (lf 101166076067876) (lf 12685058221) (lf 12685058221)) (lf 1990819) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 6715398556030482104350) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 108863999754296) (lf 1581121) (lf 1581121)) (lf 15369543845)) (node (node (lf 7379454317793767399558) (lf 900827138461597726) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 1008900880974118956) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 134153707094086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856897071)) (node (node (lf 11745353871) (lf 14362894422) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 123158187999296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 64327403610133) (lf 7852597337)) (node (node (lf 100615985488019) (lf 95667712540696) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 8560262102494514708488) (lf 3825639465) (lf 3825639465)) (lf 1810643) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 900806792530427934) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 129756868477016) (lf 1663171) (lf 1663171)) (lf 16577781959)) (node (node (lf 42332338626565) (lf 13087604776) (lf 42332338626565) (lf 42332338626565)) (node (lf 11745452171) (lf 105564793733166) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601103884) (lf 8707908139066776682552) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911023)) (node (node (lf 14161191059) (lf 702640712344371216) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 131955086458956) (lf 134702591025301) (lf 134702591025301)) (lf 103367511432038939215052822) (lf 16107962560)) (node (node (lf 31337759285257) (lf 918817892505059352) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 9003074034455920082956) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510338079) (lf 3350935))) (node (node (node (lf 11208302727) (lf 734172511369134104) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 8264952085320225423400) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 134151425392676) (lf 118210990497927) (lf 118210990497927)) (lf 1080992019110461608)) (node (node (lf 112710479126669) (lf 963865988708352046) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 7379562419573154644020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 9076843038133824847960) (lf 13624729743) (lf 13624729743)) (lf 16443662515)) (node (node (lf 99516339626131) (lf 819734302656217104) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 107761266884616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 53332287348821) (lf 3358987)) (node (node (lf 828746454143238280) (lf 774704903452196892) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 127553281785876) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 783715955829489692) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 131952670539816) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123534344) (lf 8707691956389057855526) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 62129722662957)) (node (node (lf 25840603750411) (lf 963880284506996808) (lf 25840603750411) (lf 25840603750411)) (node (lf 855780147877691534) (lf 109963377180726) (lf 855780147877691534) (lf 855780147877691534)) (lf 15101173905) (lf 7986896951)) (node (node (lf 47832446984211) (lf 8264843990133075312664) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 118756383326216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973286937) (lf 3473693)) (node (node (lf 120956816359564) (lf 109961632350236) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362592311) (lf 1359910) (lf 4362592311) (lf 4362592311)) (lf 7047258181) (lf 3440987))))) (node (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 1288063580368977934) (lf 117658213859356) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228243487) (lf 135251071254566) (lf 4228243487) (lf 4228243487)) (lf 7852564517)) (node (node (lf 92919001325701) (lf 89620667334684) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 7084369473998944649260) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012103) (lf 134152767569976) (lf 15638012103) (lf 15638012103)) (lf 130307900154029)) (node (node (lf 87420906365063) (lf 13691543628) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 117659958689846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1080987069563076752) (lf 135805995245751)) (node (node (lf 84023517438318590189256710) (lf 86871619387416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 135249057988616) (lf 31339772813337) (lf 31339772813337)) (lf 123159866687688) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 7084360459103108497438) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 135252279214136) (lf 175926223028280) (lf 175926223028280)) (lf 7449927751)) (node (node (lf 11476770955) (lf 963859941058854942) (lf 11476770955) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 7084360467899201519662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679563) (lf 134154915053656) (lf 1679563) (lf 1679563)) (lf 16175194347)) (node (node (lf 149534722342924) (lf 16107462768) (lf 149534722342924) (lf 149534722342924)) (node (lf 64325255864341) (lf 1008916274136907848) (lf 64325255864341) (lf 64325255864341)) (lf 102762974708232082422267924) (lf 1693418338862825528)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 1146892) (lf 106115288719541) (lf 106115288719541)) (lf 6510321749) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 10603888670) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907571875973) (lf 134155988795496) (lf 125907571875973) (lf 125907571875973)) (lf 7047274537)) (node (node (lf 42333143932933) (lf 900827139401121836) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068316684945203691532) (lf 963865983540953134) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906611405) (lf 9076897063737167347768) (lf 15906611405) (lf 15906611405)) (lf 202317723713640)) (node (node (lf 29139004465171) (lf 92368640737296) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 123159664394326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804250415255) (lf 3260675)) (node (node (lf 10330573028832560988168) (lf 8265105198911463276568) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499763) (lf 127552879132686) (lf 499763) (lf 499763)) (lf 1585320401457348696) (lf 3506497))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 105564391079976) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 9002983975657512042532) (lf 48933166964805) (lf 48933166964805)) (lf 7449976939)) (node (node (lf 6346382602072256233604) (lf 864790095440904244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 109963242962996) (lf 61026049810471) (lf 61026049810471)) (lf 1974477) (lf 2007157)) (node (node (lf 702645114753925252) (lf 900799095949033488) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802102669463) (lf 6125057697579801018376) (lf 135802102669463) (lf 135802102669463)) (lf 53332287348761) (lf 3490065)) (node (node (lf 972878684850651272) (lf 6715425576528734748700) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 107762206408726) (lf 4362575901) (lf 4362575901)) (lf 1990887) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 7379454321087469649950) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581247) (lf 1769560) (lf 1581247) (lf 1581247)) (lf 15638241477)) (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786378424328) (lf 8855301941074556616748) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15638012101) (lf 129755526299716) (lf 15638012101) (lf 15638012101)) (lf 1080994218402152652)) (node (node (lf 11745239183) (lf 117660831105108) (lf 11745239183) (lf 11745239183)) (node (lf 7717969971) (lf 8265042170506912530496) (lf 7717969971) (lf 7717969971)) (lf 5704933395) (lf 1112522164304265398)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 7305793433487435923464) (lf 4362543159) (lf 4362543159)) (lf 778333) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 8855256897381701435422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 129755526299716) (lf 106115624304824) (lf 106115624304824)) (lf 6912794663)) (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 7379517380278345973806) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 130857722298476) (lf 1663115) (lf 1663115)) (lf 1974511)) (node (node (lf 9731956877) (lf 6641512492847125954576) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 8855446071655795523656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 48934106488855) (lf 2023663)) (node (node (lf 7896026205551489900690) (lf 864774696976515096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 127552744914956) (lf 106115288719513) (lf 106115288719513)) (lf 6241820701) (lf 3522869))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 8560036937906308562980) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7047028777)) (node (node (lf 95117487743115) (lf 13087637548) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 123156980039726) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 8560262135479863541828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194345)) (node (node (lf 46731190542357) (lf 7084333429808762830864) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 76974940848136) (lf 65424767508519) (lf 65424767508519)) (lf 135804116066455) (lf 3482023)) (node (node (lf 101715094462601) (lf 6641539521041959993372) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 118756785979406) (lf 417835) (lf 417835)) (lf 15101305049) (lf 3195205))) (node (node (node (lf 13745036271623) (lf 107212584943640) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322021408760414342) (lf 109962437656616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 107763280150566) (lf 48933166964745) (lf 48933166964745)) (lf 15906726059)) (node (node (lf 7527046286980976582788) (lf 13087703092) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567594852366) (lf 117659824472116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1646737) (lf 7852433461)) (node (node (lf 810733705035423876) (lf 963849490866536464) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015642742935) (lf 8707601867903835865096) (lf 105015642742935) (lf 105015642742935)) (lf 6510288981) (lf 3277079)) (node (node (lf 1279072873654419468) (lf 98966515908636) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559221) (lf 135249997512726) (lf 12953559221) (lf 12953559221)) (lf 1925315) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 12751986830) (lf 6715389548831227346974) (lf 12751986830) (lf 12751986830)) (node (lf 12819226783) (lf 1998964) (lf 12819226783) (lf 12819226783)) (lf 15906676901)) (node (node (lf 7379382255801213173892) (lf 819744752982736926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 7896125292435443646508) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270217) (lf 118760544075846) (lf 14564270217) (lf 14564270217)) (lf 1080994217999302828)) (node (node (lf 96217938911367) (lf 1597524) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 12885590080) (lf 12282388627) (lf 12282388627)) (lf 1089988771729391762) (lf 7986815065)) (node (node (lf 100615582834823) (lf 783709903683698712) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 7969885227341442498568) (lf 35737953542169) (lf 35737953542169)) (lf 778315) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 7896071241543333707806) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 134153707094086) (lf 680003) (lf 680003)) (lf 15638257831)) (node (node (lf 24740957888523) (lf 878297596123529256) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 8560262128882793775160) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16040943791)) (node (node (lf 1543675923) (lf 5829873768000938803216) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 13690896460) (lf 103916265447573) (lf 103916265447573)) (lf 103367511432038939215151174) (lf 1974497)) (node (node (lf 31337759301653) (lf 7896107267041817853976) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 108861046964236) (lf 101716973658265) (lf 101716973658265)) (lf 14832738461) (lf 3506487))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 8264925063722461151272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 118758262374436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108474212521)) (node (node (lf 86321394720901) (lf 900815593925050414) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 819754093865517108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958087) (lf 9002983994349209714758) (lf 1958087) (lf 1958087)) (lf 1974505)) (node (node (lf 83418980840614172431630340) (lf 810727103401459728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 91268592222216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1108004270018969750) (lf 3178761)) (node (node (lf 119307280490633) (lf 6641584557038233780252) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 101165002326036) (lf 1548459) (lf 1548459)) (lf 876647) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 129753513033766) (lf 57729259970569) (lf 57729259970569)) (lf 62129722712141)) (node (node (lf 17043571204103) (lf 12886237248) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384971407) (lf 7527136373262611120182) (lf 131403384971407) (lf 131403384971407)) (lf 15101173961) (lf 134706416615604)) (node (node (lf 47832447000599) (lf 123154966773776) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 8707610875103090622472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5973385241) (lf 3375389)) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 118758262374436) (lf 12685058205) (lf 12685058205)) (lf 8929278100447367282850) (lf 3211609)))) (node (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7084333437505344225310) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 118759604551736) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9003074085041038983332)) (node (node (lf 7379454317793767399556) (lf 918823944785068062) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 11543412780) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 135253218738246) (lf 1663051) (lf 1663051)) (lf 1648379043718709350)) (node (node (lf 6420178585566483398790) (lf 15033172003) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (lf 64327135043605) (lf 7852597305)) (node (node (lf 118208171532435) (lf 6715425574329711493144) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 9002983960264349253640) (lf 3825639449) (lf 3825639449)) (lf 1810635) (lf 3375405))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 8855337962174994251806) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 130856380121176) (lf 1728707) (lf 1728707)) (lf 16577781927)) (node (node (lf 24740957921293) (lf 783720904101576748) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 900815588623450158) (lf 15772016811) (lf 15772016811)) (node (lf 13758980237) (lf 9003056044246666379320) (lf 13758980237) (lf 13758980237)) (lf 1958063)) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 1008923970718318676) (lf 134702859460757) (lf 134702859460757)) (lf 119311441748167) (lf 3162371)) (node (node (lf 48929945329673) (lf 112160387203096) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 90169483231246) (lf 833265998702641304) (lf 833265998702641304)) (lf 6376054815) (lf 3375425))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 98967321215016) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503909063) (lf 135250937036836) (lf 15503909063) (lf 15503909063)) (lf 8855486620552901755048)) (node (node (lf 95118293049477) (lf 963877534318641198) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 864790090139303988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 9003074076237361938520) (lf 16040648847) (lf 16040648847)) (lf 16577880275)) (node (node (lf 86321931657349) (lf 8264961079325340647440) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 108860778528776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 48934106603593) (lf 3178765)) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104466222563498) (lf 134150351650836) (lf 104466222563498) (lf 104466222563498)) (lf 1990885) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 810737553593761820) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 95669054717996) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123517960) (lf 9002839861568947552294) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 62129722466349)) (node (node (lf 25840603750407) (lf 13422362691) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664260774) (lf 8265060179407863906358) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16174915729) (lf 7986798647)) (node (node (lf 30238650327047) (lf 85772107743256) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 127552476479496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 103971162662587912732344344) (lf 3490077)) (node (node (lf 120958896808084) (lf 918820091528314908) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592303) (lf 101166210285606) (lf 4362592303) (lf 4362592303)) (lf 7047258149) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p25299 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91610f8244889b10e422640678c7a019a6b2c0691ac9360e21c8d829c330f741ed83769c2f007c2f4826c9b17062c00f42e38a9e362a16ec2dd07ae0b8a6fac0311be934762088d1c9c2b01741498df88f371ef43cd4e138b421562708c22106ca18fc1354df9844237e2707c5211c1b200c3f2c8490fc937d621885fd1be9382e695841e9c1304f42d1444584360ba412a43738862111212bc21b04ad09c6032822106e609c2700c62308a937f608a801e9bf318fc70448378d7e364204dc1d50135019e21d80670a9e118a410c4a70b451eee41b8820813700dc04d444f8872010422743d190961eec1e844818c6a12020abc1370372146c01881569ab70fd41a44847881e33e23e6c0570f9a380a3e8c2211ab51f36700879a8edb10e422741898062146c09b844503121f34422876c866f0cdc19983de869f086c1a74543842a3762266cdf90fa9130626684c10b4512063078480891737f43e84371887618cc245854286d70dac1b883de9023211c40885d884df0884137434f8c5a0d3a240c4810cb538261b2826e9b0b07346c24df79bee1a3a703c7790f09381610d862d06aa095a701c21b0c5e095a700c7bd0fae331a315c4330c5614b422b4dff883608526fec8450eae01ea6fdc7cf0fa537e63ff87989bef17b43784df58a3611126f9c58d08b61622683c4391a0d1d6e3ff875a86fb18f402f846286f70dec1ec837c9be300d40968dd69bdf103c6a04ded836206bc003810d012d208e003800303551dbe00181ac8937208c3b7434b853e126c04e434786960f541a34deb88b615426adc0691ab52f5e247860f0cb5070e57181bf87c60f9454241bd806a025400680ea836706cc5eb81bf183d06ce0de81c317b506be0d9800f035d1be610f803f04891bd620085bd0b251a5e37c85df0de91a4e34b85dd0d251e9641687a49bd31bbc58b4de78c3a09326f2c0a501cd378e089801e9bc3067409f83490779377e20883749bbb04e40d64233843200ac16282329bb704e40b54dd9814a047a6ebc0a501d5349e69385a29bab0884138c63f04e1374e2058d6c8f6b20fc3da4dd185b60b8c15c80e89acf105c6b34dcf814a03a26e6c2230572007a1a7c34f04ad372e205842e99c300442fb4cc78c5e11562198454889310e42244cbb998e1c7c38e8cba998f331c3918ce09b9310cc02b84569b8f0c441ef4dc58e2a1c4c65b4dc3844218ec2fb4dc1852618ec02e826c9b7f01640774dbd92b21bbc4b94dbb856e0bf23f3c83f0fcd36e62fb86df0b4536de2e0873c9b6b18c432e46dd8dba1bc26d9c3ff084136c61f38422907b1ca43a6c74d107936be326825118e936b642287d09b572fcc608827917f936a63268c109b4f08641194da580b6025a6d1cc0f1822368638b8c1881df0adc055811e81db03b400280ee9a13104c68445938b26171a6cfc40502e6082a6cec5c90b27109425ec80910161f1a25cc4b90b2612f26cdc5a70ada170a0b7c53b02d31fcc3c3409f82d2001c0b7409d813e000c04e4d99808a112a6cbc51309b2154a3a2c7590e8700043a287429b2b02a425f80ea9b2715342d14773907e1dca6c8c4190e69363e30784489b1b013c0258d688a87150c23142f381560bcc08f4d8b8c7a1b6c1b3870e9b130c441bb4d87808a05aa6c2c1390361152e268854b0b45360e30e804708991e3e423878e9b031b6c3874d7f82760f7a6bec239003d35be26c84d706051d4e3c585c90ea620323c1cd6f0f0535ee138863b0c7e1cd26bcc22104e135de09f81aa9aeb04e40d54d738b6a33c26b8c6bf023a0c0a6b7c84b100135b615b83029ad70ee46a24d69978213646064d67823a085a6b2c2210c8209c26b1c739163935862fe86030d91357e59d873716791dae411876a903b20dc40e4d5d8db61bc23d7c7530f5d1f3e42387ce9ab7190413747ef90961fba6acc77910051e8642487a08fe71d343f94d578b6e0fcc1004d5587e234e23fbc7cf108e1fda679c5b719e5354e3d5883f0ef5354633586909a9f0adc17f4d4d8c66196a6a5c2b70d1a08ec16d4d498c1a1bcc2f3865a8ccb199438e871f183d199661087211875198e33185db0cc9351e6128c410e46311a415c07316b11d3e3a7882a9a8b0fc42174d43877210ba6a0c3b519ed34fe1ee83069a7b03841004d3b844608941ef4d39856e0b7a69bc0f1060d34d632686c69a671c4c3888c3a9a63077c19981e49a5f0ff46864d2d8e9e1d940934d2b8f821de642487788ecf1f1c09387518ea21d9a694c23707ea0b62693c141042934963e087a990921ea2691c43d087e168a690c5610a16149268fc50b0a7534761888d189a370f9c4fe4d19856e0fd41ef4d17828a071268ac3f71a2705840ff47558eaa1fbc29d4d11840207f41fb816a955f0ffc1fe8aae9a1f09445fe4d0d86160d6a685c3b103c934260c982149a0f18642274d058f1a1e4e4228792901f03ec5e047c98ea61f223a0c741101e17623d3c84b0f4d340e09c801e9a0310042128cff841a33f63df8cfb90961e0a67cc3b319ef0fbc2174cf587ea0b6a679c0e519e30fe41004cef87fe1dfe1f38425017e1f1c0f987510efd33b605f81f319d7049c674c77910921d8a214c5ed0bca08540ca81930e1d109e21483c5084d339e2d583e703e117362de84010415172e2e6858f0b9533961c683fd084d) (q (ReplayFast.packedGroup 6 0x4aa79dc413034e085279cc4130326084279bc19504293cd62d58f1e9e6716ac78f8f319ab2171a797c5ab1e3e3cb66ac85c89e57172c0938f298ed22032793c07702553c9607082029e470834167c7830b8d0b2e16783c905953c8607884e09c27384c2704f1f87da02fc0f94f1d894e133a78dc5410b45158e28585630a491e8e1cc87a29e3305841a347ab87ca1eaa78bc46109c10c1635f8301860a0f6c1804eef87ee3bba78ac10f1e271acc1814f11811a0aaa787c25f0a2e1b7c1bd4f0d84b60dea77ac70d1de92b561cc838f15a9386612d8e1905fd3c2e308824c9e130e6474b4f078c861c92782c5b51a293c0e06e81fc9e0318fc1354eff8a26050a77ec40b1a853bee01b80989df319345374ef780c609a277ac19b06f10c8619083d09de71ebc396432f87d208a41ce832e9de312bc0564eef82c207ea776c40b1a813bae09d816a9dd31b7c28b4ee78ade26d2772c6e11cc13b8e05785a504013b8603282689dbf09441754edd879e0caa76dc6fb0e553b66185838906553b5e2d3856f0b853b5606e8d569da315bc29247ab855e0b323d1c6ef07ca3b443e08421079a0f2c166832d0f561e8a768c7a10f523b42769c50b0ac214ea768c2cd079e0cb23d7c7af10853b3e380835a9d9b05c429d4105895e0412765c2651bbd3b263a487dc9d8f1a2434285f69c6710247194ec590721caa761c3ad085d3b062e188418fd62102752c3f901b607ec0ac815f00fa02346e68ea49d77036475d4ebf856e043c35f8419060532de3268cb69d7b08dc1a04ebb819e007a082c10501593ae611b82a09d6f1ec438087fa9d6b097c1ba4eb38b6a35cc0ff803d01a2056400f4eb18f6a1e1a757c63b04d53ab6358841905fe018c1814ea787f23a9a755c6b305fd1fb613b8c748f031e043f64ea98f92210a753c5b51ced3a9606d81fb05be0b640af8ea09d470b64750c61704953a7e32686c89d3b0ee404081e49d3705841a24e99846e0d0a74bc6ef0e513a5612883589d271bbc5954e9180c6007a747c58308c206642ab4e8d867a1a5a745c5650b953a260a681f09d0f0f7416d4e85885e0f6c16d4e8388160c0a740c30b07a139ee73d84b69cff0fa42d680c903eb05540fa4e7d82160c0a73dc7e30ef939e63a6872c9cef036c1004e7585b239ce15d868e9ce317b43474e6f88120e9c67b4e6d80860912735c25b05f939a630882469ccf16d41004e658eca1e22669c60d0c1e334a0fcc03d02da07e42d14d0380c2340a731c62f04a9398609d831c85f7018c17d4e5f807e0922367c6cf17ad3976032836304dd38ae020844a85f30be4715461d8c3a011c2284e5b8812350272cc7c1084519c633882c08edb1874023876c8a7f134429f85a29c730ba471c448f85a20f7a227c60f091e113a26ec4dd0b451a8e1928e588d43183432d45d78d42175c3514e598c0e08d272bc4a90ce5395618883788ebf125433146418c8209b2065c75f0195394e0e88da49ca314ac22c4e4f8fce166a726c61b0495392e1fa8d389c93063c0a146cd8c621b32723c26f04da092c68e82489c8b1874125476b8076112a0abc05b039e025209bc039048900c60188431026e1dac0ab4e438f1e0e2411a4e418f1e08d2246c05f091a026271fc03b0926026271ec16107ee38ee2db81fe9c73189413f82549c6f1cf4215873485f70bec4224e35803e067408f45158a2a1b840a14e33875e10ba337c2d30cde388a718c5c70e8e200a717c311068138b631f826c9c570bd41ef4e29857e17da713c5e50d1d38963388e23814e0b02710c40d042d25be2b2856f12dd387e20a83de9c3b1de46734df58c2a11421b0c3610361331e6d68cc6889b00ec307844c9bdb0fcc0ff4c538626050a366c6cd0cb521264248c529bc316dc0fe4dc59bf6115a6bdc60f0ed9358e20982109a8f12ac05649b78aca15ec4db46398c72118a69ec615089934be066801e99db16d40fe484b8d9a198a424cc5904fa312a422c63b04d920fe20d82168ed71dac0004835835a06c4209821690671904231482d8c6a118a0c4c1b90311206e09c8de0902b01846f6481387da33b2405c2211af519963328d4690131c446e247ff8e6e358a3fec5b71a7908c610c8230845f08641174235843208d23fdc3831a5d096610d825888af10cc22b42558436095222cc43308b11f2e2398df48f731f2c3dc478b8f961e2a3c0c7cb0f011da63e587688fd7202c40447bd90161faa3bac80b0ee91d2e3de874a894b1ffc25247498ffe1d223eac7ff0fa91f8e41687e28fb720b43ed479d905a1e723b2c82d0ec91f6641f87d88f5720fc3d547f990921fe23a3c8490e8d1f7e42487de8cd3212c334475d90961d72051c84b01451ec642587b08e7f211439f46d9906a1b623fcc8330db119a640d86688bb320542ec47dd902617622cdc7fd0b351d763fc859a8e8f1fec2cd44a58fba1292051c75d014500063a380008e7f1cfc00047498e9200023a5c74b00010d2e0ed834a9c07015c701437d88760df26f3c21f1bcd37061108dc0846718141194cc780ae331a6ccc4391b31386e2058d449b1f10e46c742f380c60bca160c223058109b6110826c84d70884135424d843e0932125c21f0495091e10f82468493087c1244269844209a2225c4390895114621c845088c710ec231431d844a0c7228bc43f0a2d) (ReplayFast.packedGroup 6 0x41341d58ffca09b41341c084270f821de450483e70f9e1b0482a504b82e207727fed04d14123ff41f39009149a100421287c10ef2412a7feca0907ce0c447fe8193959e2a8c77a83ff055e2d1c21287bf19f61e9c7d8819314993ff650483e706222b3c77a83ff168e10943df8cfb1f6229343578ffca0ab139c6af50538f6228245678a4d07ce0b9c1a9c0fb06a541368268b08a0a30f9c3e7504f94f60944567504d871e3022825c7cf09ce2cea824c6990df63ee2756ca5701f628426fcc2b70d663ab420c8df9106d411e02c806103bd37e66fc8d4ea08b066422e8556a087110425c5041858e089c1a3503f8742109a81ec2251fd93fc635f8ff08327104c7be8193049e0bac0788210a077169468a503985760f7a1a9ccfb0f4e0d4c1e850379fca04a26c5c1911b1540d66f182169fd303947f4503388363eaa7fec3f5082a0c447dc81931a761c2c38282131ffa08dc74c834102b6058c6f185e10de134b66968788a06300fc075502f8426378e08c8de2a03f1ec43d382510716407a816c23705450b9e1e782e706b140ae203820c9bfb046c6fe50298626346208bc58503c9044608b81108a2b0fdc189815d068a14543784f2582ca3c925e5cbcb1dee31b2813c6b11fe1364618883f702c23a6c1a0861b1b2140962c281e29f6303ec2038fb09ffb3df40c98ffd04d9408e1288bfea0431e943be501f9d2a0f3c1754aff93e21f3c57f501d9bb2000c6eb4bb981862ee280dc6f1068540661fa84150622058474d8341046e090c37885e70e0a0ddc1bc901780ca09b280ac6f10689404e0ae8165003d392e7c88e4aa0231bc41a3500f87460e3c4d5500d87ba0bfa805cd2b084940260c98f929f6b19647da500787420e8c4c5500587fe100451150038746266a800c15d0a2d3ffe138880b1ffb018c1094ffb9016018c10b4e2987ba0f5c7144ff9938e060c4c24ff787ba0f5c1a141118222007a7abc43d1ead2c164d58b0502ea28b27fac3150dc91dd63ba87c69fe703c40944ff1883204746b64fef895a19ca725c2b707ea353c1818e4b05b608840528063046e09047238d190bd23fb6189801e9fd70fd468c8d3b062a17da1a9c2eb06a6081a7f4c5b704053f9e37383489f6f1c2c7db4fe58ea21f1a255c2ff1fba0c0a254c4a909560b026c8cd911fc7106438587051c513f6e0ff8fdb040138a669d8e2907bd3f8618483dd06b2093c1834fd387fe3f4a7efc0631bf13f76031826e9fb700f40754fd99a56109a7ebcbc1180f299455d8af9180b3bdc68747119806301c3888c049fab018c1524fd387fa2aca7e8c4191ad93f3e18a83de9f9b060c1034fcb8bbe176c38742e185c20d227e4c06510150dce1fa84190d620adc6a78ead05b60dcc39a4fc7802a06c27e2c05904253f0e5ac8bfd00ba09a27e0c3cf05d93efe05582c09f7b090416e4fbb86620f7a7dcc41b0e693ede38285f69f6b096c04982a89caf0aec72b4fb386ce08527d8c5bf04193ebe200820c9f5b0fe407282de9f5703c410b4fa981f605cc1034ecf82e23b3a7d3c1831f4b16fc1054f898f923e22170c3dd05c11aae17787a70f7d1a9e35386ab0bed3e8e1fb81fe9f4308dc1554f9187ea090c7bac2b705b51ab622d85568d531aa435685f69d4b3e44752435f88d20d7a768c5a71da1347e2dd8d1e9eb70a4c7ad4f51809e3dd277ac4151de93d3e2df8f509d370fdc74d4e8987d63a2274cc3f51d3138e60268e3886c304fc1b049b78af226da252c435094939de1f68f4e8913017c2444e6380ae398a669c60b19a532ee1fc8e76906732ec38887190e2e32e222bc61708ad1136249844c80d301a44194de7808e379a7cfc40d1e6d3b7676e82c69e9f16c47a74f9d8b62108c6958f4e9f3716ac1f5857b0b8e35647a24f9984b6377a7cbc3e5083d3e562d78f1e8f9f16c43e74f93882e0474108463d8c7a15242314eb387f23aca748c2b708321ac468c83131d213e4606d8eee9f1f09743568d4e9f1b20042e34f8b8b7616ac2e34f898746109a6b1c1a71ac505be0b7820a9f0f0e2c2134f85841a39940944f838b7e05d41054f8181e208327bfc10d042d347e2ae8d1e9cd710447354f7d8326104c1ba4f7b87ba0f5411b82da9d230bfc18180a51d213a1e1fa8e87068537160318dd4961b1d4c10647cf818207ca311c56f161917f62d485c888af00fc16b824c86e70a446fc435f805217f4311835f00f61d643ab87cf1b5a0dcc2b0845686bf188c01485fd0aee15ac6e2837286bb0d7c1e5835c891312247b94df7806618241b94ce18c2637da497c01319c124b6496892f029e24e2496c15502a224b27bcc70d0ab13dde386837e8c2b18542244f5b839e3d6c0ab4da79a0a369a7bac46b08a93dce099803501311bd61f385ab0de93dc667e84228c8301a43204f6f8f4a1f127b6c60b0cbd3dae1db82a09ed318dc32e4f6785361d7a7b2c4950a0d3d8e2f2865a9ebf18547af4457809e115a6e1c66b1b853d8621c843b09393d7e26184489ebb182c36984950cb51f5670187990faa1162367c6310d9d20963ea88249eb70d8c4114f598b7a3c8a7abc43b09c13d56277865a9ea710042114f5182ea08227a7c0c903e53d3612d83b105513d2e21f843b0aa53d262118f478f6a1f0a7a2c5ab1d113d0e0cf81a5003d3d062c685569e7f0af41814f3d80e6))) (q (ReplayFast.packedGroup 6 0x722756c6311ef5373e1c084269a1f1f7c3b284bb024e127c790483d907a1f0a62cc7010a1605be2df816e989733a40954c078b5e3ab257ccdd90006373a55dcaf914ca2aec6038fd71a1e03ec1348a3914c3064410947ed94c231643f68b7e94c3298413f828518953f1622d85529d9716bc1f38ead829e07c25b4c27917fd1af635e826f05f92ace0cb8eca94c32da413c8b70890f121c2704a5781a202b2516cec71fde17da511c33903f526ae35f88370c7e12aa4cdc31106e9262e03a857d038d20ae02d8fc486e7262c1b9882b00b22f0475680fb1a1e28b24c5c05b00c226aa1b9cab313360dcc511482b9056262c5308373142126ae52b882b1d5a2f02415cd0f105626aa7fec21500c2085a7f5c3f502ca037c0fd4fe7812a3f0c01b81fa891f123c0fd4fe397fa2f041748c1494af295c415899a9f8700d404a4fa98b3e13827c8c4a709c136d66da865d1ef718cc39a4f6f81de376416f4f6387ba0b627adc035012d3b3e7578f010e693b2602c80991d6b001408f4e9b8932198a159c699056537e632586c69b03208c02d809496af145c2d14b5596aa0a0413d8bf096ab2d5c13a8b54987f30fc13e827b16c530fe601828716ad1b0e61e8c3f0d8630ea57fc7b10eed064e10a8193042d0b8e1fa824102ca0d02017c02f163a2bfc1da83b3074e272c53d80731b02102c1714d81805e2c7457f83b513960e9c5848df9149a05cc1d98a7b00e604846c08b591eb62f926c0cd811d231afc6a74df99b020adc0178b1d15fe0ed41d98a7b139601cc1fa81211bf22d6468c805d012a0cc4725c03505b137e66c082b7023a0bf26c0c02f163a2bfc1da83b3074e2f2e53d89cb00e60b8e1718fc295ff2bfc0178e6f16392bfe57f8d81149a00bc58e8e1b161229ec56782e301f60e445e54d91800e06c26c0c02f163a0fd4206842e98db01747164aff805e211c58e49f183463ad240ec3a3181100be20e802f0e79206e3058f630d1d204641181568d071a247c8402f924a248434182b7005e204469480df1d21204603890070d0601c468e83c118111e460b9835a8d0701c44e583a3159e0ffc21387bf0f8633ec3b986830f220ea46044791846e272c1a9841b1ff620544088790902b01b403a82a50cb22cc23c8c41b038e05c410a468380e2272c53d80730746109c3e1874d0ee60fd43418311082a0f7c15d8791102315dc5a14791882a0c44492892107ea07240a286af0e6a1bec7db872904863f9a341c9cb159e0e8c21387bf19f60ffc17183c106a63ffc6364681882a1c34340467980ca384a329cf011aca09a4032855686e705cc5f2402f805e194c39e8121056e106435883731bf23e3c181868b0d121a146948feb0016373a329c02f00e234748078c088c8f106c7fd435393962b3c5268fa9161104e6189813906810b8e8278b0884630f741a4402f8e7a01c41fa86470f7e1f0467d87a70ef219e411b802f200a1abc17183a904620f6c16d868b06a6272c5678fa9149908c61d48381182a08dc5f982730d820b0c18f87350df6194c60986670c0a08c43c8881d0d05194e802868b20a60d4a171d0051812403c20a8810805f08dc5f9827307ea0b0c18f841b042a085c03089f107523fec5fe86af1f723054314881b05c60cf46068bd500ae00bc117878d1b5a331c22c84650a5620546c086530549206e5f98c171036181c0d882310a561e346d6854f181a015c22c49f18836085c0788c09201e400c18883ff07be0ab4175824f0dae0a8a33cc0710c8e401c33c900518120f0420a86af10231cd43868810903f1c3439a48118f7e33ec4e58b471f06293233cc0710cf20f0437fc413042a0d9c340c6af0e6919e603890071811191e21383a313950d4e4f883e715fd0c3611b82dc85e33e545a1422b815e030c10185b71675064e0c58de280e33ff4038819306220fdc20883df02c20eac1a08e9b0c3624947f1837705ea36420c9c0711ffa0eac188901915460f940c940719ffa01c4115873c857f0afc7f7422b82c20fdc584891f1246106435883fd071e109c3df87c10f8a1f0c3d887a10eca1d341788aa307ca359c526883709ce1bec59d80c3024e03c407b80f31fc20f7c15682cd058e19e4340822706820d241db86e714f61c9c115864704f20d64186830f1d910bc63588419124a248468c8e4b1a9e0c54763863f106d0ace37d8734851312b435a867280e31cf40388ffc845b3dbc3d54071959e2c241c78fd307ee109c3df87b100e22a8c1f282af06a62934357822d0836085c39a83df022610a4160422d86120f6479b82151d9e2d1a038cb09071e2b3c21387c50f3a1efc3d38cfb1246247c3608fd31ef640941db904f14f6415c52680fb040e0bac178901f02f205fc15a82b30dfe1bf434f881f0e862044038822d0511415e1db9056a04b2b3c584816107ee0d041138237209e29ec144806d00ee2cc48318a4d01f63ec41038b4702e24092831cfff17f93dee3d88cfb159e2494490830907b20c548318a4d1f622d1c35787350df61c2474a8ec71ef629ea831c31307b23bbc10b80df1bc5418680587ce9d9b1bec766505f817e2e9a82ec837095618fc17f505b847a0d020f6c14503e207b42d780bf1539416637d8836a0af343c7ffc41b1d5e3ffc7dc4ffd9ffa1cf2675c0c119d5415615a869b05dd413607d8d009ffb) (q (ReplayFast.packedGroup 6 0x3fa61fc8fe88d7b1af410350658cea4192855c40d042942a607d8f849407053450150a784522fca158c3e3065902ce15880b305993eb60788f7a94c303840fe47b59bc6298400f47918a161104290456382a2158a3c3c7870f6a1e42345c68b1f591e4618583870f2119f630d867ca14b0e1c19650a396762a8c33f8b4a8ffb34ec2db87fd094e349c81a508984724222850c3831ee1427e12d83b11ef942760aa8bde9e930e0c7a4509b84760a8a84cc3991fb1425e1f58fe720a51a7600b8011023d191634e86450d8d425638085610e5140ce0609032a1271a646fc5091870e0d6a847c697182d3a062018e809aa7354c744508d8dde2d0a845c5f71f6e1ae439a508981c60b62371c6e30a260c72843c3831575421618c8376a1070c2c1955081892e0aa283fc25b0822353a83ec31b07bd41ee00a800701d141e600a80e8a0e302a4838507787ce1092761c4091d8541861f39060940705445015075843e08841514fe782aa3f9a839c23901c60b72838c23901d1350e2068d42a0df1c3441b481f82ea07123b3c767084d1bb620a881e8dd71bac37685d8a0db1bbc196506b8ac23c22819d033024d40360a6809f17a90cce12d8e6b06020f741994f99841205c47868f990e5e4032834c40105e1406680c877a86430e6421142f7862e3e62055c2f701550b1e19082c6a0b70b6430b905aa0cf0da417e5065856e34e416d803f20c71844125505b8072092a82bc60d0cba179c3794f499e921fea829c3eb0b5e05540f84e91856e3a427d3c4051f4d3a464d58e90a01f1de40f84e45808e3912758c1830b7e0d6c758820a9fcf354c1964fd3807e39325b4cb6918413f0e01f803d06813e4e41b86fb06b535c620b8d709b232c9c6c880ea9ef7138422d85069ccb0f94166466d8cda138272fc00302cd33de1a2804306852c9e006800301d500be00c800b01cd00ae0158d67005d20461fb8b2680e31bc461f402f805e2a8c5268811163a01c41f289cb19ee1cf420083a3083e1efc67d8f83201d33de4088b1d00e2272c5268401005e2a8c1f2802b16120e340b9841f0f7e33ec3d8820701e220dc35f86fb06ba093c18048119cde204219ec33d00720d02408ca4d161233dc1da83b31396204453d4cf78056102c67b4b2782c2397c77749b9937215f42bb8b269373270c2b989b8902304840b9807317ca20445ac4bcb9046369229dc5910a752dce08e8f930d7e20dc7c884e300cd2aee1fe841e9493057477f481d82ee05cc52448179cca081a3dcc5ed0bca1c3a35ec7730f0d19c63dc88428c0f18fc38743338e5e0cca1b9c22304420bfa19ec34120060922199c2f506ed09ae0d1819d003d08ae0768ef080df017403282fc80bb1af4181402b805e01bc090802b07520eac1888415103a2d641158acf07ee0f7c7f3800d00ba016416086b51fc508ae0908f7b045506f62c68c0e80570dcc39e806f04d60fdc0de81fb0402059419c833d0b6e0dcc55d831f17962e9c60b8bf304e6181c0158acf046a1e343c78dad102e1abc60a833316b2048c6b484ed0c4e3d446cc8c0a866709cc360812105260a7c5fe8333182218a402c865108ca025a1b9c1bd005e01bc1f78739174e09ac0fd8d5706721a4c5f98c13058a2a8a135c02f037a08ae5b98ba6837b06f439e802f04d606f455d8acf04560484273901d178203ec52643338d5e3f8a135c02f037a1cf409084e701d906f6207806f07660ed41f7802f1a763f0c0de87fd0b6e034c0ff815d06660f7c16085ef0bca007c135903506e506f603783b3076a00bc09081bd0ce13f0e03783b3076a00bc0908f7b0ce320745ac40ab815619c240ec81d13953dee7e18035001a039a55dc06f00e20edc55d48158aee2cfa116c22d05e108ae037802f15462b3c1578b1d07ca0e047e9841f0f821e8411589cb0782191c7bd88150e7908ae1fb8227067208ac1634f7b805e2c74037838115460f9420f87c30ee61f143b2812b005e2a8c1fb822b028a3dec5a1482b9056025a792c5b707ee3c92827c5130b4541061fb816520b540d6691903485e30f94212406f85e21cf403783f7204b103c217501f8f0e40663b981c48fff177437842f18e720bc43ff500f8d022d1a803c6e7028a158a72fd0031cbe0d02801c3410c360d127ebc69318253eae276858c987f0fdc0b28347007e07ea4f8c7df0fca12dc2cc8520923f104c4f8481d80e629ea33ec2a3055601746bc44a989520f7a1a9d021059901be504806f083a0bc6038881d139507b603081aa80df2c7403783ef159e3f5c1f682af05e207b418483111612100c1e841ed817e0fb401787770f3e07b482042f1817e0fb40178343068a089c61f81ec814710946958c0680df01bc05189cb103a2c72092cdd900063792051c071163901be5048acf0e720d4c6f78fd713962d2c7d582f11246247c15786e7063e2d0c05f83ed0b5e053c7ca85770efa1dec3b287a50fce049416682c70a4a009c039806f0cfa08d42cc850f0f1a028c39f4fab881a3eaa7ffc64b0d91266e1d281c686a737bc567840f149a3f5c50482af080e03ec1788cfb0f4e0d4c10382eb02e2093c4cd4fef8e02142c2b081830a751d163a2807a85e31ddc1784fd7805e2a8a61fd021058d2dd61418c7496e72a8c05f8a0896cf2dcc5b3828316e92ffe61f8b5b17fe09fc6104f7b8aee) (ReplayFast.packedGroup 6 0x16f420080fb1431253e1808a0d076e1f4211ec3f71a26167c2708eef015e05842e58807101a1d943e48a17076e28346b2823d00da09647f1812b129d285e3e88301142e3f8c55e4a0d883220dc50683029433172440687c905e229fa4b7c96f08b6259e2b7857912cd1b6e4a086da847b0fdc15582a9047a3594270859f1b2a080a50bc427146a1004178903f14a11b761748ca486e719cc038873906e61b7428a45e78bce176c378438b843e089450c4259978230547f18bfd1812175c0288629104e1e6c12a838b04b11b764c185bd09ce26dc2e4880d0f92285a1b9c5c109da06f2118c4e704621ce41b984ed0c4508c611884f50ce601c41b9855b1466058477790470dba3762519c373136e03c403882f3130715ec2b7898286e713d44db82310ce601c439c83731dde28cc36ec4191d22346434182370db928ce0788dd900b2018c2768c3f00ed0dce1188feb0ce601c41fb86af0b8228cc20c88371d22346481482b706e6046c7c78dfd1f9e35dc7a5870e946726dc11880f10ce601c41fb873909da1b5436b8eb500ee3dbc11b8fd4943f15bc52346dd8dba0edc78c4a0d87ba046203bc5cb100e20343b287c912823dac03b4941943e3d6203bc941141a28cc03b81289ed70594791ca35084d3a561ff8e94987f08dc7b54a1f82ca101c2028aac943317d42f1901a8463139c118841907f603c433980710e7226ba50bc6d1084d26be4db84ed142e188c17989ae942f3d642e586db101a1f2421382f1142d1b6e57d8f23143d123e2b28a4a846313d411880f100e20c5639c84ed0dae188c247872318210bce2de8401161908c6357873507ee34ec61f84e70236045411885f3062908c6357867307ee34ec39a8c3f09ce045427689b701e201c439c85c10dae303c2c6858702c23bbc2a380eb006a077401f8231076e0bcc50c8dab02ca285218ac3150db6404c1a4903103f530fe03885c109da139c80e8eef03792bde1fb85ed1f7e3f3a51ac3a11429123e21387bf19f6123c4d74a1994323d64202895b150e30fc57b4a199432250461f8a3486b30ff41ac45158af614527d5c4071eb13c8e2018f591475285e1c78a169d2b0ff450e4dd787fe0bc450d46238af2188a61fc0c31e5529262018e9484631abc39a80050016000c08f82ff135618fc1db823d010e08c415549b78b52169c59b49af8af22902339c6af0d02170420a87350ce6162427689b7181d1bfe02c84f509da025a339c31107ee05841d581188a2b15bc4d7448f8b7a3eba0b2c5bd08023c8a09cc5a109c101c6038883e82330d1436d901480e301c40b286ff187e106c3578fb907ee34ec6eb85c10232145409c8de3036217cc2f085470ce504e61fb831302ba123c09c45158a2a29247a5cfab1e9514567e58515219e378a61fc41b0d5e3ee41fb8d3b1bae106c7f88ffb218e1ce41e08237187d1bfe0b2807107ee106c69d86af1f72170434083111a121c1481b83df0232162437f901502ba37342f086738de21b5c33245dd8ade27020b2cfeb00e3359c03883f7083634ec3578fb902ca0c441ef8673206e3ecc2ee50378d5e3ee47ab90ca8bbb044c7df85ef0bba378c13585148ce70c443578fb90e0a3424863908b07020d9c10980f1144619ca792c57b0e55288e21387c70fd6434a339c9351e4a288a0b2c4e700e20fdc20d8d3b0d5e3ee40b283810da219cc6ebd0d104291b461d1838f1359059620d8217218e05946eb8c091dde106c7fd90c70e720f043688c3f89da20ac8664a499bc60c4c5244a23884e1f143b29037024d1b461fb8a2282cb0594604467387ee3cdc7778c3f1f961b747e141658836059410a42318d5e195436885f70de212b41188672a1a715ec2e55037931e030c4df4a6ba06e109a0b2c16508363fec1fb873903f637c401f8a6b0782433636b82a494d7106c7fd86af1f720fdc79b8429076e074c7df8fcf0e1e3ab42768dab181e15942bc8a6aa197084c13584af09c213b4033508b87ee059480ad00320293f1e2dd853684e300347e34071a19a0fdc20d8d3b0d5e3ee48638739107e359c10a8ffd0ffa044c47d82711c6a0c44382836702ca400c038908a84e323ec4d9827115f6432c2a386d71e860e4c1fb816503f637c401f82a5078206cc5ad50cd8d5e3ee4863841b07ee1ce46848d671e6e38f47778429107e37147e58df11bae00fc7df8fcf0e1e1bc47568c3f076e4332868c1950326433e2f985e90e1d43363f68a66a1970fdc0d88d9102ba07ea038c5ef0bba01c471a50c9801e000c0b642e5880e0b92695ce771a560bc2863c10d107d3a8616f80431d4143160328552a12f1bbc84b43d18ad605d480f8f8286af10347bf42e599f61ec41e8820705ca0d5a582c6f91cda07ea40ec81d16091e1e2028786a1870e4c0e3461b8c361bca846d08d15e143062c38664a17f0bcc1b550bd875a0ecc18e492f8d3a24bc2fb4eb580b23ad404b4ff980ca35e20f6d0b503d9207640e8ff8a177037c1b6c15f03f504fe1b6813e9e930ff47a450b9974e2d640918bc0a16f16147e250b5802a003c08f4db99a4636e2497c92f0032047a859c31d07bd0a8e15182a10126196a858c32506462f8209fc13f215f1b8418e4eb1880a3ac20fac3eb0b5e07d27e0c25107223f0474a4a618b6e057c53042f7831a0bda775ceeb03fd42b60cc805903c9)))) (q (q (ReplayFast.packedGroup 6 0x13ac4804b918a3a2faa488cd790549243e64c8c55058a2eda330c3f11d09180e2058dba853b2fbc14e85790ae6244214ec6611722313414f8297187e09cc6418c7300ae0a743c687931b5a380c1a7834d195231cc31780570bd217cc728870e853b10e43308b91189a322c14e8c570066243c6518603053e320c13985e10be61a8c11a8ca7063e1bda626cc4d1875243e36a8c4d121e30ea626cc3f08d210e46154333882a0cca61fc43b1865198621d8c3308ca17a42f08661087230ec2348c2a972310e421d8b91172e11942f485e10cb610e421d8b910dae2e5e61f846f08f211d46654b9197221b5c5cb843b087240b45c9c46708da2e4a5cec9170dde23ba5cbc43b08722e5a5c8c5e10bd211945c884390876313432d8b9c972317842f4846508762e44233902a972310e421d84650bd217845c78b9108da196c5c95031887610fc2a8502d971e2e662398b98a05711cc32d8b98a03730ac619846b16c13fee2de84051419308e1d98c229d7b17842f986f09cf7105c10b4c398b6a348a5f7c43d087e2fa62e985a295eb11942f485e10dae196a487c4650bd2178432d48a586220fd475e4195887610fc452890f032a2bd25ecc0c11cf52cbe049849c95eb15ec4374add8da60b72296c4650c16353203cc12300f1147628e8be90a6230e228ec52f0a5a2fba28cc51d17b214645ef451d8a3a146c6184a7995ba29e43258a6c95bb19343278b2e95ab2b5457a838915b93fbe4bc867f12d93fb61f981fa8c6318c431d82a49fab0f748334fd3829e40646034d9d880216f46ce4abb871e2aea1c3c1731b3e0e1c80f4fcf892e3dca7e6c33b1fa537263178dc88c4f189c3a04b8b9b5a11625bbd00b19cd2dbe5bc846716f509ee13d8b6f171609d45bb427b9f9a0a0413d8c509f9b318c13b8c7c9cbf003c72f4fbb9c1a17127dac173080a0b3a7d9c5b504053eae32683910e593e761f88e329f1f1b147b5c74f100d3d2e25e85ca9e8b31ec7454edd87c60c82123c5bb0aca171a122c245048e000c2ed826e9d2b16fc7f74e9187623ed21afc04f06bd387e1f38e1e9c9310147e642f787620bda35bc3eb1e890afe35b82be9c6b0fa476e406180c238d20c4c431031138061f38e008dbb2f3c36e8c729c730fb40f94e1f87da2a4270bc2211c2d380670581f28627056c1894ddd81f63eaa6e7c4011f0536c60328ddc9b2b10046d84d2781f640aa68cc00d0006039a506ca0d0b91011e023844a945b17dc15d8a2c9a2730fc5cbcb91172e2e7267fc3ed03e1333e1ec83d3068533262e58c7b897a109a630c015000e03aa09ec13d02cd313e10f8c4e84ff2d64608827f17f930fe61f8ccf08d63352627c22305b5313661f8b91172f11a45cb4c3f88e211dc6644ac38b52169c561471d8e3a3042189c51306252e26306861106852db62d38b1696d733f41784b678f7a1f1a170c14f0389011e02382e0920b16a42d38904964b0fb47ce4af98b56169c49e4ab987ee40f41a28343043e404a529c171059d28d620382ce8d3f106c34f821494670ff42c94315843e0c524d7c5bd0ea6082234fc41b1f723cdc684869f21a126262bc8b2c92830c44413c41506e90c4e1898e48904b16ac2d48a00903316a44b646db800a000c08f40679f72106c03382148d3f17d42f5870e80a713d402946518fca1482310c5ab0b4e28122fdc5790aca15bc59245d78ade2d0218ac221054109563bc8e7680ef2fd41628c2280e31054382908480a701c435786c10b82139c27686d50dae16e403b805300e21b5436b807704aa09cc35786c1181e304c6088c150bf61884333869f0f7620642bc865084ab139c27685c10d5e16e4360825500a7161c295853f182630445e08c15181a188433380531432116212ac6af0d8209546078c1318222f0460a8c0d0c42199c029846d0d3e209470042558d5e1b0418a8c11178230545fe8fe30c4a175c02888270f3638e412a8b59007236aa18ac9890fa101de2e0807109ce16e436a84ed0e721abc07884d5146a01dc5298315181e161c3408a3309ce26dc36d89af12823a52529c3f5061a08dc7ba8af880ef1ce403886af0b82139c2dc84d5146a03c44db84ed14a6156c2c3868100ee28ce41b8a330b45294e03886af0b82139c2dc84d5146a03c418a8c0e946b106c7dc82150b46349c36f854d0a2d28ce2a085869433209434f45dd8af6177201cc05f00720262506c783041526263408068859f16f4167820a92df100467f45dd8aca177219ac3351f750ce61888e1e850f077c19c81e4850b25bc143898904f20a145b3428792de0a1c13e8b6693132dac13f8c4c92df25bc4c4827505022d9a4c4cc7b04ee2e224b7cc61189e09ec5b6494f8af615e44c442e187ea010402282e0832b06542c2855291ab09d45f9483d81f62352339c5a914850dce2d48b1284b316ec525423d907a109a038c4f500e108c669d8fed07bd01c6357823109ce26dc339807107ee1ce436085c106e605847778d130b3e138427686d7129e359411e8feb0896285c244825912de079c0ee85450b0d096631182590b9216f4506496f8b9625bc7f18c1114a6193c55c4a17876e40b2506cfe317aa302c28d8a2084b309644b7c80d0f92373a11ec6af07ee19cc118837302c2344c2cf84e1129e1b5c27684e7136e01c439c86c1047a25bc18a8623143e) (q (ReplayFast.packedGroup 6 0x1bec2f742498812092232fc3a71b1117ce2bd85ce803b102c00c83f1085e0adc00e85f3217a0f7a2f7c40f0e690a16142801380320fc40ca85e90026102c15b8efd0ba212aa009c0190bd2004c7ce8d78850b0a140ca80190876121e2f785e90bc217cc497843d832a3d5a21dc40b1a9d10e606d82d8805f05cc7fd4019805e00645f7892510b6065421d843d111e233c2d58f2110250cde3bc880321a500be277802f17de3132126c3ed180d09261d38e54803300bc5f78f13003213b44804019849200646f6843b032a3b547f688931f510066124840f096600bc0ca85ef0bd20074009800b003205ac7378cf9066e09bc21682c08493233c5f7802f1e2617bc2f086910016006442d890109c621340758bb9121504764248b6904ea2dd2017c00b0bc200bc124824d17de24942f782f3050a1a4408e8ebd08723c6486a884d173a312221ccbef124a09341798285023a10e42f485e1005e19740058019075e20dc86790d501d6141c7f6858503aa3d8221ccbef124a0bcc2f485e1005e19740058249049a06542f7801d002617cc00c8e17050a24bc6d58fe3116d00be12685ef0bd217842f9802f08720fcc142892f21aa065421d80191f523f6a21cc24d17de2494142811d916616f408e888e850b0654005869e823b16ac7968af4805f00bc36b824d0772102c2598bef124a17a42f0865b032a10f42718487120a0a1408e88030b920a762de88b2850b1de457a888e805f09341dc840b096600bc142829d0872213c442905f118d10e621d8439165d0a161dc840b0966223c2ad824d17de24946b388b3119e216c2de8f32849b17840058285011a0ee432f86d70556237c776824c91bf0a141dc808d0bd21784009800b05560aa41268e5b1af1197e14283b9011a17a42f0800b081e33e41268f55055510b60878300850b13bc27a85e10bd2197c45e800b0bc209240ca85ef08760074009843d0be600642078d4109c204c408782c11c2e0a141d7842d2165234e0ed81cf0aad22ae2bd85c691530fcc71948a197de0bcc49248938016006409780ea832b1abc0ca45d1875e386a2e7cdbb0d6d0a9e3808d1e832b0a9c0ca8d230ba21cf2153c2a71126173c27488a0912713cc2e7c2a7112606542ad85cf115224922e7c5cf1a4522a648b85cb10061de442d88cf1f2a223a450c5b91a45213649588cf0cfe242a21fc3b909650a9e1f9840f112606542f785e90bc20074009800b00321afc16083df054e092432e8e17087e125c3f688bc887f30e41f9840f087d0a9e20783f3003217bc44986bf05820f7c61c8195054e10fe450858c854f103c1f980190bde224c35f82c107be17cc00e90bd09b620fc86a8c39124a24140ca85e10876004c005843f09de125c24a872f109a16142ac8d7706720da412682a6914300742f98e331a820c72449c8931142103c61c83f9032a136c41f88a901b613bc0fd858d03b212ca454c195112630e486a8925120a1afc21d843f0e5e21342ac817111ca22cc42d80fb135d2136492855b123a16ec2e1880119f62132450c89318721cf2426c8b3109a216a449c89309de17a42f0865b1256240444ec64b1821224e0ca85d50d7e06544478893124a156c2e5880d0f9223ec1f3842507fe2392449c85b0d7e239434c81951256223c492855b0b56172c4328803100e19d43bc874f0d8e193445e88931bba22ca449c3f10bc217cc6a188771d1223bc1d982370de23a1a432cf8f0b95214e0a280af03dd213648e8fb111c914ce696820c89670fcc2174195853a240427184db096630fc492829d107e14cc44e85650ade0652299c6bf187e249448284b3107e14cc14e85bd080e21342e4880119f6083407d856510a5213635f883f0a66101c61f89250b7a10ec21f855302e22832299cc3f124a10ec21f88930aca15ec46f8865109a154c46981711ff512ce61f8925120a1afc34c843b087230cc61584db107e2f1439790311886239461f89250b96201c3a7880119f623f445588a1115216ec2998e3109661b1247ecc3f124a0a742de840701f6082c29a885391fa13bc4295085880241da833cdcf19fa3d4a7bcc5ab07ce367237fc7e3100d0bce37f90d5120a0bca789c46521090bce17986af09da1704005869f189b163462642f385e622ca723c4191e250bce86c843b087a1abc27080f105e52d3625e842295eb216c79a88ce8dff223c86c83e70dfe2bd440687c9157623d4401877919ce05142f485e10026002c2f986f1122e2d3482984231ea623bc1ff88b306220eac4728f7d068e427c7234b4da1b20e6402988ee95eb16ac12385c90b9616f42bc856f032a240212ac2551005217e1ff8424909b10ec21f819b1ef11bfe21d800b087a006442688770d5e138427a86ff09da139c42d8901121603a403a80c11699213642f843b001610f421c86af09c213d437f84ed109a240457a906690df15ec2b7886ea1b31ce447d50d78b56204a86ac5b71a451e0e3c190d2a153101c85450d18dde3482866c6430e59432e3778bdea117414c3c0c7810a4942162c6829ca0cf01d45af8b5d08d22d8a823c16b03f540de1cc8426a05b05146f6502b88363cda781c5b71e053ac62358b629d0b0c2c1c487011d61394618883a708120dd26ddcd590b95332e078820898af310460f832517ed315640185c2989b0a744804c3f853a) (ReplayFast.packedGroup 6 0x5c00480eb094e039c2db801b0bea2d5a18acba5064a2ea2142c1210022047c11082250312002404b8f7d02460c54729819b10c2087c3738c5702421a74142832301f6226c453855f11450c8e46b88dd0abe236a18ac189024200240088097043e047c0918221044a3df40908ddf0d3a0a1437788db01f6228a142cbc3064a2efa0c4c095023e0c520abc009002e039c71d80ea8247048c2f185f50de1048e00b8009023e0044090807b1766039c482848d184a048c0ab84110d3a2f240c48399107a22620c4c89501f623420abc01700120044482821f17f63094111822507be07dc5ef832311d5048e00b800900222414246821f17f630941108223044a104c7be83df03ee2f7c19188e70746219a08fc0950bc617d41d486f3182e02541d48b54812b22ec04a88d51811025645d8121069a055a03dc1891176218414280bf018602bc00d85f5044a01ec46c887d0b6e129c04a85a307623bd428b407b815e01ec4308285017e030c090811f107e048c1d88bc101f61962091c83f082a02bc1108011003608941bb837517861c3409180fb035a2d6c43c852f113d047e60484150022005c08f82150bc6087c1b38fb90d5e354424c48618822088411186bf05fd209e4b784268cb321e404a889e850b01ec0c488b50cb20ea41d883ad1182218c46283e3104e359c448828519f6373c83788c8904f196420a8827107e08541b384db0e69209e45f812111221a744074659981201ee465807b043e126660981d1858a2fca04ac0090036025203dc18903a201ea04ac5b71a2101ee04a8b5909320e04110821f0da60a845fe8bf31822218403a807a893317c42f18690812b04842f885e30012004404b80950d220e0432c907483a30e04110849903a225040c4887b017e08841128f7d10f2087c0b8819b111216fc413834103960c52413c0bf07de22042008b6b041507460c4849910f602fc10f887f17e2024c44188270396066c0e888890ad22fdc1918bda904f0e041108225104d2fe60b681dc97e3062424c887b07020c5224cc0af1dde12645aac8eb0dde244a297c221044a16dc6f0820103960f4c1ba4499815e3bbc2f185f50dee305a0c4c4990311123620483f31a750d2e1628bf8831304841a68c0902af08845fe821f17e608846d582730012004413b8b5902ae0d2c04c8095091a38fc5f28c0f08ca07546068c0b00aa14bc5ea860903112356110821f11aa2ff224cc27302420024008821f04422d5404c8dc317e209f424c8bf89b8709cc0048011043e08845aa809904ea0a0c24c8c0290f722d405f887a9b4f0c2c84842fd88220adc18183f907be0c5c18c82fd01a2037c00f4d8b8d621cd2686cfef12991ede3f587b698b31f4421d4b8f97262e3a074c00d000603a2613c18307121c042028d0c90ef158462c47e79ee2082a1a2c31107560d1238bcc27183e1c5c610477b8b62053c43b84410efa1dec3f187e7096e16642914d7d9f1220326aec6bf060534be0ba8567059d348e08682128423105c08582109a0716a46ce4c4d882e28b2621c573088216b42944c3f8c1a357261cc6bf1ba52fbe2058cf897733ca40944b9d8ace171a5b4c3f30b6a399c5b481fe971716ec48b4b758e121c0c1404b6f8ace3e2a5b4d0ab124a3882424c5bd1a4d1ff620687fc8a4b157428585c51c1a149217ec2b705fa34e442482d88a6b0adc06881151de111f629a847c965f1afc7e84a2f86ae28ba3bac1c90eea108a57accfb0b992ae60578d72945b085c0058214941b407c10547818f0207c24d7c08d03cd028e1f380a29257382c60346b58b5e0554845404d8d721ad41404027804e09dc0268da704ad2496052803d0015247610b83d3040101e67ec8f1e8047012c0118078922f169c2e3490b8dae198a005c00b1a0524160058ab89203002c51648fd801640f2118c00b046123ee005901284d7002c13547b580161ed247ac00b1b1523be005902e8d4f002c35341938016064a472c00b1bf9237e0058de28223002c08848cf801638a2463c00b1f6d22f60058eb28eb7002c76346a980161aa2313c00b1e8518960058eba8bff002c7524061801601822fbc00b1b990a0600585f6803f002c00f42358866189a03dc625009a0a04013823504ae17fc1c9807a8bff17fc7218758846b01342ff8281004e1e543cc878f0eb608d41cf807a916f2dbc23a846f185122ce5748a850cfe2bca3eac62f00ae1f52450cb8b0f19224e0998f5a911f3a4c5734885a01607ca43bc14f03dd21be00582df05b602946be485b88be384a427c3dd07ae0d02426c00b01ae34ba424c00b0c2e370a3b7c0070edd17a62d583e70b25002e5f7800a8bc31004167443d8a6a30ca179c3e71575006615b8018853b042c79c42858f7e3d4a125c3a31445065670e8802803b0f8c1cb84228033105c73e401387c63d4a005c92505e61cf4009800b0329004e00e801917de24942d285ab1976223a005c40f003222841f885e90bc2002c21780131a820ee432e824b1b5622f20cacbef124a0a1414e828511662fbc49285c9100233ec207819510ee15ec7da843d01e2212439a870d11e9212643b8f4f1239121e4008246850b0d5c00ec28517de249400e840d032a08540b88fb90df621bc2e5891710021fbc68f891d0a8e303a00ec019032a121c6e9843b1c3620dc00e8fde8d3f))) (q (q (ReplayFast.packedGroup 6 0x9441ae459b88f610dc21a85bf10de1fcc2cd85a71245232e07d8126902f100c0b980fb102d11ee39d847b11f1232633a80af1aa91d1e21b84330e8d231e5b3852688f711ec2728908918b3ab432d4067907e137c03348c183063e9c0b48538916b298420d8192902f205c09447e19b3238ac7d945f187f235cc06881ff01be17c23ecc6ef188111ee278847b125116b6727852288f7231445a89150c9610c421985ad0ae6230423d87d90fc1231627588fe8bc716d41fc8d7301a207fc06f841b0bc523062188435096a12dc33f80af1ae6233245ac88d116a13cc42c48bf82ee21ca45ec5b507f235cc00481fe91771bbc35a48b786220eac77a47478e8e1fc429c48b5886210d482885b117b122be3978dea914f1c342ab48a381e23402437c437086605d429c452987de371a293c5270b2214a242bc2d1066921360158976862f0adc1ea831705b634e401f801e854703041518d268f6b100c76f475b9d122bfc6d34747886a10dc3a346a988223862353c38f07260e244d0434f84ea0d3a315c05708ce18ac6fd8df6892700ec2498d7a84d709ac10a469d8da6353234ac6ef15b51a4620883ad1c310a3e3a7879d0eca19340398f3d074a3a7c162828e8cdb0fcc3fe466b87b234fa313c6270cd625ec0aa89b48cd705340a889fa8c4f27a44d1814f15c91896335866c80130024492404d801201322fac00916e917c60048c4c8bc7002451642fd80120bf2282c00916d113fe004886e87970024426400b8012002a1c5c0090d4d0d9e0048db8864b002447d426b801209aa191c0090f690c5600488f48503002447741938012064a112c0092069088e00488e48443002446f41118012044210fc009118d0746004875a82cf0024354411f8012189a08ec0090c49037600488bc80c30024030409580120a0200fc009003d006e02a8e0480130024139801b0dae0c5200dc0090442087c6d5401798ba31e413c8cac802308a471a40098012431c0048017064a006c04a811d023e0fdc42b8011077a0f2c604409587f2047a00dc32511ed00262f185f10446005c10f80950872059c2828691001203741914009802e04740b385b50012006c68841678446005c10f8095087217c42f181670d2213fc34a41679176005c111821f012a10e411088cb02ce074409982a483a31b5c1124167843e074204ac1670be2178c27884e5012a1a44191c3671825059e11281670d3a08843578fe311c10896192873c823b178c45d80170bea0e2c1914017864a23dc00b811d00a6089200bc0170e79227e3808c18913715ec2c9475387c61d4a44cccfb1091225e1fa833887170fdc1c5436f84763dd21b4c36f06d20f7a36ac6d519c1225618b8efe86770cec72641b1800e000c0d848918baa12542c546b78d6e35645b7488b8732219a2e6c3e70f7e1f0467d87790b9a06e40f8483d880a20f2444c46f1725221e1ec8fd4910710646c5465f8812197a440c3db119d21fe3438e5690fb100c7e0487b87b23f8243cc2711b2121de20c89aa845b0ffc11640478c2a011a353c6a7120121ce1f18f4885cf100c173486b87323d12434c5a714e91a2e15b868a90cf2d342e3486187a63dfa1c5c3b7071510e61fc84388f4b16c47004753880242847d346f787060c2c15846f38b7a1ab63a988488cb310641ef41678442088c0b345eb87ce2dda2c0c3e5209914be1f587ce89fb160435644c199d6414224cc40120c1107e32584c087f72124151c0fb1a59005e00b88f6850b0f9c2d881f0844b005c490416788323aaa08ec8eb003600240b6888b16aa178c2fa86f7213a244a00bc009003604740b38225002e2d542f185f50de22f7a112c11d050a0a8c1c0822487970e8c1c788688547178c004801b0bea087c0b39010844b222c439822508020ff4457865911e108963798912823b244c2f185f50de20a1408e888b05460eac1e5838107ce16bc21187c10ef207c40a282250932232c3bf84fd10ad0f2e1fd8f370a5d0a8e1c0891307ce23ac82990970ef20f2c72c411d8e6e178c2f58221043e0a8c32e811d11750896112821f1ab50a1648c888b050a244c2b088eb16aa244c28586b4850b0a141fa811f115e100448c888b07ce088c3d288731b9e33ec3df8339083e0e3447847a5823e22bc48c85bf08020e2c1c083ab10c21f9a142c88b119613941f389071cee0324695877d079a1e9416687370509218e0bb8be490c3060c478449991962c9448341d189322ec40e88ba690bb16f46cf483d830621da379c3e7125519662098221044a069c7bb452f88020ff444b41238ae2245a08fc41b1a75005e00b812310d5005e00b811f11d113062118ea90e5512361148c5c864b103c1924367850a232a192c5e30bea34ec1f783238de62d5460b43158bd6178c32e4285924e19fc483418997760b1462e415798ba31e413b8b848247219c0aa885c823f053444340e7916e406a04ac5f10bc633cc1fc868f189d01ee26b8556802f053c0a8887e802304840048011002e01ec08f81230dce025448280e7174d0256475818902461b9c08f809500f60484004801b043e005c18f828501260c5407380eb06460c9462b836707a605ac0ab4367844208941bb83751a76153437381f70982146448943258442002400d822502d6055c1e983770a8e0dd2191c121043e01ec08f8123062a) (ReplayFast.packedGroup 6 0x237e4ba8b4716362b3446b8a4b0d5a33cc59c48d791ae2ce46798a0707ce2d1c4678acd07fe10943e0877900a62d048298aee91af2b344ba88d70fe2281a46bc1930e89233e5a38745119e237c6798a070b5623fc7768aef1232292c2de85c910061de446b48ff968e25d44678cf3140e16ac56689170de6292a46fc8cf168e2c6c47f891b09620b0c46f48ff968e23fc467491b94963de46798a0691ff2c6c56683ff19e6281c1f384250f8e1fac2eb85ca919f2d1c4ba874516721cf448c8a4b0d5a2b347768aef11fe281c060852f0efa1d94467812691ff2d1c4ba891914962ce439e86ad11fe2b32356c5bd0b521ab248ccd67122f1d1439e891314ee2b34684883f180a2c1a2d9c5b30b45245601d81e692270fc46a1490d8baa3342484c38f1b65064e20d8193120f0fe485d40e181c2355a481c5b71bda24060ac84a7106e3ba42d148ff856e0fc43a288a91dfa23ee35f8877087523e6326839d0e5923de7038f3491eb05840f048f382be037c7f648d7a0a62d023a2c28d09ca1d1458d88d7149627244ba8b39051a23cc2008b3920c2281c47a8aa1018641a43e2876511d613ac59648f5883210041fc82b707be0c2447a8b071a3a2bbc00e87c50eca1afc41b907f06d629dc18380731fe523d6200838d19ca05cc3df87b11f2523ce5258acd01f610041d184270f8a1d9409388f301862a82479d061140e0e8c21387c50eca239e2da88e7024d235e4ba828d16721d1458d88d711e31fc4503883f1bfe22f455080c3045a19fc39b8b488e8b1cec14645f18b6a17c2066c0cd0e891bae06686ea80030334000474b819a1d2a39fc0cd0e7d1f7606687dc8bb303342ec4741819a1d023a4c0cd0e911d0e066874291df0fe405248ed8c961caa3bdc0c10aea1dea475c075025523a614f809c91cf02bc67848e588822384471ce2b1b3233b2470c5d51855205e03a8816851b0a345a348df9fe22dcc54b428d93920a341258b1a91bb12bc52b46ab87fe0abc3558f9691b70ffc178428d851a2d1a46cc69718811f661d98fa0851b25d414689c90af6434c4038765107e03c4094807314ee1f642068cf891af359c56648d195de29dc1f98aa1160a429a3eccaef0d2e2d042c487d88b8b16ac503428d968e0a344688a4b16361cf420085bd1392235455082b71c8e03c41068cfb0f7e200400e85c515de108c1c68d1d160d23561f28d0309ce2ce2468c97514962c6c56685bd0802212467d87bf10020bc4550904d0b8b0f9c5038cf30bba26dc2e247878ae22b1a146cb470f0e292c39c828c919f03c461c428d92ea27241468b48918f16f446348cd9aae2ce2463ca071e5e2a82458c5dd11611e1e3c3897491833dac74f48b18b12303a43ac11904910cce12d8332851b21d453b807321a60e9432688070f3a1d3c147828d0d8e2a841278699087521d62de840b21a6200467d8d9f160e21be12d83ad06670ccc0788f988f0f27245258acd0f071e0c42446ff81f6101c0398f8488271934197839d1de509ae1248db10cbd044673d821503160442052c5b51cce07fc01e841304d6029410b431783a20c5a2a2c409075a12ca23dc7871b3d10de695867f019239dc1e690211cc910c61f88339074e087c1218ff686db2c145f9425584aa17f21a2c3cb06d903361a2886f0a8a03321a2c86f019a0d1420d8436819b10c447c80cd07ce21bc37f85bb08f610c41a2841b0a72246c38688f31e962aea37fc0cd10de16ac37f4345868a22c23a3c4150e1a14e2218c345116210c44378f9f0a8a10c46ff81711f3e033443785ab123616ec3a3443190de21d42bd886f019a172c40187e508622452328c70d04910d16066886f0b560d14328886e886f3cdc21b4431829e10c2446c3e7030616fc3f3486d882a1c1439a48618a223fd242cc70d11051fc61ff9060819b11ec49186510199038606980e1003d1d7623085528ca315bc48a44378af610da2a2c5650ade243221bc56f10d910c621884370b4e148a066c47b019a248a219c3e30dde231c21140cd819a169c48a40cd819a0d144588dff0a8a0d1445884331866116c03345458866151460640cd819a246a2d6c0530e79166e7f582208a731cd4357873c886b220c39e4345886e10d42de8e30831b144c0cf815d18a503364468345019a11ec218843710b2242449185bb0b5206340a289151f76148a0c6c47b124616a42dd8431086a06342e288030fbe12dc06188cd07f207ea0c6c47b124616a42dd8431086a02bc2cd40d7831a065c1e540cd8a7216b4066815f02b222c4328883e819b22c43f880d7019a1d723f8c86103f51d7618a8d228b5b0d1443785ad0b4e16a448145ad90de16fc7c685bf086e10d43ae434588f60d1478185ad124519460838101003d16b62dd81450b5a24521a2c53910de16ec1a288b1122a38f42d38cf311da23341f48d0911e6194451988f88ca329842068192868b21bc2dd8431086e10cc48a88590b4e230447988cf11a21bec4768fc707ee05841a286510fe1230621b8433118123462d38431086e10cc46786fb1f8e1fc43f286ef0a41233e2d385bb0b8e200467d8849106e238a437c47b124516b62188437086a169c2d646518dce194229cc53910e91bfe21b84351c61166e2e186ff096d14e648a859b08f610dc2198923116216ec48b88010fde14e40b88dfe86bb)) (q (ReplayFast.packedGroup 6 0x6cc5a98b5b03822d825aace210025111e020844716592d362ed8e2689bf137c62c4a2194423fec5584b2d9cea0b72592c2371fee34a2586cd651baa155a33cc5a9137d09a66b28ef71d5e09a4780867895ab29646ee8a14932b265c2b68994955f42d436d816a8c2f0b7c30b82d88dc71b8c1ef40ad803e23440564aa78a221b8c81c8094953706842fb8368947b0c2c0a690a486a31c941a8872c82731cbc09c4a198d323eb2009c6cb00251866271858c808f112430c804692371cbc48d49f58b2a3b5a4f0c6350aad27462b78a04933f15bc4e8884913c124ce18f82c31bfe151c08f8c330482331c5fb878d045d246e43f85f48c4715bc43344238e1a0dea1c5c5ab0b4e27d21b7c6110cb5004e6db84e7002505762e08932802736dc1b78013154e2a6a009c15d06de36dc27686810d2e0e2c00986230b96267c55e4013884615e42e58801101a246c67d87c90b7a349c009438b8d021abc15b888308321c0c38484ab0716074411d865514790dbe6db84ed1b6e1abc7dc87090e060e2c34090270c8e40ac1b7442395aa346c55784230f821de4586436f8b8216341de836f14312c3659189fd0a5e2b9a51ec2dd1c56187a4c0ca3d0ae2260257fc03b1a792b4e2de85c6958f0ffc76e4aada0a625624b3c967155a11a47584aad986a11dc5af4967985230b42388b5c92af00ec02281de914f066c45349338b1a027c4b38bdb125b24b449e8933029a255a32cc2b70cb129262008edc82bb2924815815d1b6e2a9c0298a9b938e25142de8a9b0b8d2a9e2768966953720343e4896508023b744ac4a9787f223442fb815f0405295e36b8bfe949305746db868100a61a5c0b283bd1b7a309250cc3bd02ca307a4f4c5c119e6141a4d4c5c10a0d1b461fc81fe8d4f16f458646899b3238ac0fd41658d4e26a20aec15d1b6e33cc4db816520561b2c34084ed0c4615e456a8c7b0b9216f450f436f89da1b5c84d894f013a2ffa0b2c15d0ade15ec4e2415d87f205743448db706de33cc4db86d10d02014c4f485bd02ca171c07d880d0f92004a4f4c5cb123720343e48a2507fe246c21246d18d02014c36885cb133f200467d884914751b465568389154d1a9e35386d08d13332436586971466305a17dc23719e905762e0841b20561a240ae82fb0d4e14e438686d187460e644cf46958d2a2c0a0aec6892056057436882fb99921a220aec41b07f21bb43868d6302ba069c17d89e88d1340ac20d85c10d9628cc29c870d0d1226a635389a88d133fc420d85390e1a191c1de86970a5632e463f873d0e5e16346f986c10d1233142328cb51986199c3148a191b9126a64d4839f15a528ce6f48ae28d97014c6db46898d0a1a242fa86cb1f7128b62b7897288a3176c3198451093927ee2b7857b126527a6188837e8d0f1a343438094938f169c4b949b5a0c6391424e49ab9772172a494c0d11251268e24a82a492f7361c01b849c92df172c794812a925715b42e5492981be047a493c59f01591b9628886e489bb13742ac49258272154a491c3e3210d23ee0cc88fa91a30344468492187f216742898cf103fe037c0b54013956e2aac1c18012923f0f6c7fe85f692370f8c51549198b0a411248bc391149123fe7578f010bdd1a7e34c869e86df0adc20c86b111061bb43818709095607441b7838a91f7063c00f48dd873a193473c42818bee0f7a0d2c2d905ba182c739418d831a3fac1408221034a047c2fb88dc8b3706342cd48f18ade2c5a46fc00f000605aa40ac5dd102a271a46bc3a311ab3f6476547998ae61bbc39644338e921e621cbc3970aee0544219488587ce2212468c0df003d23362b78a9a89373e44271863c8003126c00048c7866e3cd2448c6ef02a23b42166c0c30cfe0b3236fc07516f90e6e36f81410a2d071e039839b038d19ee448908082bb0ea411b83110672213c48f82e30572057400f46498c9219ec364481386160e2484b474591521b861f88efd0d570adc47d460786d61b843034111882e241c08845fd83160852158c2b109e217f2158c2b116361cec2fe42b192ea1aac50382b1154217f43a288d715991d161f688df149633bc2c7904c8d5717f439d8b1b0e8a17f47828aef16920ac45508399084e1f143a784eb09ca2cb459c867f1ffd17f62fe8739168e25d41588aa10d56281c2d58813118e03c446646ab92ea1d141588b470bfa2d2435583f31dfa29dc5a0856f1542172c403874f1d3e19fc59c8e3d11a11aae5508acd11aa435c3558a0691ab03c407d88cd907e292a355cb410ade172c400880719f61d944248a4b107e03c409380af018623322fecb4716361cf41588aa10bfa359c35545fd85622a842fe86ab91aa292a2fecacd05622a843a28d091bfe20fc0298b0702e203c4577838f0d56412443942b18bfa1cec58d88f10e8a17f415b84190562281c4ba88d791ae4184260840101e239ec52542b18b6a3c141fc81ff15de0f7c5a0814507321bbc18484271a4a0ac2478cb1b12ea1d142fe8acd11e2281c1ff906111ad23c646f8a4b01f60ffc7828d7315de02bc1f181271fca109246fc8f111af139459c48cf87d607ca2fec8cf0e722d1c4678b1b11ae409c52585bd08020adc72380f1041a33ec3df88010bfa41dc50345fd949616f434585fd1671235e5a3897516362b3446b8a4b0b7a237c50383e72099) (ReplayFast.packedGroup 6 0x3b0c4c9834900260fc4031829901160164077408b80c6022c00983b90692170409c804d092e27ec6074139979624ba031c01307720d240268139135227ec1dc83b3155e116c21583f1181e125403184848273111c4d4808b00260ecc1dc842b009a0fc42e0845b0272125411d8291132a237c13184590a821b94242c92d17a91166026801307e215644908aa71ba224b430984519b7a2f7a11dc139092a116c24282a504762d9c2ac872f1ef612b42fa4447802610ac7e4801306920ee41d989a908b605c42328273009a27ec60784950a8e206434b8dbd128a1c4461b8ffb0f99022e2e0808b00260ee41a4882304721b6c00189a908b604e44ca89a286933cec009840d07e210bc5aa8013081a224c00983f116aa103410a819f1ffa0d2427f8239112a103432389a907be0a9432b8e7121790d26009840d042a067c48f83dd05760ecc2e086470692022e0458506869308e4009840d054a3ab44d486570bea114219ac4cd1cc50c5e600827917ed0bf647d90b684db184c1a440ef81de376416c42658c5e116212ec3b90551038e15b8d4b211209745a9822281ab099407183de809b013413680130ba20352136c013009a1b8406a42678c06099417e40e38632099c18b40d58026013420582b707e241bc39c8c39106e35c435f86ab01e2046c37d87030e1210ec70d8bef07020a447ba868707be1b8c6bb89b713523f142ad85cb100a1d3439480d50d4e101434a40d594561bbc523404d80260fc40268e331f3e038c07880d509c6161460789b70ade287c37986a7080a2ac2071c0d5009a1614276801307e21a3409c84e31f3e103c2178d41039a303c0ff80e30d2e146430e404d81aa13b402641ed866a0b62026c04d04da136c0f686ed1ded07b613684db0dda004c1f89025009a0efc009842b04da135426d80d509c6170422388af03da08543398c0f0af613120f6c1ed0b36189a223c26d09b6004c2f780d508b6119402684471126085408980210a8e26342bd8933180109b606a84e308b6013400983f1081e10bc26582691c2239bc1b186ed0ab2370435c8921217203a413644cb80260fc402680d509c61bfc71088af0a8639bc3868deb1242027c34b80e30995150e45784e30a8604e2457c497092a09fa2a1c1711b0209fc3af8c0f0ce6150c4c148698e1a197a223c04d088d1bfe71084468ca7190445386528d1b116c2ce88af1f5119ce2c785a90b4e2b0c33986ff137918764128acb0de6291a263c19b00f513162b789830de6265a223c8691441050e1ee81430bed0d9e2ce855881c718742238df51ba1035607184db09b2004c0268ad50b82103c39c86ed0bde198c28382690e061c2448d827f0d0e21a41b380d513d20b744b382431c890d9e3318f9f042a253c2a386c314f9038e009873900260fc402680e3013a170428384a706ce138439788d320490d9e28384a70912117c01c84d705ba21fc34684c706ce17ba071c04d0026388485c873901ab02bc00983f10b82198c28384a701c6035426484c5209e007c230896714aa09fc1348065081238cc7a08365085d295652a83fb141d2b567648f9f0139288653a856f15a927a652a86f3141d26566ea8d790c76384a4c9c01313230fc4812492f812e017c7a085070e5e3e4244ac2391c95013600983f1009a4092318c237109e34a203dc6ed0e1a01ea09cc45b0aae04e47e245438de63fec2bd8992890b1174035436f834222520d5c2a906de0a82026c04d00260ee42e0858d09da013400983b90b82163424a8485092e10ac1d983ad07e2138c0d584db09aa18c40318e370b723c6a031caaf216a07b449081fb0a86156403190af0e121c0c1529039047624ba318c42b042a151c7dc41ab80260ee42e0804d0b1a138c24a8485092e156c21583b3075a0fc471090b9132203a40d589951c26156437182d1054a18c46bc499581d2375439782a520e23dea4c8d0b91242037c37282d107be26447d48eea9323134c39785a30ab216940b88697132226544cfc6ef182d26565558ddd145526465108ddd148d1b9615286e51f5207fc46f8ddb1baa1562372c72f0c623fe42ac4451812a0b4e34b86e483731cbc2ac404d809a1ce400941ab904603a40d5404d802610ac1d983ad07720fc402681b905a613640f689e90db6155c2ce85a10dc6138c6e282bb1b7e11441b386570edb08ec15242d3837201341698013085608542e084e309b61354313cfb90b72364a0dcc0131c4201341dc83b305a6027c1f884e3104a06e404584910532374467084cb981e20944c185190de62b2a0dccc0f2172260c05785bd0de61724400880319f61de44cf81f303de0f141f5820b03722642026c01307720ecc169809f08561704283804d09b6136426588931d6a2f5431380e71ebe1db426282dc912708540cf8220899741cc346891b1c6d01362e0850700260ecc1dc8e21132a0a7c14c8697009a132c26288930c3e016c230891b0aad01361f882dd05b21a341ee891b0dca01342f74995981e42e42bd8983015e0fec4ca4b678a2617dc37142d380261ce416949e983da3f12169c01307720eb41d9842b13d20fc434b892116ce3f146f5813f20720f7c2fa865704760a9404584911bb6187c16981fa96cf202c6b290c48aab0f7c37190af0aa906ae83c81aa96af0adc1f88ea31aa92d4e83e80948367))))) (q (q (q (ReplayFast.packedGroup 6 0x68451d42e3882a0fd418883df057240e41d382e30862241412480651b110bfe1d282fe86d300bc19bc5c111610bfe402874d100e1d3c3268d3505663c9215ec2bd05250bee18883a9046e0d048038e9880ff036c1d482371a52213c15c832500fe097c75c42f5828a0b2a170c25b060d0b2e2b3881e8503361410a424b846e2c94429834680df042c03782108343101c697419587ca0f8c541415d87ce16ac2de840102ba171c4338195059d00be01789bf0342359c0178a430b7a00bc869880119f6367c0d0906f1601074633f8b1e82ff0e4c1f4830b02a241b2017c1a11ace00ba09dc3e51a560f34140402f827600bc4c3413b805e04ec0e885a90b7a1724403874f0eca200c3ef87a1002606844e685cd20de092c74f893510e226b40618ffb02fe05e416584bb097204ac7ff84a300660332125c013131d0746017813b0aa21a4c4e685cd182504ee0d088590e7216f4017813b0b5217244d9880d0f92263c1f28abb135904ee0d088830e121c0c35888590e72106415b81d109560bec1de813a83db0f94681402f83da00bc1258a3a805f07b401780130e72293c349859b182507b601780130b5206842de81ed0b9220044068cfb0f92367c17f833705c20da42d485bd0b92201c3a7876510061f7c2e082f486d341bc1258a86866f16f46cf81a110b2111c200801d20d2014c54042ff8b7a16a40f685c9100e1d3c3b288030fbe00bc0d085c10e720bfc17a81a1005e004c83785bd0b5217244008cfb1b3e2a2217fc73905c316a42de85c920de0b820f6c5bd0b5217244008cfb1b3e00bc00981a105fe41bc2de895b080207b217fc5bd0b5217244008cfb1b3e201c3a781a10e7225e4301867f0832258474f886f128d0bd6061867f0976049c362849f14310afe12d8f0d06ee05c46658886852710446e341ed929211444ad41bb87f2036c69c81bb0d1d00be125802e83770fe415b80db0c2d00be01781bb1475070642c873c837716a42de88ab049600bc0f685bd100233ec215415d87ce05742948f530eee06ec57a415d99ce0f9c29481c11ea504ee0d082b708321ac44418e4705fe1c247ee815d056e1a0c17d86850bea220a017c02f03da068420584b30b8204ec1d9810f106e1afc182870909de1f4472e858d124904ee0d0802f09ea07b4205813b0d2612cc1df8697021e20dc18282bf0bea13bc14882950526187c715813483db41bc0d0413b87e60adc06d81ed0cb210e41008fed027608e40b541ed81b607b2170c80119f6367c585402f834200bc4ea8ebf14360cdc73b402f89ea16a417a8551005e277c50586ed05c215ec34c8864805f00bc4f942f58342154417a85bd0b5215ec7da825515110bd62de85a906a615ec2e388030ef239dc54286ed0ca221a41f782f506d1154675f81a086a716f47cd43498d2e32c2170c67f14150a0673b80c906a508061f980db08723a847f641a982e625820d0c1a9158a26dc0d489bf034206a417082810af625b46ee840f0b9620143b98a431c4203c410a8f3b1e5605c41008b00850315ec0d481a1002625b454c8a0104c736ec78f41a183522b144db82e106ae06a452181a9137e15ec2de8fb5146a06a458082e1035205c42e084ef0e1a1bb40d08b01140209247cd8ae8835306a42a8826305020d24061899d15a219fc56885a90b8215ec8698f2b1006219407887df0d3212ec24f8f7a8693098c0d489528503098c0d4801314fd098e2d482e10352154430986f30026187406182631306388407881270ec61d943ef88070b92165c25d867f139a15c45a24263818616a437985cb1e5603c471088070e9e1d940618a4f0692166c140845b04c518762d486130de6004c4c78a1b081e434c2bd8807100a1d943b9861d107e03c410a8f3b024e05c45448201815e0e4c100461da066277a309c0130d2634344bc893521a615ec2078865100e201434c874f0e9a1bb439a86c912c21bec3268393128e1ca46118dbc8c07004c4a645518e720b821a4c0c3130e23ac52041a989de06a2100cd171fd906f62bc8980835306dc0de41a187e6135c1a481a9034216341e585510b3a08022e8c06b0239173e2e789d48b9b19fc4c7459b8cfe286a2acc6b9202d06f62e081bc84c71a6413141b78af615e47734195836e0652056c5f70159150e202888c868b001c1a245298b561732262c5bb098914961f58a3c8a330ed447a44ff8aba2e2a276c4090a51137e305869c899b004c15844cb856e39aa0f6ce1b056e102c1f881ec898b169c292448588021f9a22cc3ff144911461f2889a888f0dcc2de85c9100233ec4d9842b9b3e2bea1a4c4ef09ae3d02170c5c102cb1d1c0b2429987260b82140c67f0d89047e08f821484c7200c68788068477085c1ed89271239059636583bd02bb059460440ef97ea379c60d405d88160adc3ae855309be017206ac2b701a9013637185a28027004c15b804d1ae22cbc83780f1138e2514353840512c1018e4198cda8027004c39c8013081e0fc42178063002601341da86971b7a305a031c06302ba1904026801311fe1bb4386863b202e06e41248697124203ba0aec063009a27ec4a3815d013a22bc607415d80c601344fd894704fe1d7c607413982e21942045d0af0501018e03184e3011503be496809f08a1022e4c98063002601341dc83b319e60572031c01307e2) (q (ReplayFast.packedGroup 6 0x1d3c3388af305fe297c33b86750d92192c2718ae68cef41cc271858b10561b7c57346718e7219c2339cb6f13dd19c61b486278b82139c39e451599e60da2252c06112b201844d384a500c22a1446389ee894b0da4336842980c2059457143d393de3ccc54240ab907e106c7df80ab08523ee21aec70105cd018603083378836350436542c18c9a0cda030d0c7058201821a2c70107220d74338872a866f1c041c882e71d890b060098336853316ec2ee86210b8e200c3f28d21138901861e98299126a20fc6ff811300c20b040b8894d127e25842bd83ed07263f4c4b9429987a620fc16080f10532263c86b897e85330f4c41f8dff0226018416080f106d20d146ff8171107e03c42bd90d321ae20145448a9f0ee60a621a2c57b135601d427189fc80c30fbc18883a709da018467b80ab1f7e21b43ff42c1907e044c20d8ffd07de0c8c1928345074e0b021e9c165066e37fc20d85c10a2a303c2a3853885cf1ec43d3839110fa0b9c3da43cb8ade3cca1a2c40d09650c8e3fe802e84771a6c25286e90fb906466dd8f3482cb431c0b2410d821a3dfc69183d3031606441e5834504760c8a29dc53b0ace1e1a29dc9970aba2662160c41b1ffa37fc0d888fd107e0fdc57b82c1202905960b2862715550d862d38aca82cb189c0b284cd0a76064c1b0880d0f92109c1d189a68a7716ec1ff85650bd227ba0b2c627083a17040e1885f0f7e1f1c3f787eb02ca106c8158dff0a720ac40b886fb0b76159429d824682cb189c20e81c310be1f1c3f585c106c2059415846698aca0ac232ec55d1e61194601a8de48c7715942f4449f8b4e127a313c41d0d9518762d389c48c270f944c7436189fe2bb2195c03d006e04d2160c36105820f7a136c32b065a089c0a282ab04da079a301ced504fa1a4c62d45f199fa373a141cc270ce2425213ec3f316090846200821084f31bec8358b4284eb09e413e828304ea320213ecc6904fa314213cccbd18c609e463e45cd83f616e206cc0d91f7914f60da853c8ae30f6c1ee83b106e915663d78798867b0774046833c8207040c79f442b8ae62c3a0e2c14d038a10ac255455189de198a2a1c3a706222e2432e8f690c66197a215c42b0ee114062d783111c5e0d0c0a286e70f010e1e6cf847b070e1e1438985008a7b15ac40a45018f52149220fc56911d90bb620a87a70fde0bb412789411d9a362220bc569083d0e564848f47184d05a674a81691c91045e047811685770eac280406f856e01ba14ec109003d0a2608e8134845b16c4442421187ce08b20fac3eb03ea1bbc7f3410b85760a22037c211053a105c085818b032201bc08e83948a6701f400f45018622204227ec4ef0977161c0f044a1882a362472a85590e690f063d887fa872b023409a416387ca19fc3d587a10f820e646d9415b82b6058c00f42b98bea2182082c2b902090ad6250869b0cee0ad4334436b871e150a1acc50b0ac222ea186c241003d0b861d08420855b11042b988e084db156c86640a5939613c4052422da0a60e5470542178df63c220c3c40b021e3572000c001030d04ee5ea851b181d02f66898b97171d02964e5873b014902d6060812719d214ba052c9bf139a26cc4e580b5082a13cc49a80bd130e08b44c785cd0276030c4bf80a5042e0fdc07889a707321d9a116c22d133a1fc4477897e845b17c468e897f134e426482840bd939a13cc49a89bf082a02f44c785cd07ca030c834822d0f821f144ce87a10eca1d3c35f82cd024e3a7c15680f105c2263205ec4f3126a26fc4e6840120c225fc1fc80bd133a03ec13682b10b7e2ae4299426d81f60fe420084150dda1c3434c826d10be40fc21383e3131a0e044d383111b123954820825f153509b63df87c519f61d3c10386c702e2192c27e89ba817b105415b8d1d0d7e20dc83789a706d60ac41f183070b7e228a05ac9b3139a02d405e90c7130d02f64e689b3016a26b41fe89bf017a263c2e682f10f8a1d3c7ff8501137502f64e689b3016a26b41fe8ea712fe0f9c05e84250f7e33ec7d389c9137e3a9c4bf85b113660f9c4d683fd084a1f043bc81f1028a07cc057826d134e414c4e2426d936626b41c7899d04da263413483c1204509b61fa82371a520c340bccb2d07ba09b205ec9b31d7e02d64d683fd137e24d4830897f016a261c20d8217042a0e3c07888bd0ece030c4c740b5926a26fc4d683fd016a263c2e683e501860bc411687bf0f821f144ce87b10f421d9435f883708320b3409386fb055a0f3c078838f060e093c1ac40b5935a0ff44df893520c225fc43884bb133a03ec1c784270ece29ac41387bf0f821f1405e80b51b1a165467d87a70e9e081c82a86490c8a05e43a487dd0dfa0c3c3fc86e9138912ee1fc85b5135a0ff429484bb0f621afc41b85350df60e3c213887b0f8a03c408d8765024e02bc10183251dc914a61fc865889770adc3b087bf10523e1c4918427131a269c1c082371a523dd4057867502561b2403686431f4112ae2558e88885716443aa42c188560b0225cc4b90b223ed2218c3ad0861127e2bd849e89731014380816e8957053480c44a38b762e7224fcd7d0b8d0066358801880e701cc4cd4451856e196435f88370c0e10ea223c1af10c628c2215c0ab085510c62078332854f114c29e41778b8e05dc40087ef054d10ae3dc8fb8879b) (ReplayFast.packedGroup 6 0x16ac1678171081204f42e083ef076a121c0a28343153e3b0c69084ef00a6150c37390c0890f0ed427e42b5882a0de437d852b051a16ec2f481e904de201c3a788030ef220044618a8f151a031c2748a8a818f1fbc2dd850b0a6e16ac06382b50e861d2c3e986490c8a176422a86e9088205da204c31f035a04e42dd852b00c2102424784871e662512243c31f035a018450d44098b560c7c0d681390a5601cc09e840708120c441d58487091619a47c582cf100620340b887790f9233fc46d814512ca0fbc43a448b91ee3ec2243c5ab0a560a346ee894c8813101c2d5852b079a19a4167818312c10f362d583a58aca37721d0c9f30342281a1a1c34315410e2e58d81a115f50d0e0d08a8886730ff451842f7876e0fdc18882f7057a2acc820801e85f7079c0ee855b14a5035e1d580d68533169c54f428d8aca23320adc15b200509be7c584ff13b909ae76d8836847f060c24241418fa20504137423186222acc15e815a809f013c2458f50835b1b2c2058d41027905de2d384ff0a16383a0b7c9611e5e2a2209ec13d06d1050631f8556827b121c2e08619181d04668078802817b344c05e8b9711122e6203fc3ed0b5607c2032c20d027201fc032814100c205bc0bb8987080e0e9c18883ef0a5617042ee8621059e05c472882490232051472f82991c5a1b9c1a18cf7047e04f410f84ad09d216e42d14177874e1024259416f9d16200467d89871f6224d20a0c14100ca04e4106806102ee261c20386790a5617740b7417780ca01fc09c820d00c23b544c3840702ed06867d38cfb10023a2a0bbc52b0bba18840b7c2cf030626b20a0c065027208340308987028233ec40084ff138905067d388491261019609c807f041a01841b4856707de14ac0bb840702ea06842c8816f0df609ac20481410492197c3b78065035a005411883a706220fbc2d286211fd20e82135c1770342169c1468b0282ef1ce429585c10b12159c1f78177074e0cdc5278a470946200c3f2826b05f6150c50a83a5196d09ae19b84a310061de452383a70622103c1b483ef0a56286c12689d50b6e0ce425483a1071609aa1d0c203202a17b4711438b86221c1408c90010b4505de2b385bb066e291c0bb8a3080ff04e4106806109620e2c4d9807f07fe16ec2b285e912fd01fe4d989870a5617744e285a709fe37742f0880d126a060c3e489ad084e01fc1d0898c87170e2c28a83cd0c4206821e6c5670b760ffc2f489d4871714541c583cc896304e41068061096213b42588407136627142dd85a70aba184c2c944ed880e3e0c67d88010f7e068427f8b6d11b62a7a258c987066e128c40687c91bae28ea0a0c145080e16ec29581a102ea1644506816f07021bec72a8db11b1104e636587390d9604e46f7836909d2133209cc139028212c43498b49154219fc609414180c208343658139149613b459c8aa1056214342e284070b7a281c0a085d70b8d13b603086cb027213b4525450d9daa0ac2276c36909da2a8428685c1102914362d585bd0b8e200c3bc89c9049a2d02276c2b11daa281a25ccf311ced12962b78579165105064018779100233ec1f68e3903e202bc0a041398d9637bc09c43938c420bfe379893e82730bfc1c98138890f138c0db41398d9604e410641a98e5e3c5a09cc487005e101c31084e3036e06a409c82ce890f004c0178d57090e02bc27181b703520fec4e341a9880e377416781a912690bfe3658def05fd128604285328323251450d819113a90bfe36580610e720bfc1c9c4e9005d0bfe00982ff143625144c388c713a90bfe009802f090e260c20785c1149e261c51883930b960bfc50a83b309c6163460f449f8ade15e459043618ade2a7a19ec5a716890cde2d38a46861f179c35042c18dd2143437e830f0db1054e2b78b44818f031c0a981ee841b01cc5554141828a050206bc31107ee058477780d70679082e08c84a080e701cc6f786ca82830ed41f7820b041a05c407881dd067a01f404283dd1a8e23f2039caab00c20cdc4ce807306d2289476a814081971cfc06541418af616f41b085c710061de47da89e515962adc60383c51a5e0b3c09c8acc80e70da44ce8a2502820b04009853b099a05d424f840919f2172c402877312a601cc52c449f82ea14ec2e081af17d6138c2c542c1858226720a0c141002613347f4853b0b760d840a285c71002200c67d87e5144a3e9c55b8361093e1b9c171449f9a422b2a0a0c14113390a360ba857b097105062bd840f144a16f42db83ef06c23ed42e38ab71002201418887ef0ee612a424385c1051a05d42bd895300e60e9c2078acb14b2347c37d85a30cbe39540a0825f0359121e27686ed1c4a355a19bc061157a267451285bd093e2b2a0b2c5ab1e6a1de4401824680c301840b28337155505960b28061094a0d5c55e442990821caa160c95314fe231c4f24061a18e19cc252806102ca064c26685bb08522b8c4898d09107e37fc0788171058216ac2e488010fde121c2dd8ed30e022b6a243ca5b06ba2b5a173c70105ce121a214c739085119ce030895900c219cc41f80f113de435c54242c193da279c4eb8565058119de7e58fb88ce7106c252806102ca342441f8dff03162b8c1f980ab07be42bc338c4db1f711296030895900c2269c25280610a2a1334009841b0b820da42b38673100e))) (q (q (ReplayFast.packedGroup 6 0x10fc34b827d00fe08fa12cc22918d508fe5a48b4514fa1bbc141839d04522c2c1d78c6480ff004407b840f087e07b42de819500fe16a412c823f030629d212cc5a9030629da11fc67f002201cc1f98e33043a0a0c531421d8452180a0f6c0f700fe0044000840f087e096452785a9030628520cac0f700fe00440008073145616f4207843f15e605de2d4818314bd03de03f85a9000201cc0bb80f70b7a052c50285c3140e200c3f2823f09de27f207bc25913aa16a407b8a4682ef28ac4f7814b8b7a16a425c40f79e6239fa03fc0110e72004403f8ed501ee2ce40088ed500e6052c34b8b3700223b5403986ef0506103c21f8b01075e2cf40ca8a7082973b5457440f7802201fc76a8001148501fe008873900e61a5c31080110002170407b81770b7a07b42e3840910061de403f8145166e2d047428b03075e052c565840705f6023404781370b0e315a0f6c4e9140106561ce82290c9a31947348cbe82ef291c20489d481ef188451585bd13de2bbc2e38ae90342200c3bc807f028a1a5c31085c115b60ebc07b814b875e13e415a85870cc6199207bc20d080e0b3c17d8171011e12ea008c1951522065447881950c4e0dcc1628073065e00444b286971466030c2e58b17100627c42208b110b0a329a059c6ef0a1e052c7684011865e06543138373058a00040da8073056207b42e388030f421ea43f28965146628ec5718b1701861bcc0bb84c507160fa40a5823f157a110c58880b3163e3a44533839d002102ce06185c7100e1d9440187a10cfe060c166812b024e02cc10e80f701990ace15986c6858b0b140ca88f0858b0654313800100e617041b9832f0d2e28cc620873d070a161451d85bd0b8e200c3d487df0fca0b1458843858b8206540398a330d2e1cf462085030b0d0cbe0ca862716250ca637d8f06858b2c5c57183e908821bbc2908599096e12d41628ed90d022bea193c6ef073a193c2ac832e85071bbc1c48282847f1bbc3c840ef89fe200c3f2850b00e605dc2918327065203ba0f6c5bb0b7a28da0dfc3e904520e120cac48b03da189c039819503d216a420085bd06c201cc0df888a832b06545418a950b4e08fa245c1ed07cb000450d43c18336342a0f6c48b03da0f04000807314560f941cc84a9148e1a5c50f86ef184a31041d885851462290455d84bd125512a61cc85c1148e1a5c3778c250e8e0eea245c0730002189c52183e5136e2ba459b823f880216f411f43df8b760f7a1e0c3e50c4e0f044db8d9c878300041e08a4a890f105429c43df8aca222a1e9ca2b045228521e0c073000221ac5154385870a420a1bfc409162d0ad604682b48687074c65042b58762096c27c81ab0d760ad2177c2ef1006287c2e342ef8ef2414c52342b58e161aa2129d05312e508fe1cc862283d301cc5424165870608fa0a3c39d0d8e0acc395413f882a0dfa086ce0902d902ae1c48701083d01e60b883c0800300048158dff1a1205c445a80ab00f20ac40f48d670b7626dc5658b030616100c15a40ab800237fc41f902b1ace02ac03c82b102e2106c039810d07e60f7c09f8670821b106c2e085390df6347c3f9880509fd03164208ed6816f1f948684079821a00061a1800100f23e7c58b4079a18e0d0c4b982b1140a059454f40019ace0d0c86381b507a6000454f8061140a16ac1cc8078800320fc078852b00c2081457c894b127a21444a8839907fe236c1578e010bd61efc06280b7028e1e9c17782eb0d323ee437686fb12ba21cc129800087a7359c86382b10b7601841e985650c42171a1a1c3431ace0184204d0530ef2200c2b789f511750d0e1a18f9f13f20d0c7cf841b1ace01842e085390df60e6421387c30e9a274478443d3873231ea1a1d0c700e60d0c20482b10b76157427f88030ef2414c1e944099ace01848638d09056213fc402874d13e60a36377828c8687431c039897509fe200c3bc8aad127d0cde1d88f0c856b15941c487010b861edc1ad42999d6e1efa146c389212909be08781348493003c35f8223094e3c5a0f4cd6700c106b64e6898f131a060c4df40d781ae3b5a0c1c67f1182170a06bcf6b0d9101ce18f81ad027216ec295806100e6035c247833704de171a06bc31f035a04e409e83430aca0a34124831f035a01cc20381e9027216ec09e85c7059e20340c187c90532035c57d88db15110a664ef88db13f10a36124831f035a04e42dd852b00e60a64334828c85330a645b68581138d0a3618f81ad00e604e412485bb0b8e377440689650f92236c4a64249863e06b409c8565051a0c7c09e8343035a01cc20381e9027214ac2e082cf02e2060c243816113e6170418f81390a560ed41f782491ca23b0c716807d03ca13bc2c3428d863e04f41a181ad02720ad41464343a076188215ac52b0cd10a3618f813d076a06b4039840703d204e429585c11bba0b3c49f817102c238f47f68519164e0bec2c380931f9d07a618f81ad027214ac030807303d2123c7c5826f901a1f2450d88db147637bc09e41e9863e06b409c856503d20c7c0d68073080e10242d581390a5604f42e08f8b059e200c0b8877919fe051424385ac83d30c7c0d68073081204e4295813d03d20d0c18883ab00a614ac20385ab051a0b3c1a1817b02e23d6407f80fd056907a60f4831f035a04e4295828d04de200c3f28073080e) (ReplayFast.packedGroup 6 0x3f2408e823915ba0a9209cc0011b6e0fc40a98a0b1b6e00041f8813902a717fc06d81fb11e6052e09a8159018a0a7209cc0011b6e3e744f9814b027200046db8f9d081e35ac4ed864d04a223fc2a88c748297279409cc0011b6e3e7437041198a260bf208bc3ab046104161ff82e081e7000c12440ef87e60c8a06bc5df0571034e0db89b8819f19e40524065863e0192066c31f027103160678104816f06d41b440b388320cca055c97b02d501be1ee8606809701bc03040118af216ec76080aa8003000454f815300022a9405980b7009616f4000856f0022103c21f86ef14a2031447c40b7800207a2059c04b000207a405983eb06c20462059c00113bd01fe0a58dca80970f94000c073009601fc000801101660fcc5238aed016e3bf456586f31dc60fea05bc3f3160a429c53a40b38002012c523807f0b7a3cbc502407f80fe012c4b9407795da08a453a404b82a6065402585850ade303a025c1f501a601cc34b8011022e0fcc2d3807f056215746ee80d700962b4477e8b05047d012e0398011022e07d4069807f056215742d38ddd01ae1a5c1f98195016e1a4c0258efd158a1bbc33f8c4880971a4c27f880119f63e9c2ae85bd00220fcc2d38073160a012c1d781be809713fc403876510061f942ae85a7036a03bc02580c300ee0e74538404b88ca04ac0938029009603cc85388b90166033205bc55d07e616dc0ff8145016d035e2de83f3041a3bf40bb85b7120207fa069c0730d2e045c0ca807f0022256451689791b7a035c2c280d30d26343466f40d387e616dc5308d5703fe034c0a28159003e23ec2098e9d128d035e03f80731b7a25e451689590d2e07d42de8011022e0654158828312c20ebc0cb86931a1a330c66f8ed701ae02dc4008719092e05143f7904b1da5065e1d783f30b6e29846ab81ff01a605140ac801f0826065c4a38f0f104107d603986970022045c1f9819500fe00044a28a4f1456287c37781f507723bf451282af04aa0ac42c28cb90712131c518425587d2169c2dd80b70b8605144018ded0f4216dc1668a4283eb0fcc58281ed87a6317208bc1170b7a07d412a840900fe045c2de81f504aa01cc34b81950b4e004450582ff13a217244f286ef081e20044028cfb0e9a23e44ed83b9012607b465385850741095603983cb13dd07d6039807f12b2102449f411780fe00040398a2b07d2275450f811683db3d3419482be832b00440008073032a0fcc0f681f50e72169c2b78a410b7a377476b8ae71d262ccc5608efd1df208720fac1ed002206542d3807f0ada07d42de8ddd0e72169c2b685c310061f9400883f30b8209543778507094e16dc2d181ff0a120514768425580220fcc039820d1dfa2c1433185a70ada170c403876515e6297c32580d706963c9a0fac0110e7201cc008819500fe00042e08a2b03ea05146f685b70a0d07d6377856d149e192c10e8d9b0b2a3b443f487e50e9e20ec0fa421d900e20143a7874d03eb1b1c34f8724816f169c2dd80b718a907b603f896900221ce4039807f0ade00440ca80010b8225144ac850712f20fcc2db81ff028a0c9c6ab80af07d216f42d3864b0b86251c4008803100a3bf43d0874d12a61e641578407058d06562b78001032a07b452085bd1e6627f20f6c19502a6169c1318011000201cc0f685bd1bba27bc2e189e51416201c40286ef0c961d3c3a686c70e4a1e6434c86fb073a0e244ed869113e507b613189d4832b01fc0008073127e0fb44a2811912b1054e39c80108233169c0aa8118822f169c0aa8119032103260c7819b063901fe008873900fe054c08b8073002203241dc807f0ade2bb453a8ed5043a060e33f8b36819301fc0a9807f0ab600440c1808f022e0fcc6e58ed500e61a4c064840f087e09f42b28b410ca629d40ca8b368307004408b8ed500fe01cc24f84a50cfe15bc0f681f5077208740c141f580fe01cc00881171daa127c252867f0d2615bc2b2898907e6156c6e5840f087e09f4331865304ea060a0f6c57915c9065633f827a822f01fc08b80c913a216f412a84e9166d060e2bc8a6882970f5c0ca41178002291c064c56f00ff004439c80730002004403f82b50d2e103c0648ed5087e26dc349827d022e16f40c186ef0296161466f8c67045229f433f8a70830726dc53a8b4503062cda0a5c011029622a40dfcb0b1602060c531414b8dde171c1c48803100a1ea43a681bf0e5a29f43258a6e822f293c5238a4307a61bbc33f8c6a819301fc00880c901ef0ebc77a83d51c650326000801100fe01cc34b82b50192188407b83b9011a2b4c31083e9100620143d481170e9a101413686ef140a04640a282fa81ef0004008807f00e61a5c15a80c901ee16142748c410dde28140a58b3681ef18843318ad31006045c07b8a751656193c60841178ef227cc8298b0281ef1bbc3bc87a920a606fc4ed40c9949e275452380c914620ebc0cd8ef5022e0f545208ec301ed0326377815507d20e2418581ed065a07d450a87ad0f5203241dc808d0f7a20ec52184f9171a149c396847714810ad651587390b7a103c16282b513dd0b1676a843f02ed0ad60a584e915d104662de81190b8d09b61c4830b04d903de4ea8a4701ee28520bbcaf302ee2ba20f6c1bf0f5e3eaa0cac10f1d0503de0aa832680ff004439c801100e603dc0ca81ed081e)) (q (ReplayFast.packedGroup 6 0x2c415889cd004a261c2de80b30196200467d8431135a101441b86bf01e620847c0849a819716f405dc61d0b9102ce000898d0c9a18744e285c90ade1bbc10e40b18002019401285bb130e041474589ad100233ec218898f07e60c7c0ca90a7131901960328825016200bc15885bb0b92200c3bc893512fe14bc4df40b1904a0c7c012873900020fc400984cd0b76091c4008803100e201467d87790e9e1d3405880cb019a27541d083af016602ec3268e9f073a419464240cd8ef216ec0128001104a233c29780af148635540d0867516023a7c1d780b30175032e0008025099a16ec4a28fa712c20ebc0598001099a00944a3864d0aca0e7413540b1904a1334123880312f2282c3bc852f16790196012802d00ca261c03285bd126a25fc797898e80cb0094000802d856e0fc42078c39106e1afc21d887f01c642fc43b4025804a00b427480b6805b009405b802d0cda01840da80650be6027c34b8a0502a2432a016c02d041a00940da806512b21e0c515402d805a009400982b10ace02dc05885cb1002201467d877302721adc42489e5073e0bd47f440b180260ac435b894512a624fc2038fe9073e05141e8402d805a02c401280b70b6e434c40187e50196208428488911595032e01290d310061f944008cfb016e16dc42488210a12224452340c780ea262c325847d083d02c601280b7005a16dc4a285bd10421424058812312e502c640187e5112225ca016c025005a15ec86985f30322200444c89e4805b25141a9893e804b00941ab802d004a0184066873900260ac42dd80b119e6033c2ee85c3100a1d344e689c5051a1bbc4d688f90a8a2632058c02d004a0404030402d804a03340c98739019a009403080111a123e7c1588913005a29645688ab70aca3a2c326839d0e0210a2016c0250e7203340088d0912263e7c158883f01e202c401640bb93b614bc53840b1907e03c403085651d162004402874d016223e41ae86ef160502c64ed840914e900b65058a7d161616ac1734025804a2674025802503ea261a012c0cd0e72103c0088013056216ec0128cf3087e26dc016820d159615742e18a5915a2201437788dc805b33cc4db840f087e004400982b10b761ce401680b10de617242478a15100e2014326874f0e9a34d434c87350df61cac392839d07221b9c51582e3146102c652786ad167900b60088013056225140d088a912c1009600880cd00260ac4012820d13ca16ac0b58aca804b0334016801100260ac42dd80ef019616ac2e488070eca200c3bc88010f62031c3798a2b076a22b41f882c30aca291c28580b103e607bc093896f07920f141e381450292009407a80f900da1cfc3c680bb14621c0448b8a15045e08dc3ec8c5f187e092a05dc31105da405434c886c816316ac3798a470a1616ec2e488070e9e19142b288050e9a20043f787eb115a030405d80b101fa28c438082c11da63f1c0c2817d0e961f5c22a8df90c961a6c36483510c02176207ec50b0b7616ac2e488070e9e19142b288030fca1de440080fd07920f140f582ed1c62148c6908d61047503f618881f10a02051411b820a81970e4c4ea40c78022004c15885bb0b561bcc177402d819a004400982b101de24fc4a28af9002203340d38959076a101c42a801305620fc4161840f048e06842b288011006201c4b08f59059e1de43f2874f062203c407e80ff02e205ec1bc83750df6042c0a281ef12e6142c29180c7005a032a085c3110682400c11b821f0c82189408541a7802210244b940ef80221ce45058a4f079a25e2066c1fd00c2000403985c1034e03bc2c486970bba033462041a7800207f4030898f133a25fc0d383571269069e15783e921ae3cbc79a80f10b761ddc10989c91d02069c4d641fd8002080c0fe899c840700044c341fd809600040fac9350c3a1bca0f4c06f0cd506fe4008cfb1f4e2c2a0cbc0752151065637c8e6d040505de1fc8ffd120e17f4045416b8b76197482941538df239b40fe413d82aa2f6a09cca47020f16ec09185a70dde38342b141058342261a080c97f08122712066c6ef1389012e09e801189de004200cc3ff07bd00460008ebf020a00640838011000203342078d411ad6198c5738001081e35ac7ce810708122afc59988ff009503360808b110dea15940668ae6820b1ce400881050d962b9a082c107002204062048b2a8033004400080190e723e742078d6b0cc6040451f8da9141d04063238ac11666012e57e8daf14dd00666db8011148240ac2fd80188023000475f800102021ce42078d6b0cc63504008889d15e50046083810100021ce42078d6b0cc600442d585790b7a171c401877907e210bc20488cf015e2b2c2038f5901e204d40ed8c0e802300042078d410022012c51540118af200041f8840f085e35ac7ce8739020a004409c864b02d6054c50a825111fe31d20b5cb071f3e28c209cc739149e40ac5a440118af200041f8840f085e35ac7ce8739020e16ac09c864b002228c40a9c3431bfd04e62bc8a2f149e29f46ff864f02e20d12082c1070b560414512902b159904165688011156d040627a8db680330004083804b107e37fc6848019063e0fac0808ef7062a0eec04285cb101a1f2408282f314ae299a082cafb156e0414531410789ea04e200cc08d003220fc6ff841b1a12041c080818b062a) (ReplayFast.packedGroup 6 0xfc7828aaa807f03bc39d80ef0032041468485b51e0a06d46ff883f08361cdc32381930316089445a84eb0042057c34988b300ce33b463b8c991be2010401f862f1702323c62d8277009d041608280ef1e0a00645158fb10f1233ec3b287bf1e0a28ac571810720d22a12083cf05145603ec473410581de3c1400c8958820300045a140ff800200aa07ec00112e103e60008b1481eb000457540f381e600040158943107a257a079c00115b220f451440ef803203560008af1019b000442640cb80022c72027c46b009d006600c80cd0a0a34240658ab7157a1c041f1838300f30ff421087bf00f237fa066c001159e032e06a87370196006406a80ef116a37fc41f88bd031605c4684822102be33b405780cd16162a240b18b0081df37fc41f88bd02e214146848afb1522100c18583890e020fa4157835b0f661e8439b8b1f059a22d458940d5803200046848dff161205c4201830b07121c041ad8b430f6220e414640cb819600646848dff12c205c4066c2991245032e00c80250a0a2592012c00112ed0066012800100322b3a063c3ff1ee23ec200cc019004b13c40124019800200641ff83e312ee032c52640258002009400c8a2515a21d4c55b8acf00ca0f8c20a8399206e1f143a784eb1582192c1598416804b00641f18025018e293c1cc8ac70f861d3452386ef0ac21cb432584eb1481031e063801907c60194065cfb119f61efc19040c7803225141f1839512c22b1c3e1874d073225e418f8dbd12e61a5c2b088f9128e01861d88c86804b00044bb8a4d0b7e413200cc025003222a403040258002009405bc4e516390186000873b149a2b3c5a18b0901f605a2012c02500a71ce4025c00109e22c72012c02500960c7c00c80010d261cec8518b3b149a2b3c5518697211a03ec0618bbd203a2f4a025c025063e00be3498b13152207445198348804b00040128b170e762d0a012c025005e1cec0008b0905062932017c3af0a8a1cec000831f169629ec34b908d0ac20e743268cb91eca32fa012c00107f20c7c58e8b131cce13ac5888e2b14661a5c220855f12190066000873b12ed004e684896080230fe429a86b3082203546a740018002014c063400180260004008806116e60da2009c011000202dc03040018096004451580fd0026000406380190562139c017401980223de400c8401150a269c2f882f08033031c00883690d1627ba009c011004a08340098019038603d442f87bf19f62124515401980220834009800112b203e40664013800200440128a27134203bc2de8cfb1002048c56f4001802203f400080cb145500060798001018e004c1fc80190a5103f6008802515c503e600880f881e700441068001099a03cc1ff85bb01fa032c31d89ce81fb0044106800101ea03e66798a2b0d5a2ba207ac01112b103ce008802512aa2db41d28a2681df004401289551092289a071c6bf08324172067c3f507560af408b83111c5e2acc18640bb844602ea066c9a7145605744f740cb9ef227ba063c0251b6d02ee41b86bf03d102de7f88000816328ec4d98abd032e2c42017c02f00260002037c40106710196200845880230194008839f1445019601280110af601941cf80b7036a0c7c2e0869714661d1c27183bd0b1a32e2032c011004a2c6c0838b16803310643588d4f00de20da008c065002200644ce8ebf00ca004401280bb136500660328011004a26cc02583e3099a187400c40118162004405dc01310d60ac2058c02501762af420c8011002602c429483f9106e1afc0378d4e817700945b6801100260ac42b28965063e377451d841b016234240bb889f15f502c6012837f13f101960328025000226cc1cc84270f8e1fac058899d16e600bc0678247139102c60128001136601941f183ff016200bc06783df139102c601289b30732109c3e1874d083617042718539138a06dc10b40658002261c01289b3149216f43e387eb017500960258065004a004c039c3f108a101960588065018e032c03980250e722bcc5158a8521a616f4400880719f60a3c42e8a5f08622b6a065c07312b1031e0008073134d02ce6998c1880cb0194058cd670049019603280b1004a00b405b40b181620ac403280250166286c86988030f5241bc518817f148d02ce012857b073e434c400880519f61d3442e80b3106e1bec74b8b02816741bc01240b18166032c03285670b9620143a68773100e1f6c29580b1036a00940668a1b073e0a3c0638a151482111c1d6825b0cf6320a066c065073e02dc2db902d0595032e0598065128a16f4012840f0af6434c4008807100a33ec3a7874d10ba258421889470c9a051a059c065004a1ce44bc80b30562293c2de883720de1bec23d8b0a81671ce4059833d094502ce39c8a4f02ea159c2dd8025100220140df8cfb0ee610c40e38a7c8163019405b81b5004a02c4158883720de1bec27180b3037a173a059c5bd08f605bc4f940b180ca02dc01285bb0d6e159c2e5880119f61fbc4ea81751e9e03c441b86bf094e1bec15384e080cb02cc26685bb0162019406580cf0e721724403874f0eca200467d8935139a16ec0128987020a26b4133843101e2263474f88c9024d032e3a28024816700940588001019e1ce401782b10b7617244c3880119f63e9c4d684310bba06b2058c06519e61ce403280010b6e)))) (q (q (ReplayFast.packedGroup 6 0x41fc027404b80022c7402584eb1621012e51d811912ca012c09189f9011626cc05b8b130ef62c5a045c1390116000458e85830ba6038a073c0e91ee5038e41b84c708320adc5978d6f01c6135408a811b209e168c00f854d010e255c07340b7800202da09cc0011476012c09189f9163a2af409c84e5162504e608c89650b62030415188cb0b2e1d8c3ef84b708822c5a091c001163e022c08c8965163a051c4d9807502722af407d8817024604a209cc1390002106415b8b1d0232051c4d983f90b6a17546b981ff01be35fc2be8223178904e620c80f10d7e35b2045cb170002046458e808b1366051c4fc84f10271051e2da8d15005504e60008a910232259458e85af1e3e02fc3be87e309ca2c4c027904281172a4408c896500ea022c4fc824d017e312a045c0010aea119458e808b09f62394589408b8002119458e84e50115048e57d87690dda20c4849408b80022c74471808a823300042798b1c822f059c4408302822300042758b1c82170ee4007808103322fe2083c5b51f450416046813320b503f6000803f01e60d645a140f38002282206ec0dd0d8213cc39e40ef8a3a10f460c40dd81ba00045a48737168d037600080dd09ea2d2a06ec0dd01de1cdc1ac8b4481df1cdc50540dd800213cc578408b8d262c4c58b804f16221104617402f80022a8a015c011056240ac00c84f10032139400c80110562160c01584c7014e022c0178c0f0e423022017c0150d261a5c6588c8701ba00ba05dc4190d7e088c79f40a78176423a015c01909ca004415880190b0600ac053869711c6136460b80e7111d00be00a802e81771c74607402b8032139400c80110562160c2da801500561b5c05386631a9203bc14a83050176303c60b888f0ae62b2c4078a4681df004415886d70cc60f040f281e70332152c0af88fb095e138439986cd0d7e184440582a081bb0e6445940ad990e1c6c659402b803213c400c80a700220ac447186970b0616d400a84c70cca0eec13980ad01ba00ac2a580bd111e2d9461b8c4718820d7c618402b80220ac42c1801503be057c0fb802a815b1cc46d14063815a018a06ed0b901771a5c3498dbd1a1a32c2031c063106632fc38d8ce2815b1b9c404883319ba1c8466040a99882368462340a789d60062045c29f077501de0cd842280e300043f68a6c80c300042158b1480bb0004598402b98c203ac0538554802b00ac479801105620fe400a82b708163bf445486e316ae034447d805d005600541fc8efd00220ac42c1858500ed0056015873b000202a40568061005601dc34b908d00220ac4386802b081e3b3c47983f900e2022c00a811880e30004038808302ae29ea056c02b00220ac42c280a900ef000439c8697211a01da054c02b081e10fa03cc19903ae017c1b381fe80c3000401580110562103c39c8697211a10fc45480770b0a24640308dea80ef000453c8663188d01c622e8083136901861fc859d0a262a5c371404182be0564056402b80820adc00c80110562160c06e83f900220ac40cc800f083200ac2aa404180320044158858301ba064c01585b50b060fe434b81ff028a35cc06e819919e613ac747875d08c21f8437d87310e121cbc2d086e3154e3c5c33782d100b242b430f83810c8601040308ae915da0ab4573406180c2039c749406187c61c9c41d88430f521f2437b8db314922872020c3f90b6a07fc0a28a3319e61c9c41d87e516262c446218b168057066403d401980021a5c8468c16802300646b3800100223c1401580111e0a018400c804105ee0aea030c00100223c141fb8019056e0444149802b00830c7c07980fc8023004427280110e6e02ec00880410baa22cc3498c3d0ac22bb2027cb1f152219fc589404180821cec008404180221cdc020804f07c600641cc806100e22c0c523870100f101c600c80711ace28c2038c28d1d52248a030c3e30b7e01840b28b0280c30e64377856120b208f2027c01915f62c5c1418d67147501060088697009e0e642da804103fe02a45a286ef0ac230940ec8c408083013c0088d090a5600641cc80410d2e01c42da8077148e1bbc030815303d901de02780110a5600641cc80410d2e01c41f185b50b7e04140a98c1700ee2fca054c0111a12013c295801900821a5c03885b51cce07fc05781450152291c3d1859b09ca290a054c04f002214ac00c839900821a5c03883e30b7e340424280f102e202a41b68c1700ef1bbc03b40a98822096c19b857101dd01c64cf8a9e809f004400c804f1522342451d85b50d2e28cc58b807107aa0f5c0548153091a299a054c5bf0032104412d83b106ea0ddc0b886fb0e5e3b4c18387f501e21e2c104407180222c5c2b08a3300322c7c0278a910b6a14ac73381ff028a057c0ac841314ce096c1d880710a2e07e405484e501d504161eb83d508023dc4208825b07620dd41bb81710e5e34dc10740ef8e5e0c1a05dc0110032013e295804187f203744838659001e02ea008c00100222bc201fc00115e100460088739007e006400883f31dfa14ac481800107e62c1453d8aa30d26428c846869704b100fe00c80110a5601ca008c0010032004458e84351a1237fc37d8b0902e221ca008c011000200645268b1d154610041cc8f970f861d3413c8836802300040088b091d0a2932008c01900221cf200cc01901de) (q (ReplayFast.packedGroup 6 0x29456083a301f61d9c05780c319e22a4a03cc7cf12d101de376858309ae229a039ccfb0f7e421202cc123073a00fa016c14f00f20164001802d0dda03f4158404d807e0d64080402d80f200b41d7872f0e720684026864304e600fc1ce81bf0155013660c864d18421c5434b8c46805b01e4001805907e2103c0688077056e30e40168073106e41bc3818659063a032483d86170b720474026407781a201e402c8003004a053c1d78161016203cc0d380fb016a047c6938fb10b2a0ac438680770d2e06fc05686b4823f016407981610f0a1de4829810080ef053c1d780d100f2000c01283f100ee047c34b811102fa06fc0c5825f04c203ec3438f6f17a1058603c803e829f016403c8191029e00fa068c913024501e600180cc80b3000c47983f1002a00440b08eef1a2a0ed415880d10b3e0c4c47d801f0a32077403c8059035105e6113828a82df103c0eb414382862bca0acc58303bd047e383831905a5035606a815f07ce045206ac3e307d6046a00ec11f024200740ab817901aa04840c8831f0056053e07988130201047e0ac8024803b05e400e8191019602c408f80cd007e053c0b7411f803a047a0b7c09b02dd06366a9852482f31ce40d0401d83421ce40ac819102e6101406580cd071a00fc18583e3003a1efc3d882e506b641640d3415989ea06820a7c701117d052e1dc89ae82871bbc5a2407f906e1cbc03f8365085901fe41b872f00fd04be34b808a823f431c058404981fe00fc09080cb0056402407980b1009230241d881230227084408041098c52111204dc113013640ac02081090e8e06fc34b83bd190d04762d084ad0bea1372089c0f3021240ac0ab900d007d03d60a780f48183030406189de8217431c0124109a18e0332083c51b032904161fa82dd02f20b62072c3a91149038605284e502ad037e2fb889681b307142c784aa80130fdc7338107107e00246ff40ab984a415c610409b813614141ab80248137026c39c850501b20fcc2068215125207ec090819f1f3e19b47108893031a010c28384d909b617bc2a381a50155036633685050e7202de0de8fd681370d5c158801101be42ac138809b01c20fcc3368879016e07ea04dc40d07e610bc1f9840d01be03641ab850501360092070c0df06ae0ac4008840d0362085206ccffd01b1037e206821506ae0ac4008819d034620d41ab82b1002206740d180e1014a141406f8fed11a237c42c481b3074e021206fc1a306ae0ac4008819d01c202942828113064a021206cc28103f502de2068e210016085204dc0e501a2103406f811f02420ac400880a501fe02162c4853d00e306fc46c40418082055a024c0cd00920e6401f404980920062035c35901f1012607f819680830e8c065400f89ea1cf2001c4f50e7a264427a81590006003c04683b901ba241c06d83f9029607ea007c1590aa21a5c2778104800713a406280030332066c0e781d311f6063c08e84ef026a13d40f7810f001e360c11c82690cc602f413f80b6801f073c0c78199039a0122001c08509d2000c0ef800f08c2134426c81ef008216e4827400f810a000c0ef80d909de13d427485530aae144c6cc800f00d60b7409785d080d72d340358f6d017a01c2035c4df0549003e2a985130aae0d94007811d04de3752007c55706ca154c2ce8cbb0b42077c08490c91e2e0fd41db8d3105f23aba001c0d909de021406281d9001e07bc024810900d604d406d84e909de13d404d810b0006071a085c3b7075633d415b826881372d347ae8ce103d6000e00183b702161cf2024c11d003e0b747af8048801f13bc27a84e9000e003c18985131dfe0dbc04d869702860f640f48b4d1eba10e409785b9209e134c08283031221036627a808509d207b400780d905ae0b5409a84d51b2e413c0ec85cc83db02140f781ed03be0a1c2a9804302da167465d41ef88c2136414441ed89ea3d9c27484ef010a03140f680d9003e33841208239020907b627784f5021201ac09a82911f9a07ae0828159876a1cf206cc4ef010a03140ac801f01b2010c11c81df038f1d7c34b810482b313a428981c703b205642dc855309a2168a0e3c31309de021477f81df06363d9c30d810507721cf204dc5131dfe050c1ea82da810b0314047807d011a128404d8313010904160e381bf195902160998513010a01f477f814307aa041416f41e987aa3d8a0cac4730f961fdc0ca41d797fa2d6413f82771b6a18445f94001800240120e8c0011405029600080a4838f000453c41c3800220720dfc001211906f600090a2836f00046af41ad800226120d3c001159d06860008b4a832f00044b14195800215fa0c9c001167d06460008b088317000459a4185800229120bfc001138505f60008ac882ef000458c416f80022d1a0b5c00113a505a60008a2882cf000451c4165800226c20b1c0011349057e0008ae082bb00044be41578002272a0a9c001153905460008a5c82930004508413980022992091c00114f5046e00089f6822b00044f54111800229ca071c00113b102de0008a6c816700044f140b180022932054c9570895022e05980a8809f000c00790468097000458e804b163604442728b13009e28ec2df811912ca2af415180b1002227e2027c001163a13c458f84e516222c6c41b86bf0baa15a43258c3b0cc614b46a68c3d1f96) (ReplayFast.packedGroup 6 0xf5c0ad400181e600040178d2b036d010606680f3090e1c3402682b0802f02846b380170082028c05080f3016602e40d688d5148d02e60208d950f7e1f0c67d874d20de0ac46e780a5106e139c37d81a109c602d606e81610e5502ce020816502ce057c059906f02ed02ce2b5817520b2036200bc0170141028e05080cd002f070475f81571ace03cc06580411c3e235400b40a18196069c079815707fe028c080408fa18e02c40b9819080fb3b5406d81a480f702d40df809f0d2e2f7a038c5ed1cc240e2035c5411f95019e5be813b191501860bf8b5c80ab35041878cce80a3306438b871b0e3230ea022c3b7001d00e620d8ead09d6136c33b865a804f00c4022891480472fcc10c8023121609cc14f829500a201540a7818d193e00e46388c890c1a18b422786cf176e326c36b86a10bca018464c890f0c0a08cc33380270f1a1bf43a0405582fa2dc45bd8b870c561c4c5bc8b850c1e113c36786d70d422d3c5c185e500aa2e04030c4c30d1d015631780570432181411986670f1a1e4c11a86fd04ad01460b08bf309be01445b88b7b1702015c317811f16f2113c5a788a104650146319814f031a322436b8bd6807332743898c9e8047242c31a8bf304e60a7c14a802316e200e45bc80330c1213645a886d70cb6182c3068b81170a012426b8b828093086431480510cce1e543cd86eb1c8100e6240844f09b21b3c3698b4f16a22e0c5c082331a0a0142011c295031a008c01c8c6e804709cc0c6863502c62fcc10c803909b21b5c5e6865b0c1601245da84d70045012631a86d70d42324c3898c950cb6182c64784d9052a05f40b181610092029406989c1097e15242d94049979a09cc1db872f19220c04314805105d2199c3cd86eb155100e636b84808047008c3ac87570f1e1e4c1198051195d00ae75f802480431044033401b81ba1b2200bc0f9030a419c0c9400f802e1cec0074017801e13c400b80611d36006c0248c108037018400d800f09ca1daa00dc06103b6008401884890035008603880610cc5006e0158061001e073c0ed84f300620df460c82b100d6136400d853102fe2f9a00dc05f013200841be8c1900d22fac5e28c0100fa2eb40bd81810142086c219801a8063023c61a8c3b023e30b2015c0610056003c27280310242039c0188121001e01840ed84e50ed601c43318055187630b408f8039186901560188121001e01840ed84e50ed601c4331808f007300e40da81d503b614ac059800f09ca00ac0e7807b0776041402a40b397462eb45d781071755015606180be8063003c279807103aa076c0308663001e13943b5802b039e25e40598e150e1a0eec18f80dd17ba30ec5f68c03185a086c02a851b006213940738baf127a02e44b540b38aae20dc03d84d909ae1f447f18952811f023c0a6817f1851023e619812d185501c6278800e80d730ec2988bec80c313ac007404982320374509402b801e051c0ea813319d9005e0e78dfe801f003c684800f075600fc00783ab075e005c047802b0092046c030806b056101860ed80608093005c04781db001e01c403082b106b206141d583af005603540128381018e01240d34071802e023c012838103b6003c1d583af005603540b580610562031c02480b280c3116c4534017801e0ebc1d58381002e00ac06a80711e76018409c80e302921004705815120a60442030c00f07560ebc00b802b03b60754089815f0236018409e80f88227003c1d583af002e00ac079800f075601c40ea8f3b03b6044c0b4818502aa05f45ed4113801e0eac089803e80fb01a401c831680e3003c00b82b10756076c0b08070802f048c00783af0e8e01f400783ab03b6046434b81bf032a336a007c1db031e0094047800f076a005c34b81bf194e01f60be81610325005e0c78025001e0ed4016813700fa023c09181cf03b605040ca8697037e005a0cac4f50cc5003e0c7800f0049063e0ca818e832f00b40174195876a00620c7c0ff0775017623f805c831b11d402e418b88ee01720bfc47300b905f62b9805c82c715f402e41618ad201720aec47100b9053e237805c829b11b402e413b88d60172096c46900b9047e233805c823b11e402e41198c9e017206ec64b00b9013e1fc804e8177107406e4005800a02ea084c12d0ca10146028810881af17b406b41158232259207ec54d073503d602881090f2e1eec17486290cce1a92077c5b519da00dc68840d1829a10140b980d10b1e0e1a068c39f031a12ac389875a819f03bc5c8407580ea0172064c1e703660292061c13b181503062008774817b034c2c68697013e06fc05a8be2815702f402e407988820172033d029019d0176033873b00b9019e588805d09e603041ff806713fa346c21287c10ef201e402e84e51645019e02e84e5083a01740a380a5074602ac520800900ce37fc6048c0d077a0f0c1b1834d04e61f345fe40ab8156030a060c0c11581030e599873700b9030602e80c309ca017439b8b33018202ae59180ab12d1030e279805c8183359c52040bf818227fc05f8a94816b02b40ae816302aa05fa056c1d101ea0452055c6c1015604845998507080241844fe841d0242051c05283a3084e1efc3e08cfb0f621e847c182b120de20dc57e86fb02e60d6c1e78309078e0b342948a92815712644fe841d0e7a107409085b5028e))) (q (q (ReplayFast.packedGroup 6 0x16e2c1800080b313dc000404f8baa0002026c5d30001010e2da8000805f00bc645803f83162df2017c11d00c100b62728000805713cc000402589d6000200cc49d01550046470800080171cec000c001001600440da809f0d2e06fc0568be08003000420a800b005a00440da8019004a036c042807f0a8a12cc7f68201009e3a341ee802b0e1a1bb4422813f009a136c195402b801606fc00881b50b1214f4653400180021cf4016840f1a8a00440da800b00f6002c00881b5077e103c015802d07e200040358019004a036c76a8fed009e24846ba80710376069c405802d002206d40218019004a00bc2f785f50eda0244098858d01a61b72017c4d7037100ae0358011036a06bc0e18be480170214015802d0086103c423803f1cde2644770800b00da048a005c03f002206d40358019004a39bc411809b005e00b40008059020a002c6ba805b02690166016806b0002103c423803f1cde264400881b5035e208c1fa824306760cc406b9039012a17d435c8e36807f00640128e6f0022023c5f2402f805a00640628024805700b400c802a805b000400c8025005a13a40de402d8032009427484ef00021a4c02181a101ba3112008c0010e7a004400c80251daa02946f78019000200440128ed5014a00b434b81bf00cd00460ab80851bde0214016802f007e021400c8025002201fc079802d0086023402c83d71dfa01da046c04300320094853812301423c4203bc123048a04dc13f4059810a0064008818700490046042801100b20ee40c8803f0712302202cc0010342010c6d481228023021400081a1075e004402c864d02450166021805919090046042805d034e065c042802d0032009402183af011a0aac6f38077049e38cc1f08001014606f400c8025011a13e40348010814701ac00c80b1080e00040d082af044e010c01282c90f3e1e9c17580f109de04d406e8457195501de0218019004a023412e40438002010c31b807700fb198c011865a80ef006427780248087010c0008019004a1cf403b802301221b3402a85ee80ef000474d8043800200640128077008602140518ed507e6048c14d807d016d028e0428077008603cc050c12300d602c41d683b30772064401f80d102ad010e03b80430542048a021c0430137006427480248087000404d8085081e10bc1f78e690086032424a804881372644042c0010e7901de139800102de1cf2036c8571b5501ae085801981fe0062021c2a10552010c78540678d2606f4624405d80ee03dc3a340578762003a02ac66300a7008c6a6404d8336376a024c8c50046198a020c4f1000100f60b98163218500567828014803b147c02e4011837e1a5c2c3804c800313d402986c1003a010420e800105620044066803c80831b04340801c807b0214070403390961b34011c03d0baa183430586570046183c1398041052e3024019804918162ff408f8c0d1ad2135c07a8c1480931c8465840338c1a182c30786110046010460482970bf209cc5f98ca3194e322c63980330d461e343c98dad00aa325c26c804880ab176c2ef80571c0600a41a7834d0a561c3c65440418cae008c307804100cd00e68158d09007220fa020c6570c1a183c011803d181e13cc27285d302c6058439080a5056201342a581e4807b008c308860b0caa00f4330873c807b195402a86570a0e0104308860b0c1a00f4264873d081e33e40df8cb1194e06240be8152807b195402a86570a0e008c308860f0c16183439e840f094e133c035803d19f212cc086406b868e06fc1a38bf3190e42c401f40558082008c308860d0caa195c39e840f096613a46a28055068e052c05e40558caa06f401184b30c16183432b8cf9037e027c66f8cd3011a06345d040418046028c207805509d212cc6a285b90146008c308860d0082195402a84e9037a195c2c3858d037e14fc04680a080ab028c01186110c16183432a865700d6141c264866100aa32c40c4802e80d7028c20780230966195432b85070c1e182c78e88210146008c30885db0cc2346403686bf106e126c035810904b606aa036c6550cae141c307860b1e3a184401180a30cc2346441084a700da1cbc1b8854100d613842c58d09024901b601286550c16028c32b85070c1e3c74057840f0342190c39a869909b61b1c417875100da069c059809b1e72162a059c12701f602c2036c6550cae141c307860b1e3a028c20786550c16184401186611a32202c39a8699015e00940d086430d8e20bc3a882a100da04aa051c6550e79015639e858d00aa06fa050c60b0c1a3364669813b1741019e60f8b5b031a306a026c04d00ce2e5408f8b9a80cf053c0c68ccc809b334466b813b173d00a602b82648047184414f860f0caa195c01484d90046013439e83b90b19013632b860f0c220a7c01484d90baa008e0118067192d00a63088bf3052a0a7c307860b0c1a195c2fc8273009a1754014404d809a0ee43088295053e183c32b8305034e163401186dd16fa322c26b813b192d013632a873d0baa18445f98295053e183c305860d0cae17e413980298046329c6398ca316fa322c014813b192e01265e7804909ae3292020cccf19f1005e2ea803080072d840a68b5e8003010427480170082032c3a380bb082a14e438587050006342439e86c10d5e00041d58311021e2acc78a8103022e) (ReplayFast.packedGroup 6 0x2a7a007c001005a01146094007800e28142bb8018801b01ac0b183a3001a007c00a8c088003001c000800f006e28140128012801f001c00089f8800f001c02c800f0746109c3e0877900b6235459b4007800a001c00783a311aa058c006803300aa3ee4523400f804a001451d800702c6106c024800c800f00e446b803e800b0094002803101c2001c0028031040a058c035800d010a00b4007852b003e11340278022801f001c0b1800d121609cc008800f00d61f540148173080a00f402386bc80230214017400f80fa18dc0278c00801b03740278c3a800b001c0028025005a03740278a0502fa280461d80791b1e0042003c005000e01b40188036800f001401b800b004a0084035801f00d6010c01081b5000e0144006802d007206dc00783a3028a03041f0801b007d0016002802d00160814025840100c22a6459b85af00bd00160168005001608140254019809e303a002c401004a00140318161009e010441b8055187603740134005804a01cc00c86bf083200140788d6c800b10047d782070b1e05c41f390850f821f143bc876503e201340a2806b000a029200cc02500e6006400e81710056011c03381b701ba2f1c019805510b601f2013c061036d00762008207008e007200cc401040a03c410381710031007e0278b608033015c225804f004e136400f8018808301cc029802b880200760308ac48027007400940238082008a007c02b001d01b602089cc80930104024406b80ea004a034c0410285019e260801280c700ac158405580820152030d0610025017e3bf801280bb0104459405ba0a2004a02bc02b0db5014e7d8801280a300ac04b404d8252004a023c0fb002501160208692807f01045a2403b8082293a01cc041163d00de0208a0a80371a2400d402f809e30ca009c00b00260452010c02502c5006e03c81630021004e0158973003600bc0158013004100be0158021205625d46b3804100561c041c7802f07ce25e44a989090f861d3401280b4805f00ac20e806b127d0086015841d00d624fc020802b005a25b44bc8437129a00e44a2803b07ea008415888b712c20e3c17987c10f8a1de43ce874f050a051401f89470c9a00bc01b8d38807f0edc318402f805601044a9802d12f2251c082864d04a205e2010c04100561004016896d12f210dc4a683e706d6258418883ab082a008421287bf0f8233ec3bc8fa5050a05c40a2837506f200bc0728c6c807700ac4a2895914921f043bc8252807300ac01680af12da00e401d822d0056107403589371a1200fa01cc02b005a107403580ed00720fd483d80e9008a0c441d58fc301bd011601580450802107403580af007f24ec1c7803e808b00ac200802d015e08b44b64039805600b4057896d00721004116802b0072100420e806b015e24e41cc803e807302bc01d802b083a01ac01f838f007100fe015802d12da1e9449f403b87fa00e60158013128900de015804112f219d4364401b805601044bc802d12da02941d18577006e100421387c50e9e009403c801b072e34344ac8047002100de0158945005600b4052803711ae24fa01bc02b006e00044a64037808200ac016896d12f20b0c33f80370d26002434b8dbd196100de020802b12f200b44b68437127d00d60208038800b0014036402f809e078a00ac015005d00c6015800b00d5005e1be8016805f00ac474401d8746109c3e287c30fb61dcc3a6857700ea03740e4801d0e5900a619a8028804f010403b4007800e00d403340238056008c15880cf002e00ac029809c802b073c002c025004e114c00a806906fa00bc020804f005a001402f8639105a306441b803117d61b0c60084d906aa1b7455a4031804e114c00a802b02c20ac2017c05706f5009e020802700aa00ac0278557019e0ac2013c04f005a02a400b401f8ed600c2001c00316c630ec0a78c34801f1b440758060800b013c020881b000a029430a81630022003c01f8c3a801f003c02084d100e2338402f863d0115003e30a8030800b185401880050c2a007a002c6150082114c007800501022d3423140238ede3692007c663001e013c7af801f805e3234650818d16fd003e0158663009e008c00f809d001e1b5407e80628047013c57f8663007600c200fc09d001e2bfc331804f03c23bec02f80308007000c08e815d1865005600280270126021c016844a800b008c013805b006e001400a854f03c20114053401580b6001400a8045025d005602d81e1009a152a002c03b0a22152400281d500ba117c00a807b0de23bf433e401580b60754031400580761524289802b00d6021c04081cb09ae017401684d9003e016c0028735161a005201dc4d100e100561ed822b002a285c0b640378046009c049805b0061008e02080270126008c32d863500aa016c14f8c9718321c6c60e4027804e00ec02d805f0106242c018402780b6003c03f803703c20224013854f00a2021631a807d808201f2013c0891216003c044805b004d01fe0158025013101ee19f8696807700ec015807b001e307201dc493005601ec61a87230926016c015807b007633542488d070e3e335a03dc03b00be120c04c407780fa01544f040018bc6000200ac015000101c65f48000807300e4000406d82b2000200bc017000101ae0a3800080cf03bc000400980120002030cced0001)) (q (ReplayFast.packedGroup 2 0x19c441f400780023424002400180020382002c005001628ec0008005000e00c44c34007800a2754003802d000a290c21b805b00ce018450d877901e2019403787c109963c8a000c00b000a0004004803b004a0032004c005000228ea003c00500750006003800900021a5c007802d182e017403486ef0306) (ReplayFast.packedGroup 1 0x60014815800080070014000802d009e001c0048fcb107e009401a84d90892005c0014009800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25299 : (runProg 6 (evenMask 217) (s25299,get4 s25299 0) p25299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s25299 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z5163 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z7416 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2527 49)⟩,⟨⟨Z175,Z4146,Z175,Z175⟩,⟨Z1003,Z5431,Z1003,Z1003⟩,⟨Z1847,Z7618,Z1847,Z1847⟩,Z2753⟩,⟨⟨Z328,(R (R Z4584 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1197 u88 88),(R (R Z5678 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u104 Z2074 104),(R u60 Z3009 60)⟩,⟨⟨Z530,Z4927,Z530,Z530⟩,⟨Z1413,(R (R Z6824 u24 24) u88 88),Z1413,Z1413⟩,Z2273,Z3458⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5228 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7438 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z195 1),Z4220,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1036 u88 88),(R (R Z5497 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z7667 u24 24) u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z2811 u39 39) u63 63)⟩,⟨⟨Z353,(R (R Z4702 u62 62) u126 126),Z353,Z353⟩,⟨Z1309,(R Z5754 u106 106),Z1309,Z1309⟩,Z2157,(R u60 Z3068 60)⟩,⟨⟨Z554,Z4980,Z554,Z554⟩,⟨(R u60 Z1431 60),Z6875,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2322 109),Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z5275 u62 62) u126 126),Z926,Z926⟩,⟨Z1723,(R (R Z7471 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2617 113)⟩,⟨⟨Z262,Z4318,Z262,Z262⟩,⟨Z1091,(R (R Z5549 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1957,Z7721,Z1957,Z1957⟩,Z2840⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1354,Z1354⟩,Z2218,Z3318⟩,⟨⟨Z581,(R Z5036 u106 106),Z581,Z581⟩,⟨(R Z1464 u124 124),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,Z2435,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z971,Z5358,Z971,Z971⟩,⟨(R u103 Z1809 103),Z7516,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2678 u124 124)⟩,⟨⟨Z291,(R (R Z4414 u62 62) u126 126),Z291,Z291⟩,⟨Z1146,Z5603,Z1146,Z1146⟩,⟨(R (R u103 Z2029 103) u111 111),Z7830,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u113 Z2934 113)⟩,⟨⟨Z497,(R (R Z4847 u62 62) u126 126),Z497,Z497⟩,⟨Z1389,(R (R Z6786 u16 16) u80 80),Z1389,Z1389⟩,(R u60 Z2245 60),Z3392⟩,⟨⟨(R Z614 u80 80),(R Z5108 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,(R (R Z7235 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2509 113),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z5185 u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2532 49)⟩,⟨⟨Z182,Z4166,Z182,Z182⟩,⟨(R Z1010 u24 24),(R (R Z5452 u62 62) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u104 Z1851 104),(R (R Z7643 u24 24) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2773⟩,⟨⟨(R u103 Z333 103),(R (R Z4615 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1254,(R (R Z5700 u62 62) u126 126),Z1254,Z1254⟩,Z2083,(R u127 Z3042 127)⟩,⟨⟨Z536,Z4942,Z536,Z536⟩,⟨(R u60 Z1417 60),Z6833,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2291 u106 106) u124 124),Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z5242,Z894,Z894⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7444 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R Z5514 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z7671 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2817⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4715 u62 62) u126 126),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1327,(R Z5770 u106 106),Z1327,Z1327⟩,Z2162,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z558,Z4991,Z558,Z558⟩,⟨Z1441,(R (R Z6935 u16 16) u80 80),Z1441,Z1441⟩,(R u45 Z2331 45),Z3564⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,⟨Z932,Z5298,Z932,Z932⟩,⟨(R Z1759 u106 106),(R (R Z7480 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u60 Z2639 60)⟩,⟨⟨Z267,Z4346,Z267,Z267⟩,⟨(R Z1117 u24 24),(R Z5567 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1965 104),Z7734,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z466,Z4801,Z466,Z466⟩,⟨Z1358,(R (R Z5858 u62 62) u126 126),Z1358,Z1358⟩,Z2229,Z3325⟩,⟨⟨(R Z591 u16 16),(R (R Z5045 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z7079 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z983,(R Z5375 u106 106),Z983,Z983⟩,⟨Z1821,Z7552,Z1821,Z1821⟩,(R Z2705 u61 61)⟩,⟨⟨Z295,(R Z4442 u106 106),Z295,Z295⟩,⟨Z1167,(R (R Z5623 u62 62) u126 126),Z1167,Z1167⟩,(R u104 (R u103 Z2060 103) 104),(R u60 Z2949 60)⟩,⟨⟨(R Z508 u106 106),(R (R Z4866 u62 62) u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1400,(R (R Z6794 u24 24) u88 88),Z1400,Z1400⟩,(R u60 Z2250 60),Z3399⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R u29 Z1505 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z5203,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z186,Z4194,Z186,Z186⟩,⟨Z1017,(R (R Z5462 u62 62) u126 126),Z1017,Z1017⟩,⟨(R u104 Z1857 104),(R (R Z7648 u24 24) u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z2782 u126 126)⟩,⟨⟨Z340,(R Z4656 u106 106),Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2121 109),(R u60 Z3054 60)⟩,⟨⟨Z543,Z4966,Z543,Z543⟩,⟨(R u60 Z1422 60),Z6841,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2298 45),Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,(R (R Z5256 u62 62) u126 126),Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7450 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨Z249,(R (R Z4247 u62 62) u126 126),Z249,Z249⟩,⟨(R u29 Z1050 29),(R Z5525 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1924,(R (R Z7679 u24 24) u88 88),Z1924,Z1924⟩,(R u127 Z2822 127)⟩,⟨⟨(R u104 Z386 104),Z4739,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1335,(R (R Z5781 u62 62) u126 126),Z1335,Z1335⟩,Z2199,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z562,Z5007,Z562,Z562⟩,⟨Z1447,(R (R Z6941 u16 16) u80 80),Z1447,Z1447⟩,(R u45 Z2338 45),Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4021 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z941,(R (R Z5325 u62 62) u126 126),Z941,Z941⟩,⟨(R Z1763 u106 106),Z7496,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2651⟩,⟨⟨Z281,Z4370,Z281,Z281⟩,⟨Z1127,(R (R Z5582 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7751,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u128 Z2877 128)⟩,⟨⟨Z475,(R Z4819 u106 106),Z475,Z475⟩,⟨Z1370,(R (R Z6736 u24 24) u88 88),Z1370,Z1370⟩,(R Z2236 u111 111),Z3337⟩,⟨⟨Z600,(R Z5066 u106 106),Z600,Z600⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7115 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u128 Z2473 128),Z3642⟩⟩,⟨⟨⟨Z153,(R (R Z4113 u62 62) u126 126),Z153,Z153⟩,⟨Z988,(R (R Z5388 u62 62) u126 126),Z988,Z988⟩,⟨Z1828,(R (R Z7569 u24 24) u88 88),Z1828,Z1828⟩,(R u113 Z2720 113)⟩,⟨⟨Z300,(R (R Z4506 u62 62) u126 126),Z300,Z300⟩,⟨(R Z1173 u24 24),(R (R Z5645 u62 62) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u104 (R u103 Z2064 103) 104),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z512,(R Z4884 u106 106),Z512,Z512⟩,⟨Z1404,(R (R Z6806 u24 24) u88 88),Z1404,Z1404⟩,Z2255,Z3432⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5133,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2517 113),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2556 113)⟩,⟨⟨Z190,Z4210,Z190,Z190⟩,⟨Z1029,(R (R Z5479 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u104 Z1863 104),(R (R Z7655 u24 24) u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2787⟩,⟨⟨(R u103 Z344 103),(R (R Z4686 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),Z5738,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2150,(R u60 Z3061 60)⟩,⟨⟨Z547,Z4973,Z547,Z547⟩,⟨(R u60 Z1426 60),Z6850,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2306 45),Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z5263,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7459 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨Z256,(R (R Z4305 u62 62) u126 126),Z256,Z256⟩,⟨(R u93 Z1076 93),Z5532,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),Z7715,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R u65 Z434 65),Z4755,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5805 u62 62) u126 126),Z1347,Z1347⟩,Z2211,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z569,Z5016,Z569,Z569⟩,⟨Z1456,(R (R Z6977 u24 24) u88 88),Z1456,Z1456⟩,(R (R Z2381 u106 106) u126 126),Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4043 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z962,(R (R Z5338 u62 62) u126 126),Z962,Z962⟩,⟨(R Z1791 u39 39),(R (R Z7506 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2673⟩,⟨⟨Z285,Z4386,Z285,Z285⟩,⟨(R Z1142 u88 88),Z5593,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7788,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R Z2916 u61 61)⟩,⟨⟨Z486,(R (R Z4836 u62 62) u126 126),Z486,Z486⟩,⟨Z1382,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1382,Z1382⟩,(R Z2241 u111 111),Z3352⟩,⟨⟨Z607,Z5083,Z607,Z607⟩,⟨(R u93 Z1489 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2505 49),Z3654⟩⟩,⟨⟨⟨Z162,Z4122,Z162,Z162⟩,⟨Z993,Z5408,Z993,Z993⟩,⟨Z1838,(R (R Z7575 u24 24) u88 88),Z1838,Z1838⟩,Z2744⟩,⟨⟨Z306,(R (R Z4547 u62 62) u126 126),Z306,Z306⟩,⟨Z1192,Z5658,Z1192,Z1192⟩,(R u104 Z2069 104),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z524,(R (R Z4899 u62 62) u126 126),Z524,Z524⟩,⟨Z1409,(R (R Z6819 u24 24) u88 88),Z1409,Z1409⟩,(R u60 Z2259 60),Z3452⟩,⟨⟨Z715,(R (R Z5146 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2522,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z722 u77 77),(R Z5173 u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2528 49)⟩,⟨⟨Z176,Z4150,Z176,Z176⟩,⟨Z1004,Z5434,Z1004,Z1004⟩,⟨Z1848,(R (R Z7636 u24 24) u88 88),Z1848,Z1848⟩,(R Z2756 u62 62)⟩,⟨⟨Z329,(R Z4595 u106 106),Z329,Z329⟩,⟨(R Z1198 u88 88),(R (R (R Z5691 u62 62) u106 106) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u104 Z2075 104),(R u127 Z3037 127)⟩,⟨⟨Z531,(R Z4930 u106 106),Z531,Z531⟩,⟨Z1414,(R (R Z6825 u24 24) u88 88),Z1414,Z1414⟩,Z2275,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7439 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z218 u13 13),(R Z4226 u106 106),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R Z1037 u88 88),(R (R Z5501 u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z7668 u24 24) u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z354,(R (R Z4703 u62 62) u126 126),Z354,Z354⟩,⟨Z1321,(R (R Z5759 u62 62) u126 126),Z1321,Z1321⟩,Z2158,(R u60 Z3072 60)⟩,⟨⟨Z555,Z4981,Z555,Z555⟩,⟨(R u60 Z1432 60),(R (R Z6902 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,(R (R Z5283 u62 62) u126 126),Z927,Z927⟩,⟨Z1730,(R (R Z7472 u16 16) u80 80),Z1730,Z1730⟩,Z2628⟩,⟨⟨Z263,Z4325,Z263,Z263⟩,⟨Z1095,(R Z5552 u106 106),Z1095,Z1095⟩,⟨(R u104 Z1962 104),Z7724,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2841⟩,⟨⟨(R Z455 u77 77),Z4779,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1355,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1355,Z1355⟩,Z2223,Z3319⟩,⟨⟨Z585,(R Z5037 u106 106),Z585,Z585⟩,⟨(R Z1465 u124 124),(R (R Z7071 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R (R Z2456 u40 40) u64 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,(R (R Z5361 u62 62) u126 126),Z972,Z972⟩,⟨Z1815,Z7517,Z1815,Z1815⟩,(R Z2679 u124 124)⟩,⟨⟨Z292,(R (R Z4415 u62 62) u126 126),Z292,Z292⟩,⟨(R Z1147 u88 88),(R (R Z5606 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7840,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨Z1394,(R (R Z6787 u16 16) u80 80),Z1394,Z1394⟩,Z2246,Z3393⟩,⟨⟨Z615,Z5110,Z615,Z615⟩,⟨(R u29 Z1501 29),Z7275,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2510 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z5188 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2549 113)⟩,⟨⟨Z183,(R (R Z4182 u62 62) u126 126),Z183,Z183⟩,⟨(R Z1011 u24 24),Z5455,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1852,(R (R Z7645 u24 24) u88 88),Z1852,Z1852⟩,Z2776⟩,⟨⟨Z334,(R (R Z4616 u62 62) u126 126),Z334,Z334⟩,⟨(R u29 Z1255 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2084 45),(R u127 Z3043 127)⟩,⟨⟨Z539,Z4947,Z539,Z539⟩,⟨Z1418,Z6834,Z1418,Z1418⟩,(R Z2293 u124 124),Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,(R (R Z5245 u62 62) u126 126),Z895,Z895⟩,⟨(R u128 Z1639 128),(R (R Z7446 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),(R (R Z5519 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z7673 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4716 u62 62) u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1329,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1329,Z1329⟩,Z2189,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z559,Z4997,Z559,Z559⟩,⟨Z1442,(R (R Z6936 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2333 45),Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,(R (R Z5301 u62 62) u126 126),Z933,Z933⟩,⟨(R Z1760 u106 106),(R (R Z7489 u24 24) u88 88),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u60 Z2645 60)⟩,⟨⟨Z270,(R (R Z4362 u62 62) u126 126),Z270,Z270⟩,⟨(R Z1118 u24 24),(R (R (R Z5570 u62 62) u106 106) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1966 104),Z7735,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u128 Z2868 128)⟩,⟨⟨Z469,(R Z4806 u106 106),Z469,Z469⟩,⟨Z1359,(R (R Z5864 u62 62) u126 126),Z1359,Z1359⟩,Z2230,Z3327⟩,⟨⟨Z593,(R (R Z5049 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1473 29),(R (R Z7107 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3620⟩⟩,⟨⟨⟨Z139,(R Z4094 u106 106),Z139,Z139⟩,⟨Z984,Z5376,Z984,Z984⟩,⟨Z1822,Z7558,Z1822,Z1822⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,(R (R Z4462 u62 62) u126 126),Z296,Z296⟩,⟨(R Z1169 u24 24),(R Z5633 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u104 (R u103 Z2061 103) 104),(R u60 Z2950 60)⟩,⟨⟨(R Z509 u106 106),(R Z4869 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1401,Z6795,Z1401,Z1401⟩,(R u60 Z2252 60),Z3417⟩,⟨⟨Z688,Z5122,Z688,Z688⟩,⟨(R u29 Z1506 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2514 113),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5204,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z187,Z4200,Z187,Z187⟩,⟨Z1023,(R (R Z5471 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1860,(R (R Z7649 u24 24) u88 88),Z1860,Z1860⟩,(R Z2784 u126 126)⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2122 109),(R u60 Z3055 60)⟩,⟨⟨Z544,Z4967,Z544,Z544⟩,⟨(R u60 Z1423 60),Z6842,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2299 45),Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z5258,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7454 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113)⟩,⟨⟨Z250,(R (R Z4248 u62 62) u126 126),Z250,Z250⟩,⟨(R u29 Z1056 29),Z5527,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1930,(R (R Z7685 u24 24) u88 88),Z1930,Z1930⟩,(R u103 Z2823 103)⟩,⟨⟨(R u104 Z392 104),(R Z4744 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1336,(R (R Z5784 u62 62) u126 126),Z1336,Z1336⟩,Z2203,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z563,(R (R Z5010 u62 62) u126 126),Z563,Z563⟩,⟨Z1450,(R (R Z6943 u16 16) u80 80),Z1450,Z1450⟩,(R u109 Z2357 109),Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z953,Z5329,Z953,Z953⟩,⟨Z1765,(R (R Z7501 u24 24) u88 88),Z1765,Z1765⟩,Z2661⟩,⟨⟨Z282,Z4376,Z282,Z282⟩,⟨Z1131,Z5587,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7760,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u104 Z2878 104)⟩,⟨⟨Z477,(R (R Z4824 u62 62) u126 126),Z477,Z477⟩,⟨Z1374,(R (R Z6749 u16 16) u80 80),Z1374,Z1374⟩,(R Z2237 u111 111),Z3339⟩,⟨⟨Z601,Z5068,Z601,Z601⟩,⟨(R u93 Z1484 93),Z7164,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u128 (R u104 Z2475 104) 128),Z3644⟩⟩,⟨⟨⟨Z158,(R (R Z4114 u62 62) u126 126),Z158,Z158⟩,⟨Z989,(R Z5398 u106 106),Z989,Z989⟩,⟨Z1832,(R (R Z7571 u24 24) u88 88),Z1832,Z1832⟩,(R Z2731 u125 125)⟩,⟨⟨Z302,(R (R Z4507 u62 62) u126 126),Z302,Z302⟩,⟨Z1186,(R (R Z5648 u62 62) u126 126),Z1186,Z1186⟩,(R u104 (R u103 Z2065 103) 104),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z518,(R (R (R Z4887 u62 62) u106 106) u126 126),Z518,Z518⟩,⟨Z1406,Z6807,Z1406,Z1406⟩,(R u60 Z2256 60),Z3434⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5136 u62 62) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2518 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5220 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2557 113)⟩,⟨⟨Z191,Z4214,Z191,Z191⟩,⟨Z1030,(R Z5488 u106 106),Z1030,Z1030⟩,⟨Z1864,(R (R Z7656 u24 24) u88 88),Z1864,Z1864⟩,Z2791⟩,⟨⟨(R u103 Z345 103),(R (R Z4687 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2151,(R u60 Z3062 60)⟩,⟨⟨Z548,Z4974,Z548,Z548⟩,⟨Z1427,Z6853,Z1427,Z1427⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R (R Z5266 u62 62) u126 126),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨Z258,(R (R Z4306 u62 62) u126 126),Z258,Z258⟩,⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),Z7716,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z440 65),Z4756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5809 u62 62) u126 126),Z1348,Z1348⟩,Z2212,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z575,(R (R Z5019 u62 62) u126 126),Z575,Z575⟩,⟨(R Z1461 u124 124),(R (R Z6979 u24 24) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2383 45),Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4044 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,(R Z5345 u106 106),Z967,Z967⟩,⟨(R u103 Z1796 103),(R (R Z7507 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2675 u124 124)⟩,⟨⟨Z287,(R Z4394 u106 106),Z287,Z287⟩,⟨(R Z1143 u88 88),(R (R Z5596 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7820,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z488,Z4838,Z488,Z488⟩,⟨Z1383,(R (R Z6782 u16 16) u80 80),Z1383,Z1383⟩,Z2242,Z3357⟩,⟨⟨Z611,(R (R Z5086 u62 62) u126 126),Z611,Z611⟩,⟨(R u93 Z1490 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2506 113),Z3656⟩⟩,⟨⟨⟨Z165,Z4126,Z165,Z165⟩,⟨Z997,(R (R Z5410 u62 62) u126 126),Z997,Z997⟩,⟨(R Z1839 u40 40),Z7582,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2746⟩,⟨⟨Z308,(R (R Z4548 u62 62) u126 126),Z308,Z308⟩,⟨Z1193,(R (R Z5661 u62 62) u126 126),Z1193,Z1193⟩,(R u104 Z2070 104),Z2999⟩,⟨⟨Z525,Z4911,Z525,Z525⟩,⟨Z1410,(R (R Z6820 u24 24) u88 88),Z1410,Z1410⟩,(R u60 Z2261 60),Z3454⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5150 u106 106),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1553,(R (R Z7408 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2523 49),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R (R (R Z5176 u62 62) u106 106) u126 126),Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2529 49)⟩,⟨⟨Z178,Z4152,Z178,Z178⟩,⟨Z1005,(R (R Z5441 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u104 Z1849 104),(R (R Z7637 u24 24) u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2764⟩,⟨⟨(R u103 Z330 103),(R Z4596 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1199 u88 88),Z5693,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u104 Z2076 104),(R u127 Z3038 127)⟩,⟨⟨Z532,Z4932,Z532,Z532⟩,⟨Z1415,(R (R Z6826 u24 24) u88 88),Z1415,Z1415⟩,Z2277,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5233 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7441 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z221 65),(R Z4228 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),(R (R Z5504 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1894 u39 39),(R (R Z7669 u24 24) u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4704 u62 62) u126 126),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,(R Z5768 u106 106),Z1322,Z1322⟩,Z2159,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z556,Z4986,Z556,Z556⟩,⟨(R u60 Z1433 60),(R (R Z6932 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2329,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,(R Z5293 u106 106),Z930,Z930⟩,⟨Z1736,(R (R Z7474 u16 16) u80 80),Z1736,Z1736⟩,(R u60 Z2633 60)⟩,⟨⟨Z264,Z4326,Z264,Z264⟩,⟨Z1114,(R (R Z5557 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u104 Z1963 104),Z7727,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z459,(R (R Z4782 u62 62) u126 126),Z459,Z459⟩,⟨Z1356,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1356,Z1356⟩,Z2224,Z3320⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5040 u62 62) u106 106) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2457 u16 16) u40 40),Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z5368,Z979,Z979⟩,⟨Z1818,Z7519,Z1818,Z1818⟩,(R Z2680 u124 124)⟩,⟨⟨Z293,(R (R Z4416 u62 62) u126 126),Z293,Z293⟩,⟨Z1160,(R Z5610 u106 106),Z1160,Z1160⟩,(R u104 (R u103 Z2058 103) 104),(R Z2942 u125 125)⟩,⟨⟨Z502,(R (R Z4857 u62 62) u126 126),Z502,Z502⟩,⟨Z1395,(R (R Z6790 u16 16) u80 80),Z1395,Z1395⟩,(R u60 Z2248 60),Z3395⟩,⟨⟨(R Z616 u80 80),(R (R Z5113 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2511 113),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z5197,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z184,(R (R Z4183 u62 62) u126 126),Z184,Z184⟩,⟨(R Z1014 u24 24),(R Z5457 u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1854,(R (R Z7646 u24 24) u88 88),Z1854,Z1854⟩,Z2779⟩,⟨⟨(R u103 Z335 103),(R Z4651 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1266 29),(R Z5710 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u45 Z2089 45),(R u127 Z3044 127)⟩,⟨⟨Z541,(R (R Z4950 u62 62) u126 126),Z541,Z541⟩,⟨Z1419,Z6836,Z1419,Z1419⟩,(R (R Z2294 u106 106) u124 124),Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,Z5253,Z899,Z899⟩,⟨(R u128 Z1645 128),(R (R Z7447 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z244 u77 77),(R (R Z4245 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1042,Z5521,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7675 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2820⟩,⟨⟨Z380,Z4733,Z380,Z380⟩,⟨Z1330,(R (R Z5777 u62 62) u126 126),Z1330,Z1330⟩,Z2197,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z560,(R (R Z5000 u62 62) u126 126),Z560,Z560⟩,⟨Z1444,(R (R Z6939 u16 16) u80 80),Z1444,Z1444⟩,(R u45 Z2334 45),Z3569⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R (R Z5305 u62 62) u126 126),Z934,Z934⟩,⟨Z1761,Z7490,Z1761,Z1761⟩,(R u60 Z2646 60)⟩,⟨⟨Z275,(R (R Z4363 u62 62) u126 126),Z275,Z275⟩,⟨(R Z1119 u24 24),(R (R Z5575 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,Z7738,Z1968,Z1968⟩,(R u128 Z2871 128)⟩,⟨⟨Z471,(R (R Z4811 u62 62) u126 126),Z471,Z471⟩,⟨Z1360,(R (R Z6716 u16 16) u80 80),Z1360,Z1360⟩,Z2231,Z3333⟩,⟨⟨Z594,(R (R Z5052 u62 62) u126 126),Z594,Z594⟩,⟨(R u29 Z1474 29),(R (R Z7108 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3632⟩⟩,⟨⟨⟨Z141,(R Z4095 u106 106),Z141,Z141⟩,⟨Z985,Z5377,Z985,Z985⟩,⟨Z1826,(R (R Z7567 u24 24) u88 88),Z1826,Z1826⟩,(R u113 Z2713 113)⟩,⟨⟨Z297,(R (R Z4463 u62 62) u126 126),Z297,Z297⟩,⟨(R Z1170 u24 24),(R (R (R Z5636 u62 62) u106 106) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u104 (R u103 Z2062 103) 104),(R u60 Z2961 60)⟩,⟨⟨(R Z510 u106 106),(R (R Z4874 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1402,Z6800,Z1402,Z1402⟩,Z2253,Z3422⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5123,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2515 113),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R Z5206 u62 62) u126 126),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2554 113)⟩,⟨⟨Z188,Z4202,Z188,Z188⟩,⟨Z1024,(R Z5474 u106 106),Z1024,Z1024⟩,⟨(R u104 Z1861 104),(R (R Z7650 u24 24) u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),(R Z5733 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2128 109),(R u60 Z3056 60)⟩,⟨⟨Z545,Z4969,Z545,Z545⟩,⟨Z1424,Z6845,Z1424,Z1424⟩,(R u45 Z2302 45),Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5259,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7455 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113)⟩,⟨⟨Z251,Z4254,Z251,Z251⟩,⟨(R u29 Z1057 29),Z5528,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1945 u40 40),Z7702,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4749 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1344,(R Z5797 u106 106),Z1344,Z1344⟩,Z2209,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z565,(R Z5014 u106 106),Z565,Z565⟩,⟨Z1451,(R (R Z6972 u24 24) u88 88),Z1451,Z1451⟩,(R u109 Z2359 109),Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4041 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z959,Z5330,Z959,Z959⟩,⟨(R Z1788 u39 39),(R (R Z7503 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2667⟩,⟨⟨Z283,Z4378,Z283,Z283⟩,⟨Z1139,Z5588,Z1139,Z1139⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7776,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u128 (R u104 Z2880 104) 128)⟩,⟨⟨Z478,Z4827,Z478,Z478⟩,⟨Z1380,(R (R Z6779 u16 16) u80 80),Z1380,Z1380⟩,(R Z2238 u111 111),Z3341⟩,⟨⟨Z605,(R (R Z5071 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u128 (R u104 Z2478 104) 128),Z3649⟩⟩,⟨⟨⟨Z159,(R (R Z4115 u62 62) u126 126),Z159,Z159⟩,⟨Z991,(R (R (R Z5401 u62 62) u106 106) u126 126),Z991,Z991⟩,⟨Z1833,(R (R Z7572 u24 24) u88 88),Z1833,Z1833⟩,Z2734⟩,⟨⟨Z303,(R (R Z4508 u62 62) u126 126),Z303,Z303⟩,⟨Z1187,Z5653,Z1187,Z1187⟩,(R u104 (R u103 Z2066 103) 104),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z519,(R (R Z4892 u62 62) u126 126),Z519,Z519⟩,⟨Z1407,Z6812,Z1407,Z1407⟩,Z2257,Z3437⟩,⟨⟨(R Z696 u13 13),(R Z5141 u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1531 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2519 113),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5223,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z7435 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2558 113)⟩,⟨⟨Z192,Z4216,Z192,Z192⟩,⟨Z1031,(R Z5489 u106 106),Z1031,Z1031⟩,⟨Z1868,(R (R Z7657 u24 24) u88 88),Z1868,Z1868⟩,Z2794⟩,⟨⟨(R u103 Z346 103),(R (R Z4688 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R (R Z5745 u62 62) u126 126),Z1304,Z1304⟩,Z2152,(R u60 Z3066 60)⟩,⟨⟨Z550,(R (R Z4977 u62 62) u126 126),Z550,Z550⟩,⟨(R u60 Z1428 60),Z6863,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2314 109),Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,(R Z5270 u106 106),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7469 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113)⟩,⟨⟨Z260,(R (R Z4308 u62 62) u126 126),Z260,Z260⟩,⟨(R u93 Z1082 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u40 40),Z7718,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z441 65),(R Z4761 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R (R Z5812 u62 62) u126 126),Z1349,Z1349⟩,Z2214,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z579,(R Z5022 u106 106),Z579,Z579⟩,⟨(R Z1462 u124 124),Z7028,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2386 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,Z5347,Z969,Z969⟩,⟨Z1800,(R (R Z7509 u24 24) u88 88),Z1800,Z1800⟩,(R Z2676 u124 124)⟩,⟨⟨Z288,Z4398,Z288,Z288⟩,⟨(R Z1144 u88 88),Z5598,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),Z7821,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z491,(R Z4842 u106 106),Z491,Z491⟩,⟨Z1384,(R (R Z6783 u16 16) u80 80),Z1384,Z1384⟩,Z2243,Z3361⟩,⟨⟨(R Z612 u80 80),(R Z5095 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2507 113),Z3668⟩⟩,⟨⟨⟨Z172,Z4134,Z172,Z172⟩,⟨Z998,(R (R Z5413 u62 62) u126 126),Z998,Z998⟩,⟨(R Z1843 u40 40),Z7583,(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2747⟩,⟨⟨Z314,Z4568,Z314,Z314⟩,⟨(R Z1195 u88 88),(R (R Z5670 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u104 Z2071 104),(R u60 Z3003 60)⟩,⟨⟨Z528,Z4916,Z528,Z528⟩,⟨Z1411,(R (R Z6822 u24 24) u88 88),Z1411,Z1411⟩,(R u60 Z2262 60),Z3455⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5155 u62 62) u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2525 49),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z5181 u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2531 49)⟩,⟨⟨Z181,(R Z4162 u106 106),Z181,Z181⟩,⟨Z1009,Z5443,Z1009,Z1009⟩,⟨(R u104 Z1850 104),(R (R Z7640 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2770⟩,⟨⟨Z331,(R (R Z4614 u62 62) u126 126),Z331,Z331⟩,⟨Z1200,(R (R Z5696 u62 62) u126 126),Z1200,Z1200⟩,(R u104 Z2082 104),Z3041⟩,⟨⟨Z534,(R (R Z4935 u62 62) u126 126),Z534,Z534⟩,⟨Z1416,(R (R Z6827 u24 24) u88 88),Z1416,Z1416⟩,(R (R Z2289 u106 106) u124 124),Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z5236,Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7442 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z226 65),Z4230,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1039,Z5510,Z1039,Z1039⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7670 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4714 u62 62) u126 126),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1323,(R Z5769 u106 106),Z1323,Z1323⟩,Z2160,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z557,(R (R Z4989 u62 62) u126 126),Z557,Z557⟩,⟨Z1440,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1440,Z1440⟩,(R u45 Z2330 45),Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,(R (R (R Z5296 u62 62) u106 106) u126 126),Z931,Z931⟩,⟨Z1754,(R (R Z7476 u16 16) u80 80),Z1754,Z1754⟩,(R u60 Z2637 60)⟩,⟨⟨Z265,Z4332,Z265,Z265⟩,⟨(R Z1116 u24 24),(R Z5566 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1964 104),Z7730,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z465,(R (R Z4797 u62 62) u126 126),Z465,Z465⟩,⟨Z1357,(R (R Z5855 u62 62) u126 126),Z1357,Z1357⟩,Z2225,Z3323⟩,⟨⟨(R Z590 u16 16),Z5042,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2458 u16 16) u64 64),Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,(R (R Z5371 u62 62) u126 126),Z980,Z980⟩,⟨Z1820,Z7549,Z1820,Z1820⟩,(R u49 Z2682 49)⟩,⟨⟨Z294,Z4426,Z294,Z294⟩,⟨Z1161,(R (R Z5615 u62 62) u126 126),Z1161,Z1161⟩,(R u104 (R u103 Z2059 103) 104),Z2946⟩,⟨⟨(R Z507 u106 106),(R Z4861 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1396,Z6793,Z1396,Z1396⟩,Z2249,Z3397⟩,⟨⟨(R Z617 u80 80),Z5115,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z7297 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2512 113),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z750 u13 13),Z5198,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2551 113)⟩,⟨⟨Z185,(R (R Z4184 u62 62) u126 126),Z185,Z185⟩,⟨(R Z1015 u24 24),Z5460,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u104 Z1856 104),(R (R Z7647 u24 24) u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u103 Z336 103),(R Z4652 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1267 29),Z5712,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2090 45),(R Z3049 u124 124)⟩,⟨⟨Z542,(R (R Z4964 u62 62) u126 126),Z542,Z542⟩,⟨(R u60 Z1420 60),Z6839,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2297 45),Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,Z5254,Z904,Z904⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7448 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2591 49)⟩,⟨⟨Z247,(R (R Z4246 u62 62) u126 126),Z247,Z247⟩,⟨(R u29 Z1044 29),Z5522,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7678 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨(R u104 Z383 104),Z4738,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1333,Z5779,Z1333,Z1333⟩,Z2198,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z561,(R Z5005 u106 106),Z561,Z561⟩,⟨Z1445,(R (R Z6940 u16 16) u80 80),Z1445,Z1445⟩,(R u45 Z2336 45),Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R (R Z5308 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1762 u106 106),Z7495,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u60 Z2648 60)⟩,⟨⟨Z276,(R (R Z4364 u62 62) u126 126),Z276,Z276⟩,⟨(R Z1121 u24 24),(R (R Z5579 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,Z7748,Z1975,Z1975⟩,(R u104 Z2872 104)⟩,⟨⟨Z472,Z4815,Z472,Z472⟩,⟨Z1369,(R (R Z6719 u24 24) u88 88),Z1369,Z1369⟩,Z2235,Z3335⟩,⟨⟨Z599,Z5060,Z599,Z599⟩,⟨(R u29 Z1477 29),(R (R Z7111 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u104 Z2472 104),Z3633⟩⟩,⟨⟨⟨Z146,(R Z4096 u106 106),Z146,Z146⟩,⟨Z986,(R (R Z5380 u62 62) u126 126),Z986,Z986⟩,⟨Z1827,(R (R Z7568 u24 24) u88 88),Z1827,Z1827⟩,(R u113 Z2714 113)⟩,⟨⟨Z299,(R (R Z4464 u62 62) u126 126),Z299,Z299⟩,⟨(R Z1172 u24 24),(R (R Z5641 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u104 (R u103 Z2063 103) 104),(R u60 Z2962 60)⟩,⟨⟨(R Z511 u106 106),(R Z4883 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1403,Z6801,Z1403,Z1403⟩,(R u60 Z2254 60),Z3427⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5125 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2516 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z5210,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z189,Z4206,Z189,Z189⟩,⟨Z1025,Z5475,Z1025,Z1025⟩,⟨(R u104 Z1862 104),(R (R Z7653 u24 24) u88 88),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R Z2786 u126 126)⟩,⟨⟨Z343,(R (R (R Z4668 u62 62) u106 106) u126 126),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2133 u106 106),(R u60 Z3060 60)⟩,⟨⟨Z546,(R Z4972 u106 106),Z546,Z546⟩,⟨Z1425,Z6849,Z1425,Z1425⟩,(R u45 Z2303 45),Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,Z5262,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7458 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113)⟩,⟨⟨Z255,Z4260,Z255,Z255⟩,⟨(R u93 Z1070 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),Z7712,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u1 Z408 1),Z4751,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1345,Z1345⟩,Z2210,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z568,Z5015,Z568,Z568⟩,⟨Z1453,(R (R Z6973 u24 24) u88 88),Z1453,Z1453⟩,(R u109 Z2364 109),Z3578⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4042 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,Z5335,Z960,Z960⟩,⟨Z1789,(R (R Z7505 u24 24) u88 88),Z1789,Z1789⟩,Z2670⟩,⟨⟨Z284,Z4382,Z284,Z284⟩,⟨Z1140,(R Z5591 u106 106),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7779,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u128 (R u104 Z2883 104) 128)⟩,⟨⟨Z483,(R Z4831 u106 106),Z483,Z483⟩,⟨Z1381,(R (R Z6780 u16 16) u80 80),Z1381,Z1381⟩,(R Z2240 u111 111),Z3351⟩,⟨⟨Z606,Z5075,Z606,Z606⟩,⟨(R u93 Z1486 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2495 49),Z3651⟩⟩,⟨⟨⟨Z160,(R (R Z4116 u62 62) u126 126),Z160,Z160⟩,⟨Z992,(R (R Z5406 u62 62) u126 126),Z992,Z992⟩,⟨Z1834,(R (R Z7573 u24 24) u88 88),Z1834,Z1834⟩,Z2737⟩,⟨⟨Z305,(R (R Z4546 u62 62) u126 126),Z305,Z305⟩,⟨Z1190,Z5654,Z1190,Z1190⟩,(R u104 Z2067 104),(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z522,(R (R Z4896 u62 62) u126 126),Z522,Z522⟩,⟨Z1408,Z6813,Z1408,Z1408⟩,(R u60 Z2258 60),Z3451⟩,⟨⟨Z714,Z5143,Z714,Z714⟩,⟨(R u93 Z1532 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2521 113),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7437 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2574⟩,⟨⟨Z193,Z4218,Z193,Z193⟩,⟨Z1035,(R (R (R Z5492 u62 62) u106 106) u126 126),Z1035,Z1035⟩,⟨Z1871,(R (R Z7658 u24 24) u88 88),Z1871,Z1871⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z347,(R (R Z4701 u62 62) u126 126),Z347,Z347⟩,⟨Z1307,(R (R Z5748 u62 62) u126 126),Z1307,Z1307⟩,Z2156,(R u60 Z3067 60)⟩,⟨⟨Z551,Z4979,Z551,Z551⟩,⟨(R u60 Z1429 60),Z6866,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2315 109),Z3527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z5273,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7470 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113)⟩,⟨⟨Z261,Z4314,Z261,Z261⟩,⟨(R u93 Z1083 93),(R Z5544 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1954 104),Z7720,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4766 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,(R Z5838 u106 106),Z1352,Z1352⟩,Z2217,Z3317⟩,⟨⟨Z580,(R (R Z5027 u62 62) u126 126),Z580,Z580⟩,⟨(R Z1463 u124 124),(R (R Z7068 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 Z2395 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,(R (R Z5350 u62 62) u126 126),Z970,Z970⟩,⟨(R u103 Z1808 103),(R (R Z7510 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2677⟩,⟨⟨Z290,Z4400,Z290,Z290⟩,⟨(R Z1145 u88 88),(R Z5601 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),Z7824,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z496,Z4844,Z496,Z496⟩,⟨Z1385,(R (R Z6784 u16 16) u80 80),Z1385,Z1385⟩,Z2244,Z3372⟩,⟨⟨(R Z613 u80 80),(R (R Z5100 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7199 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2508 113),Z3672⟩⟩,⟨⟨⟨Z173,Z4138,Z173,Z173⟩,⟨Z999,(R (R Z5429 u62 62) u126 126),Z999,Z999⟩,⟨(R Z1844 u40 40),Z7585,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2750⟩,⟨⟨Z317,(R (R Z4583 u62 62) u126 126),Z317,Z317⟩,⟨(R Z1196 u88 88),Z5675,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u104 Z2072 104),(R u60 Z3008 60)⟩,⟨⟨Z529,(R (R Z4919 u62 62) u126 126),Z529,Z529⟩,⟨Z1412,(R (R Z6823 u24 24) u88 88),Z1412,Z1412⟩,Z2264,Z3456⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5158 u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2526 49),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25299 ok25299)
