import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 17181081620) (lf 57349)) (node (lf 990878240020267148) (lf 8855193839290336739344) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 7527091331768779194412) (lf 1548467) (lf 1548467)) (node (lf 876645) (lf 891797948303196180) (lf 876645) (lf 876645))) (node (node (lf 22541666230281) (lf 3383707) (lf 135256305746036) (lf 22541666230281)) (node (lf 22542605918217) (lf 8264916047727113371672) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1130534359360454692) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046286980976582794) (lf 10940039198) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 112160655638556) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480269) (lf 9298077857433082495048) (lf 15906480269) (lf 15906480269)) (node (lf 141303419347177) (lf 1099005862830047336) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 810731505810817156) (lf 900827140072210486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 9297933724652820332584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712777) (lf 1130537656016338952) (lf 712777) (lf 712777)) (node (lf 9445872513899808129212) (lf 1153055654153191432) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3178821) (lf 7305658333195195957270) (lf 1335443)) (node (lf 319523) (lf 7527055287578597376016) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 1130494776001740822) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454789) (lf 107212048072720) (lf 1153051257985663012) (lf 92918464454789)) (node (lf 7046766601) (lf 1008889885857841176) (lf 7046766601) (lf 7046766601)) (node (lf 12027736542807803314182) (lf 1080962874132299828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 1080956280485314600) (lf 11745239183) (lf 11745239183)) (node (lf 7583686697) (lf 7084306415907579953182) (lf 7583686697) (lf 7583686697)) (node (lf 1679561) (lf 117661435084876) (lf 1679561) (lf 1679561)) (node (lf 8389566517) (lf 140754334679156) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985504407) (lf 12886237248) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 8855247895680004816936) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 1130504670935449612) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 6789140486433576091660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 129753513033766) (lf 11074084997)) (node (lf 125906229469349) (lf 864770298930003984) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 7896017207143898185774) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 11141341222) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 89620398899224) (lf 1153030368606601272) (lf 1006739467)) (node (lf 1044936279962468488) (lf 92369446043676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 109963377180726) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057627309) (lf 1130538758749208632) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956877) (lf 1008900885470511148) (lf 9731956877) (lf 9731956877)) (node (lf 11216124825265393434640) (lf 95668115193886) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15101141137) (lf 123159664394326) (lf 15101141137) (lf 15101141137)) (node (lf 135805928259766) (lf 91268592222216) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677910037) (lf 688195) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 9298059825442386935848) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 698140415144149006) (lf 6510321741) (lf 6510321741)) (node (lf 3293453) (lf 82472901722126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 130855037943876) (lf 4764852231)) (node (lf 96218610196615) (lf 1080943082922999824) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 8855337970971087274030) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 16846340214) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 918823944650850332) (lf 1153052359644790852) (lf 95117487743115)) (node (lf 59926403915789) (lf 810733700471226396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 1044943975603830854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 1008901984982138926) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 112160789856286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 1130493675550572552) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 1153012773199069192) (lf 1024123) (lf 1024123))) (node (node (lf 101165338640520) (lf 6641530507245635469328) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288719541) (lf 6641611587432091074604) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1071941932995690510) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 1153029266276384782) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 9003074038853966594068) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 6641602564839673528336) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1062934734143586324) (lf 1925349) (lf 1925349))) (node (node (lf 79791760533807327459983364) (lf 878294295977984016) (lf 8560036937906308562980) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 783709903683698712) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 864790090139303988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789388457) (lf 140748495478820) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603766799) (lf 810740302842593320) (lf 25840603766799) (lf 25840603766799)) (node (lf 855780147877691534) (lf 10469670940) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663175) (lf 1135017065582329928) (lf 1663175) (lf 1663175)) (node (lf 1990771) (lf 140753058881640) (lf 1990771) (lf 1990771))) (node (node (lf 30238650343447) (lf 1080963977066709046) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 7379481348182792060968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794709) (lf 140754333794312) (lf 794709) (lf 794709)) (node (lf 141304224555201) (lf 7231790286609372577804) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3342661) (lf 1153052356557783062) (lf 872488965)) (node (lf 1466531) (lf 8855220860888101011472) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 1008900880974118956) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 891797948437413910) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111941) (lf 10939924496) (lf 1153022670817132582) (lf 110512261111941)) (node (lf 128104447402149) (lf 8855446045267516456984) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 117659824472116) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930605) (lf 140748629696550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 11275624488) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 92369580261406) (lf 4362444841) (lf 4362444841)) (node (lf 1843401) (lf 138552156323916) (lf 1843401) (lf 1843401)) (node (lf 139104664461493) (lf 78074452492296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782161559) (lf 13422362691) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 7896026211044618059816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 7305658327697637818380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 17181229094) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 7527172381168909221904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 819750795330633774) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 13154607172) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 10939990040) (lf 1153051259327840312) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 7379472334386467536924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028745) (lf 12214501430) (lf 7047028745) (lf 7047028745)) (node (lf 9298240007368016167116) (lf 1044942876092203076) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 819741999237611550) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 131956428636256) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 127552476479496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 4362543159) (lf 1008898681950863400) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 738675560569667598) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 101164599672846) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 127556637229126) (lf 9597689991)) (node (lf 127004935774343) (lf 8855446040869469945872) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197744825) (lf 8265060175009817395246) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 1130494776941264932) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 10940022812) (lf 1153051260267364422) (lf 86321394720901)) (node (lf 130304812884133) (lf 98966515908636) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 1080969471202066496) (lf 1925323) (lf 1925323)) (node (lf 1080995317913796782) (lf 1071965573368102982) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 1135002774548742190) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 123155906297886) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 1130504670667014152) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 85771570872336) (lf 253979) (lf 253979)) (node (lf 106115288719513) (lf 783720898799976492) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321431) (lf 1107970730014720014) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 1153056754067488782) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 107762206408726) (lf 1335429)) (node (lf 10551960982613777399822) (lf 774698306382430224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 900814489111822380) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1098963531162615828) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 878297594512916496) (lf 8707691955289546227748) (lf 79791760605869320014209028)) (node (lf 3825541157) (lf 8264961083723387158552) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311429) (lf 900818887158333492) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080992019110461608) (lf 1130511269750145062) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365067) (lf 900812295390167080) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 8855446047466539712540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1630351) (lf 123158724870216) (lf 1630351) (lf 1630351)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517438318590189256710) (lf 900825489529700416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 794697) (lf 698140415009931276) (lf 794697) (lf 794697)) (node (lf 141304157438144) (lf 91268860657676) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 127554355527716) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 8264952072126085890064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107757) (lf 8265105209906579554348) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1071941933532561430) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 878294296514854936) (lf 8781713119864653971494) (lf 110512261243017)) (node (lf 101716168319113) (lf 8855148809891132719132) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430036103) (lf 131953475846196) (lf 14430036103) (lf 14430036103)) (node (lf 110016382146554406048989228) (lf 891813891691561016) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 819749701120606252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583834157) (lf 774706002963824670) (lf 7583834157) (lf 7583834157)) (node (lf 1843345) (lf 14362001492) (lf 1843345) (lf 1843345)) (node (lf 134706416615604) (lf 6051198663690790535176) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782210711) (lf 1008918479804039244) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 864783493069537320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 8707691942095406694412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 129754720993336) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 8855337954478412857360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 100067235512366) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 15570526312) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 774708756574732316) (lf 8707755023276515573828) (lf 24740957921293)) (node (lf 11745452171) (lf 8855211860285916020764) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 123157516910646) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 1071964473856475204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 7896071241543333707806) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 698134917183275016) (lf 5704818709) (lf 5704818709)) (node (lf 974953) (lf 135249057988616) (lf 974953) (lf 974953))) (node (node (lf 84122774184073) (lf 16107462768) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 8265105207707556298792) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369885) (lf 1130504671069667342) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 129751902421006) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 135255500439656) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 8264843990133075312664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 1080959575597416494) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1130511269615927332) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 810737553727979550) (lf 1153056757825585222) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8265006121918684200988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 117660629778496) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211049) (lf 1107994370387132486) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339626131) (lf 900827139937992756) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 6641602578033813061672) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 1130512367248523272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 9002902895471056437256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 86871082516496) (lf 1269899) (lf 1269899)) (node (lf 101716973658265) (lf 95669054717996) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967038111) (lf 738675560972320788) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 91269397528596) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 135249997512726) (lf 1335431)) (node (lf 999903581552459926) (lf 9297933711458680799248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056363) (lf 9298059827641410191404) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 10067337238) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 900809545336029200) (lf 1153030367264423972) (lf 92919001325703)) (node (lf 57728185999397) (lf 8855337958876459368472) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 8265060178308352278580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 1130531060959739942) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96216999387271) (lf 92369916166184) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154485265) (lf 138548935098396) (lf 3154485265) (lf 3154485265)) (node (lf 16040681615) (lf 1008918473160163404) (lf 16040681615) (lf 16040681615)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 1008911880586788928) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 7084360464600666636328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792315561036808216) (lf 738675560435449868) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 17181212708) (lf 4630683653)) (node (lf 99517413531813) (lf 7084369458605781860368) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 123156845821996) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 1130538756467507222) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793297612932) (lf 819744752580083736) (lf 8560172056890246201400) (lf 7379454317793297612932)) (node (lf 828755251310133384) (lf 7379454319987958022172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 8265006136212335362102) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 1071957876786708536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973577) (lf 918828892922937388) (lf 1140973577) (lf 1140973577)) (node (lf 7583637521) (lf 6715398556030482104350) (lf 7583637521) (lf 7583637521)) (node (lf 13758963857) (lf 1135039055815114836) (lf 13758963857) (lf 13758963857)) (node (lf 7986667575) (lf 6124994647185017716744) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 123156241842260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 900812290088566824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 8560181039900245147660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 17181376568) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 8855355968876922372112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 16846274670) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 9003056050843736145988) (lf 42334217805837)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 900825484228100160) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143666995246) (lf 1107993270875504708) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9298059819944828796958) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667591) (lf 698140414741495816) (lf 7986667591) (lf 7986667591)) (node (lf 7852597305) (lf 1153011673687425032) (lf 7852597305) (lf 7852597305))) (node (node (lf 828746454143238280) (lf 7379382255796850196496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 9298167911833444024360) (lf 3825639449) (lf 3825639449)) (node (lf 16980353229) (lf 1130512367651176462) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 17181032462) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 17181802604) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 756688305919426584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 7584161865) (lf 1130531060825522212) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552966797) (lf 89620801552414) (lf 1153055660998295662) (lf 112711552966797)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 131954281152576) (lf 14832738501) (lf 14832738501)) (node (lf 16175194349) (lf 1062977065811017832) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 1080962877555081268) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 774711500521963560) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272597) (lf 1130533257969762312) (lf 6510272597) (lf 6510272597)) (node (lf 141304224653533) (lf 9076842994153359736840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038606860) (lf 7379454313390888255504) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495894168) (lf 8264952087519248678956) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 17248821471) (lf 828747553519894548) (lf 17248821471) (lf 17248821471)) (node (lf 3326247) (lf 129752305074196) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 8707601874500905631764) (lf 90117)) (node (lf 990895282651873428) (lf 9297915697060171284496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 1130512368053829652) (lf 843811) (lf 843811))) (node (node (lf 40133852274697) (lf 878285499884830736) (lf 17181868148) (lf 40133852274697)) (node (lf 57727112241189) (lf 9297933715856727310360) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 1098968479434702884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 774711505823563816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 1008892084881096732) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 112163608428616) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177961) (lf 1130537662458789992) (lf 16175177961) (lf 16175177961))) (node (node (lf 810733704834072708) (lf 918834390481076278) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 94569274638376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839069209) (lf 1107970729612066824) (lf 5839069209) (lf 5839069209)) (node (lf 9335178535360133824700) (lf 78074720927756) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1153012774138593302) (lf 1597587)) (node (lf 1351843) (lf 783705505637187600) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 8855355984270085161004) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 1008895936393117712) (lf 1153052357497307172) (lf 110510650499205)) (node (lf 57728185999369) (lf 1080947480969510936) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 1135006070466052148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1098969578946330662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 1080971124227833896) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 7379454321087469649950) (lf 4362461201) (lf 4362461201)) (node (lf 1843405) (lf 9298167931624653324364) (lf 1843405) (lf 1843405)) (node (lf 7852433461) (lf 140753998405750) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 109962102210632) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 9297969753449839362088) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 9002749775282748817420) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 130853024677926) (lf 13221568645)) (node (lf 99517413499013) (lf 8265006115321614434320) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 8264952088618760306734) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 16845684774) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9003056044246666379320) (lf 9597722763)) (node (lf 1044936279962452104) (lf 6420241642551826022428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028805) (lf 8265060179407863906358) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 140754334187576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956873) (lf 1080958479508570156) (lf 9731956873) (lf 9731956873)) (node (lf 11216124835161132302352) (lf 810734799982854174) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 16174882961) (lf 131955757547606) (lf 16174882961) (lf 16174882961)) (node (lf 135805928128694) (lf 101164197019656) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301641) (lf 1597524) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 109962437656616) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 1130485979371716622) (lf 8389402717) (lf 8389402717)) (node (lf 3162383) (lf 1153003977508569102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3309935) (lf 134153572876356) (lf 2617434119)) (node (lf 127005338443943) (lf 1134986279256752144) (lf 127005338443943) (lf 127005338443943)) (node (lf 864796144030826654) (lf 109962840309806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577798375) (lf 2097307) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 89620667334684) (lf 1153055658179723332) (lf 95118293049483)) (node (lf 95119232770189) (lf 7896017197248293535772) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 112163071557696) (lf 1679563) (lf 1679563)) (node (lf 16175194287) (lf 1130531063107223622) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 963857187447930910) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 747682759421771784) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 1153022668803866632) (lf 2072827) (lf 2072827))) (node (node (lf 101165338624136) (lf 7379400270195359711248) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107974313) (lf 7084333445201925619756) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 1130534357884059662) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 1153030365788028942) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1153055654958497812) (lf 1106053)) (node (lf 10551816850382935736334) (lf 7084324422609508073488) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 8855301941074556616748) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1130533258775068692) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 774708755769425936) (lf 9002758795676143108132) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 8264925054926368129048) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 8265006135112823734324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474212521) (lf 828753601303609382) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81604190059559036492267526) (lf 819747494782369827) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 8265105201110486532124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663119) (lf 13422461000) (lf 1663119) (lf 1663119)) (node (lf 7986913395) (lf 1071986464089030764) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836387863) (lf 1135007172595253302) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7527055300772736909352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256153) (lf 698136016963354636) (lf 6510256153) (lf 6510256153)) (node (lf 141303419248833) (lf 7305577262904345001996) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 9076897045045469675542) (lf 1409359877)) (node (lf 1351717) (lf 95667175669776) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 1080958476085788716) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 1130512368188047382) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 734172511369134104) (lf 1153029267886997542) (lf 92919001391241)) (node (lf 101716168335497) (lf 123155503644696) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722466349) (lf 140754334040102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 783720904101576748) (lf 10671480967) (lf 10671480967)) (node (lf 3020234769) (lf 6420241643651337650206) (lf 3020234769) (lf 3020234769)) (node (lf 1974473) (lf 1008923970718318676) (lf 1974473) (lf 1974473)) (node (lf 138554908754148) (lf 7305550239107557474312) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 118208171532435) (lf 13423370312) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 8264961092519480180776) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 1044920335097200652) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1153012773467504652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 107764488110136) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 900799095949033488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 16845930564) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 1153052358839484472) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 8265105215404137693238) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167084) (lf 1130531062973005892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8264961087021922041886) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 129751499767816) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410069) (lf 15033172035) (lf 3825410069) (lf 3825410069)) (node (lf 31339772715033) (lf 1080956277062533160) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 107761669537806) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 135253218738246) (lf 10134560903)) (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 8855355985369596788782) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 828752501791981604) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 756694358199435294) (lf 1153052359779008582) (lf 95117487743109)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 1135012667535818816) (lf 1663115) (lf 1663115)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 131951999451166) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 882790748243132424) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347548) (lf 1153029265873731592) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286299) (lf 6198817656675055681552) (lf 1286299) (lf 1286299)) (node (lf 101717107875993) (lf 7895990184446622285868) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 1130538755930636302) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 82473304375316) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 108861718052886) (lf 1597573)) (node (lf 105014031999119) (lf 7895981161854204739600) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 7896107278036934131756) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1130537656821645332) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 810737552788455440) (lf 9002839860469435924516) (lf 84122371432583)) (node (lf 2751766537) (lf 8265006119719660945432) (lf 2751766537) (lf 2751766537)) (node (lf 1026932878649893058) (lf 9298059832039456702516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 891803996086911014) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387275) (lf 900827139132686376) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 9298167905236374257692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826959) (lf 9298239987019668127816) (lf 1826959) (lf 1826959)) (node (lf 16577880275) (lf 1099009161364930670) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279848181778) (lf 900827140743299136) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424767508503) (lf 8855220874082240544808) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510157849) (lf 10403020812) (lf 6510157849) (lf 6510157849)) (node (lf 1157563658807279808) (lf 101164465455116) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 129753378816036) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 8855247882485865283600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 8855401020266358947884) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 1130534358420930582) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 774708756306296856) (lf 1153051258119880742) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 86871887822876) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 138550545711156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 1130512370469748792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 7583670289) (lf 7895981169550786134046) (lf 7583670289) (lf 7583670289)) (node (lf 1974417) (lf 1080987063388209236) (lf 1974417) (lf 1974417)) (node (lf 1135041812513980596) (lf 6124985639985762959368) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 1080976071694614604) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 8265006128515753967656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 9002839847275296391180) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3178861) (lf 130854232637496) (lf 1105927)) (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 7379562416274619760686) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 16846225512) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 878296495806578716) (lf 8781541999571487998020) (lf 42333143965709)) (node (lf 15772016811) (lf 94568469331996) (lf 15772016811) (lf 15772016811)) (node (lf 13490512009) (lf 131953610063926) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 1130534361507938372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 900815593925050414) (lf 12013723795) (lf 12013723795)) (node (lf 16308920467) (lf 8265006123018195828766) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 1130480481410842632) (lf 7852433429) (lf 7852433429)) (node (lf 7986815033) (lf 17180983304) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 16912769148) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 8855401018067335692328) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 882790748645785614) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 130851414065166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 17181769832) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 85772107743256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922748) (lf 11677630510) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 819744752982736926) (lf 9076897090125446414440) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 105563585773596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153036) (lf 8855446067257749012544) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194665) (lf 1130538759688732742) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321931657349) (lf 918833290969448500) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 7084324435803647606824) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 1044920334828765192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719085) (lf 9076689871766028861448) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 6346436645261274316816) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 7084360466799689891884) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826975) (lf 1130493676355878932) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 101165002326036) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 17181098006) (lf 1597575)) (node (lf 999903581552459918) (lf 94567664025616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056347) (lf 109962706092076) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 16845553686) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 900827137522073616) (lf 9003056033251550101540) (lf 110511187370119)) (node (lf 57727112224777) (lf 109961363914776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878448541828) (lf 8855355988668131672116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 1062940781927301158) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 107213658685480) (lf 9731956871) (lf 9731956871)) (node (lf 7583686701) (lf 6346436652957855711262) (lf 7583686701) (lf 7583686701)) (node (lf 14966907023) (lf 1080976068271833164) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 140753461534830) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 1008913531800387648) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 7379508369780556333096) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 747682759690207244) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 101166210285606) (lf 4630814725)) (node (lf 95119098552453) (lf 7379517363785671557136) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 131952938975276) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 140754333909014) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399558) (lf 864780748853870616) (lf 8781532985775163473976) (lf 7379454317793767399558)) (node (lf 1044936279962468516) (lf 7527028272577902870556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 8855301946572114755638) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057823917) (lf 1130534360702631992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957193) (lf 918841537910636588) (lf 1140957193) (lf 1140957193)) (node (lf 7583834129) (lf 783713202218582046) (lf 7583834129) (lf 7583834129)) (node (lf 15101173905) (lf 16107044948) (lf 15101173905) (lf 15101173905)) (node (lf 135805995245751) (lf 7305586267904576503816) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 123158389325908) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7896107275837910876200) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 1130538755796418572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 9003056020057410568204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 108864805060676) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 9298077826646756917264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 8855301942174068244526) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 16375832692) (lf 7986798663) (lf 7986798663))) (node (node (lf 80999653353768227677749252) (lf 819744752848519196) (lf 9076843027138708570180) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 8855220867485170778140) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 1130538759554515012) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 95668451049518) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 109961766567966) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839052823) (lf 10402988040) (lf 5839052823) (lf 5839052823)) (node (lf 958521) (lf 6789149491433807593480) (lf 958521) (lf 958521))) (node (node (lf 84122707067016) (lf 684626313834856464) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953443865) (lf 123156577386536) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832738461) (lf 1044920335231418382) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 1153011674090078222) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 134156391448686) (lf 13356032135)) (node (lf 1384489) (lf 8264898033328603856920) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 1062939682415673380) (lf 7584161833) (lf 7584161833))) (node (node (lf 6346382602072256233604) (lf 963859941058854942) (lf 1153056760509939822) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 918820091528314908) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 138551351017536) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363561) (lf 1130533264412213352) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 1135006073083625524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 7895981175048344272936) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167561) (lf 1071941932593037320) (lf 5839167561) (lf 5839167561)) (node (lf 9445872513900345131228) (lf 1153049057083326472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663780156267462668) (lf 756683907872915472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 8855247897879028072492) (lf 516147) (lf 516147)) (node (lf 17248821469) (lf 1130504671472320532) (lf 17248821469) (lf 17248821469)) (node (lf 3162411) (lf 130851816718356) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 8707691946493453205524) (lf 90119)) (node (lf 990895282651873420) (lf 92368640737296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 864785692092792876) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 1044920335634071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926016521) (lf 878287698908119056) (lf 17181884534) (lf 40134926016521)) (node (lf 3825541159) (lf 94568200896536) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1130537657895387172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046286980976582788) (lf 878296496611885096) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 96218744414351) (lf 1080949679992766492) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 963880277192114248) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952557) (lf 1108013062084804712) (lf 17248952557) (lf 17248952557))) (node (node (lf 810733705035423876) (lf 963870386754863158) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424759956) (lf 6641611585233067819048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712729) (lf 1130538755527983112) (lf 712729) (lf 712729)) (node (lf 141304224686305) (lf 81373255860236) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 9002902903167637831702) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 9298077842039919706156) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 882790749182656534) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 1080953530431176720) (lf 1153055656032239652) (lf 92919001325701)) (node (lf 101716168335525) (lf 10201235480) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504384708614) (lf 12080283700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1130537658029604902) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 1134999476013858856) (lf 10671480971) (lf 10671480971)) (node (lf 7583834159) (lf 8264898036627138740254) (lf 7583834159) (lf 7583834159)) (node (lf 1974477) (lf 123158993305676) (lf 1974477) (lf 1974477)) (node (lf 68727329169461) (lf 140754334695542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834823) (lf 1080973874818842696) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 98967321215016) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 1153011673955860492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 134151559610406) (lf 10000375941)) (node (lf 125906229502117) (lf 8855301925681393827856) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 8855247898978539700270) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 12349300792) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 1080953530968047640) (lf 9076843020541638803512) (lf 11476770955)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 1008906378532257846) (lf 4899512329) (lf 4899512329)) (node (lf 130307497500845) (lf 891820488761327684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731940489) (lf 1080971124496269356) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 16175079569) (lf 138552827412566) (lf 16175079569) (lf 16175079569)) (node (lf 1112522164304265398) (lf 107761266884616) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910025) (lf 14362632278) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558569) (lf 8265060171711282511912) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 10403037198) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 90169483231246) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 135253084520516) (lf 4764917767)) (node (lf 100616656707719) (lf 9664364560) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 918829987132964910) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 2097403) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 1008895937198424092) (lf 9076843028238220197958) (lf 112710479093899)) (node (lf 130303739125925) (lf 8264952078723155656732) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 963875879145603136) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 1062958374113345606) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801155093) (lf 1080959579020197934) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 10603888670) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 1130494775062216712) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 8707745983091911983112) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 702640712344371216) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 7379481350381815316524) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 1098963530759962638) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 1153051256509267982) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 91269531746326) (lf 1138821)) (node (lf 10551960965571011592206) (lf 7379472327789397770256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1071941933398343700) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869319544422404) (lf 878296495001272336) (lf 1153012775078117412) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 8264952076524132401176) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 9298023803242437673012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789159081) (lf 1130504672680280102) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448974183116652550) (lf 819747502097350696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 8855401011470265925660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827015) (lf 117661166649416) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 1130534364192292972) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 12215148598) (lf 47830836371475) (lf 47830836371475)) (node (lf 1499191) (lf 783718699776720936) (lf 1499191) (lf 1499191)) (node (lf 696393) (lf 698139315498287116) (lf 696393) (lf 696393)) (node (lf 141304157569248) (lf 8707529812508821061644) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 91270471270436) (lf 2483101701)) (node (lf 29140078370853) (lf 7527082309176361648144) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 1135001672419541036) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 1044920335768289302) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 734173610880778264) (lf 9003056034351061729318) (lf 110511187435657)) (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 118210990497927) (lf 123157382692916) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 882806692436803640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 878297596391964716) (lf 11745222791) (lf 11745222791)) (node (lf 7583670313) (lf 7084324430306089467934) (lf 7583670313) (lf 7583670313)) (node (lf 1646737) (lf 1080981565829988436) (lf 1646737) (lf 1646737)) (node (lf 1135041812513980596) (lf 1152999579059339272) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615985488007) (lf 112161125466188) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1130531059214909452) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 7305739392490930634764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 108863999754296) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 7896107262643771342864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 13288824902) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 756694358065217564) (lf 9076897063737167347768) (lf 1155085)) (node (lf 11611234443) (lf 774704903452196892) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 117659958689846) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855504637150434525356) (lf 1062957274601717828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 100066161770526) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 138554572243056) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974965) (lf 130851011411976) (lf 974965) (lf 974965))) (node (node (lf 3825410057) (lf 15033983072) (lf 3825410057) (lf 3825410057)) (node (lf 3825655849) (lf 1134999473396285480) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 108861181181966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 17181491270) (lf 11208302727)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 963865983540953134) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 1130504672546062372) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 774708756708950046) (lf 9076897071433748742214) (lf 95118293082253)) (node (lf 846771849111306380) (lf 7379562406379015110684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 12885590080) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 1098987171132375110) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 138549069316126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 1130511267736879112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050675216444) (lf 8707754990291166740488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 7379409277394614468624) (lf 1302683) (lf 1302683)) (node (lf 106115288703145) (lf 8264925065921484406828) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 698140415546802196) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 1153003977911222292) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 127553416003606) (lf 1138823)) (node (lf 855771350710796430) (lf 8264916043329066860560) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056371) (lf 8265042159511796252716) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1107970730417373204) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454791) (lf 819744752043212816) (lf 1153022670682914852) (lf 92918464454791)) (node (lf 7046766629) (lf 7896107267041817853976) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 109963242962996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 1130512369261789222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956875) (lf 918826693899681832) (lf 9731956875) (lf 9731956875)) (node (lf 3154485289) (lf 123155772080156) (lf 3154485289) (lf 3154485289)) (node (lf 1958031) (lf 131954818023496) (lf 1958031) (lf 1958031)) (node (lf 16577880243) (lf 1130537662861443182) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 918839888039215168) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 9297942731852075089960) (lf 65424633159703) (lf 65424633159703)) (node (lf 794649) (lf 9396248588) (lf 794649) (lf 794649)) (node (lf 141303352131776) (lf 107761535320076) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 134151425392676) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 9297969740255699828752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 117659287601196) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1098963531296833558) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 783715955561054232) (lf 1153052357631524902) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 6346436651858344083484) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 900827139401121836) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362412049) (lf 8264916051025648255006) (lf 4362412049) (lf 4362412049)) (node (lf 15101173961) (lf 1135030259721961556) (lf 15101173961) (lf 15101173961)) (node (lf 138554908639412) (lf 1153002877594271752) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7895918115861830975622) (lf 1135019267223158860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 8855301938875533361192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 1098963530625744908) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 7305793435686459179020) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 134152767569976) (lf 1006706695)) (node (lf 30239724216359) (lf 918813494458548240) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 864786791604420654) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 15838961772) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217707533) (lf 783715955829489692) (lf 9002902928456405270596) (lf 42334217707533)) (node (lf 15771984011) (lf 7379481341585722294300) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 138550679928886) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1098986071620747332) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 698136016694919176) (lf 64327135043605) (lf 64327135043605)) (node (lf 974905) (lf 7305649318299359805448) (lf 974905) (lf 974905))) (node (node (lf 101715094462601) (lf 6198790635077291409424) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 117659019165736) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1130511268139532302) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 134149948997646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 134156257230956) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 711652309645639704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922744) (lf 8265105211006091182126) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 900809546275553310) (lf 1153052362329145452) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 7527172387765978988572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 9298167925027583557696) (lf 13758980237) (lf 13758980237)) (node (lf 132507192107241) (lf 140750777180230) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339658901) (lf 98966985932852) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 7379472340983537303592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 1130531058946473992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719069) (lf 1153030365385375752) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478020865789331144716) (lf 6420223621556246741008) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992488) (lf 7527082324569524437036) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843297) (lf 747682760227078164) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 107762072190996) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 7305649325995941199894) (lf 1204363)) (node (lf 8191210140077751713934) (lf 7084333429808762830864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 918828887621337132) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 738675561106538518) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111943) (lf 918823943845543952) (lf 1153049058962374692) (lf 110512261111943)) (node (lf 3825541129) (lf 8265060162915189489688) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 9298077846437966217268) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 1008898686447255592) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362461225) (lf 6641584558137745408030) (lf 4362461225) (lf 4362461225)) (node (lf 16040648847) (lf 1135019264605585484) (lf 16040648847) (lf 16040648847)) (node (lf 68727329415253) (lf 1130538762775740532) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879251) (lf 1080969474624847936) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 810740297540993064) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007711) (lf 1130494775330652172) (lf 1007711) (lf 1007711)) (node (lf 3195139) (lf 135249326424076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 107763280150566) (lf 9463472261)) (node (lf 125905692598437) (lf 100065222246416) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 138550008840236) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 11007123492) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399556) (lf 900827138058944536) (lf 1153029269094957112) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 8264898035527627112476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028807) (lf 105565330604086) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091597) (lf 1098979474550980664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1224988445433233416) (lf 94563637493795) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11215908652483279650832) (lf 7895990176750040891422) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16174915729) (lf 16912449620) (lf 16174915729) (lf 16174915729)) (node (lf 135805189939383) (lf 1153003977105915912) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13745439023113) (lf 138549404860500) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 8265042157312772997160) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 140747891376140) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1153052355886694412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 127556503011396) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 112159850332176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 16846323828) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 864780749122306076) (lf 1153049061109858372) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 95667980976156) (lf 7315234853) (lf 7315234853)) (node (lf 15638012041) (lf 109964048269376) (lf 15638012041) (lf 15638012041)) (node (lf 132507192090799) (lf 140750642962500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15944596496403) (lf 107214061338670) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 918821191039942686) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667543) (lf 16845438984) (lf 7986667543) (lf 7986667543)) (node (lf 860217) (lf 7305658325498614562824) (lf 860217) (lf 860217))) (node (node (lf 101165338640532) (lf 6198808649475800924176) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362543145) (lf 131952670539816) (lf 4362543145) (lf 4362543145)) (node (lf 16980353181) (lf 1130531059349127182) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 1153012773601722382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 135255903092846) (lf 7305658333200028598407)) (node (lf 2751782949) (lf 6420241640352802766872) (lf 2751782949) (lf 2751782949)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 1130533259848810532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7526974222789667537028) (lf 1080953531370700830) (lf 1153056760912593012) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 7896125283639350624284) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 918844280784126024) (lf 13758931085) (lf 13758931085)) (node (lf 16175194345) (lf 1071984265065775208) (lf 16175194345) (lf 16175194345))) (node (node (lf 702645114753925252) (lf 12080930868) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702859460757) (lf 8264916056523206393896) (lf 134702859460757) (lf 134702859460757)) (node (lf 712789) (lf 1130534357481406472) (lf 712789) (lf 712789)) (node (lf 9445872513900345131196) (lf 1153051256106614792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386137229) (lf 7895963147455695224848) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 9297969755648862617644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589668572) (lf 882790749048438804) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178801) (lf 134150351650836) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 1153030366190682132) (lf 155655)) (node (lf 8117414155484147122316) (lf 6420241635954756255760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1130531059751780372) (lf 1892581) (lf 1892581))) (node (node (lf 79790579942186610048679940) (lf 756694357259911184) (lf 6789149506826970382372) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 7379481339386699038744) (lf 2751782921) (lf 2751782921)) (node (lf 46734412161093) (lf 7379562419573154644020) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 1107975678689460260) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 783718705078321192) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1134992876326518812) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1008916274136907848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952553) (lf 1130538761970434152) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7084333443002902364200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256201) (lf 140747891343368) (lf 6510256201) (lf 6510256201)) (node (lf 141304224686273) (lf 6124985642184786214924) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1153030366324899862) (lf 1089541)) (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 112161729380396) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1130511268676403222) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 1134996725959720976) (lf 8560118003799113007142) (lf 110511187370117)) (node (lf 92919941079177) (lf 117657945423896) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430052551) (lf 8265105214304626065460) (lf 14430052551) (lf 14430052551)) (node (lf 68727060930637) (lf 1130538757541249062) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 1135014319756378152) (lf 11745222795) (lf 11745222795)) (node (lf 7583686673) (lf 9297915704756752678942) (lf 7583686673) (lf 7583686673)) (node (lf 1679505) (lf 131955086458956) (lf 1679505) (lf 1679505)) (node (lf 139104664576181) (lf 76974940848136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879239) (lf 13423108168) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 7379517376979811090472) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 7231871351402665394188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 135251071254566) (lf 11074117765)) (node (lf 125905692565637) (lf 105562780467216) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091037) (lf 98967723868206) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 16845832248) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 1134996726496591896) (lf 9003074058645175894072) (lf 13624254603)) (node (lf 3154485291) (lf 6715389547731715719196) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1080963973643927606) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 1130512371275055172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724123619464) (lf 1135001675037114412) (lf 79724123619464) (lf 79724123619464)) (node (lf 7717969971) (lf 7084369466302363254814) (lf 7717969971) (lf 7717969971)) (node (lf 1080987069563076752) (lf 9298240000213807661152) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 135805122822326) (lf 108860778528776) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31337759285257) (lf 1135030262339436640) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 112161460944936) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 16845488142) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 91268994875406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 17181474884) (lf 4765048839)) (node (lf 127005875314855) (lf 117657408552976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 747687708499165220) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 1134996726765027356) (lf 1153049061244076102) (lf 112711552835723)) (node (lf 130303739125901) (lf 8855247889082935050268) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1008911876090396736) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 1130533262130511942) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 1080971124630487086) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 828747552714588168) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 8781532959386884407304) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 8264843985735028801552) (lf 237595) (lf 237595)) (node (lf 106115288719529) (lf 7527055302971760164908) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 1130537656418992142) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 1153052356020912142) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 101165136543766) (lf 1204357)) (node (lf 10551960982613777399830) (lf 7527046280379342618640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 7527172396562072010796) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1130534358286712852) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209030) (lf 783715955024183312) (lf 8560118002699601379364) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 98966247473176) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 105565196386356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110461640) (lf 882796796832153638) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196806) (lf 878307491728326696) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071961176664260750) (lf 117658213859356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958087) (lf 8855446071655795523656) (lf 1958087) (lf 1958087)) (node (lf 16443662547) (lf 1099008061853302892) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 7895990182247599030312) (lf 31339772698647) (lf 31339772698647)) (node (lf 696345) (lf 1130484879725854732) (lf 696345) (lf 696345)) (node (lf 141304157569216) (lf 90169349013516) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 107763145932836) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 810727103401459728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094009373) (lf 11543412780) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 756694357796782104) (lf 1153049059096592422) (lf 110512261177481)) (node (lf 128104447402121) (lf 8264852999531353325596) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909063) (lf 9298239976024551850036) (lf 15503909063) (lf 15503909063)) (node (lf 110016824881924623630630956) (lf 1130511270958104632) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 11745353871) (lf 11745353871)) (node (lf 4362444817) (lf 7379472335485979164702) (lf 4362444817) (lf 4362444817)) (node (lf 1974497) (lf 1135024762163740756) (lf 1974497) (lf 1974497)) (node (lf 138554908754100) (lf 81372987424776) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 118208171532423) (lf 1008918477656555596) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7379562412976084877352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 1062934733606715404) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 8560117989505461846028) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 127555697705016) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 8265042144118633463824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 8855256906177794457646) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 16845946950) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 878294296783290396) (lf 1153055657374416952) (lf 42333143932939)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 9298167919530025418806) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368015970476) (lf 1130533261996294212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 864777995511398430) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 85221278965768) (lf 7852433477) (lf 7852433477)) (node (lf 7986913337) (lf 134149546344456) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330428896601853558792) (lf 1135039058432458864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 11274977320) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 828747553117241358) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 127552879132686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 134155988795496) (lf 13355786375)) (node (lf 127005338427527) (lf 131951059927056) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 1008901980485746734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 882795697320525860) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 783715955963707422) (lf 1153055658313941062) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 864776895999770652) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211053) (lf 1130537660177088582) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 6420241649148895789096) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 891797947497889800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050138345532) (lf 8781541966586139164680) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 711647911599128592) (lf 1269907) (lf 1269907)) (node (lf 106115288703129) (lf 8855220876281263800364) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827031) (lf 10403086356) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 90169885884436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 134150485868566) (lf 1204359)) (node (lf 999886538786652302) (lf 8855211853688846254096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 8855337969871575646252) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 10403102742) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499207) (lf 864780748316999696) (lf 9076689887159191650340) (lf 110510650499207)) (node (lf 31338833158153) (lf 8265042148516679974936) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 918833285667848244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110232232) (lf 1044926383417786406) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 918841537642201128) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461229) (lf 131951865233436) (lf 4362461229) (lf 4362461229)) (node (lf 13624729743) (lf 138551887888456) (lf 13624729743) (lf 13624729743)) (node (lf 16309182643) (lf 1108016360619688046) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546408279848181766) (lf 105564055699520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93694038668630720082395158) (lf 95668786282536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 598041) (lf 16845471756) (lf 598041) (lf 598041)) (node (lf 1157563658807279808) (lf 127552744914956) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 135250937036836) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 8855446056262632734764) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454313395251101828) (lf 810737553325326360) (lf 1153055656166457382) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 6420223628153316507676) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899528773) (lf 864791189650931766) (lf 4899528773) (lf 4899528773)) (node (lf 139104127639725) (lf 1130531062167699512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973581) (lf 918828887084204067) (lf 1140973581) (lf 1140973581)) (node (lf 7583834153) (lf 94568603549726) (lf 7583834153) (lf 7583834153)) (node (lf 16174915785) (lf 15033172052) (lf 16174915785) (lf 16174915785)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 13691543628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 105564391079976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 8560172032700990390284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 135252279214136) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 8265060158517142978576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 15973179502) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 878297595318222876) (lf 1153030369411907652) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 7895990175650529263644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 7527172407557188288576) (lf 15638012101) (lf 15638012101)) (node (lf 13503521126143666995246) (lf 1130537660042870852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161436819) (lf 918829992434565166) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 900806792530427934) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 958569) (lf 9002749773083725561864) (lf 958569) (lf 958569))) (node (node (lf 101715094446217) (lf 6420151563962208682000) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 8855446054063609479208) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 135249460641806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 135255768875116) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 7379454317788934766616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441906360) (lf 8855401021365870575662) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 1044925283906158628) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 918823944785068062) (lf 1153055660864077932) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 900805693018800156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363565) (lf 140754334302278) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 7527046293573482151976) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1062934733338279944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 9003056017858387312648) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020038606868) (lf 7084306408210998558736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 833265998702641304) (lf 810742496564248620) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556818524) (lf 1130494775867523092) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309863) (lf 127553281785876) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 9076536757075279380502) (lf 1335435)) (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 747682760361295894) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 89619862028304) (lf 9003074047650059616292) (lf 84122371432581)) (node (lf 7046897705) (lf 963853888913047576) (lf 7046897705) (lf 7046897705)) (node (lf 12027664485213765386246) (lf 1008905279020630068) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671497359) (lf 1008913530189774888) (lf 10671497359) (lf 10671497359)) (node (lf 3154452497) (lf 6715371534432717832222) (lf 3154452497) (lf 3154452497)) (node (lf 1071978770662473870) (lf 13690896460) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389566549) (lf 140753864188020) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421443301511) (lf 1135012670153392192) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 8264952085320225423400) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 828747552983023628) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 17181016076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 127554489745446) (lf 10000343173)) (node (lf 99517145063557) (lf 7379562399781945344016) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 810743596075876398) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 16845668388) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 918823944382414872) (lf 8560181064089500958776) (lf 1138699)) (node (lf 8560118005452542083208) (lf 8855193845887406506012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4899528713) (lf 8855337975369133785142) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091565) (lf 1130537659237564472) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 94568939421740) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124835161132335144) (lf 8264925058224903012382) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16175079625) (lf 8855446079352376918102) (lf 16175079625) (lf 16175079625)) (node (lf 135805928259798) (lf 90169080578056) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301653) (lf 1335380) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813353) (lf 8855337967672552390696) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 698139315632504846) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 81373390077966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 129755526299716) (lf 2617368583)) (node (lf 100617059377319) (lf 1008885487811330064) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 8265042160611307880494) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 16510050422) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 900809546141335580) (lf 1153051260133146692) (lf 86321394720907)) (node (lf 7315234829) (lf 7527082315773431414812) (lf 7315234829) (lf 7315234829)) (node (lf 1044945627757707400) (lf 918839882737614912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 140754334285892) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465171) (lf 963865988708352046) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 9298077834343338311710) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 9002758780282980319240) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 828746454143238280) (lf 6420169578360718196752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 138549740404776) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232406172) (lf 1062934733740933134) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3359007) (lf 1153022669206519822) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3539325) (lf 17181818990) (lf 1122313)) (node (lf 31338833174565) (lf 7527046284777389129752) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 1071946881670430756) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046280383705464964) (lf 1134996726899245086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468943) (lf 8265060165114212745244) (lf 7449468943) (lf 7449468943)) (node (lf 14832738445) (lf 8855355999663247949896) (lf 14832738445) (lf 14832738445)) (node (lf 17248952559) (lf 1130534363923857512) (lf 17248952559) (lf 17248952559))) (node (node (lf 810733705035423890) (lf 864791194952532022) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702322458773) (lf 8855211866882985787432) (lf 134702322458773) (lf 134702322458773)) (node (lf 794711) (lf 1098963530357309448) (lf 794711) (lf 794711)) (node (lf 9445872513900345000124) (lf 1153052355618258952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 846763051944411276) (lf 8264898028930557345808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1130511268542185492) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 135249863294996) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p34506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b22937c70d0ee61caa936c7d50fc147c68f88822a4d707f40c15269805e4922933c2210cbe09728dbc667236d47e611081c3071e47e4047526585f6096a931c38d0aae1d12930c7b924bf204c41a9202a4bb0114082525b88f6196c2ac84a2a4b346044165247a48e1fe292bc83b0fed4956334915724a71864374525185fa096a927c773249b1b2c925c6190e55492623c86310a9e1232923c813106a12828f1c47b1062127a2bac47f099e478a2b9c5730b5215d2922c70d0c8a188a921c5510919448623e9120a483196c2af84a2a47f02343dbc83b0f6d0ede337806f09650ed61da8409076d48f601e813f243548ee31c8694a38f087c8e352398fea1f1e43487c6a46f003c00581b2a46b002c0da523384420a2c12d91f701190e2e43087ce870f0e2c2008386a46317bc253856ca2ff01ec8bf522f89ae18ec3474ff3839a07247f9522da10640e41af90008e6b3cbc7a7835f1e7d1cbe111804704911b4e39a860b0e5d1b3e36986090d9d48ae390872319d548a634f86e8a44f030c07d52258e1a1cb21d1c12500490e7e1d1839f08393eee22e83ae9f6718840124faf9f763ecc7d752238c0e488630486e890a3204c4284fbb8eba1d6c7dd4fb38eae3eca3cdc79b109508ce10f803305c208ca90fc14d030148760618130a437030c07f52198ec61e423a3c70d0e611d0e3a186130e8d44fe0f6913f0b75485e11282798ce209e28c7c459231d08662f98218901b21b4406521585de0bdc16680fc8437118410d52138e821cfc1d6856e840b07ac1025211818603f2907c1f103d603f2906c227059a00928f6c05b23d9482e88783f302f548261c8825ca40f1164236482b8f5e1e6e3cd882b0941481600c8622a407197c250c47b0941124e23e8492a19b1d5c3ae90cca40311ec03384a2a3ff0d2420e51fd880a105c17651fb844a19b431151f984ba47de42487aea3eb0aac336806d04e928d68fa8a350e3e28ba8fac7210e46298a8f9c08b0fd31fa48f8c8710f6120064348800a3df1a0412d884910951ff643787fca3db11ec250808b23d720ac43787aea3d339843a58e5ca3cf0b2c18451e59d7e0d6470951e3808612628f0c6230eca1c4c2dd51df809a12628eec6610d2132ee1ef83cf197521ae33f8bb48f531ea4435448b88f2122a8edc7e723b321bc41551d7a3ae40fc13e9030a3af0a54144902c974f0e445d351d5843e08ca8e9c06b01691dae3b0876aa3a3198434751cf844a19b4311801b04ed4736395870f8eca1c3a8e5ce5f0ea239428e4c7bf0fd51c3e38785baa38f0d6431580370469471616580c9026104160a6817c820304040068104a247117c89151c383d2114c0c4820ea38310c4356876e8f03210c422881a88ef07b410c41858bb21e020bfc17f001e061223ac2230082191c1bb82b1049d02f623b83ff08e902ee05e800b017546fe02684948f3f152c288856e8f3b00243cf879ca37b031c27a80fea37718ec24951b98c7a0aa434951b7844a0e941568276a36b18ac11951b387660d240c1430581920c1409851b186a210728d7c7511f9d46ae23e91aaa35b11f4111804f004946ae24d852109312176437885ca35314248d3c50d0ac616ea8d2cde31bc216ea8d1d19f10994686324804f092d209e41d8826a33f21c43f45179829a1fbe025837f03011e9e3d387ee819707c406547dfa2f21f7a8cec23b00491f96288850f061d1eb63f285f70f5a211a8c8d1910fbd466e3388276a333089413c519782a606ca8cac14d03651f6e2eb87daa32704bc1875191910220f28c7c2cb061d46368bd85f6843717cc0f6812f043545de0f59176a31708943398278a31320943dfc8690f7d461e21d8472a2eb07ac8ba47cb90c21f2a42bc86910ad4616386872aa3071d8c3c0518190e2208a8bfc67304ed45f63ea883ea2f721d441f5179910221ca8b4c1eb22d145de2ed9175887208128b9c82710761fb28b8c5d90a0d45be21b91309073208c4388838a213176c884516d901221b43eb51698bba45a28b5c82310e221328b4c4470409459e390842d0ed94596165830aa2c7198c347516185961b1411e82eea2bf181c3a046998eae1d6c82746978d2e181c34c515da0aa1d74837515b8f5621f28acc0cd0d4a44c28abc6690e81455643a9144a2a710dc2365145885645128a8c3f308d9453e1f7910ca29b1044189514b81ea08128a4c22704521072898c2cb05e529468988a51065e305a8a3c763088a1b1c3c151258ec244928a2c7610ba21c843b65143a25e119a3fdc8170fab21dc3ea42c98f361fec1645141847210f4176513f82aa086289ec817100f21dc403513b8902120c2dd489b91362264012513986ce44d289bc349226b0b2c21e841ca267079c2e881f6a2630cc419d8a0ca25f21d440b512d887e05d4101512b840a080421f8180a2530d141cc512787d60782892c5d10ed9448e0f681a1043144863228498a23f1f9c424c86f0fe120763d6881c8c0b1e6c4248604a23b0fac04c911b834a078288cc14d0049445e0f6821a90eb21dc43a5115902a444e44087dea22310041d8510f87da443621a846ca21710f4177510983d603e43edc44304091eae3d587daa20f186430484470bba080c3c181750e61080e0f58202a20b079c2e2842503ed440e0f485e5089e083a880c0b103c543fe35184170b75) (ReplayFast.packedGroup 6 0x1a4298cd13707f11dee2ea877aa62f190424d5315a3b2471a989c69f10d94c46318848ca483097492b84a28c0345743fa860124812c8e53b8bbb03162c8a987c62922b94c3617d825aa6170abc05c47a18f420432984c0430c76125a927c2fb249d4c1e3318694a60b10e4101530388b6085280fc559203d4c0622f8214a5ff0e3c92f508f818e03f2844c2af00da02da843d089211e0a2484352fd8bb608023d0c7c70f41496692c84a2a12f156c2ae9096a5f701bc90952f980864bde31d92a289cf139c06552f59ce639d42dd52f38be6085a3d2c7a50fed4bc691c8629007221348c0848c952b15fc2ca8a94a5d7017c17d865304b548e63148680821f017c17d825b2472043a96fd25724cd4b2e03092a08ff31fe48e352bf8c82125a95dc7190c454abe06f8024a543471c32f82fb0ff14a263c580bca50717b488b52658bae0802927c10d2472096a3fcc8350ff2096a844c29f050a42223e5c66d04e900263e58008a48b17cc88b524190be1b62919c6730965484e33284b2a3f318fc92747cd83821f328f7d13b25bd477e23e91dea38319c490951b580b248ca8b3c28b23f144ae0f5912aa2bb194c8f7514b8c4a4afa883c597254143fe3b390fe91031d9c88346998d32457243bc055259521c637792ba90df0164932486d88fa4912433c0672511211623d92409087019c957483b843e46d23b0c761238107de0f381f6841707a4105421183d2084241bc5db22951dc63b087708463087c1184237843e08da117c21f045d08d610f823483f3079c0fc41fb83ce07ea0fac1e703e9122623c8488891f11e4247420f83d2083a106c1e90419095e1108256894711ec251425b8442096a12cc22104b120ce3b091668edb1d843b644a588f612923b7c7610edd207e26192ea8fbb207c3ee4813908a210a3dcc8130f711e9641d87a4902320ec41947c190761f02405c867106d1f2643387c8901321b440443fd90ee0ff23dec88110151e8e43887bc8f3321bc3cc43fd90220ff2004c7a300111e863d080088f331e6400447a58f4a0022926c7730c7e493293fc0612505499e0339266876f11fc1db5203897e49fa8fac22523e908ce3178232a38f019c90141858ec6061214cc299238d46fe23e91bea2a711648a951bb88fa46ea8dcc66723710c1603983048fb707ac3ed415983de056238cc7650e310b5e11382d684eb089413a4273844a09ca0ffc1eb03fd08060f58200840f07ac103425184460942127c223049d092e111824a849b088c1264271844a09c224ac47d0929126e23e849a8d471d9c351477f8ec61dfa3bec7630ef91dee3b1877a896711fc259435584520d522a6c4830a9909261118248842f07b410b421d83da087210ac1ed04291e0e3b18782a24b10cc892449788fa125a1d6c077075921a63378868a36f01dc8db518b80f6462a8d0c47d2341451e2ec914685ef066401242f185e2100c17b52ef8c8a15d2921c4c324854bb6060810ca5d700e492152e9803a03ea8f7c28923dd140e3208502a26f117489b52e786ae0602972c06d055649d23fcc8130ff14afe14f92bea5c70e6c20e51ef84420bf437891eea48f1944923519b8ca21e6a1d6c225075a466a970c225074e19c41395275844a49d2921c4790c52490a967c47b259d4b7e38785bb02aa153296ec1510b751dde3bb86d2a5b70884181825a891b11e4246425d8442097296cc44108394b5e09a808a84f301dc11283ad04f149be31f926ea5ab194425052cd844a4b32969c02b03920232968c12700494b3e2ad84a2a4a30884928517f844a0e9c8bf52cd874a45fa965c65324c94b2606385baa58f18a432686f10d014b1609d808aa4f71c34322927aa4eb19c493a52c38d3e1dcc36448518f72214434052c190a21ee295fc6f30d014af68f8808c832b052c0e0819490cb075c4325287a3ee021a2b3c567250d146e28d85ba90d311fc03c856b0965215643888548f8721bc3e1485f90d2217a95dc2df0c5a13bc94852b98fe20d021a1c2210685219601f80b890c31b64407c7f91026219224cc47d009212623e7c881101e0ff23dac7cf10c21ed295bc43d07114996110828724c94ad607c817ca56718dc34f86f50d99127e23d849ea56311041c052af871e499a956c03f0169497e033925f24cd4aae112917ea553074405c525b80ce496a92fd25f0ff14a9e31c92a58df64772951c47d09314a8632f806708f60f3c2c2926724ae128a94fc4a1253b04343e3882ea53718e494cc6630d2149e6348862305a61b741874823904621c403392788ffb17bc0a8856e8687096c1a187f18ffa1fc294bc40306114a5622b83af080211b293ec667055e136c93e47cd807215440a5848d032a208443787cca52716c42b6450388fa0124281437386e60da420e525ba4b6495c9045261a4c20232904c22124114a4634e86b0a51f0de40bf528d8e2a1d0210cc21924394a2e30a861700490e761ce841ca51311ec1ca924124ce495e92b88328a07141424b44f78a0613dc2dd52878ac216ea8f1c7cf10c2478a942c6570db14a0e32b84a0a503016c250527f80b6496a13bc22504ed49f631d8694a4f70de43985279905a480a93bc22100b2482632e920881231a7c366408f811e00040485275874e09da939c479005e1232927d24f0ee60b2c8a086d2a4e3197c8f6524ba496)) (q (ReplayFast.packedGroup 6 0x1ca639387290c4552f622f85f1036211daa5dc6130c0e1cc2a5cc45f0342085210bc5f10346085aa5bc5f1034611da0d6c45f035a0852a5ac5c5295d52ce2e294af22fb45f42fb54b18b6216ac2b854af885e03440fc40918df20242a56c4470efd51be2ee946ea9471774a5154a58bba5292188c5ef0962147a186c31108160c32a42c43f290952ae297878e99070f541e48c82a953069c0f054a78bae44b2a52c1752947111c10154a1888e45a42808184a93f1ef440254818baa5202139c67104e552762e188329a131c84684549b82da52662a58158a92f11648a854958636318aa49c03f016d524621d87891e75523e21d9182a91b10d41f78470a91701cc138548990d248cc1d84365885208b41eb8364a90f13ac065548582ea07faa41c643049951c622c914e8b8f10bc2e387250fba21fca3853e58c7e4f9436654818f12460a929c61324a551fe2e6876ea8fb098413583f6a8f70e9403b9194a8f31c549f9547784be0c2aa3ac787017951ce32386430f0545de0779176a8e31ab42e68770a8df111c8c147618b9a1d82a36c3fb06c504562758114a8d709ac7dd54698d761ad431146a188ae1a82a33c1210611519643f941aa8c70f9c2365461868a0f0c406542f888a50baa2dc0eb28b5517e11c8380a8bb199c347545b81c2009208ac1150195516632092a2a8af1c9440654558baa1dfaa29c5d70fb6080c02280e302da0092a23c345101b10b4a2347e3901a1f8aa17c5d5285d5146039830ea827110ca09544f8dc60c2aa17c785285d504e2eb941295ef162457b544d85e6512e17694498c86093aa23c363101221e43b6544587e602640f0544382ea0e12a20c239287e1dcc177543f84720e0aa1ec437283150ee0769168a87317a42fe4d098e463422a1bc073004950d625881a70ae5503e305940ea86717ac2fe54318e3e1c84648542f8d7e460aa16c5c9106550ae2f69122a85310eca0c541588c25052a13c70f0e6150960b081f6a8471044177542188da507e20582eea83b172438f876ca8371c7c892541988b211ca982c5d72609505e1a287ce8b8f10a42e380d903f705a40fd5415823a4a0a3e8c3f30179073e3e881cea82703b410247d18faa1f42a08c04d257d503e30c86c8a81b115c1f0910ca817012c124540984be0c22a03c63d049550162eb9174a043175c1024f3b88ae0fa42384f39a0423cec03380651e713cee8108f5d00c63cea810c05700b2016c81051eb80b212fc32f808d23d6128aa01c63526f9500631e93ff808209329fec29126f94bee26a92faa7f7015409c8086a7f3071c9bd87e9011d44660389118a7ef197c12d52d98e621cac1a492d8a7eb4df409d91f2a7e7053c1aa53f180e64b3a9f7c02d027647cc9e253ed8276023a992d3250f614fae330863d27d31bf434952bd805e073495e9248a623155498852418aae0e3492047cb80e61f2a9f3c04524d6060c8a492aea7cb186439853e38f5e212443b51df8c76477a9f0c02b098a4d529efc04704994f761ac822ea7b71bf491753d9852618cc1af80870fd208d29ccc04b27314b9e31a92e6a7af17c488b53d58c720ab48ee53d3896a1a3a9e8c71106a949ae022926aa79f1924027934aa79b01dc1d28276a797012c323837f049d4f260248494a78f04e48f653c58c564df29e1c649009e126a9e0c457229d4efe1fe93bd902e119a9ddc651098200b49dcc62b27554ede01491eca76b00bc04653b38c32182439853b18c561934378936126f94b5e014805525ad4ebe0a6837503014eb615292cca757214404553a98c92013c951533580924cd29d3c2e308394e962658498a747144c2dd53a18c76135c24c539f809e146a890c04d22414e7601791eca73713b48dd534d899a4a8a28dc2a92699145e28b851aa4a319649285399856618f49cbc375049d4e5632c886ea71f0d6c9c753938c721a3a9c8c63509154e3e319823489cb1394351534f8aa24d3a9c6c65904b54e2e8fb825aa71318f434a53878ce609d29c2c029026a4e0602a9380a70712d434a5381a4fe47ac044516b891645ac340537f80be4dda9bec03305b647529bdc03906b208d29bcc063071e09729bbc0c1026e493a9bac647049d4dce1a4845d07654dc62cf8570a6df10f4898536d8c7a13543328694a6d706740ac536985120bec5c4536780d6075405c5365856a0104036934ca6c718f41265361a33e2134340535f8c7615d29aec03b0c6a4d541ac935b90521e9c11a53598aa20b6c9a7535780ce197c92853558aa212329a9d3150fcd4d4614a84c3269f18d48ea917309194d36333863d269709dc13a824f226e0932526c649049d27b652689d9031627b29a4c43708da4d1e20582f2a68b19241265343808612529a0c06b03aa02ca99fc04104914cf68cf83c304694cee2f9847697530eec1da838f17514ce60ba843f266f176c101533589fa1252973c03b25ce08d2999c653051e096a998c5f50f294cbe02c828f25a54cb632f806705fa1fe2967c3070cda46623e5c3070f95407e2ad901ea12f019496746a187d211b2173c2e70d42425a995c06124fe0bfc94e532986920e02993c69b0db14c968c0848aa6470b4c31153218c221b2284bc0c505ad407684b901ca63f116c23951898c5a030401a82df01ba4624245524588b6491298ec6610c6e1bd4348531b8c6e) (q (ReplayFast.packedGroup 6 0x2b2c5fa885905fa209c245848f02d237d46ab82a9098e3812469c27b0dde1a7402081f103de46b46d18d510c5a21846cd82a91b561934a69486185fa196402c886104b5035e202841705e616e40f7840d0b4e07c44a480d7044608ac8d694e7004a141c23f88d311ae0b7ca6c8db11b46369c6cd94d506161bbc17e8dab12ce0ad43468d510976255246bc47f0b4e16e4283841703d610346d78f0b1d9a3b9449c830b1d360bf44ac80d911ad24e632b803504f60a9c1548d771df204ec25d805b01161bc4960923891a73954202841705e6169c2dc81f103de035c8d68507044600941158949081a536418594ef29d5035e4a48405082e0bcc0f7840d03e253b4a6b89391bbe0c3c1858225004a035c4698db10dde2514a678dab0e0e36f2469c47d09de392206bd4d703d6234c6d78e7b01a6035c44694db1df2050ca6e82931aed377ea6b81ef03e207b449694eb29de3c2c73d82fd05fe00cc74d8ddf044a04c401281330c2a536c13a8ef904f65372a77c92d127213bca7785b903de16bc0f894e9044a0094a78c47f0a3d53be0f781f103da04c4299852d29e200943078943092e53baa78c47d128a53be3778ed0a9d724b40f781f103da36bc6d886ef05fa0bfc6cd8d8b044a04c401285331289535ea7594d71b5d53b64a48405082e0bcc2dc81ef081a169c0f8850708fa0094112830b1c1253a449694eb29da36baa75c2db05be39eaa74d4e905fe0bec74f54e98b7216bc2d385b51b964a8617e91a49c1307c40f6852702612526202841705e616e40f7840d0b4e07c44a48e090a2a0c24a7494eb044646b4a7380250a0e11fca778d9b1b16368c6d3805f254212e425d8dab056a3542a77c2df29de24b2a75c40d080a105c17989490a2a0c2470485b903de169c0f894ed05be53ac496802508fa141ca77c93909de3a3c17d8dd2a9db366c6c58d9905f60b7449654eb881a101420b82f3129214541848e0905be24b4a7594ed0a4e14944458327128553b60f582df11a2183c49c84ef01a6222c2968533092e250c3798ec8a9d70b7c49686170c1e1bf44a18327111614b434754e9929207bc0f8827b29d20b7c496832129ce5384a7580250dfa250aa75c6fd1289539e0f781f129cd53a613d8d9b04fa0a246cc93631b55539e12682230c1a009249dc44f08cd24e60f781f1127224ec01254e5a9ca09f41498d62a9cb399c1438d5ea9c3538414a82891ccd538673b827d1d2d3826202841705e625240f781f11d36382401282231cf609f4a708ecd0a1e3b9432f8daf044639ec16d890303d62344019860f29ca24e424b80d3096a222c8f680af1aed53966d782231cf60b6c2938515111604dc6ef54e19d36088c73d827d1b5e500c3f3884929c2143c77254e18cbe019ca704e09880a105c17989491d3636bc23e847f1d9a3b9401a865f00ce382473d82db0c6a09f48ea87e71092538698685151bbd382674d847f1dca197c23e8ecd006a1834126825104f6382477c82b51aee04ec25d91ec9c1309ec74d847f1dca019c32f847d1d9a12e470494e110221282a70c0670cbe07c40f687f725d6096c6ef82f91e1f050c0984e0988fa3b3423f8ee5097219dc13d8e9b00ce00d46bb82c102760dd41bb808b1c123c3c3d89181262125262dc81ef0b4e07c4112802508fa11fc3068507129236bc7668ee5006a538473d824d04f60a9c1548d771df204ec26394e38ca247b2a70c47d1d9a00d4306866d03d60b6c49d88d301a6536c77c86fd29ba09ec149869309ba35daa6ec47d1d9a18d416d803508fe3b9448282af1aee12eca6e54db911a11fc772847d1d9a12e414a883b126a24143f680af0f6e35dc02d808a9293169c2dc847d0a0e11fca6c82dd0c5e24eca6d8da31b4e00ec4a48dab0de6194425c829529bf4d8441d49498b4e16e423e850705ba24eca6d8da3007611fc6d3862f0c1a19b420286fd128a1a9c6de89490f064f5495293931b3e09ec15784b523aa35443f6805b039a48faa6dc2dd0c5e183423f847d0cda10142d3803309de3b14a6d8ec90dfa25143538edd12921e0c952939304f60abc25a8d6b29bb016c9fa54db85ba11f437989450dfe3b72a6cc60d08fe11f40f594d905be24ec46984ef01a639bc762888d049a0a9c1548d6b1d92130437989350a862512a6cc1ef03d6368c6d38d990c5a093413d82a5054e0aa46cf8d511b5600bc263805b0de61944340884f0f6e02340dd81c702fa3632a67c405082e0bcc6d781ef03e236c4a6a8225299e009413d82950c1a09346cc54d59b6236bc3128405082e0bcc0f7840d03e2366c18582fd125a0b746cc8223235a00946d1847f1b4e019c25c915c925b07bc0f8892d12560092a67c64d0c4a1bac0f781f1044a009423e847f1b46369c25c868110964764a6a94cf29af0b746cc54d5844a07bc0f894d504f60a846a88041004a183412654d583e207bc8d68da30c9a0894a69802508fe18346d3824d09720a9c9408d50a9a707c40f791ad1b46009c020804b1aa2363426392f10d0215544278db50f6e191ca6981c71b3e0a9412554d3811a4fec02d8d8b29a314446d354cf88fe369c25c852b12694f3e339807b279d092e1bb824aa99b03640fc54cb9446161c50f54c98b86450c3b754c7844e089418454c58b8a5092a61d169008a528aa60c1ab035e0092a5fc2d1061d) (ReplayFast.packedGroup 6 0x1ecc953880107060cf41ea8b708f4f1c2432a866102760b7c06b8027055214546e480c10dfa1e9c3d887a301ba13bc9178e6e8f4f0a740138e7a8e131c2415482ad1cd51c2632a86610276035c0088013080a105c179840d0f9609d43d3863d0e12186493c480389de46223d3ce6b24ea3a1c37e93d50e9a3a0a384c7cb0cc2004c0f781f1235a18f48fd87091b9e3ab4277938323111c2620985b524ea235a32ac0d70022004c202841705e616e42d7840d0b4e104c2da90ff10c20c2c401827b0caa0a4c150829d10b61c2473f8efd0f4e3ae242dc4130b6a36646d58d9f0f4f18f4333927514251c262d385b901ae16bc2da90ff082e1034430830b100609ec32a829305420a743d38507061e009c0088013080a0bcc09d870910b613bc6d7485b85be048450747098e123b24316887109de12ec429c859104e122a384c65708f60b7c34e866710b639ac756863d0c5a21c4277862310a624dc384860490b7199c20985b5236e49d442d863d1427188c46bc24b0e31216e2d7849d0b6a15dc7378e1d1d0e13bc2af8c1e8f4f004400984130b6a013c73b885b1cd51956401827b082e1034430830b0b4e16bc2dc85b521fe035c0088013082619543d3848514fe0a541488d731ace216e333863b24ea188c38c84d724751e9e32a8d5110c2395c377869d05f235ac438885310ba4a1474d4655882e1034430830f0242035c02094d70b4e16e40218507080a105c179840d10c20c2c4018e5703d616bc2da865514fe368c14a82911d923ab497291b71db238942b8855d159e307c0698a128cab105c206886101ae0104a6b85a70b72010c283803f0dde1a74401830b05f2009c20282f30b5e16d432a8d9910e2214c42e86d90cae1f9497a46558dde09ec2028413052a0a4432a84ef1b56363426e866724761ac66da83890aaa0d7c5fb46558c5a1a740f58acb0d62214c42c885b10ba209c3d386d9091e08dc325865502d209dc6fc83a71c29200e43080d7004e200c46b8a7f05ba18bc8ea87e710ba3be46bd80431da13be617c8417081a1a7437786d90cae3a6c02187e51d893a6e20b840d0fca35ba46bc405082e0bcc17c840d061e16e42d384850a0e235c74d869d0dde3b946a8887110a61f9442e92851add3b960208e3c9d3735ec0208e7e91af18b401381eb05ba47543f387eb0fda217442b88271d3636c46bd84ef007e2b2c5bb88d7091d3a6e34e86ef0db221c432b94d09bbf467c3ff4a7f94fe013c0218d5e94ff35ac0208e6e9007105c206886106160c3c17c80d7004e200ca6b8a7f0c5e47543f387eb10ba20046ef83410dde36c42888ee900b612fc9fa4ddf882e103417c813b1b621f9434e86ef0db2195c6d34803882e1034430830b061e0be406b840505e616e40f785a703e246b42838803027636c477c87e50d3a1bbc6d3865700b61b6425088639022218a401c04b03e207bc8d682f9004e07b46ef8e9b0dde3b9477c82df06821ffc40188550f6e21c40438dfd037606f40e38e251d5a3c2e1d292369df3368c25d94d09dcb1bbc0f881ef235a022c3d887b3230220041a082df1b463634766c62d27c13a6e6d88ed105be13bc5bb823f04be0a945fa8c0107863ae26efc1f103de46b402d94d11bbe14447744ddf8dde0b7c1a087ff10aa21c46d7c5111d8929fe01385b90b5e169c2da94d71b3239fc09d86ef06821ffc40188550f6e21c4737804d1be224e453f8086927307bc0f681bb038e06f47358e1d074a06ca430c861127238f26bbc13b004e16e42d785a70b6a07349fd80871b9229fe02d851125e924e649c886114fe09eca728293052a09d43338d7294ff24e46ad8d7710c2395ca6b86ef04661fac4008959127204eca6b8405082e0bcc0f881ed1b5e29fc6e24daf942e051c29685111c9a12fc60b4d779272101420b82f301ae218472b86ef29ae169c2d785b90b6a43fc0138d991aa218bc14991d50fce21246bb8daf1b3601649284daf8d3a1bbc6cc862f004e0a4c8ea919f109a1fb43db87e7043e00440098405082636bc6d58667055a367c6ef8da308f23a6c30287090c4618e43448db507060d6c5fd4e9b8cae369c2888d8b1cf707349fd4ddf9b3e36642028413009a36341c0835917fd36be32684c90d0135de202841705e607c40f68b6f16fe0bfc6c58a7f8a6604c249cc9391b2525260f881ed1e1d24e62d385b901ae010c2838405082e0bcc4308e570dde535c0f881ed1272252411987eb10ae200443889591e1e374a4acc2ff026e0d024a4c04303e207b473784ef17ce2ddc17f80a10262372249cc0430dde252473784ef1271252613d8043052a09f44a484ef1d92234c74749498dde24e65f38939184525162778b7691af0294706816314fd21864308e5691a7199c13a48618b4e16e40f881ef235a141c06b8041080a105c179869d0dde234c46b8da31aa218b44308d9b04ea192c3338dab0542534a430c28710c1235e37782df11ae13bc5f38c2316ee24e618f8533141d235e16f86ef1ad604ec46b8e8f04ea19cc3338ec51d9213041508b7516fe150c4f948d785fa0a1c5b748d38dde012c02081f103de46b4013827b047e234c16f88d71ad637f409d89391d1e0bf432c805906821fc412d493984f607c40f791ad054a0aa47568ec9038e1934264914b25824fb246bc2df03d613bc316887117ce)))) (q (q (ReplayFast.packedGroup 6 0x308e15080a303de07c43ae87570ea235dc8d68daf184636d475e8e8327de4ec402c80551e263a8c6f283a7259d36be1508db91d0e4fbc9d8805b00aa3c5c778851d1bd1308e0f881ef235a11f4150926f1b7a3a249f793b100b2308a6bbced51dba49bc76c4b8181461d5c3a88d7705422e026bbcd7f1b0e49bc6c14b8181461d443ab875d005e35dc6d78821230221248ec884d258e2e0491c8e9b1c2a39ec02d8e350b0a023273dce7b1dd93a6e02c825b064e022a5c0c0a30eba35dc6d79181109a4b1c3a887570ca22e0273dc5af0b6a3bc4749870d23812e060518e15170135de01787510eae18a43d887b72302213c24692c70afa3a6c73d86510ca62e0423f8d770dee3c8c6118f1e9aef18a45c0847f1aed39ee3db884f258e3a6c3d791d9247238d43758e7b17013a6e78b8f1b24de3c4a73dc66b0d3e11fc3db884f258e1ebc42487b1230218a46bb805904b60be43744e3580b6128a70ac50f0a2236c496b8de09b5f0a840178485103e49247228e7b02764fb404581bb1b5e01640f58ea3251e37d26d7ce7b0276022c02d93ed038a06ec0f781f1044a38541528e351c0201446d74e3583d607b471a4e7b83d636346da837902fe06ec0e9808d00ae364270ac1eb03da04ec9f6808b0376071402d8e151c6b51ec0bf83791c69385670092cd1bd938460f781eb009605f26d7c47f004935de0179269091613b45c08d770a1e3c4a6bbc63f18463c5c9618f22984718fc386926f1e363aa460fc69f23f52e067788ef524de3bb253fc1ef03d605f2509c4fb0925251612182ec926f07bc0f8861f1f65235e27d849690b712d4951480380b60a5c40148518516200e0e6808c8fff07bc0f8928a8e8f148434946b18e061a5a32ac747046505761ac8b708147028c72a40d780ae06f404340a381ae101420b82f30b72169c32a815d0d621ffc021850710a2028c054885b14fe13742698ec910063b1242dc2df09de283c5bb831f06722f9c3718c2290a3169c021803f0b72141c35882df10a213bc60e855110b6143c700485180863922401c62f0de60a5432884bd10a11ffe202841705e6035c32a815d0d62009c401850f1ade235c2778a7f1ad618bc0268d570ffe467c42687a71ae61bcc14a8651097a1a0246bc15d0caa035c202841705e61ac4401850f1ade0b7c013885b14fe35ac0268d570ffe1fac3df88610a2a3552430c0c1026e037242dc5b90b4e121425b8507181d200e06b865502ba101420b82f30d6216e42d3885b090a13bc283880290b712d453f8d6b0c5e135c2658d731ade1bcc14a865110a34d84119480381ae19540ae8405082e0bcc35882df0a2a355409b8147141d1ffe317822b05be08cc11b827b29ca0a541af866d1ae648ec6bf47099c9a12e472846b1804e35440218041007e368ca6b8d990e1236ac358866109ba1bf49c946b19b1a36646d1840508261ac2384c62d0de60a5441d919f109a143c6d384b90ca21a020aecd930caa035c0138405082e0bcc09d87090ffe057440185151bb5200e02d86f30c4a0a8426086512755057602d847b02760b7c01380c110a2200c764804f009a39dc702821f052608cc3f387eb0fda1e643df87b701b605740434803827612ec40148518de6189415084c10ca2214496b47ff804e143c09d82df1dc21bcc150885b0f621fcc3ff834105f221840268e010a2a375c97593fb1d2606f40e3866d233238a41d28eb090c316e42d385071d8a13bc2638a0f1846150c607485b8c4a16e40f785af0b4e16d40f89181233e08cc97a91ad1d8a13bc263848a8e8f1fb43db93ec8e131c24149862f26fa1fb43db865501ae009c287874727ea4b5c02d85151bad1d1e3a384bf080a0b7c20b82f31dda08ac2028413098a3b1402683891c020d7c2a98bf68e8f0a4c317937d0fd61efc330813b05be009c31c874701ba00149fa84b50dfa1a3a3a3c0270e8e135c9cd47a78cc24f6a3a3c4ef0c7218bc33086fd0d1e0a4c25a84d127ea016c76247098caa04ec16f80d7004e101420b82f30b7207bc2d381f10e121e9c13d885b235a012c31e823f0566141c43088d709de3ab47478dfd038e016404387af109248243a38ed891af09ec33084050b4e2fd446b91830df64e4c25a89371bea37f46fc80590c5a0f649928086926f07ac49b8aca91af07ac5658bf511ae24de0b48c1c91af2fd420684131bf21cb41e1870d07623002430c5a70b72141c20281eb0f0621845fa8acb184a307439281691c2121862778ead1daa37f437e835d17f61a9c5fe485b85be009c202841705e6169c733805910c21e0c741885b0cc216e42d386fd11ae48bc28348d7984a1c7c60e486184f604ec31c885b0cc21bf4917868f1cde12d4316848b23e2022a42dc66109de4f6c73747a78e1204ec16f807f0caa101420b82f30f4e53944f9885b0c724a94744485b8cc216e420285a70f062e0474486fb16fe1a9c5bb85070a7218ec34947a785be195406b8405082e0bcc2dc81ef0b4e07c48d6804b0c7a141c3d3885b04961e0c43082871d1e37d475184ef0aaa3072430cb7717021a9c37e8b7e90b70b7c7458ead050e25123d3c2df053a2182384c2df0caa035c202841705e616e40f785a703e21c2414e87a710b646b431e850710c32ddc95284ef1db9216e330827505f20a741dd813b05be10142098d771d12) (ReplayFast.packedGroup 6 0x28c20b81ef080a10340f886370e0601441768223067a35446bd8a45112235bc348823b055200946b1830b05fa4f4c70a89550e3a3552522cd7b03e207bc8d68417081a199c33286630ffe358c185804b05fa355c6c18d6f1ad616bc2da856d0aa21564636433d867a3c3c2dc85af148a199428f4a45867a105c787840500a20bb405187030c6e22441644a299b363a7c7498e151b95224611181ef03e211fc268802504761a4a19ec405082e014417680a30e0618dc19e84b50d2e08ec3ff868e8e8f00a40178da2867b14440f881ef080a105c02882ed235a028c38186371e1e39247268d93005e016c09d833d106a1ee40458287053a3904722869b8cce1d1a19ece570a22393432b928080a33c3c05180510a421c0c31b8417081a0cf4a2e830a8c631014206846c867b3c3c05180510a421c0c31b8e090592199434742c98b7216bc28f40cf819e0794505831b1489079618b8325142d033e50380cf1451014605187030c6e3c3c2dc84170b5e1034366861100a21a4434782ad09a20c2c38e851e819f0cc450e40518d36028c19e80cf00a209ec164889080a3028c381869b03e207bc31b86cd0c36187401280270c220cf40678f0f082e103402881e5061618c4347496797ca31841988c528c6312d4268871d1d3618c44b387b10f5e46048ec8b2b24d236ba595ceed1e2649fc6f2496781162e0402d8eb08c63023c3d891810c62368c9348db48c6318c49348ed11d8a4e146e946319dda3c4c9c28de480a3028c38184050d3607c40f786370d9a186c30e8025004e0cf406781eb082601441c1863102fe06ec25a89671b3239bc74193ed23e249a24b3ced909a2259c5c087b1233e4e3c76a94031b691a6e0f881ef01461c0c31b86cd0c36187401280270c221b3c19e80cf1e1e105c20687730c6212d4268869b0e3a0c2c0f287471122259c5f48ed916562e025f4cd991cfe39cc09d8be18cae47b25c0c1cd011d2cae6de87b1233e3ecc76e49679122367c7588ead1cd6016c31a93f491230a4c14e8e6a8e8f0ab4348471d83e207b429681308d3718c426885af1e1e16e428f463181461c0c31b86cd0c221a3a19ec7030c6e13ec3668611245d033e7878d7b1aa2028c3818637082e07bc20681f1019e1b2c367869b0c3618743088025067a18c46b1830b0cb238246aa80c1026e017c927827b050a53941258d668c633c3c05186370e06354406786cf0d961a6c30881f103de187430d8025067a35ac31885210d26028c8fc8d868c6313b401a82751c120aa41568d551abe359c060813705b618d49fe8347a392037219ecd6b1af6105c206833d0c62355418782ff068d18c627685111ade195c31882ad0e8d18c631882a9059118c66b38d7f0c6200d423c84050826357c1c1821f05b60d6c9fe8bfd0fce1fb430288270e3a123a1a3cd7f080a104c13a82a9055a357c6b3838305b60d6c5f0433d9ad635fc3188d7b082e101420684131ac60c2c17e8e091aaa04dc02f889100960cf46ab8385068e359a448cd631abe53949be911f24a10cf66bf8d6b00960acc6ab86930aaa14e451140cf9ad635ec3818637082e103406781e51ac60c2c17e833d0566092c9cc8d7f1aae15545f48c71065a2e3219ec6370e0607946b182fd1ace361c3b98d7f067a198c3a78d82867b359c1118d6b1afe0b2419e804b047e355c1a3c55506ba30fa19ec7030c6e07bc0f88025125a186c4b383330d9a224429c868e85931014209940729ce012c1c241e58cce2e02067cd7b0e0618dc6af92791e4613b4366869b019e3c7c6af927905b60b240f28d86859316bc2da82ad24ea4f346c18d590ae215745bd41e59ace1dcc3ad8d7e819f357c31a82db043e11e46bd8d4f082e07940f5840d03da358c18594e505fa1964a018b2b16de2b0c3f387eb0572034c06788490c0a20041dd833d059209641a3844f084a4efa93ccd5f0c96199c3328d6329ca35bc17e8067280643fe88f825a9e473c8c78f94029e4718d401a87ed104e4f4c2454f0f81461be478790ff1e4549be25f84c51d89462601680291b3143fe31b80910cc214843474fb38526500a791c9df1ca13c3e4ef8f0f1ca13c7e13d86909e2f105c2068de89e1f1984051869f0df2101420b82ed0c86103434882a91bd314546bbc3090dd12e06154869093bf028c20b81ef080a07c45c089df1bd246b41768d769bd3143c78784c7098237a2787cd6f097235aa4efcb81096a028c4ef8f0f098e130478b8a131b453c5e78b8f1f14263b4278fc5110542284c3788e6f1ba60b6c9e28ddf12b13c5e5098ec49e1f277c5c084b5014635446bd8d5f0de20b6c14a93c50fd620044ac8d550a2235bc25c8d6b1427190450949df9702105c0f7840d03e246b42648d511af635ac37884b91ade14446aa830f026e0bfc4ef827b05124e1c6b149df83e207bc111847f004a07ac4ef8b9314522b6c11d8bef01b2149c63549df83e207bc111847f004a07ac299852513ea277c510823b01b2281a77ccda31aef19046bb4ef59d8a3af47374ed98276364a75ec05b27753a6e09c813b1b1539ee033915c9c2b030409b932a9c23018494f4c23852a4f125c0c0a3082e07bc20281f11702308c6a88d6b0c8246b41768d5f052a4ec46bd869f0eae35fc6c387730dee1b2a6f4c50f1d8936be0dd81c91c2237f26bbc4fb0121)) (q (ReplayFast.packedGroup 6 0x9eca7093cd1c3a0a547164d8385d6360a6d1ce2d1acf4c7428f4d598b5e16d426a856c8d631ac4636c00b14ff00f402846b194fe0514028809700da09ec358888494ff22c40c3827b0b5e16d405d80b309ba134c036856f14fe35541448ec91c0a31b47704d558b6a16bc0c3856f1d263a3c6fa8c6d8ab615440e08a9e949347c49694a2d9412036451649a5809213f49074993882e10140f581f101fa040402382ee92e312ec250496783d607c407d8527020525660a2803d016d25560f781f1044a01ec01249498c6a00ec8f991d4919f01340c1488d8c4a0a3c34047f1911a1fc446749378ba210cc3b74935850e3aa246bd11508cd233e20b840d00a201cc18580691ab61c0c441889b0a5635645c4489b89923942446c7f10e061c14295888d00a2226c6ad84c91e11226e458806f121d223620b840d061e37146c98e571ca24da470a8e411c9a222603d9386910b39441448e4091070a1c1508e968fe31bdc73147099846186e6ef83408c130a74745416b85fa4ae49284009801205aa054c1c50ab647aa051c7030d2102860288d93026e04ec6e280691ab5014605180511162222405084b509ba134c30480a9054e364c7248e511c9a390409b86291cf6371428a8e568153014405080a31162222405880a9096a09ec53f8d931c9238f46f7803526b1182605180511162222405080af0152105c0f7840503e21824012822305da3554445460980a2028426980a31162222405880af096a09ec20b840503d6220c4428d931c9a1824176861b01b22232304c27b054e0ac472091071c89028605180511162222420b8405081a028430482ed047a08ec11c86b904460ad415887ff126e188c23f870908da243c0f781f1113625c44c98e4501560f4c45e4709814601444588889080a105c30482ed04761ffc11e8223126e028435c862308fe0ac415a86c1081a11b448789a50676264a304c0a101460144458888903de10340f886090446190c02082a7056a0944012847f0e12443c4878993065e24d2384c47f116207bc0f88709121e226a384c417081a050c29e8dc50612443c4878e4105f6259a304c0a300a222c47248051014622c4444827b0142364c38484ed082e103401a8e3d05b6500c3f587bf10c21822384c4ed0c3738f4724803b0c6a368ca0146099b8a252428a851106160abc38440a18146101420b80510c36010417680a1012222c4444827b081a364c72b8609061e0c2c28882af121e1fc2304c0411c7a0b6c4a48dc5026e0bfc52440a18146014445888890c36010413d863701421be430487f19ca2364c71e93b11cad182605180a10df21014028861b008218dc20b82ed1162222413d840d121e14443f28d931c7a395c6e282db026e0bfc6b340a1814618fc31b86090c0e101420b80510c36010417688b1111202842d386cf0a8e1dfc3c48d93014200fc020827b082e10343f887e511ae233c78b48d7807e010413d8417081a0c2c467c2ab1ca238f47268def1c92391425c935c8fe3252406781371b89186e0f781f10c36183430780248c37028c02888b11112105c0f7840503e2233c012861b0fe21c0c15a8c6c8fe307c40f788cf004a186c05187f10d9a1c1473147f19b2607c40f788cf004a11fc05180511162222413d85b9082e10142d7840d05b20bb415382b111ae1fc47628e8f0ca2019c6d788b11d1e14549bb8dd291af11fc74b8ee10cbe019c46b851526ee376a46bc47f0b72105c2d7840d1b5d1fc623f8417081a235c185894929d2255425c8e931bae3ba497586f10fe2256246bc47f082e103437c85150612235c25c8e931bae194c9bf490580be493a46bc405081a26944aa832508da264a467c0a300a2105c20281eb081a088c112861d05da1b34048870506162524a74892d11aa255c06c8dbc9163190402184d911ad22266fc8051082e101420688890446089417694e1120622c416d88cf1292145418548cf844a366c20694c71b160bec48348b183d623341118d9901b2034448a8527110d22260288889007e009c7048ee51b2639246f78c230fda209c92148899c1201440f781f1004a222414f82950512233c059860d1161233e70481f103de0094444829f0c1a01440518417080a233c74d82ed1c8a11d43ab8e5a919f0a2414a829f017222c63ff8e3d1c82391412783e504ed2226306847f1bf20144467824f120a22244588913121f1c2472448b18a8202b448f88b10b16246a482c051081a04cc05b80b30a56248c19d890e919f07ac467847f1c12105c20282ed120a35446af84b9122639ac6c94e9b8c3618342a185390d9939ae06c80d1122e14e44444e099ca237e602880a30b72105c2d7840d0c6e1c0c26e86930cc2199c3328daf8616252428f4da3a2e6122a6c1c04129cd35fe6d582db1ced35466a88da29af71c043484d6f9c7a0a447224d559aaa364a6b3ca491259357e2dc85af0b4e16d46d382db25e9356672082fd1cad355e73382fb1b91292650380a116dd278e52489e301b228326aac2db1c79354616d8e6e9a9f105c20681f103da04c428e830a921f453c487490583de07c44818905004931b617686cc98c30a1c9384c3f8c6e1bd48e84be98cce1a425c0c2ad26392cae0e68df8948b4c1c2b849df811647dc928489180b24a1c928471d828e27d219ec29d1d6901464ef8e511e1e) (q (ReplayFast.packedGroup 6 0x141424d42c99caa1a7c304850105911826023800b01460b640758609233e20ec71e46098c0220b496a8e4c8c0307c40f6805b00b201547498dd7060e04c2164c047008a012405181eb03da040409982c90f62022c047805b00b2015c0dd8ec51c0239cc7498e290c524fe47858eb08593028c72a919f059237f477a8e6f0dd618ac11a86cd06be18fc76a42c9a33e46040518e550c5212343018e011ce64c4411a8eed06ae059431f808f0e621b343db870d0dd6213c778864f24710636085818d0266028c72a81eb0592016c32886010a0235640808027008e0b6473f883b23b61282300c651014639540f586f10c0214049078101004e012402382d91cde18aca6f46018ca2016c051879b258d0b260518e5503d63ba42808d59134a040401380471d8a0b6473992c7234620ea0c6c10b014607bc0f581ed059208940c686031dd219343788601258e213c3db808b011e014c02b81bb1c5206cc1d28eb1038e49747004601814639540f781f11d8a11f402480250c02014c9dc46038146538a0c6c225014639540f781eb03e2009c001802f005a182437886012656180c039802508fa3bd4175818c8c0316e40f585af0b4e16d40f892f50c023b12304c1eb03e23b443008e7e8c0707ac0f88dd31b92180628282eb02050b261648e570ca6016405182fd0de2180492842c98216028c72a81eb03e23a4c74f86f11d7a399c1758047031b1404081410b8146014405080530c12042c03980710592226c301818d1b363a4c70f80290ca2022c3d791d9212d06360518051021601cc16486091136180c03880530142194c3588747005200ac6d38d91031a36c46c68e7b22ce189c6cf927b1b691ac602880530142028c04587af10924ccc17e80a30ca602848f68ee88c07014402980a11b563a5c77e802913bd0b2628a810a831b36ac6c88d9b1b721304433410b8c12014402980a101463954085818d1dc2375c6d380c105924b5c3d788490f864bac749810d05f20bfc7748e550c86014400d869f23f61be492942c9896a131c19e8ec4831b014402980a1014606342608651276e194426080a31b1620ac301426989da087e314848a831b014402980a1014636ac6ed8029097e022c3d78849031a38b403b8e970cbe21ba0c6ce551bb636ac02884bf1c2a3bf4050860900fe061c03e866d031a0be437c9228831b12fc02980a30052022c3d787c325d9042e304805100a602840518417081a07b48fe91891136022c3d887af233e4764164847b04d20be4184826b061e01dc130810b1cee36ac6ed8e2d043e4fd416d80c10f3a17fc58d818d0945042e23d80a100a2014c051918901161ebc3e191d923fa194425186b11b92366470e80c1021606340c7890b0f311ac6050805100a6028c3288e5527de4e7477c42c99dc2357c41d8e7284d30b2405080a32312226ca71805100fe0af413480770142014c05191891caa226c04587af23b21ec48cf80191cee36ac6ed8e2d28064fd470a88451d9218cc77e8f0526263c02164c6090d620b2238ecdc924fe39fa358c07f1caa1be405080a30e3a47f4050807f028e27cc18d8a008c1301fc028807b0d620af42068075082e0c24029800b014639542878d510c123a5c7338d9b10ee3a3a6a8c4cb28b1182602880530c123bf473f8db11da221de26393ee8c1346248fe805100a6028492887f70f6e022c304830316de35442638d7e8d63014403a807b00a6395428787f101461ac443b8de11bb6372c9878dd290ef180c3d787b71092213c49a8877272a3bf249ace971d3e4b1c74747f189960cf2358ce55096a0cf426484c51d9118266ed84c71ba5180e96b8d92877346343b7433d89f64682051ce5504f6028c6de88831b5e29fc028807b04f6028c6de8daf14fe014444180731b7a16e42d7851f0d3e028c13d84130b6a220c336833d279a0a841498ee11bb638b473b847b00b604e43218a7f00a236ac00d800b005203048fd824f049a0dd41bb82d91c0a1c640de814b25c20be408687c50f8e1e8c3ce882f0f6621843018971011213b476484b523410cf6150833c8147028c13d86371b0e29fc3f892988147028c13d8d8714fe4c7402880790b7216bc038851e81471ac413d8d8714fe356c02880a31b220a1c70f931d00f601cc7188e291b8212fc70a40a38146104c20686670772361c13d863714fe0144005824f0d62356c3048377273219943089363126a1c0434b8e0907de37e48a393c3050e3552704c1db07f137e63c685350d9124d63588d5b0146199c49a4609850e1822051c27b0c6e028a53fc04714fd361e358827b29ca199c6fc8d7b1b0d37e635894e504f60a4c3338e891af718dc6bd4df5882e1034970945124e9377e6d78d5a9b7b1ac46ad4daf9c7a0a6c7284d838c82124a6b7c1a903b9359e0e880b294ff190c175824c8d6329fc720806d0d6209ec0288d831add29fe35882851c891ac613d8d670d6249d453f91ca9ab314049074a7f8c6e291633380a28d631ac40ea827b0b5e16d453f88850c6e135452292fa94ff22146b38d591b4609ec26e8a7e9b4704fc0284a7f94fe02da6acc27b1ab1359e13d806900da01bc6acc8850b5e16e46b346b184f616e42d786b11ab201a4036806f00d6387c1448da29ab31ac413d81ef03da014401e80b90ffe360c6d78e17036a06cc1d48d589b5f) (ReplayFast.packedGroup 6 0x17da49cc04705d6094249ac02f0c52194449a808d0f621ebc8c091d9091a15f471a49358ca200bc314858f0b0a496424646d78d3a1b5a485c14f27a1226e02c933290ef134c4ac47f9a33e4b9a38ec04d093517fe01d86350919160e31d934c890b01ac0a681d1036d0a660f781f10531062e31f924a821713ec36440958c52130c8ae4013802602546ad409d87e60ae204ac09d012a025e0348da2812b395404a810b00de22c404b410b98da042a04bce49096e393204ac09d18da028c72a810b082e16bc20685b503da01bc04b806d00d6025404983090ade2e245918876813b31b472a809d02171214028409d821631b40518e550b5e16d4037806d013a026c034806b0ade17fc2068417061207b44fa89d513d627f40c588768217028c38e805101421034036841700d20c242c1810b00de16bc2da806b0ade39540f687f910ee27e404c89ec90ef387c17d8dc08ff322c4487458380de16bc2da806b0ade287c4fa8a250132160c4eb410b8e3a014472a8c3f00de042a38ecc6d0e390c1e31a83068c0318d401d86008e3b121472a40f181e21b22327c1891c2d182603387f8860f00ec1834601a6220d7c9ad4485828a3562164c03b0c6a4752085c5b90b5e01a428f40918d8203f2009ce5500260b24242810b012249ba2ffc1331ab20282164ce55021618dc38185ff0cca0b222ffce4d0026042c0f781eb0bfe00a40158601231236349cc8d9f03060dfc3ad8db48c03395408580130bfe00b401786370c02182473746019caa004c2ff802f03d607c4175864f020517fe02d80130216028c72a81eb03e218042ff80910a0235640a0810302660b64175808b0f5e476438e89491ba649fc768479d855229fa2ffc6011caa042c31b869f0dea17fc28086c88bff004c3008e550f3a016c051813301161ec48cf8e5523da17fc4b382d905d6475471e479d83d607c407e86c701f51e6600d92048c03395408580510f3a180434f86f50cc21e640398f168f33198434f86f5082e10346bb931d055247f429092b28c03016c05180a101161ebc8ec88491caa042c31b86010f32199c8f685ff0cae36c49fa871d05521a443808f1a8f3b39540858c3f00b6028c050808b0f5e212431b87030c0251743ccc49d145253a49fb460180b6028404587af109201440398e5724a23902183c48b22e64752048c4d728b1004e0058051008e011402480270216028c20b840d090a226c333801301220c1c1878275055a180402d879d0f32071c43b808d0c061ebc8ec871c90ef3b446e9813927011e660058051008a009c706879917c11e7675c8dcf0cb7195c9e346038e8e071c91f87ec8c033b147008e731bae3ac431a813927f10c1e0f5800b00a2012402284851caa02440a0850102020b640238027014637bc71e934f1c9102460058051009249ba009c48500160144024926f1caa042c44d86670016014443b8307090a18dc280809101d6180416c8b81008e01140248027014624d43d8919f002637f473793dd1d59004e72a810b1136199c005805110ee0c1c24280130c6e140404880eb0c020b6436a8047008a012401380a30c0604e43ce87988c07028c30189491ce5180e0518e55011647b43d885ff0cb646048cf91d51cde180c6f8489b9272121472a810b0146242c005805100923a3c74984bb004e3a7c44d8657278e372a49cc48500160144024810b01463954129805924de242c44d94e9126a1ebc424925104b6197c7744935801601440228027011602340e4879892171c0c34f86611e2d1fe632f87f89137105c206830b00a207c40f68141026121de34f86f50dd121be36480f70d9512160858665090a3952415c70124991f0e31a93f88e8f18d49bd46b18cca121631b870305931344347410b9136042a14cc223008e0092085c10b1ca1063632080490c11042e085807f1caa063423f8299004e00bc016802b12aa20ac1644299831a143c085818d090a11fc05186b112aa012402280471da21bc414c81390a22374a358c10b031a121435880a31caa20ac74787c300b2374c09c8747011520ae32093a48e8f53a441546b19caa1404051800b00a601ec03a920f026635440458e8f27c6374a242c18d0216028c72a81eb03e2121435887470016014c03a85010a1e3564081813305b20bac04589491aae20aa3a3c18d0a1e1ac43148485031a042c05187c329d21d1c02a882b108b04e4045482b8f5e1edc424884f266624d23a3cdcb0e8e01648ae47c38282353a358c18d08fe042c4aa80450d6204e43e185111b7d1f0e28780a302721d1c32686f10aa24bc23ced34f1b911e6609c8dbe8d63042c0c6847f12aa011c022862901461ac43cc92c70a1e38323ccc0a30f321ec48c0881e8f33072404747478b7216bc2d385b50a224692358c00b03da21344279181233e1edc246808b011e015c0dd86b11bda3c2c59546b18d6224e214cc1ed1cde37f43158ed10c9a1a04426884f233e1edc14c808f01ae3ab40dd8f0b1c49180e98886028d63059411a46039cfe3a1c741869f0e1a18fc8fd42c99cde37f43218a7f05d609441ba82c0831b042c72a818d0592009c017802d0c06193e2828e488c0707ac0f8810305d64c5c73742c99caa0b2430181331ab1180e1648603014639540f581f10a0235640a081031bae0b6417580551ce6022c3f4883a8c13))))) (q (q (q (ReplayFast.packedGroup 6 0x4b848fe520584e647f68c5827100ee15ca747cf5905063dea351c33b0d46462475c8ebd1a8e2c4416591410d4a109c94246a3866a1a8c7478bdb1e2f1174165843d04720f8c12f82ef22ca1bd415d4e8f86920c8c21e8ee118fa2b6411c83e3084e0e0c1c0871b02b648cc89946a39a961ad419a8f1723fa3a3c21386a50d821a8c3b7887d10fe1eac40e92052613112c1e38466a4f704cc5488bbd0176020c7a151fd884e0b2c21e8a7114f6174411c914105de0334352927a9e2f0c8c35a8ee11de22a2c63e8c4d078e109c11c8ad9087a119c40b87d510ea47f478b86c117c13c5e899912502b63c5a980c03f07012a4654883db078e2eaa548ca91078a29ea97ac34b029a0e02976c4270ed94bae90c8e64a5cf0b2c22086bf0f064b5e1bb82eea3271b8c8c952d18746445a967c6bf17c14b362f78dbca58708e417852c187ca35ba952c199074549d627185070a424ea25c0c7830e520b4e16984e88d6b2e040ba86b52946352a6cfc77522761ca25c0cb81250d348e2e58ee897031ad493a8b8107ca367c69152758ec6352a691c6b525822e0490c8d231b3f4a9489b80130d4a3a3a691cd2318fe0c5c61c4d238d6a348c6a54b8199a2112c93a86b5162a10941e48467102e1f544eb8d9f05960cd45c08d238d7e3a3a5c0c43d1a462f643608b80a58304cc1918ee117da31f421e8185088208e435f921517c205dc1c041858d7a061295cc42513ad367e61c8d9f1a6d43fe03190fe8d6b1ad41f88e72a56b01a403881daa54f069c25685728d6b1ad4952c32f1871362e20484111b154a7e3f0820aa51f08a47d94bc597ae3a5c5e2528b834624e235ac6b5250f0cec6a452858ba2033493dc76f1b1b456c51446b5a4ea10f493d81eb02ea27244e683351d1e2f6c35a86bb04723634940c409070149ee2138b150ba23a3c35286c10ede349443e87ab13ad49e63b382cf083949d61918c7e85ef067c17b527180d202da934c43d083a0e04121920c874704ac1d1525d8ba21dba92cc4550421493e43a876ea49704b4968524383de0d2c89a41298ba210cc91981f6824704a4091523f848605dc1c35233a2b64492902caeb13ae330a8fecad913ae31a28fdd1ad20b147e690e800b243547ce0798024a3a31cac1c151cb82e205e401251079d06441a8e4c72b070d46b61ef83c915213ac63468eb0a34b191c39551a387ba0f7c53d518986460cec63d5187808a4ad28b9c41108060e0a091c1230049459e0b78024a2731204a785115869a1c62351c5cd0ba22bfa274c4e90d45441e165843d22ca0c3c9b782ef044a030c03989930472090c9a591350c2a3ece1a580249e4710f489a9149069a188a78fc5cd0b92346278dc4310ba23a4c8ad876e9e2f1c6c1c44f13866a0cbc5be4f0586163c141874f0184063c041024f0fa2924c8c20e4b4b889e112c5a54bed86460cbc5f64ef1889a3bc2784c07324e93c1603982769e03011407f4efd840a080c022921a9df308e415e4ef5a38a48748a04ef188963132776c0c322813ba658189d71a313b4621e8ed09dcb2f144eb8abc9dc30cd41918b909dbb01b41384ed9859610f4009913905d93b5612182f09da30bbc762c36708393af621e832306763ae463d82391cfd3ae619a833b17ad3ad61ef90589d63097c05882c089cb0b3c2724ead903a119a74dc44301f20bca744ccad1a9633dc21389cd13923ac43528eb51a923a6c40b8ead066a0c8c197801317b631fc61c868d0d6a1aec7448d8d155611241ef84669d3733dc2138e9a9d5b0eec233833508963ab45ed4eb5867633da758ce8f19ed3ab61f18cd09d53063c2f3820e9d3f10f411c8be107113a6e43a941d1a6d3a5e353947e9d271744a574e8f866a0c8c1978bdb18fe30e411c82cb22151b6e36d86df0c453a2e21f82029d1302c4743c23905853a0e21e82451cff0b2c1774e778dba1b843114e73866a2f6a737c29327e939ae01b93d8926b12e449a4891850e2242446c653111938c621394c890a301644284803897e200a716c29527dd38a601d935083cb0c8c0f2497180b625c206bc02b01ad389621f94429c3f10aca124e1d887a50fa706c4c9265d382601b93dc9c0b0a549d84e0180724d5254ac591152937f602f930c9b6310bc6d84a29886628a243bc06f10ed37e601d93909be3019c9fb424b8c8e092a6f6c4c524d1378601c93109bb70a249754dd788b64a0a6e9c6ef0cae0bfc36b4d9b8ea2433241bc1eb106d24e62f98d9a9217190c49c436f86de242a38ec6450e39255623f89549b9f013c9a24dcb887652026e4c5dd2959370615a94009b7f136c9844dbd80f648ca6dcc45b296d36d613191649b63173ca664daf8b9e119c3fd94cc9b570814a6180fe9b4f17240b1843303ed368e12f8fba9b3f172ca5749d78b9e275a6cdc461025e08726ccc66f0ac212ca6c8c44328a536366c386230eca0d3489a4d8b86962caa6c3c2630dc245926bfc1b12601357e1ff82ee8013030401880089ab3138c8a386c722e20bc4322804f2355355e3c391869aab17cc6a8c11f222d353e22e9408987f068422f83ae97c310442008b8184720bba595c30b061e030ca1b4b23887a508c1c14b1b884e5072514c5d103f1289657680d319ad27f6039921693db176c10249eb8d8e06124efc7ad0421275e06981f8934b162466c49678b82) (ReplayFast.packedGroup 6 0x5c43b18ef51522391475c83350d7e1b7453d927b0a6e441a77acbb315264d6465c494585962514772c06900da0c22770c6e704ee0c22739c0a319ed0f2e59f840908c211743518e73014604cc5d98a9319720f2c5a94ed9834a51aa59fc0a3036d1a8e05186b519ed06de7708f60814710f40b880a307da11b41f6843d0812102ca2080bc81472f6c0b88ef50d46116416592d70d6e1b0c352943d0f0e0f843b180a3226a06dc1a68b3f23ba473c8eb4b3f82e23bd4351845905964b5c35280a30ec63b64a1e878707c20fbc099830b231e403c03992791dca2cfa96bc763087a3b4417785a706ee1e0a351cbdb25ae1a8a0dbc43d06ce06da96bd2d71aae05c296bcef502e2102c23492d70d7e1a8a96bc43d25ae1df277ad1531de947ce21e82432621403e16586671e0a10f48ee931d048a0bba772c08115552e463318ee50e811a8e18f91f282e31a8c0b88b9108b233da1e5c08103120f2c80793011e8516ae2d5928581c6032a6e2c43313ad3576371830c989b0a8414390a697231a8c5c88cf6978b10cc8994b9197220fb477a4b9190de05c4205843d1dea08e417787050179258e0ba81d8923f51a4274862290df1e3405e4171a64621bc1f683ef12c605c41658133123e09bc333894517b62aac0408d5b167d247e21e817110de11cc1f083ed0596247c7824b3f9aba3d2489a829506ce3cfa4a2c43d24f225124b1c43d08e605c48b2891f8dc61e3236ec91f123a1b724a2c945016521be8a9817084cb0d241d741718d4609940b88cf707de0fb41f08edd04e201dc942896282e305c4991421983823cd20e7c87f0ee106de172841c82e309940b881b7087a11cc1f083ed07de073c6e28b91189a2a2c59f8189201a0ce41448c7b0e0e40520e7c47300d6073a0dbc43d08e60f841f683ef10de08645e281b71b8a2e448f9c33918f52f16099927912c737145c88c4d15162cfc04081891e6d086621e83ef07da11cc0998243043121be2398133246e086605981cf9b8a2f120b8c1710be605e20dbc70505e1024604882ec82f311dc038911682e307b413283ed12c610f423983ef026606dc0e78d7b02f221bc8a4841d241a05c40ff8219059a05e44b191f329822a2c2c28c7490df390c6ae886f050e2e420bcc43d02f203cc0ff51f3859a530418f8a7b0b0a2f426bdc0b324f200fc0ff41cfa67609941f683ef0776352c0c38d7b17222a2c56c8081039e058c6374d7b84ca0fb46e24bc597222a2c0408f4105120ce47a4870718f521be721878d05fa1bfc72c41b784ca0fb41f08963087a11cc1f78d4b026608a4208834d06960d9c17782ed043247cc0db421983da086410a41b792c606dc2f89117018621ba4b1c963063e247a437c02501ee2f14303861110de1c048eb8a7b0b1e2f225e2cd7b28d2475c5e28abca4f300f405952699ad20a7c6ba51c58b3e168c28f4ef59b8a31fa776c4e30a3d3a268e2921d05e5371618f8bda84cb1a8c21e813308da266c4cc8c5920a64c3c11c8cf3069209941338e1d07023a2416186391dda2d4c77a81091e5237146e3813b24f210747c18623008a1c34906814d07653a26351930f047210f467983490702414c132846d18b2266c1ab8133261a3bb45a98ef5021237146e3841d241a05bc74480b49ddb08e421e834907021a8c236899b297a33bc776858515253bb60f6834902de448c2d6926899e74c3c11c9053087a11b462c918b1dda0b0c333919900e601dc10a8b5302123ca47e6813b064e3e0c67993a10d1a3f2c25d8cda9ddb10f42368cb9261e08e48298c591332266c099806d26b62a4c7768b531dea04240c48fc125ea06ca776d33b261a08e421e92f5264a17c47769116a61b08e421e803f007a4c32776d4c1241a3bb29add05300da4c3c157918b087a11b462c8133014a02c466d936116a63bd40848fcd097a3f3a987c43d08da3d867b08c58a0a710f42368c591332266c9ad823905720aec8298cb906920ec41d78e1d0702198c97a806b0e1a18e401f80250c4607c493c5053887a11b462c935b04720aec15c8133261e2a4c1e7903b064e0bec17e8cf31f92414c37a868d00d24b0c9b1c03d01694c3e21e846d18b24d6c11c82bb0572266c09980a501324d845a98ef502123f1c7e4832705fa0e3c6798fd31f821bd497a930ea6c326644cd92a4a6b710f42368f61863e2eca747ce8f1ec14d6604083cb1e854d563318740a6a310cc89987dd28c94d3e03480b7269b0034098534589ba1a5a999c54d0b750a36999828d05163d22999d03f05463d02772c60b0d21073e21981cf22652f1621981f31dca456c5e2436d86da1072238c78d08e14c0621e806b260202ca995c1a1265630fa997c15b03bd4a962f98477254a445a995c3b30ce209d40398214a603090c9804f5b84aa0f2c7ad532580d606da991c6a319ed4c5e01e82eca4d310f420e926902ee4832989c07123892c8e1228b229e4701b413b46dd8d761b743708f231ced4a16138948b00ee0852791c7651e4547ce07191f2a327116c8874f1785860aec03692168d47119435192869d070b2c8c946bb8d763a0a351cd4b0d6a4a147398f17235a1a8c165823919a2112c2139143087a0bb417780f90d4a3c7c3b7519388c2464a988c0f305d94c3e90682eea61b45042088380a50b1ad41ab8e8906462a2c2cb8c5ea3fb)) (q (ReplayFast.packedGroup 6 0x4efc6925385888a008c65687d710120d8435f92869d5333dc0118cad162a10ac6a5821b16d2113c9bb9143270931ee0c986b517b6008c6568b1508560b2c22c8437286e1d8c9fa8b69283231ec66893d3068a4f1469285cf01a6275c3e987d90fae444c40588091d5235042f783610d4a1de400984f3083a13842dd943f8e2e152c1aa4361885639fc115943f06c14f1658a8437286e31ec6688023195a4f4c1a282cb278a50fe0b48d36a78b10ac363914705e61c6c06693c4a86f008c6568437162a525c5558c7b19a20f043d2542d877a3a5aa12c4450d8e4c948a354098d7e4c943be53bf825a4efa642d409190a322aa04c3d5078632e2a00c25f08ba45929fec4d301694fe63908170a7ef3f6409c8f52a7eb086c0c953ef8eca0d4c20e53e3803a003c07e53c7803a03f29dfd1610d8e451c2ec84e3226a44c473f82990e1d31ee21b93c6832f1c942e481651019064e5ed8c7f032631fc58a8023195a10ac35a8197088a4f8c69289d70fae20241938d490d7e1e1c3be8c7b0e3633449e98d37068a4efa9f1cd370b1a148468853df88ae518a0cbcb151a96008c65693dd1a6d064e1918cf6800f065c0038192a7bb4e048ad942ca7b708ec05282c2a7b3088c11282baa6b305a49ac53d5807a03f28a8c45b22a14e6e1a783b2a6a3116c93cc43708e51e9655581610f4944ce2e893508f4b10ac6a5939b22da44ca35ac6b5187111ee23d87a48d6b1ad493c537787aa33da35ad3770d6a1e1c1998d48a7a70f0c66853c788b2518a35ac6b528524dda5e4c72317914f169ac81f48d6b1ad461c4c7b88ae0f9c237428d86660a3463d53bf82d20d8a974c6650c4532161e48c84a4d70114974926aa7771c34a5d8740a773116c6ab47a580ce1e946f853b1a762353a9dbc4530f7a444c1cb820b04a6041c18453b18822368a9bbcd4b162a008c9bb8caca2ab455440b93ab87aa119a9cec34f1b454e6e6688aab068a1c840b08362a72b09ac1845391859644c41778047270f18f41275385a28a32b29c1c63d05e11f7e3ef8832a6a34d448a253818856172c0b481f6a6fb17440b49456a6f7205c74bc44b08cd293621985d10faa21d45264dc59b8a456c74b4ea988a63aa29bbcc3922b31c841334a4d945245643b747e3809e29321ccc18f0bce0e643f1820ea6d3116423753618c721cb29add35b190a0f4465c535b877e0f146455359a2da0d8a9a8c87d0f56387a99dc00f002e02ca0b8c5d1086605c4514532585e60bbc991c04726e94c6600f801101f94c3e0258104a61b011c0228380a6031ce46a052f588b2355a96bc51f094e151a8fdc00b02f947be00a800b01fd3a4e2dd856323dd341e8c3804107012a860ba8e932909073e0e785970b1e341a0e7caa10b1a2a5a011c1cf00464a7a0e7c1cf07da008c8fd52d1a46e474a967c6390e56184c34841cf8046073c94fd279187149ee8ca8202a4f30cbc67b41cf839e481e21a9206a4670b4407284e69abb04bc6ae51fb97b60cac61c51cf8d5a3c6a8e6c32b176546b61689486a347089c112830a9ec3492c7b05187870239cc126513b8c861b2a89ac6e50dce188a1fec3fd253d4436351830ca20f0404a435053825e24e4807cee100ee0c227b0c30d297e09ac0124ee19dc20c3a141cf491e820a0c79f4ef58b4613ac780436b86d63722774c70d22be1caa75ec54b0b753ae62f9913b25a13a7e1c28e73239926c64d789b100493a4e73993df070139ce1c086470709348e275851e97db2fb46918c589c4b3894204948c9c8b0aec161806d233133ce2ec8cf29a470c8c18c8c0899e71af43c14c4d80e206ca61bd12f22492c4622d91169527058c9a84a9188b64432545c66f0e81266e2f99122839f073c35ac31918fd1a8e3388740851b0c9c18c8c3684cf48cc74941cf804630e20b8c7dd039d028e1468c4d1e85008e0b8802304ce3724051843d0bba1e0c1e5c6bf0f29099e011817106d605c421e83cb0472099c73f87730ec6008c0f59137014633dc35a91fa84cf266c351826706462a2c2c78c6e84cf05c4011826706d70de4a51426782e21afc133402382e2008c73986bf0d460cec554858f1a65008e09983cb004605c48a38239087a3a7c69192c28047028c0b880230d7e0dac578833b16210dae0b8876319e6008c3528013226e1dcc36380a30d462a4c8d6905906d644d42248a9099e705c401186bf13371a8c05191891525008e21e83cb047239fc739802307c63bc41dd92c3019a2c542128467102e1f540fc85cb1a6d008e0b8843d079608e473f8e4513d604cc05186a30f2a08e421e92cf25860e0417780f7230e089c1678023002e1ca434282c30a6e02d2133c0a31332266c21e83cb047239fc0b882ef08160b3c679905304ce1ca2722ce73079639141f18ef107761a8c58a8a91884a2a443fdc7fb08cd3916739817102660f2c7228ebc95272a4c2c78ce69c8b08e421e92cf25860e04691c04524291b762e586dc952310946918a90967f4874005921087972cfc35183cb014605c43b18e450d4a004c98c4e45967e0b2c35183cb014605c496b845d07f12a762ee94a306f21e0a0cfc19f25e52a462128ee903ee275c0b18a9c928b172c21286dd82c607da1e5c0a302e21d8c0998b3f07961a8c4a286dd226e39146ad829d23462eca36ec133167e0f2c35189450146) (q (ReplayFast.packedGroup 6 0x14ac3838ab9086a1e1c1f7914f281a102422c948b1542028c4fd4ab9820e17d43c894a529a626945ae87cf025e2cba51cc7d50fba20fc43f8a3893f72dd455c89fb06322e548e78b8a9573164455c49fb8b1227ea541cd350b120ca44fd42658352099253eca7d0a56041c2928707230e0b0c11f921b1d3e1e1c8b48a829d3f0b0403982c3047e486c028850b0a22144c2fa8791086a46542ef910f0812116c22c94db1d3d46562fa8791086a0b0c11f921b058201cca06910f040a07fc22d85a1232a53728c3c5110a26149453e852b230e1e1ca6fca7714960cd44d251878bea1e4421a940d08da102422d845923f20034a40948d230e05f410285a129bb15bc54a54c9a342124c8df8645070d369e2ee9169018636aa53ec5f514fa0fb43c8852b020e1494a6e8a83a9a626945258b5d13da04bca644a7d8a56539c3c394df0a4a144468e94eb14ee292c18f832b150629f409789ed0bca17dc41f87d50b162a146d38c2ea9d7347421a85ef020e29dc525831f065629f4097812713da3c0410685a1030e15baa74c31f065629f21a1c6590685539e2fa852b020e1e441fc94df0a4a1c14a7094d3297a538e4d28b5d13d953862208a9ca9bf14ac54a54dd888245a4a6194a324360de46794a7395e6338c0698a468b172c242c58a72a9b752040be4213a3ba084c0ec54d9943628ac18b8a46a9ab115c22c918aa9a717142e085bf15f553462bf8b638b122d8aa67c57f0b1234c2a66c4410e521e0a109c12505ee084c8a4528f887e4a3c1c283830446472aa65c1f9145210bc54153b784464eda106c5e50f5a0832a64c32f064629f2a63c951063224caa4fd49f111e0c5c445549f865e0c8c49553ff8c1e1874368536b8c864ffa098c34b26d50036006800b02614f4e9e9949f066a0c7c629549f947e0c7450f53d393f22e241918bae960f170c2e285bf160d268e2c8858913452bde2c88af6a76f089415c52ed8faa36c28b3c03f22ce02e2943c3bb08cd2c8659083dd07922c7a8c6c5e523193c9e09c81371e4d2cc64d28b312996162418e89fa93eb16544fa525d80de010405b5191a322083a4fac57f13e93b16020927086e30dc4762522183b60dd40f051dd82ee05bc1d14a778b2a164453b4ce58b1233928e8c07100e60992821c5c325d93ece2c88a0c900b0c6462b47cf900a1f3a754c43f03d645247d9841c970f0bfc17d904296630c8c19a85891719292e2c48591149528e65988a1d8bca17da3e7ca1d0f9e3aa45b94a1d97c62e1c1958a1c900b28e440251c38c26181c3954a75844608a48e149ed8b2a162453a40ef81de27b28e1c6210c1e4742541cc190b262a0a5f2cb1b084e450a5aec5e5089e277a597cb2f16b30cbc5a3c58913dd2cc65ae8b2f0ec22d6253ecbe50b2629f2590cb21079a2d1a597cb2f0b1a2cc24d2c59113493aa618a831913ed34d62c48a1096eb2dd42c68b789a3b170c2e085bf1a392d662c88b5896bb16245ae4a9f8b62147a503c7070d3127d62c48a9e900b2014503832913e928e61978323066a2dba505c3cf1471201618b831d13e51f3e18f831514151ef608f82168f4b005c00581828b3b113c5b44363a93e0d8a105c20b1a922f6c2ce943d064231fa2cecbdb065a30e21cbd1dd0cc24882180c4330faa21d4514925d019a34d2162c7231d51082e65680bd07760f9c1f994bf1aa22aac5b48cd1068a082c58a81eb058a17746e4946f28764a1c6a0930107310b166a581971a6d082e668834527a607a4555818908561e9421d880522261ef48e1820b072e16743e782c5060231fc22c93b69aa317cc22d8d50a97f064c53548058fa6201421581611c3e0d8c2de871b0efd383612f9466834b069413583b48e5f1cbca0581fe873710741cd83089957226c8fb8e0c98f7191c39646b58d6a31ec65546b58e421ad2301c02f0c0552be04687e923a952b61f383ed06a94d36034934d01695236a408c4ca6b74d6c5d58b9f077a2eca988c23b26210eae079817303fd054e1d58152a903007400b8130a8ff0aec15c80b10d1d054e0a9871506a90e662298398a8f704b418641fb885607eaa29d4a302da514ca5c41fb8b9607eaa32c2711dba01dc0ec54578bb605cca2b539d83364e72a31c1a700d207820c9c19317b60ce46a4545980ee465a943c63f28b1064e13d9287032551662f787310c321c3c27186cca8af03d41005453a986048a0d8c1b112715146258807ca887109c3b75437a2d2530c6d5921b297d505e8f79362833f0e8c0cf8024a3c319bc8f053f58e421b4c84153d388a6334298fc439263d3a6e3608e9a8ee310b43b852d78c8e391289fc5ef25ad3ae61e08362851b528ca618180832733dc0c9943d1a920c9c63f4193832610e4a0c828d187120de2f981eb2292176c41b84e3227e3ae24f5c44513d50d8611d8360a78b111420e53bf84be0fac61f5155885645529c2c1691ff94dde3228730a27b190c3644ea988564d649c04dc5803e00640984d358d4a0bc2228c451282d31ee3918d348d6b1c7c64f45e1886637121b0c0f705d9064e35a802303262c54656842b18f633dc754844526ee17846688345270a275c69286c706c244f474b45e198f6008c65686b503262f6c9bb8ea9088a33dc58a842b139227341658d4f2802041c10d8b69089e119c40a881722261f5410889d70bc2) (ReplayFast.packedGroup 6 0xfc9544fb3882610341d74f279bfa21843df87f49deb01a405a4eb180520a1c9624e9f80b20a1c0454e938cbe4802429c4ef006a214c438486390c6374a554cc2b0d5a346a551c7a529252a665518aa90b0e2a62743d2710a3d389603682749b3f005c8fd4d8b8f121dfa691d26d041d347621d878908e5319621b86a0869b0d3489a8d8a975310ec3c38184970310849d54b3187de3892597c3eb1d6124d602d8934900700b44014b2b87d64e7234dc6390d352c8e21594c48dcb049c8d642d38dca0b4a57ac41700261a9420282f29573468c5954a9f887a510254ec18717511f3623c87cc8773170c1dc4a9580f25222171c42505c52a460f793ee94ef18e459149f58b2a2a9a4b1c42f03f1028e29980a28c3f112420e44558bca2ca21fcc3ff07650d0e213924e85c71fec0fc413182de04c2167c5e50bc62d9a121d15b0ec1084e084925881471bfc12180a3059e1e1c0f1817503c20fe421e846d081e103410985f50a4a1c142ef94cf269217bc8d48d2312c5028e12183f9059e1c1c7439207281a14ac53b8a95240a028a167c6ff04860fe421e82130a4a1c144ed82e303c607840bb8175242a09141bf85f50f22533c6d785ef0b42471489c84af0ad60b3a171c3f90a561c1c1218e8729bd09e6231841c84871bfc10982e30a560d0c1218a390a4a09e41f083ef0c3e2a542c985ef0ade147c91b908e84f30fe417182130e0a28e48e287070a5617d43c88daf25ce0ddc13c83f1166109e64fa84550bde15b42b7827905790b8e37f82130a560b8c1f783f107ca4aac1868b3085c714ac38383f904262a441f083ed08d24aac30f8a770b26475c442837705c62cba548c52b0e0e0fe421e85f50f221afca6f83e304720af473f918a8687084c1fc8a9103d617d43c883e107da11a41f783430dfe1c1c295918f13ea29dc8fe91d6952310f435f8a9c8a1b17bc2b743f98a1a0fe40f181750a4a040429582130b26292a51cc5a9153d287e03c84b293f7005400580fa934746442fb491f8ce6188a3bac5e522f9164e7938f2902763e0a2c5d1ef0409143629584e98b2a164454d43ad875a15b21fcc6ff0486084c1fc85250a561c1427484350f0e0fbc68e8a3913ea187c2f7851f1dea2ae4a65858a89d317d43c88441153a04044d28af509d20fc4793861e89d33c9c54143f98e0a090c109852b0a4a1c1c1fc83ef07c20fb4955830d0b250fe6284850d08fe17d490c879108820fe41bb877509d20f8c15e82250ce62e048c544e986f2110454e810109d2076c03c80511d2513a6220847f152a12bc4d18b8108a90fe66d785dd02020fe41f8861f1e4e2bd21fcd4df07ca4aac18687ce84871bfc12142cfa22a188c167891e8487084c2f98b110a56084c2f98525227227ec21e85f50f221afc1fc84e90a3e13ac3838e871d06319450f824312c60bc2121c22304862a42274c21303da17cc4fd85f524321e4429586bf227210f44ed911725e61024205886905de13a412294cf095e158c6cf92ba87f327ec2fa87910d7e084c2f9843d222e102c22f82ef04720fe410b94ce9d17181c25949fb8e0a27ea6d7c4410f0535fe1978bf094f310241ff8382943f05d40f149fb943e464c50f89fb0e0e1bfc29582130bea1e4410d82c3047e0b049db85f3227235fc28f84eb152229e49794d7fa31635fc6de4a918882168c275878305ee0dfc0ef4a1f93f62a4450f4d35a526147a632ca7713ea028c6bf920493f71bfc10985f3162227ec10985f30a4a040489c821b143e0fc41f1911725e6102ca43852b0e0e29e415e82792316147c2d8856d152929e6111823f29822a5250fc21b0f9d27ee2f982130bea10fc88b8a9d08b61e424edc22318c927662ee878284271bfc109496381fa090ca11930c8c3f16442ca89d88b2729dca7485911f660c5450f4513885e36ba22ad3d30b26161c53c89db063e2a221b3d269053a0a8475b42138a4a084c3c389fb0a56041c68e940d0a261c14383851106ce187c4f68a950bca17dc106883d030e444c2b78573042215243a0844908aa114c338916518a1187e21e83ef22a64d247448b3f00e2258a1b3d40d025e049422d914f221e11dca4589a3152a29dc1b394c10486475a1b3c4830c3e18543a0856c868710f41b383751d1607fc2d293a6860b0bf41a142138a4a27ec2fa87910d7e0c14a5282131d3e10f409382cb1a6a4dba74fc43d1d1200340389221242934d6177804701f9084e09785f50a5627ec21e83052432084c5984aa18e8215da182c9fb0bea1e44295810715420c14a6994e2860b1afc21e85dd29462a743c1837f05de0b2c18282b916612a864fd8aa1025e14ac3838e871661319611382ee954327ec21e85f50f221afc54e94d3077604bc2958a951496269459894bd06464b0c55080cd084a07e43ea88171d2e31425c5c5c10b7e31925bac6430da12cbe1b88e5315931d5c72e49fb8a4a27ea53ec6a5002527ee2958a7d13f62b243b18441042652943c3810715eb534c4d28b5d165d084e2f99123025604bc0f683f1276e1c1c16082c3233208fc30a82128263152c0984ad58f6a0642564ca7d13f60fc42fa8791086a1c1c16082c300e60904a4b940d2332184c395869895732ae406994b50b22303a55ccab901aa2b2251ccd1d14712b262c88ac89573164457a4aa18b222b524fdc52514fa)))) (q (q (ReplayFast.packedGroup 6 0x379c017889b064e0c9474f87b12302320c9394de78eca3b6c8ab8ed299f73c5428a8de699071d8c391871f0da333ec1f68cb28ceb1d943b1898e821709ec02c9251117a376c90a810b1096213c3db8eb10cea19ac36885151bb11b4645e80592336042a33ac6491b664e9498a8eea821709ec02c9251242a192445e839305661d243b387650ec6388408586691e1a13ec36887571df231ec78a410b9c4201649288ddb242a19243b387630cea19ac64190770df2042a33ad2150cea1fc47864e218de62232641c74b242a1d943b186750a2a379c4c7c37718f522f61c982b31ca505ae377816a8d0b1d9439f87410aae0e3471a4393a4d2394c7238749081e10541c986850cc61a1c1d888bd080e103c8ca846f19820f2466e48cb990632d41e18c86917b088c31e926d2752465476f8ef68727088c31e926d1c42391c1c987490ece1d9490a8623117a3b1c01788cb096a1a3c4c0c7071ded232e13d876513021cfc3a081a9039a232a4c0ce951de649dc428c7f70f6e214245ec40f082a263c01784bb117a0ec44c08415081e0ec48d68e330d1a26aa719d1951d55260613d8ea70cbe26043468e33265a3c624c0c68f13020f3c8da8f2505fa1bec78c48bd931e12ec13d8765080e103c3b1873f0e82155c0d4838d1c6a073445e868d23263aaa71ad2df1d25263e13d87651d22197c4c78edb0e7e1d042ab838d1c72499c92b8e34931f3a4420784150e6e0e441d8898e9c4349a47238749044635d431e8e21242a4902710cd650832103c20a86630cc20ec46c2830b1c4235f2920d26d1ae2359492f8d851c72197c033827b0eca1cfc9208740a4bf35c46b2827b0722497c25a868f25271c1c6c4526d8ece1d9423f92e8a4d31d2433b82c0a4b71d9c2db841b0b5a169476d8ec724b311fc8f0524f8c92481e3b291cf8ec61caa816c7591b013b0e3348d7c9d771d8c3a591c31d7d3a368ca8ec29c671d9c37482f90c11388e277848a989712d49d44867898e4ed21c9c415081e0ebc3a4827b0b5a16cc1608dc310ce192c34286610cca15dc1c991951e490e4e79c840f082a0ebc62583930832103c1858e951dd638861c88e2287271064207830b1c6638841c9855f199938ce90483910fee20448168e331c470bf46284c4b8832103c1858415075e3a347118eb31d760e542af8c4a9dbf3b7c25d8d8890cf088c20a840f075e1d24160863d1b861d9c3b292150c460b0423f8415081e0ebc43389ab239e481c6c28ef309763b6a903c98f07220e5471151cf9aca3a5425d8e9090cf11fc20a840f075e09ec25a868d10ce46547558f25235b0e444c75195880e103c3b1919388da1e3a433ce8d1c463acc4338ec09c7338e46b684bf1d8d38e625b84c51ae1370e3b293548e931d942078415054e0ac43a483af1b862a2c20a840f075e16b42d98e2f8ade1d0a625c2fd189515d632485749b8749646e14c4f8832103c185841507623b6c7488eaf1da60e4437882fd189d1d267178749096a0ac443491951b8538be3a48dc31bef12d49d48deb897a130c7634dc3856a394a3a4c2b50e9237ac6e18ee29bd71d2415a924f054e4c5474c4dc38e920ad413d924f10920ac475b82a71d32370c71787650a22377417d805f1bfa095c904864b071a4a4c7834dc380c6210c1c792511dc6095c9038efe8e93493c8ec884905620a9c13d840f082a37ac1d78df70ca6376c3a4806326f249446e88ebb212e147475947498eca16b42d98e231b86464c71c85111c5615bc033874924a219a471951938722496c12c8e2b05fa14747194df7854e390a6f5c27b054e0ac48c9884d230237ac32586531bee473a6f5c2b1249e212493491ad1bb649b46f552938ad61d22936d1d904f62124928825d071a1d743b28ebb0cd21d242ab856b09463aca6f5c27b249e212492882b11bd6374475d851d262a3aca6f5c27b249e212492891d9241237ac78c851d238e3bca8d6d269054e493c8ec91ad09423a528d6c2a705623a3493691ac9bef0a9c23f80410ece1d9411192150c463a4432382411d4a37846fb81d1243d49b62698868a4d309ec15382b1249e464c426918110921d9c2db8765083616b42d2822300024964934847f0cde15ac8f092150e92191c1c6926d1d224924752526d9bb6096417e926d1baa49246f3526d8a2a3962934c2a71c9e019c721525985624652927c84b05620a9c15a827b2326394a90ac7670eca088c23e86490c45481e17d851d1bb9464e3b385b7083616b42d28223232611fc8fd864923c246528fdc7670832103c8fd8e8d1d5e194c96392391d761bac33587e50dd147ee23f87670b6e1d9420d85ad0b4a088c8fd91e10c4619ac90387531db5481e96387531e31480678692c71d9d47ee321864723f6194c3ac8ea4a3f7452c3ac8f10a327464c3ae8eb31d1a14549658dd0a39f19443298e94a35b1d4c75351958eba1d447605193a3261d747595193a3261d7475d5193a65a1d7474646278c52189c76b511f8cbe09f46fe911f0591362e21d8d8aa32301b415580b694db0b748ea4a5b80da010415380b694b3296c53686ad14b1296e35586a914b5461e21c81fea05b01942af84a488630a0c14d828f20590ee621886a907713a5e1e48e96a2fb17b422d84768c6700bc316848c846f00dc3198236a2b70b7414994aea2730ddc991508f80d6) (ReplayFast.packedGroup 6 0x134c6c446838ece1d8c5ba46278ece1d8c89e4575806a388a244c8bd0d06263c341862709121274004810b126a1e6c48d8bb909be01042ba87570ca21d8c709881f25e2208437591d91e421e3484b8541268238da48dc54f0aa236042ba8e128f371e6c34146278912246c765849d0c4e137c0048763117a3c0c684875b0a9e1d346488eb71e0e0dd4545491b8c4e12743b285ad0b661d5c3a888bd1b023c7414791c11d49189e45e84891ca60104004810b0832103c32886270eae3b5c48d90971c6e1e6c5d382891d49246e004882d2302380470985750eba3afa2bac10b0aea0dd448d8643048a502a5d3c06d26820e940a18ee11db912161c6855709092e6e02d802b038e0232338c7650ce20e9c3a04a8b9d96381c6f0882123b22a2c33891c71d312a2e3b2873f0e82155c1d38e931d31208e4118de092bb2f045dc87251735246e020837503ae4cec0c048a190a636b2341c4891ca518ce1d8828b174d15d60259396891315d429686830e9a2a2c34187370c7a481c3aa9203105a46040048ed71d7e12249cc85511c25122601786330912320c276891e8d072a2c31e849d0012042c1119207123600bc34188a120ee3c7453f87031bda36ec5f4882902763a9c3dc8e9e91431d9c20c87650b5a103c2d986632382188c34887030dfa3c4418588a0923712743b285ad0b663b6c33191c112363a42341c5b30c7a481c545849d0012042c3b384190eca16b420782230d06198c8e086230d221bf418588a11d4a246e14386849143153c450891b063e2572341c6a50aea18f49038a8b02163c742a78cfb0cc21a0c3778c4e99f71a443838f248d071a0c3338bcb050e3a9a641cf110e9a41da627c00902163b4c7868f19005e18b4901882d230249247008f152796383a625ce0b27963c422baca8b189e042c34b810b0c7a006c004876708321d9420782230e0e15d448986230cce0c2c6258eaa8aeb1c1c2ba8667050e3aaa627c10b0c7a006c72c4c4b85fa2e22545c63d1516247c381852102161a5a545ca8b0c7a127408585b70b5a13746e0801b048a3b1428f42458832101c1224a8b8c7a042c9498a8b1b021a44331874d1b092a2e31e9206923f1d9c3b187030d9115d60859388801312d49d480090aea38e223dc7070f1d006e33093e8801315d4085804100124e1c3f1801b1bd63b8a122c14505e5006e08580090fc612dc72540098aea12d40858419080e091405d81451c9e002425c8e4b1b9e22c417940098aea0024034801b0b5a1d9c2db8765044611ec7294245801201a42d6801b0aea1d9c2db87650446091448f8ee308f718f423d8622848b12f4122491f8aea37da122c00900d216b42ba85b7048a394c23dc6610a3d09162078419001201a403683090126006c08587670eca088c3118245229e1f3a004c0410aea12d40858419080e002423e860d0c2a09344ac82f31bd6052477184b71d9505263818692801312d40858041016e10642db800912b2050c06540098216010425a80b9037602dc2ba8419080e103c20a85b3044600940a489590286320c1ab916702b207540cd8d071dc20bcca3288b108f63a546d48dd91d8e380c110805f08f2002223dc4b71b4a37547488dff1d5e00c4060822105f60a1423d4575896a247c6258a8b0aea042c020806f0172497423f84190b6e103c20a85b3044621dc2878143061e032c44480251906459c0988159076e075429385332342313a641c10b0832101c124824f0c860bca2bac23f0aea3b2a625c4c9047e247c6258eca8ea71d4c3a58eaf0cea3b5a63dc74b1e292a2e48f8c4b1ad9247e2618866921711fc08584190b6e101c11188770172032c179802502620922433c23f1ca520461108357017206ec23c84190b6e050c0a28ddd1b5a032c02f802522ce052470380098aa2002211fc2230c7a49b2085c23f02160a9415482230e92191c729879b9cba1d64723423f847e393a3a4c7670eca11fc48f44a18ece1d8c89d86c905d613b46a98035043d08fe11f874902160aa46ba82a51ad21d943b184a10eb21cac6c044a182160aa43a4823f1aea0a946b48647205908fe11f810b0552394a11fc10b047e485433884a10eb21d4c9278f1c8943042c11f92150ce20a9475d8ec0847f1304328805b02160a9413d879b09423abc75f8811047e08e448588672471242e017884d109e46043db821f011613b4099813b0272368490d8dd0894309ec49a84a0917b1d943b191a490231d943b18c7a89431e6c76b84a10376071c0e18dff22f2389a250c79b1dae1304328805b04f6128441a88110f72213c04693ed229600ac6d28ecf1bfe0dfc485479b82160a943cd87591d5d1e6e13d810b054a1304328805b0f36194491c875910cf1bac74647f180964eba085c10b1c850e4e3b28a8a82171d2408588bd07261d5c6c043938cea0e4a085c8bd02161fc42608059248d1fc6085884910961fdc3db87f3230222f41c9827b0fe219d43138059131e00bc263848d0b1e219a4c7c7571dad1fc63b28763131e320c3f887571ddd320e9d484b50996388477346d19dde1d2c779410b917a13241c987650ec6263c72e8393117a042c02c8c83109e1edc42691810c4e226c13d92510ca609741c687630e96379c01792731d3e1c8c38f83230da1320e313827b00b249446ed865304ba0e343408cfb0e96)) (q (ReplayFast.packedGroup 6 0x109474b4603852e180a5bac45922c90c0e823907d06063f5a564c0ed05d92a2e7478281053642ba536d08705220a5413e90a69387420c81a870505ba41d24ddc1d50ae526ae21c86a090a718b442949a387be0b8a4c7c3e922a52606a0f9278924f18a401d829522d51d2e84290730e96420a491c0130de6394248fc0010832101c177491b887211b248bc72328da119a3c0c78108cd244e976883e9217429413e90b688df4a04237482580024d2a077c0ef2876209245ec5dd088e51bc0c288bc8efb111435f877c917b1afc6d5480d87aa1c842138833101a21fc1fd8eac91431e1c35f948e90cf1afc73f4865a25e24ea412c6cd28dd204622382068f7f12ec7a4479b8f2a064a1ccc34507861ce41cc4753a1160a1c7ab474987de02f2385cbe11c391bb621393088daf0d241f08457075d1b5611c83868a831504347447d8a5211f2308c5e90add11f623e89aa8c1b116c9eb4481886e508223fc45923cd11f636b84bd0c221b5423f847d0c1a243c76584810b2216344dd46d788fa184423f905a8c2312dc30846d588fe11f483684b720cd1b462f686838bae17f2317c62f14d905c616d81708ceb0b74164466b85ba447a319c59f0405189e2f284531345185697f9056890717ac2dd44818902120c2fc85fb0b751846306847f098641a2306c4b50c2a183423f86270c2241b2313c4b7096a1854306847d20ce1846383868e8487090c6d8426587ca0992278c80b09e118162c489c28aeb1c6c0ad81288aab363449b454f8a9e1544094448f8aaa123a246c62f22b50e861d092e28913181c30886cc88f301b4432441b826a021a0e1c057038510563158680838700b40e1829701190d9e21c9418849b18b42ba424b8496404c2ae906a8497156c2ac9018848b09147fa854f1ff909162a9855120c505ae317816a847f08fc5eb8679177908fe33d867f1a1d08862ea8d8a82d70b7414891d48217013c0008955279d0006000804f0c9246aa01ac433228624da004ceeb0ab23c62002c059050e05aa000c4890012042c00286a5000200d41108ee31d9635d4316887711420932110c10b0c7a08fc6b884dd1b82006c122824b1dd500d600080050912002408580351d8e3b8c23c862d0c7a0d9c9cc86751c063bbc6f0882104423bdc1bac7070d21088632586610cc6199c7758ef31d2a1a7438582210c090d9e2448eb306ce198c3aa8ef286cf12241b38eb30c7a001408587670eca1d8c1118623053a249c4c089230d4e148448b43679d6618f4004810b0ece1d9411183670c460a7448943679d66103c20a86630cce3bcc3198e94806b219c000c001006909a60358d66806b00d4126c50f1cb1092e02086d5021616dc2d68e8680030014352810b006a0004020806f09a649740a1824512163a2c1264001806a193400286ed0c4a00240858419081e00046b682a10d02212c424824b117a3a42125c2fd1135000601a80050c4a0024085885304d2092c6a991391b0200048c0884d258e122c3a586711b090006004810b24921d2c0008d8522ba45fc6b2424b8012189442986a502160a84963884d2302092c89c8ac8849700240858419080e0bcc1258db71bc2363c1ba940a84d30014004862510a600d433b810b06ce4b1c425885d04d2106c17c82fd1112367220dc64d000a1bb436b4269801219dc1b392c71096217401a864d000a1bb434e810b04d21b6417c82fd11123592134c10b0012001437692c7005e1b5401a884f0f6e106c246813910962174326869d0832103c36c85110fca0bf4134448d940214ac4fc441b8832103c09981411d3e022c187805504d322246e640358912393a002c4890216106c7638ee714fe36a401a866b1dc600146b88269053e0a247598e9525ca11d43684269821629fc6d480350cd63b8c1348eeb00124b1c4269181043e13b431387051ded09a608580051ae24dac16c8a7f1b5200d43358ee300121d8c37c862709da087c41287bf10c237640a18ec50a6a1e3477b4005821629fc6d480350cd63b8c32180090eca0a8409d8005258e3bac37c862704d213b474a821f23e23a7a134cc1f0a42244a002c629021629fc6d480350012213442791810f461edc134848d27da022c16c81bb000a015c06d8e2b03e6058c9878e028cd7042c53f8da90c8600243b38763123e1c0c276913b05b219ac6b886831d2a14848dc468382760a1c02c8e9f0f621ebc3d1884910c249446ec85151dd519ae08593448837002408587670eca088c23f823f08363b2c77d8a7f0c8636b43a48623006a3a64325866b1dfe0bf42508d75008201bc269925d1022093a250c287027601649c58e9e8837143c0858419081e106c45e848b8512390a20dc48b0836002408587670ec612847868a7f22764dac3418db31afa14dc29e813b13f1128600492c7109a460448d82698012042ca418683004e09a2245c48904463b3c321875324b5106e23f80090ece16dc20d85ad0b4a088c2459201258e190c3a491e123f63c6433a8c7a8917212c424822309163c3432187491d42376c2888de2891721348c086290012042c378879b177e134c48d86430c4e1284276802f0915246e085881f0eae312a3cdc84b10921e6c0858419081e22f63f288888f37042c20c8407081e0c2c3cd870505e63a7443b82fd113635e23cdc00902163aac17e889b1712) (q (ReplayFast.packedGroup 6 0x647018fc9026a04247a1895711aa37fc6f480b49c070c4c0998ddd041237144a580cd002200641f58593016a0c646ffc0d50a42255a6eec9010be6448c4a580d101aa03344db8ddd11d10c4e4a58dd7125237fc22e822307ce0c4c6f34dff865e26826fdc225044e4f6437a830a8627187430793d908da02f421d83129bef0ec430b86210e7d02ce059894a9be722cc1ef8932816702cc1118de785be0b6c8194ddd802200846f340b39bba02ca6f3c5db225502ce059813b04460b6c79f40b3826618743078011003202d40598de70a421b326f3c3bb0d1a4f626eecddd01a223a26eec0cd290a45a46ee8de712f637ae39189bc9bcf0334a4281eb0776089411480d5004218841118de71c7e37ac2ed8de9040a3cfc1ff8135075e3f140d4854d09c64e8a6f5c9730e4a26b26f4c2250452176c97e820503a20ffc1d74de786b6378e38f89749bbb0334a42860f0c4245a4399822305b640d26ecc457087245226ebc32b1295296648180d11199190e22e82cb061e07ac221841d069e0d4432180e301e6009250cc0d501a62b4a50bc7550e9a431a507ca59141e285c3538a18983f0c3c60f83089bab1b1c3c64dd1a5562dd2542cc3d185e2b4c5498a849b9f005400580fc9b9b063c1e1873908a644a246bc8d7041d371e1a4946a9b870d241f283849b83173c06982e29b77415c3a8904e9b6711648874da98872175c8108da9040536b62a581ab0ae136a68be847d1bad084e2f28212906f116c41b4da5894e1432321c2cb061244c432182ec8ff70b2c0718127290d1b76213893a85d310941ef87fb0db90b9617282e90839368e053809b00493686143925081bb0b7c06e447d8186011423e4d9da22e0ffc10245ed8baa17b422382032042530c9418477018611f26afc2cb1abe4592422c0551089106e6ed91f727f500a602a802908353646213941d225e1bb20a4c6370291363e0a0921a9b1b01240c6849b0c8a1e0a6c5c6f70a461e3223ec47d22310d3623e834c9b1311f49474d8588fa53326c0c47d23b935f623e8ea89af311f48e5419f88fa067a17bc47d05ed35de23e94529aeb11f47b04d7188fa44d236dc47d0db535a623e92a49acb11f492543a388fa0e8a091c47d0245358623e8f0e957311f455c4c1f88fa307a67dc47d1b2132be23e9468993b11f473b4c9b88fa5302394c47d0e51325623e93e6982711f4a2d4bfd88fa4832311c47d0c45009623e8024879f194c02c8297005a2ff412e8c13079e0232609c62b267a1ec25fec0590c560a5c01687f30fee467c3db823507b2023256ac2b90d2911be21a846e8d0b015c0de814b15aa1a12524c14324e127e6025851a8ff329249f046718ce238fa342c02d00ae02322d6c14d03a200fc3fc447b8b5a16cc1c98e2e801311ec004875d1c8d19c6723835b1cb919a6334867117ea1a9c5fd46718d5a1aa464d4669993a2ff43558cae88f7394c7328009081e101c236876308f50d7600086691cda3a141ae8df28cd347941ad835f1bf516de31b83128833345c57c8c9527ba342a189c7010d95002667d80091cca00043b1867109160c4c03f82bd0992106437f878d0a6227e409c85151b8d10662458419081e0c2c5c48e4305fa3962189c6691cca0024338850f062601bc2db868503aa343c60946858002390c71f8e591c3618ac031915c86271064207830b091600042038d65057a35f437882fd17261c14177831316dd16de732850f0ce21d942d687630b6601bc3428d610b6e07542b884b31ace181c6b483ef0e5935a634291e88b6f143c288806f1a1e00047218d971c7e371c2db87088d0b399420383931ace1a84732876307ce02ec29886850f19358637886f31e1a130c4588ed28cd319a425e8e4e8d0b14cc05d46698ce21d4424580010cd235946b08d851ae218ac3428e7b1d8519a624580011cc2390c334862b0c52189473888b11cf919a672786851cf619a472c46718ce21d447304d678ec652ac90c4cfb8012394a609c0011c7e39647298e051b2d1d9e14a827d1d3116de2db85ad0b4a16cc17d92a08753194420a43138002358416e8d788013399400482ad1ad9002673280010ece1064203840f0ec6002433283a90e0e1444917878f0d2e1a3c18983ed056e18dc1778d6719f613140008e911ce23b4c6098ece9acf00046b28d611afa35e4609c2fd0dde0b745f743a98cca147437d8d76801339943b38419081e002437d86611bd1002600084191cca0ea47278d6d080e1d8c3b38d67056e09ec00487070f1a148c8dd8e39265a390a004c0010832101c17785b30b5a15b46be80091ad212fc6094d6d8e0e1a5a6b4c0011d020b747864d678c6e1c0436586c90a020bb21d4c5ad0b66370c6b383a90add359e3b28d538cc61cfa4a4c13905ba2522687c14526c51c2609b87089a1300fc03581d10169341e303873e99f71d8c3698e5d19273424a188c92990710942e2877503f131ee23e82f305de030c8ce4c4f8596353c22e841d1b46004c03886a505320bba625c47d08ba0b2c1a49137248607c457a930d004a47449ca4709852a0b6c3844be188fa03a49574bd7831a4ddc3c1464388fa190c60f429988fa0a6402840039c22000c8f64bc1801e48d25dccbb91e920a1c81f4bb985420a247a049cd82ea517a302c3e526e511f623e860513991e061ea8780974f) (ReplayFast.packedGroup 6 0x240c44386a90d5a248429e89148ea7033443e87ab03f11cd64a987528a6f047418441718026452429b8170860b424416d8fb082e310d40b8827b0c2e183c11282270446475c3488305125e1cd481986f5062a0c2c4a64735925e088c11291d70022089c010827d05b60c548208f91129a1bd455c4305844608948eb827b0c2e183c11386210e5a1a4418287211c2208b481986f5062a0c2c4b44305844a088c822827d206905c621c84350c1e188411183050e6a2334484892512061cb439081708ee34014804835b20051cd621c84350c1e004401086210ee211ac90587350e5a23623b8c61d044a004411386210446007c9ec80bd1b2e4d842db80fb027e4144819904120ea0c247e8835b05f6253239ac439086a0044010846b24161cd4449897b125e155430e860f0446379c365853d27fd05c60b890348e6b183c310872d044648b2182c439086a119430782250022008431082230e6a24bc48188d105720af404e920b0e5a0c144594735887210d430782250022008431082230ee20ae415e809d08d6482c39688d90e6a296246cc223245a236252cc4650aaa231c182897a8e6b187430782231be6379a182c61d0c1e0894111873502c23fc47fc80590d961bd437583051ff51dc621c8435083e221c4668909124a174452c87dd10fe1c843b84a59924a174430e860f044607e46d88de7122a14f436545378026452421c84350022008400f813301f614dc6eb817b1bba364c52c88cd1212380c4574d938a6e10e4008801f026603ec30e860f044a088c15c82bd1b2637ce38186ca9bbb0084008817b044a088c19588b31c0a0204798827d1e65375e1128227044602746ee833906560c7c4a1892b06161bf48eb409d844a088c04e45378a6e375a6eeca59119a24249fc89249b2f18746cb4dd7887210d46eb8dd98022007c09980fb14b237fa6cbc0bd0b6e365a29bc4390022007c09980fb086a14dc6c993d91b2f18841118f9920a240cc6f39361125e0d6c83a4d93887210d4008802104460fcc9058f991ff2379c70245378c3a183c00880190d964ffc3818537016a0fcc9ec48e78e42239a6bec0110032007c0f580fb00a134d61138229086e276c53e841c987f25e439089ce95ab229c390889292bf1b1c22289da92b7116c21d914892a70a4c13e8f5e915722dc0b488aa812310dc00882270446007c04889da88630584471428388620a0c81f8281206123ee49d833b11f922ee30e860f2212110c36489da8ce30cbc19d89428bb746a469a457b81564eda2b4c30126f513de227890082cb058c0b288d8878f407c80e41b5836a0f041de88ba836b22dc1e3896e816704cc30e860f044a004400c82290446007c0598ddd1c162b5438d8d7d09ee0ebc0da83831b120e1c220843501f607447c78f93016a15a43658f9905ba37ca2b4c68d0eb23e5a0dac1b512f913de0da8ad50e36382c1118a7912f906d66be8ad51c163774059813300220084111801f06ae15ec05888f501f603fc0da84f707fe06046c944f784461c6c33881eb044a08a41d883af06ba45242b2856903d61c6c20381fd09ee091439089bc836b04cc11180b31c162b5447a8d7d1bba15ec38d81b486bb07ac3b18447229106d6058801106ae00840c0801f002203fc27180fb0bb607ac112801900421884114835d1b260ffc1d781b50be64cca47acf8f06b63e4a2bdc1330032382c11282291afa004405a8c3f15aa37640d4857b08ba37da2bdc223026637146cb8953021223d447d857b11f1254e4a9895f0af6256a6eccd7d0266004400c80b50446382c56a8225045230fc0998fbb1b8a365c391895b021223e26cbcfc906b63f126becddd1c164eda56ace0b1bba02cc6ec8d7d08ae117c22e8ad49b27004400f80fb266e03fa56ac1331b8a0ffc6c9860f044a004400c8621003e1cac3988d9715aa02d40ba80fb1f22384c7c14ad58c2e183c112822315aa0afa6cbc22504460ae400f813300220084058817d22d2148407f4d938266371430780110c4208a4111801f07021cb4a5180fb1f1e3e4c7c18f8506b2383a6becdd9016604cc3078011044e188400f8d7d01f6365c6c992d89afb089470582290762183c31091cf03d6183c0088227003208a400f8d7d083a111c9124dd99c1602cc0998011044e00641148223003e3e6c72d90551cba40d407d8dd91b12386c20e81fd1ffa0d64703892e9c370894822845f08ba386a707c8f102122532705cddd07ce382c099821b293e531a705cddd0c1e18841f18e0b0e5a383c1f38225044e388422e830b0dc61e3c8414e21844a41140998e1b9b8a3f54709d49f05f62542705c1330022007c0598ddd07c60f9c1f58e0b01f600841464e0f8266004400f80b31bba0f8c1f383eb1c1603ec07f871b1c1e111c6e48cf30a461e52707cddd07c637ae6f58de312f537ae3908dea9c17183c3108e0b22d21cb47cd8e0f1c2324bc39089469c1f183c310872d1f36381c1118f8f002200841af81811f09382e1118f8f0c1e0044010862102f63e147028e0706be1cc47cd4e07865e25ba702c92f116605844684ddd9bba252a6ecc1eb1bb1380e0b08f849bff2424492860f0c421cb43908f9a9bd31c8481a4ddd865624a2189c9090e422492059cdd712960c4c0598319120d02ce18981331bba08246e2894b01a2035405980cd0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440108621044605f48e4416593a60e244748deb02c90ec64e9838911d2239c4e983bb071223a43078011004218840be872b11c223345424389871222ac47483fb07ca122c1dd84250c1e188439583b1137a174423388170faa21d40fb815b11c224fc121832f135a14ec44f43b18c1e18843958389115623a41fd83e509160fc41dd84250b96119c40b87d503ee056c47083b111d20e2445583fb07760f945f2848b889252dc24543fb877637ac21283fb137a1cd4224844f296e23e21fdc425118225ec9c082c50faa0fec9de48c1884a1cd49ee8449089e52dc47848ab91560e2447488c111be242c48c93dd12f924661ea897492171744212822308ce1cd401a82e3102e0b7c1808e1092130f541e4896c91bf25ec1ea88c1084a119c40b87d511bd2306224844f296e2402455c8ab14ea0ffc21e8545118122ae47488ab13a5240e11382291cae396420e48f5887a15d2473c8d902cb059409448e18452088c95b48dfa70226f2468ca7d13b504761128227023a519c0da48ab93a20cc4455857491830ff4a4f45758452088c1c18575070122ae21e894a8763251c1948924871323a41c486210c2e1cfc4e989c51182089411483bb07aa0ec4455897c918317441138223119a252c46887d510ea28a449b8833019a1a94460897c91a3109440b893b120250ac2c288c8919b109419788a9119a205c49d846712021134a0a896a919b21d4a0d89be8713188430b873f11d21094114822313a627144c688cd0ba2112c39c8ba705c600d439a88170e361c843ea897d178a056c1c4843d12960b8481b48cd8792263244fc8a72836227a460c43d05e922fe3718d5e91570ffc53a488b8b86219621383d510ca20ca40dcde71f32204616f88109027112c226848b0862253a408c2dd1f1d065e1a281968ecf0b6c7144735986e119a34ac4250a7119c624588e9084a119c40b87d5119225144df45b792820c5c4b045398bca171423385379036204c2fb448b889e112c4794431844a089c23085368853238445f8b2312e5107e2258be482cb059445588c082cb0594218897487fb0894113944e83d3177440841b5836a19c44458331114906d644b899d066624ca0c4c1b512da25fc1e988b8823b047449589510662259208ec11d12660c944a1411d862e0c6c4ce409d8312047422c894b12d60c5418c892911520fb49db809d015e23242cb89a68313047422d8901023a11644a5896b03120c54494809d063222a20c4c11d08b225ac4a582c712fa10a422b898d068a07a422d8449003200840d988c90312107c0838e1907f9107e22c896b08ae263446481890042006422d81b3044a403417d8fc0813b02ac04e43758312406a0b8c2ff05fa3f7208ec60f0c4205c43b18407023a1cb44a5837508e61e343758deb001212d43b1861d044a088c7428ea505b60b746db8f1127fe16dc27685051e063b5c329892686eb05c420384731296047430781710ec618743c586cb06ea148c20f43758c1e18843b1872d1bd63c4208ed10f02e2101c236837507de0f844948171119226344a586170c1e1a441128227003200841958315115225ac184830b023a1bec0d98901031238ea1bac48b06ea05c2245c3ed27b10dd64948313844a088c24587671cf105c60088227003208a400f817108760d7420e85a7002601446be86a50206372c3c18ba906260dd434a846d0a720fb41f780b88d2b089411194e5057a24642c4891c86eb185c307869127260fb405793b6862705c41138229087610742d380130d4a1e0c30786210e6105c61ba8695087210d418981711bd6183c310872d0022088c00f8735028a03ea34ac31302e2089c114841d044611ae16e8e3c86270c4c1138019004208a423583ef281a10d44598931083a07b447681b30c9d11ae18983750c1e0894008822700321884114846b083a01446be872d027e0c244968e111d460bec6f2446b8c1e188421c846b0e5a3844466869512060fcc46848cd802200840eb817a8d2b0894111890a8627252c1ba846d087210d40b88225044e1884111831314da02f49b088cd0df60c2c34a831512d11a5634a831512991a56111822514da09ec30b860f0d2a004400f88df015a03ec390873491bf08b411183d7125e239c84948cd84460894536827b0ea7185c3078690883f107c4e786ab1369107e35686a913650c4e1ba81710c1e1884111841f086a10e44e988df119a24242e8872d062645143a9873491bf1aa431093d926c2237c30b860f0022088c00f8c3f0d1e1cd405780fa91bf18849ec93610d1a4a2447a88e50b22237a47ac97d0022088c00f892f0af603ec39a8ad501a223d2497c011004205ec1118a5911911cd616f82dd1f450dd60b8837512a602f421c8435125e364c39a4a5982c2296239ac60f044a1884111872d0e6a240c16e90a49b2708941118e1106260b747ac8287211924be307801100421884111809d24161cb44978e1105ba40e2497c223214a24bc8054a5985ba3fba4a9c37508e524be16e8e0486eb05c4113822906ea10741ba846d04460894a7281eb0c1e004401086211c7a0b74481910f013a482c708872d11a338147fe4375886a10e423593b711a237649db86170c1e0894111837514d923462358435044a188411188d114da4d8411182251bd61cd246cc7211bc5234623593b7124a) (ReplayFast.packedGroup 6 0x1d8c9e243078446089c1e88894806b113435f88e90d4a00d41dd88f507110626111822707a2059447480110032008400f89b512ae26c42aa8937089a0c7471880cd10fa24541dd87ab228215ec214411f92d2223c069855481e3002446680f112d2223c21385cd066a1dbc483887f0d1a207494393d881e30c8c18e88a7110e109c2e6868d0ede4f6443f83bb1d5902be3528013229208947218e6505fa1bdc4814091815e268417c894b0c3a183c112822704462dd4478843708fe1d8c48f800905da12d40788091023e1b22048c8f1123e08945ba80910dee0d9a078c763086e0624078411f89da141428e8313044a088c08f86091cd20c1c748411f9cea0c1c76340af9296047c05783df1191043e1ef88c6815f02bc2328223021e07cc1a1844510ce22e21a1c10f03e602bc00882270446007c1a183ff0892276c17686a501fa00d436088908687043c0f980af044a089c111830b0dc622441a186a5072b24dc43e87ab1452033420f82ec8687089c0f9822322160e22087c0af0c3a185c3078225044e18841148223123a23a40f5844313b60bb407c86c9021e0c2c6b081898dee3992087c0af123a23a422189db044e088c17680f90d4a1174230810f0ea6109c4e9410f915a23fc47b88f30dda17341a18816815f089c11183d111d2088c11383d1084a02bc0c48395089e24ec40a881722261f54180810f118e14ec88181c12209043e1138223088a043a1cac431044e08a411188eb072a1d8c222895f13b60bb447b86a5019a173c009861f05c50e562128223044e10c447f8569072a23ca0c4c4250862088c19b83c511fa23e447f84f706024ef2057c431015e0ff41e283db115902be1dd8223044e0f442328229276e02bc00485450312313c22283888a8b0eec114843d189e122a1fec3df115d047e4a582230a8a0ff42188813023e23e427b88bf077615ec49448bf884a088c11383d108ce205c18089089027088c11383d111d1047e1fe84310a8a089411388bf023e1174a33411f91de0f2440984250446089c1e8811f1202257c484c53b0a7223fa480c61d0c1e089c1118901019a0bc417684450d912406112822301560af4409854111f5047e1138223124a11144af82ed023e245247dc0110032008400f82e30ce217144d848ef9026089c111898b121a11144af857b07e20bb44c18909023d22fe111822707fa0f443b4889581e2107e21e838887fb151423282290446107c1fe88b911d210944488301102e22fc1dd8569112a0cec47d8921277e262244ac88707d6225245fc6170c1e089411188bf067651fc44348bf8c2e183c112822328fe2482448c8a70676273a1fec22504460ff436088be87fb088c113931905da0ffc1fe441f8a8a089c111844313b60bb407c841f084e108444888f9124a25ec455c3f114e9224630e860f1121107e113822308860bb407c89db0c3a183c20f8891923a1b2220fc2270446110c17680f913b61a942a288f9083e0ff422e8753077629d448447539276205c4db89d310ea224220fc753045224a448089d3277e263420f89be91231734a214753877624a448084611bf5151619a88a9044e088c1e88545084a23a22a2c43112020f16111822707a20cdc11183c513a223a449d88f9102e0c044e943d188862b221e2c22504460f14142829107a226347348e67226e25f22a0c6170c1e15142a0439588ba3832078c61d0c1e089c11182ed01e2276a1a3c033068e4752087c95f05da033408743759fa60bf47e3411f819a19c2077c0ef06ea24742988794821f0b8c33885cb135903be3a983ff06ea24740c280ef112222ac477810f072a0894824861d0c2e004401086e908c641fc1f188e905fa05ec4a688b502c24002087c2252092185c310820908be047c3a08fd9210a197408746718b9e0b8a1cac91d06ea1d4c45588ef07760894824889107fe03bc30b80190042188422e87410366421480d83950ce225fa448c753123a06140dd86170c1e08941119049207222ac05582bd1ea61a3c02c802d010e12d444887af20fe4c54287906c9157185c30789210d2241cc33c852d12211d4e111822504f61d4c8eb43758c2e183c112822306ea249c13d8691115611a453648ab8ec622aa493c76311560dd448e8469125223be30b860f27b24edc057868e915734d404e437588761d8c113822906ea398c20e4375844a088c1ba904904fa40e21bad4290c3a185c374845711560894824907f05fa006401088ef129e241c3e881b306ea22d2077c91d0c3a183c077491d830a22a2485c79528dd061648581851391246635f89da921716244df47ad8bca1eb410948f9888a219a478c4591a69239e2e282e291c30cec193895091bf028c01148c18856275a44fc22904464ac20c2c133003e175444f8447118250bc3c281851b552306460833b13a12306460878913412336226896a916f0f7c1ea88b69173004400f88b9036a257c07e489f8266227c29788b891831754a1948b9844e088c45c81b5088a0bb245cc227044610ec176809c915707b43b1895a913f04cc008801f0a4603f2399c1d50ae115d63b98a788a7705944e343b191ea15d421a8932862710dc13d822516ea11644ed8d35263a0c4a1c4c97d004200440c188e91bd6183c3108733270a26fa0b2c38907620fec0b2448b87be0f2445c43fb8c1e)) (q (ReplayFast.packedGroup 6 0x10c0199047052a140c83b86f30c5e0b743f58801068204cc24c91910c8a4332001cfff0c92000c018802b1f3a3d4426c849880071924027801b20e2397c0018f5100520a9c036810b104a41ac336806120fa021c25a92d51c2a20bc7ce885f14fe374c83b4087a342149c52d402980063d44324801b20e2411c6ed87f30f46136445891a1093241dc2768f9d026e030406e40038c92013c00d90711ffe04e41508029038e06f482b90190006411c6ed87f70f6e216c74f4003874a0a949d6807704e209dc83582f90c96130400140298542397c20d9047005241ac21382a50c1100a69d484b505424fec3d791d900aa4b5200dcfff01523f5c00d906b0052411c019833f206d00a69af8f51027200ac02a8583067e012481b8f9d05260b6c0608029021a0be444482ad20ae073470487e927f500a6060802b0f8a1f1c3d1919f0f66036c11781610051006e0548fd71ffe4e8426b8f9d00620974823801b1b7e46847a88087206d006e12e904727423e74060813709ae18ec27684fb20ee03743dd87c110ba1fb46e9907d003609ec1548233206d09769d08f9d018204dc26b863b0cbe00cc81b833d234241dc27682df01ba3c9c3dd827b10ba006c6e9907c81533ffc12e807100d201d403990191ea241ac823802b050e02a212ec25d206e0cfc13e906a867f13349d4427d84ba40dc13e8f511cbe107c82382871ffe07240158059097e498213ec4db275109767ff8033208e4e8428884d71f3a41ac0438f51055e010c524408785b600dc149813b0392016c25f8e6b010e195484087b120ee467c3818e090d36415a11ac18d20ed08c63ac908081ff07447ff4033846a3d44019906b01fe41949af90710c5609f428788b120fa41dc17e86f105ba1a743a98fd71bb61fcc3fa8855233e200494886af0c5e08c419f85cd006e203207fc0ff0ea63f5a07fc03b006641ac13e82fb00be09747ce80ff0a1e41f432c92510fe61fd48cf885f0c5e0b2483b82d9066614042ff809520e117fe31b8703264e1b3207fc03b046a3d4412e8f9d007a017c019906b04fa143c0a2907d0cb249443f9919f0c5e0b2483b82d90a0203fc05f890484bb017c019906b04fa0974a014235846a4194016803320d617fc30a4485a2ba096a11ac059006641ac13e823520e2194c24292511bb641f428e8fd6890b00b43f98849233e1214611862f096a3e7428190768ea700cc358c51120d518562888fd68bff0bec019906b04fa17fc31790770d62185483846b180b209f432984c711362124242461580661ac483545ff80b209763f3884924a2096a11ac03320d614447eb827d27423e7411a825b8a1e41f211ac65926fd00ce0198235097e3d4211ac033046a12dc8324235806612d497c82348457145483e4033846a197c033827d045617fc7a8803309ba097483288b1274241dc1788f9d102208cc50687e71092494412d907d064e1bf460b425d846a17fc7a884dd0066127413e861504ba415c15b81d5017517fe01685ff1f3a04ec63045ff805a08d413e93a120ca18d498a87af0fce2084422862f23aa37e47eb907705b213b430f4235a0e217fc11a9353184517fe25e9070846b41c47ce8235096a12e499a9064846b197c033827d046a3d4498a8485805a18ac3d787e71096022c8ea83330d0108d6315865f04fa4c543f3882110961a0437586f320ee4214458906500760b242ff823505b21c8c92690808067197c13e814502863e747eb82db006637f4793911f0fe613b4832919f1b7e20ec838425d84ba4d747ff425d8cbe019c2d687f3105a09742428e928c2b41ac13e8615056e1bb62b9824b1775185680c827d0c2919c6288830c8c3f1c0c6c781410d9e530c08046098eba415a2f6c44713b1173e1f4874286ef0ddc9ba4569898a4af22a2c1fd24d50d0e22e834288d711ac009451b812222ea172c00105c9139600089f8891f00e4247447980b23ac2213c001279d107e000939e87fb000428d43db80b23682134c03f04d10f462f88dac878b0d742f6439b855611e21afc1d30fe108de1af8236872b00049b243758d7213921b8c45d07350d0e8d18d7484a7094c54e430788c2414a113c0331cdd062614b87c282e318dc53b411f80020dc2087c4571aad03e62df8bce81e316fc2e18bcc815f0b2c74d4091815e11144688090815f111448c4091844e08a407840359296089c1148091006a10dc4ed86a5002602bc35f80f181de0c4a076c1711fce0bec85a40af886e276c113822305da03c407680f90c3a183c364896b044a02bc22d8dc5021e1bdc5c38374821f412417d8fd881e310dc4ed86a5044e088c17680cd13a6155447440359296089c111803513b6442c2228443071100d6048894b134200d41ff844901e203bc18340f1844e088c17680cd0d4a1afc36080f1021e25a44ab84270b9a1dbc43f881d08ce0eec1ea8a751299043e19188a7113a109c2e6876f10fe207423383bb07aa29d444940f1844e088c1e8818911d219c42aa83bb12d20c74492857b021d00d63528013044e08a41118313060e00d41e888e901e20e544b440f18452089c35280130626088c1e8841f015d00d63528229044e004c18983070d8203c419180af114e110c01a40f18452089c009831312ae03c408f841d08862352183c30706862594470888e86870c8c19288a48627) (q (ReplayFast.packedGroup 6 0xabc7a882ad20ae09ec112802d20d6016c1138f9d00ae1ec48cf805480af000c832802f108a070c06d40558006419401482a9206e18d41578f51005a41ac02d82271f3a00bc156905704f605ac164907705b21404959861f20fa196c7eb402d8006419401482af1ea200bc1569057055240dc13d80550f62467c0b582c9271e41dc16c802d21010156001906500520abc7a8802f04f6013e42286148073000c8328029055e3d4401782ad20ae0aa481b827b038e015c3f687b727f63f5c358802b89762e6a014c061206e0154027802b1ea2000c83280291ffe00e409c82931fae144483584bb00b61234301860120ee415c84087030d35018602a802b1ea2397c09d81391f3a3f5c023807307f9015e14b874680ab013c0158f51000641940148fff0072015c7eb805500c220a43dc84c50111018602b804f00563d440148fff0cce000c83280a920ee052403084b520ae078c0c4829d13aa40dc3ce8146815300ac7a880291ffe000c766906480af013c0158f51000641940148fff0072397c03987cb0a2241f483584bb00b602243d891811bc2420402b9077091a214c81b8f9d008e0ff202bc6391489013e0158f5100523ffc0e381bd20ae46dc80c402b80523ffc3338e5f072a40dc0158f9d009e3f5c26e814920ee0b84001906509de00e443087c10fda48ec11b9080809f00ac7ce800320ca397c1ca90370c6a199c0148fff0f9641f426e814920ee13bc4388859104e48ec2479080805701b426e8958805300a4333800320ca397c0158f51005e013c25a84d120d6092c02d91b700ee415c272829d039a40dc2b4808d21021ec431c919f017e1a42027c02b1ea2000c83280290aae36f483584bb0cce052483b82251cbe092c8db807720ae1394054829d039a40dc7eb8655009d00ae014855709ba4bec847824a805300a49cc903700563d4426e839a8057000c832803b236e406402b802b10521ee426281c50526023205fc00320ca1c0c83b82930ce900ae0158707210900ae001802b20c9018600190650e0600ae34d8ded210100a60308fd7005600a47a880a98cce415c00190651cbe0a74054906b00f6139481b84c5029241dc02a800312924192054c667029241dc0019065097600bc42287b10f5e467c8ec867524fe40dc9f5907c80c300ac0148f5120ae199c00190651cbe01cc3e584e520fa0a7481b8511029241ac83b84bb00b6195c33a91db094500ae01584d120d500b64159084805700a47a8805b096a415c0019065093e20b441a91810f7237b44019081279640da014c22500da00fc46982f90052423c0a68269096a13540128133022641ac05f8fd700c24a7424f402980da234c3338f2308ba4dcc1d984dd007e089403686671e460d3c012841111a6117472f8e612112325408a400380563d440149071000649f48234003805a000c014907100563d4426d80a9211e092c2b99019006640dc9cc9057050a094a054c02920e200ac7a88037856a00c60199036805300ac7a884d9005100b60158f5126be133c01490708057000c01590710c76013426b92a28057000c0158029096a000c27e84fb1f3a41dc0169037053619540dd81c501ae4062016c02d0062411a016c029096a000c329828f006e00b43d887af233e476405484cb09fa13ec8358f9d20ee425c119901906be40da054c02b000500b602c828f005212d400180a9206e00b404681bb038a406401580d7829a013427e84f922560412054c029096a11e47ce84fd278500de01484b520ae19dc03f800301ae3e7406e8029096a02a4835805b1c5a00da06ed04705820f3c81b93cb0461036e80c847d1fad035e82b800309fa1c74118402b8e3a00aa054c4cb0051013e23e8f9c8053000c890802a803700cc8234003803641c40018029206e013c23a802a810f471c823404f8c1241c2015c7572101000e0018fd70d623d4400d90710982021c823805905423ffc0158029206e000c7eb804f20fa035c83b86f30152223206bc649003641c427d86f90d3e1b243ab90850ee64202027c65300b2013c17e915d094218947ce90770a0a0bac6c740a9909e1edc9694087803641c40148037a06e00c602787570eba420482b82a506ed00a60018fd7003641c47ff80370052021c83b8031109a467c611818d1f3900c67a89071052a144483580310de208aa043cf5120e20a5401b86f30c5e467c42686b1006313041d44029a0e20a5431580290fd6467c42b884d116241dc37982dd006202a48354031a0ee010c28e84cf20fa4a44276849480530a54611883b0c5e3e7416c90770a0a48f2001c029000613647a84003805212d40019037003641c402a8e2d010e08d47ce4029800640dc0199047003641c414a8fff006e00a417c82ff20fa00c483b86f30c5e467c42680d7010e3d4206bc01b20e247d482b80a920d64bbc11840a98ca212f420a4087803641c40019037052a3ffc01b862f0fda1edc26488448063000c81b8033208e006c8388fff006e00a417f907d0cda0be414a862b0c82140c7ce81370182308c16d83470fda13b43db84970016010c13a91991ea20b0c06b83a5203100a60148f5100aa04e401890770a063e743848e2d0de2130483e850f20d500c614a86f30c5e0b7430d4029808600c40148f9c80630a54315813701821c2416d83470de613b495f90768053) (ReplayFast.packedGroup 6 0x3c0405582bc80ab24a40438089011601544e9806107c62684464898d1b2226fa045c62113a6183c396822311b2270c01a4087810e022605f809c810f23a44d089290166035c06d80fb0ec6088c01a846b010e11048a480ef0112144c4db86bd1bce022c17140898112122a043c8b7002200840bd80350172109411184670a26205c3ea808701ba25dc4bc85c50d7a379c4b140dd806a02e411180ff05b6379c7f786bd01b903fe2128467102e1f5417181f50b8a058446140fb934202cc06b80db0f22088c81c803505b60b742aa853b118e17144d140dd82c2231206dc9a102ca03ec04880ef0239035e49480dd01b6059406b891c81f71e1407f40db81ba24a406d88dd1252267c21980fb019a28a43ee887f283a265a07dc99f044603ec1f883b10af6204478d889681f7267c3078621044625bc3968721206a3e6c16d803481bb24a406e88dd01f60eec1f583f112fe25bc1a282c5132d03ee4cc822504460ae405885911321037606e80b31252089411180fb057215ec05880a91146164444c40fb81f623942c488e281f703ec1f883bb020625dc1a282c51371040e1f883bb0712061404888a9084a14e447685130a4e23da07dc3eb0776236c4798695130d037649486170c1e0894310822301f651fc1f580dd0e8a000c08189870afe261206ed4b701de037447441038e72271207dc0b31252268447480dd0122252c07f81050122040c07d410584461c146f340fb8022088c00f80fb1f1d040e07f80910022007c16d82dd02063e6407dc0fb0af610c41dd88e70b6d040e35e870111f60eec9ec40ff81220044111801f207200d416d82dd1f3e41e435e810281bb088c3c889d3207200d416d82dd0aa9036e048809d030a225c06bc223044a02ac2a082bc81830c5c01a40b3817e02cc060844b1319030604e89a08167027405989a109ee233421888a8817f0b6401a40b9866200d2054c32f0069022e2e285cb13710226008802107c605f444f4087885226ba031ca8b1d1e4234147909c80c3183c00880190c42007c3958d8907f50176294800880ab10fc455404f847a39fa01cc26128f500ce95583ac805f0b2c183402d8bb21e0a015c2c100820aea00dc05d01821e82001c01b20e2000c83284c3000641940198f51005e00b400d90710056212c42791d90f6e21147eb85150a2241f4835864d12e100de3198476805700b400d907100064194963907d0036000c019802b0a1e137a019c02b003641c4019865109a641aa019c01b20e200cc37586f10de641f483b90850d3e1d5c840863f0ee6362c3644033805a000c832801b20e218a4340800320ca006c8388629109a460442591d9005a00ac269906b0eae380484b90811ffe40640e885ad029a1fbc81b402d803641c41508295053e3d4481b905708ea420400d875720e100ae019906b0072000c832801b20e218a401b802b1ea20154840802d2302018483b824d1f3a018c340884f0f6e00bc0274063803641c413d82a30536415c89c903680c30154840801b20e2000c832802b1ea200bc0169181043e13b484280578e0a00c202ac02b1ea2000c832802d230237b201cc01b20e2193412d4037803641c4019906b0a1e1bc483e4033803641c4001906500563d44150893480631dcc0c5402d909a1ec4001906500563d44017801b20e20a84963884520fa3f5c28e893520d500ae00d90710056411c01682ab0c1100b60168033003641c401886ed26ce1822019c01b20e200cc14a9036806709ec018802b208e006c838800300820a7c82b847526ce0e6c12582450ae63412018c0310056411c155905700361d748384031805a00ac8238dbd0aae4b3403682250006419400d90710c52397c73092ab11120e3422e80b9016e06a43028121203215c47eb805d0a961f340128fff192a1b92016c01b20e2000c832803d007e01047ce8fff206e15443b3402b803641c4144802b20d600b49658fd6805b006c838800320ca18a4015906b1cf608aa015c02d00563f5a016c00320ca006c838862900be1212015c06f006640dc020801b20e2000c83286290a3a41f48ae92c700c6213480c91810286380407f80b480531864366401b8052411c01880370cc241f40158f51005a4db483580410036137452486971fae1c0c93f886320ed00de0158f51005a4db4835801b0052411c0019065006e4e6423a80391ffd00de01b90568073208c840403780563d44016936d20d618f400d8029208e1a4484286fb20fa0a14996401b805a00ac7a8800320ca12d425b906b0cca006c81b863d24ba14cc349402d80563d440148037208d00ae0019065098a00a482382870056415c00190650052411c02a8fff00ae40dc159802d00b21fe4316803880af016431a82810ff1015601590570052411c9cc803080734c7483b402d8052411c143907d0056415c014904700b2006c81b93991ffe4b4c3d7884907b500ae014904700064194017802d10a200aa016c003098a4192015c02b20d600a4823828b00b200e4287802c80731ac4015c01b206e088c0149047051601640019065005e210c6f8926720320be41c68039106a1ee4015808d01163ffc0dd81330096053402a83a32919015609c8fd6807300a4043402da08e41f4181938c8037006c014c00320ca00a41578f51098a00e47ff800320ca00a415490370c6a)))) (q (q (ReplayFast.packedGroup 6 0x23e416591310dc6011c908830f161e08bc22e838885430af4164832318ce2cf40698c82820734842e082a1059e2d9c2fb8b5d0212211c0838c79103a0b2c371830f08ba333474b8421066a32a40818bd4867b3a0c1a6430181e6007a150d4a302e60a848b442c995ae2ab40848b5c858b1c4c0aa854c857b17142e08afc85771b0c35b802084d335141bb8a6704d20b1418082bb25120fcc1c042bb94ce0ddc13482c506020aec22c833d07e6246c1f182bc85770aec16483db87e64a22162c26906ee299c162843707b61164a4b82291a860ce45ea43db84d20ddc1628a67072a1e2c3e88302872b31e41938d428713348466683c91b810b16134852f07590a6e1a283c3058909a6533837704d20a6c20f8395186a2c3c1c48266872b10e4a4b8381986a0cac5ea433d867a2dec1998bd2867b0ce41958c3285930b2463b833317d50b26193831918650af61ca8b0c8537350415e826906ee0a6c10d9471086e0b2214dc2bd04d20ddc5338303067a2d8c63c8b0f04260fec14d87e0867b10a4181c33d18f10af61bb83db04d3299c21f82bd04d233c41978acf16660e046184269887e0af41348a6708d60cec19a83031a7e2c2c5e880230dc650046538ccb077a0d149be8d2a8607170c5b38775060628a4587446b99ca33ba134ca6704d20c8c56b8c75167a0e062e88306857b299c15e830188ea33c215ecd4114ce33c415e83ad087e0ddc19a8bd5059e170c08185f7107e21d421390428207110c16581750d760fc411c91f32282040c1c042bd94ce0c04235843f06ee299c23e8323066a31d459e8b8f0b8617942fb883f108e21d440e90430dba1c6c1dd8479057911f621f8a6704d333bc62b8b510426444c41e8cef04d22d421d6ca67075a33c223cc1750da911d61978c3488d72fac1918c06887f086c21f409188c20b2c22183ab006e06b404880d70b56445a01bc19902da00da21fca67069a33c2219c5891a5d10c602181e2885310dc8a8442799521c9469843ab88860eaa20fcc35063231e220dc3f31235105607185a101b6035c0ac43e3a29e0f8a208c2cb0dfe1c1478282ef0c0e093a164c5c30592293441f82cf0bed0b262e18aad231a0b221fec5c30bee45ec3b043fb8b862d9c65487df04250f8e61a915919510f6e21c94cf0d420d1a1e7c17503b90ece0b980f3230d0ec63b291b0875b0cec6a1422f889e2d9a00dc22f00350dde1bb8aa6875309547c343a381ee02a21cec459086e0b2c1ce915287371a9c279439586662b3a1c4c71f1a610dde17b85290b2e34321b5d3c9237e49921b3c5d11c3d0d7e048923286bb13ac942434d864631e21a3cccb0e860d069808002867f028c3c6433d863e2f52183cc83060704dc5ae4301865e201217bc9f51a810b264198ae2857b20cc62042bb85762fac1958b8e85770c6418f8b7a84e3522c138807726050aa639285c928c10a8ea51801122d1087e045821e8543038c115429f88ae0f9c48d429d8bba228214dc239060105f622d87630be605f40bd9116852f1e2c1b342958f1250f2147c91312cd097612e8020851702ac0ef42858c8a124a12ec549222908be12e822e843b17c4043821c8503198c13fc27d0d2103d627e824c81cb039407a801e84fb18e431b85ec84eb12c428642698bca170c2fb425d8b12270212dc0c303b64ad401e801e84af05d40989485020a069c04981da842b17c4306845b22d2528c0088476835b11840488214822f045c0d642538f26064a126c4470bba36340f4804d0e3a126c32085ec845f272c11789c0846f17ac11ac5d50f1217f2119c0090b7508c62ea87850bf908be294858d135108ae0b680da84531e2c93c42278d4e24da112c43523fd088e8d78002843f0b2c200834f05de44c4023801e8403111c2ee943683eb17543c141cd983a2fd456593dd1849071e0b68104838709fc90441b58086136c97b419f8ed20d5c39086d320a906362f28b64831317dc2f281858b122d920bec439106d05ee2238da682d710248a64165828a00f40349211006a343a0a4c2fb00be095a008c01108f9050e0088da282470044321411d802236a2086c0111895042e0088c7a820b00445f0410380220d3207fc0111b0903ee0088d8081df00446bc40dd8022496206dc011033d035e00882f6818300446bb40bf802235c205cc0110db502ce0088d68815300446b2409d80220e8a048c0110245022e0088cae8113004464e40878022326a030c0110e5101560088c12806b004467d4025802221b2010c0110c45007e0088024803307fc10083ff0b3e11da008c089002200d419489a08023004400c80110112089401a82d9036a007c44b83191aba254200fc0a91151006604480350862268418b896a8023021c044861d0c1e004428d80190d961e3c111907920720b7401a401981de0d72008c929010e015400f82250042088c146801105720af4a70870106d50046010801f051a528c8b48447012202241128011003208a4111806105760e0c3469121016a14f409f809d28de1bd418680b31d6a022a059c225132e26544c88951090e2e1c7e5409d844a088c15d80910f0a1bec18689a1011603042ca8960811722d418b88b280c345a41ae809101120894a70836b07c61af437b8463247a0c3200fc4470bba024430782250c42088c00f94a50e6217b46e48cf30e02) (ReplayFast.packedGroup 6 0x602109c3470bde48c4109800908390d1e2d9943f0839084ea1f856d0ae212c48cb418d831a17dc41e911304262d92183c34502c23ae217ac2f520e5007600e847883230194054401d8a060e0429284f5003a10f426083810bea4bac1a385c5060e064447c83e70d7e08e40668993226e112c59082e2870316241c041918b8a0c1c278883f0faa29340c844f18b8a0c1c2128b6113ae034c2fb87d916ca2db42cd854f09e1112e2258b4c89eb13041a385c5060e0c8c2c48b3a8983086c26044f38b1216442908d0a898f19942b944c18b12180a25ac5911a05127e19d832319011246558821315b503fe2ec80fe868f0d1c20cc58916110e2e2e2830687030cec69d42f5897241b2106c2ef05e6191c27a9426832b4ea417840278c7a1a3a00ec0270a4a140c013852b003902360239210803b10fc1a382f5032a111401386bf041a1b8c47c9131008e484407e830d003a296c0c1808d03b50bd601382f50a56292a17ac0270a56009c741820d8b2218120cac0270a560d1c2c8841883234ae45af408d830e06a4304406380864afa013c5f5087e009c0ca933100c62d1c0c889eb0a35018e29081a3011a018a0c8c53b168e17944b38847103a16240c84195804e292a0c8ca41145e17fc4f7414b8a920aea09ac135029612e43df414ba0d2131c7a34135a0b641742608f44824f03dc27184450d8e451c2ec917124ea124417a8731082e1c3a013c0270a42009c99889eb0da60d1c8418555026a41b409385ef0ade152c21f814b030606440ed80990d2e160a0a5c9eb00b6419c25b8418826b009c99884a7096226940a581350323135405484f2826b129c00484e30bde019427f8134829703dc09acf9f026e14447ec4127868e009c99889eb160e10fc0d4819d034e068c36990830aaa04d41ca84d5024e13ca09ac9eb0da6420c07b8f9f0a42061c2c888cb20b207540e98f53200204d42a9820d16ad01960f78ebc80b7010c02681da804f10fc0dd83470aae534c30084b5094e4cc4013838d035236942a5906d2036019402d849f10620e2c0ca9001030601140538f9f1ea629cc09a8b5c811b17bc891405b800e01948f14027a6621804253843f068e155c02d8da50a9641b401383f50295018e6d285490b6a16cc2d084a70ae612d410486a322ae1d0451c866309b60494053806280b7129c2ab819d20da009c1fa90590eaa1d6c84293bb2105009e25a81bb04f602c47a9805b093e20d43dc808d25a6009c0c19000829707840ee80a70305018e79c8027037617bc2ab838127860134031860f0c26127c418883507161ee40c8808d02963cd2309d00721321a147ba460fa04e408c8f58f3c848f091c1774609a9a618242c3818d0bee20f48898b65220633b2304cb5b0c4e3302302ccdd0646318a301cced064631ca300c5f50a8d135626a80e7003d17fe2278b80840f110c00f830102e6081a2e1c3df141516de88485468b5b17944ef43818ade151c2a583808a83069c0ce85408b571adc9d985ec89e70cec19184f28b071d5c839457b895a137a2b4c1391e8515569158c8d0e3e32222a0c30122d109de1aa861304ed14ee2c48a548a3716245208a63111628ba28bc5a126e114162c48a408a07162453244fb8d8a1ae401044d589aa007a27cc73d0e761e6227bd3870fc6137a279c58918e10db6000836c89cb2ff418940f381c603ca26dc09d0a96145c28644d78a9215c226acbfd09cd03ce07980868197168c06544938596124a266c2bb0bd9128e2a487188943145c2bb449981e608ec178449388864c42247c5891a3d123651c850c8917038c1ca4485884250b223ec847103a2e021cac1a707290c06071830087cf1afc8984347887e44241d583e7068e44b40ba8131290a16842cf80e3003e069c2b7806f03b50f9e2df83e6868f0d1c23c844f0bca162465284210f0217da23cc58919d911d61a7831288d701bc9fe4347868e10fe2ca858915490f2e6e483cb0bd9107e16582ec87f716245a74347a2120d1c5aa8b6116ca17040c4883f108e201c43a881d16362db4a5194a502b62d141ea8421122d0f9e2e08d1e87c7069ca2243c5a8fa02a423f43c1931e51c48a9845907560b2c0f594a322d20c4c0b681d328f2038c00f83ad896215ca1cac19d003d0e260ce816d03b90e060a184de86df007c0a194a8832f0f040cb43478756036ea5b8409042e068c09280db0456526219ec44313990b3e16782690206299c3c38c350666350a167c10304d21e2416787871a7e0cf48a98a67068e0f9c19c8bd0859f040c19e826913ea51c421d82bd14ce086c167433d820609a4533878707290b3e1678b0f0b8a0cf43639131019a17dc2e2883f0faa07e42158ca8867b171416785f71a4220fc3ea88c119510af6134810314ce177415e92f51142107a15ec10304d2299c15e833d1b921774a47912d06de0ddea5093e486df50f41ca433d82060af44d5833c869b0d446a9433d84d2040c3c494cf068d0b2622c891a80530dbc9f985ed0c1600a215ec2690bba040c15e88a125ea107c53342bd84d2040c15e843b14ce50641ca42bd820609a43c482f685430b2c1b99152845f11841e24103820614a4698858d1a19040e0818d40840337242f686f70401040e1d6852513ea33c41d6810308ea299a081c26914ce040c533833d054209a435f844514ce)) (q (ReplayFast.packedGroup 6 0x49c5ba8375059604f4a12878c827b0b2c8b0836104c6181405441278bea0074013807f011a047ca3882cb086e1e343b185d9284a0d84091c5ef0a320642078c26b01e20a6420e411fa31e11fc33681b128e20b2c2f786e309c61e3409385d9284a019413084d4811b009c046801d131e01fa046c01d004e0a8c03f85f5023e10dca4b915328e20b2c22c83470bde02343718b7525563c242b6408d825a10dca4b85ef22a651c41658459068e1e343b18313078202343bc85bb0a322dd47848277033a128208fc437292e454c1519471059611641a3918f08fe3b8433693cd001610446d2854681ff11fc1358122816b09b430f408d859610dc046407f803a009c22c82cb086e17d48a9821b016a047c8b7891f01ee03fc20e807f069e02a41b8407f88b2047c48f82cb01fe10dc03f40ff823e45bc07b843705960bbc169845903de0a6455c80a90dc61b9c23f878d01fe51f203fc41d1da201fa08fc6c11ba902d6013801d22a6116416584370bea0a8c0c6852b0f1a02d43b1831307620dc41d0834f01522dd437380bf0576091a05ac5f5003a009c151818d02a6129c10d915308b20b2c21b878d0ec60c4c05a85490a9650fca568ed1023e1b0c1768c1f017e06cc5ba8f090ae502d62f7813d025a465c2bb871522ae02d45ba41538a561e343b18152831b007401382a30012084c0c642a38026028410fc6a51325084e8a982cb086e0e7c1ce8371074215cc28e8b74831b009c00e915308b210dc2fa86010dc62dd40c6855311be0fda0c6c2a50e0a39fa0a9c43708b20b2c0f5841d0436454ca51836900fd04f62f7918f08fe1b9ca2c928d0aed03c61a8826d043d02d68cb86a30aed01fe2f78213068e1c540a98741095e15ba013c43f016a009c2fa852b0a420e9c3c68107003a36e407c84370d4203c48a794a508162cfca69818d05da06240c39221107a210403f91130f9204f2078d205001a129c1518da50ae616842a493bb0e821e0c078944923ad0e9e05a85210a5610fc00e8db9086e17d43508625030e1e342a0818da9a616240c6435d823e0bb2151c2a32626184a07cc0f90a3504f609e8339063e12440698c6a831b063429d420d956e2e54a0d8b8c81fb18dc9c140f18956198c2b940b5803a009c07e80b5001217d407887870a8e08346ac40f1803a009c07e80b5086e17d43c688df0e0a1c1c1ae8e8901e201cc5dc435d88b636e4a5e83f708d9010602083ef1376093c146c60b22bd03f6013801d086e17bc07e80bb1b721a84902835d0f0e1c1438386ff0a4a0a3428f91c5147213ac1d380f123ae010412783950c16181c55043a787de44b49ea934886bb007421b802701fa02ec35085ef0bea151c271835d0a3e49543c68d5912b201ac2b943a5874a0ce418f8c80874b2f741938b9686bb151c43b8d590f190a3643b925d05e103f60048027003a10dc2fa860d0b2608343c388df0e0e03c45dc8889240a115c23683a525c215ca078c45501e203f2106c5ef003a10dc2fa86970a8e138c07b80e709fe13f4032801f096204d41068bb9240a01dc22b8573074e11b2106cbbf064e2e2207ec5f7107e21d407e949d172a1eb459340fd970a1eb458e40b5a69e36e405d40718da61a62013c0270a56009c2f7801d086e1854236845b081e103420584090bea1e3454f8071016a4d243bc87730a1616ec2a482bb0d0e1a6205ad481001a030c90e836f051a14846e74071803a185421b846d0bea1e3401384570c4a009c00e8615086e11b42058409153e115c22d8071016210fa038c5210b2601c42a0819d220201140c14071a46e06cc90f94a2804f007421b861508da116c03880b5004e1c14383860f1d11009e00e843708da116c22b85f50f1a009c034862b1d1102d600e84370c2a11b420580b501fa08e4382910a81fb02d430a801d28ea1b4c50340b580e217bc00e84370c2a11b422b840f081a102c20485f50f1a2a7c10680fd016a026430084e30bb2019426a40b58bde02d403785730a8e495477640fd84764c5a038c01d086e1854236845b0c5203f4006948100e21c1430d40fd803a1854314843708da18b431083950816521c0d3819d09aa0d74a3a840f081a17d42f780fd0bbe159437f85da8c5b11b422b845b25a2164c38386ff0a4a0b040d994d500ee471493d4629803a10dc30a846d08b617d43c68629001a5204038861b0c571b1c2a34629803a185421b846d081610242fa878d153e115c22d840d041a01ac96880a5033a13542a3420d8bde164c2a384ff0a0208348a3461f8e7a0ed2094c7210251009e30f80270ae5189e2a48740804f27f41608663004d189625385731b4a495451c461fa316187a311c4ad00f9188638393da8c3f009c33282c0804f0b0401382b88c3b04e47e5461b97fa042a30bcfd502723d3a0d9d2371b9e06ca07ec5df01fa483c9644615803a0fcc21f44c18b2a1302046d16f011a0bba0d9d3c70365184e59f800d289913ee9a8801c83631d9427d891e805f06c4017460f80e601a41604609859610dca25916e8c0b2a4401046039fe63cbc0e58f428bff181c990459b8b6a0d1a2c1c51d1ba1154e1658ee5016e010498b454f81e2146a29dcb3b0c4e312228dcb290f5a2e5a260c5f509820c9c54c44f5a316485c2b944f19b9e4d8a260ca890b0e2a1a1d6d21d00e20eb21c0d481001a) (q (ReplayFast.packedGroup 6 0xe8208dc51d087d03ae2e0818880ab160c1ce83e708e610fc1f785f510de10fc1f78435092e0074350914f017a102420583c5023603ac02a82f2892f125c25ac52d0a75125e2e087ad14de0c6c50d439d87ce10fc1f78583022217d4437843f07de0e748a780bd078a2dac1908b2888e711cc295853a88e711cc293852d096907662c88c1081d304c40ba948501be03a4082839501260762239c3e708e610fc0888583092e13ac27dc7ad0a05125e00e85f5225a4ce42d1948523f244fc9299223294a1e343958b3088e7044423984970a4e2d82008c01103c1125e5b0801d267227c459b8ab30b8a52d43ea883f031111ce08889ec87cf0f9ca67445f96da2cdc1218ab2822b015408a43e788be160c1f384730b821eb4299850288e711e42c1849707ce14cc1918a5c88bf04442c183e708be14cc23944a78b22343224bc52507cd11ce00e8317166d083e439887d22261eac10784a7178911968e1939287cf11e41f383250b05117e0888b5486ab15fc13441a187ca06a439e83b50ce615ca0becac306622b6a088c17d022210fc62e8db91336045a0bec17d1aa2125a0bec35102fa068451b43158e2e0d520bec497034211946dc831502fa13ec21d845b08e6117c16744fb84d2117e22f8ae882fb17d498f817d0f190c5624b81a1062a153c5d48787020213ec574454f862a119424b8db9034209a42a7845f8bc652cc5ff4315892e11940d0845f07e60c5418c8b708a9f0c6456244fb9f3e139e06980d117e9125e0d08111191d11960d0854e88bf116c48d4315862a0c7c50441a1887e04440d043858e7228f20d0c47908b6453a088c1a10222311a0d0c385022206821c2c533070906861928cb0822f1d0c0018c510e7231e2088c38508ca17d42998795087e04443de857f1a8633341e4905907e213ec5ea411188be0d24a5c83e503424cac08b8110879f0c5c1e742cd859a139a1c2c385092e0d446bf45838b1231ca2a7c595151d14ee2c885891a1500f601e922689d717142df8b08892f0c8c1c2c35108ca53621c1c4390e5d0bde3c6820a8337066c9cd415988020562175c00f001606e20b7cfeb038a3cba0a3c04d092d045608a801e81d703ac76a40e183760bda02ac13101c2024c02a40e181c204c41ca920509d6015208dc4450ee648fc1c1838505d605bc08a801f0126046c0a3451f8a5a34442c68d368a3b1e1c3a4451b8b1a336a28cc48926350d963918169270245b41b242d785ae0b9c44042f78b0a0bda1a0c743068233420d8c4470bba51cc0d8450d815a0782088c111015605dc0ec44ab8f2a12aa26ac12109a907ee21581fb0e464d62012d29b004a42e227fc3f1220113ee33d90730a5a1a5a275c11b28a11356055814682ef05bc0bb801e8983177489684aba8de4f946e444a7830e4cba252c3eb27610456166811489430f2428943c5881610241f88a9e86d315743af414fa2a60b2c22c831322d2530ca51814f06d20f14180449188060b44780441f883e2aaa23ac78908ab17ac341441f8a52107c54d444b8ade15cc2a49157221910f622286c30c721e0a20fc58d1549104622286c3009d103e165845d08e906ce168801e819f06cc06743cf864a2b420b3c2d1079d057e39c8bac8037059c0af801a857f0fb49b4425f84be0afa1f3c5891a750f3e22e91fe84df09bc18641138226046400f40f186522e82000c00101e102e61988ac680c31d8c2f781910e1e16ec03080b9095e28e21e0c6ad1a990e9e2c48c2e87432db43b08b36873b2cdc18d8b6a873728644f480d914350dee18c8327187508ae2e6839a82cb059491e41e982e608aa0d9c1e9026606ca183c42b060d0db61bd836c872f0fbc1e7433d87e20cf20becd5102f9089622b822486eb113c225435d888a0f9a1a8c01d299d0d3e1658d4e854704cc1514347a2a60b2c22c8af5086e0d72174c5ef0bb509de212873484c7113c46b410d887a0432123c4450d7e1e0a10fc2e91a3d084e226844f1681018622080610efd083661d86a7187907a60f48c5b06662f8a0f4c3270632302a065d1170816032c6ce41b3867607941978bee83630944025804703d106462f79426831b116416582750a1a160c77040f1859603c20a9c013043e2bd209ec6650ad9007600e8502808310dc9ef402784fa1a3a00ec01d004e50f4020407f9b0e0b2c1528261083e39fc1808a91011501060208521008214940a9869700fe007421b802701763cec76e804122124d444f5904920e60a240c6407f80821494020852102a606c400e8437004e04f479d948b032201044f5869700fd06c601393f68323009c27d418d960e062441f887516521eb41064153803a009c3e880410a4a04f602085210981010600e8027017a10fc3e8804120fe10dc239845708b611248fe904905fa04f40838b8b0b5a2d0209ecfd9026e04e47cf8f5310ee075424641278c4e15ca08fcc230c9a0bf487f40f9872a3692046c65f0949010628a8027003a02f4020801d087e0fcc37e83968083007421b8027087e3cec21f8027003a023408f80f90a1e1be405e84370082260207cc08d003a10fc9028db9177203e208fc43f004e00749299157023e143c4dd80bc823f488c2fa850f0a8e137c24d80490b25023621f80270fa2007203fcbb90a9d009e04685250bea0074013807f011a047ca388459086e) (ReplayFast.packedGroup 6 0x78a014c0290a8614ea008c01103c500a6003801d015645dc29d80290da61b3c03e83f3070601dc2c48d3919422aa4047407d800e02ac8bb801d0a7600a436786d3015a078403b85891a72328455487210afe431c69683c30352334a03bc0070a7602ac00e80290bea1e343e880b8805302b421c917703d61d8ca5194c322d20934260816d01be041403b83e907e6074c2348029083a0b5c08984a909be01f4333827e80ef528c0b69169020a09340d880ad03c201dc03c84df057209fc28c94bb0bd902e6196839c8157001c07580b9083203a41f985e5051e149c05540e9883202e4a67853b015a143407481a908a6049a074c5e503c607840ad81871a4603a2075c1b3003a16242c88ae1168632442f2828f0a42325a055cd1f178e0d9458040938afa34f2047cbcb0e4208b484f405587ae08b433d9093280e430a003c479000e023c2f285c100aa02aa003c00709e6024a055c00702f9024e2c48c1c811f001c0d98b36800f001c1978502803706a48934007831e007404980070036170421185e507aa14dc49d401b8bca0ff42c48ca2800f024c00d8133031e03ac2ab81b3037600745a28b6d0ec20c5c43f881d065212140cc86d3165202ac0038b3b1692048425240078e3e161c80b8f4f011e1ed40034199833a06a40d38b1f1672041426a4093803603ac279853b294645a40e380932986037c1ca816d049a4a9c2a1836f095a137c6c78281055a188a0c7c4f3091d03ae197818f01d503c665980f119a906463548d28831f00742fa857f031e1e443699083084e10ca0c7c4f3003600742fa84ab0a86129a0c2c57d16c9059e1f5825e820f138c0c840eb820615e4532401b88f2006c08380eb02ce06142f2844f071608443f087d5033236c40c78a5c833303ac0c285e50036041c2278211222620541c58167003a2e04504418f830a059c07585e50036041c22782110fc21f541c583310a4a0074519938114c106160d98b3703662d640b3c01b01721794083844f0422444c40a812102ce2e040be4167862e160a075c01b020e00740b380eb0bca113c1089113102a0614211832f12760f544f04167803603ac2f28107089e08448898815003a04840b3818597022b1200dc18f0b8a06140d9801d00362cb45f985e50bee20fc3ea93811809006e0c78185003606642f294b30a0906660c281b307f5063e5798185830a06cc0c7838b065e2cda0c2c01b030a17940c785c5003a28dc02ac0550bed061600d8184831f063c1978ad2831f006c4f4418583662d1a0acccff0486344a00dc4790172006c0ac83a682fb00745ff4159883216240be842503b103c61de818e80ab113c23e401b8172149ca69805501e2056400d8c2b0b0e14b460b401b884a17940998185183a24f44b3883d107e2d7419291130faa006c88141858bca4e043e987d52226205c41f8325066e440c242896717ce2ddc0c384a51801056605c852729a60154078844f0662162468d83d50a2503c62f280f10bed01562f2818502b22b2c5688967107a211c889881d066e440c242805482b306140ac94d31439061600e8ae706622b1200dc1f7003607e2078c4250b8a007441e883f108e444c3ea881d220607dc49d818702b60eec14580f117f60cdc5b840f1866203c20acc83d108e444c40e9103090a0ca402ac18700a903ae0d98ab2817306cc0c2405580aa03ac25280b919a503ae0758ab481af060c0f792dc81830e6c52e4019806e11840f6876329461774060844702da3c04168841d27a20804014400f801e05cc12d8018806f515c01b819906be035a01bc461035a11dc0b680370b5205620d9c589299e36e410d8ced185e05f618b8c7282cf0c5c56e4055879e05f200ec35700aa0072075c33106522afa051c395014502d61068c26814702640ef4055887e01540ba853b299e095c27f83a080ab0e9c051820f0366028c02a821b01d6534405a832f168e14f413740b5887e11041f2876302ce370c39383491ce64ca476c845d035202d414c8d6084df0dd45a684a116c103ae21f80eb16a9083e10d8ab2836706cc10d80a306622daa051c419087e028c21781b303b3113c29d853907ba0f241ce8b2f024d06ce02a80a3087e11e4075c44107de0afa051c3e70b120cc469d4055874e117c20c80eb085e10fc121858905e60154051853b089e179405685390776083c3ad91248147149c66f40558a06117c099843f0bea0e8405181d9036602c419f80548147028c57b852b0146117c1dc8b18814704cc1aa845f071610fc09983a107e217d423c843504de10fc09983a108be0e2c23c843507e24da4098853b078a028a1dcc5e507722c5a22fc21b030906ce0d9838b0b122b321d0c3a107cf10fca38847883b316240ec43c582861b94290810087432a0c19a832f0b122de21cec589179d063e0c7826285e751c421f42bf8f0e4da20b3c3491db2059c0bb426f88b211c20b3c1f102cd06ce2c48c0483130cc419689f6824f1624664411b865e2dfa08ac1b31dc10446370826e81d310bc2e281f6813f049c2b74055886a0afa00ed4cf07ce11cc21f8055003a1d249e0809f087e0fbc074851d074e106412180eb8b1234f200ec583022200742e084fa803b10fc1f7811b003a1d249e080eb013f04c4051809f012602ac08a40eb887e03a422f401d803a046c075883f10ea))))) (q (q (q (ReplayFast.packedGroup 6 0x22c00b80010766442400c82bd13560a3424d80930a560252057c44317fa0c041764095800e0bda049c29d294645a4140816d01c60c040a1857a8117005c0008019057a0a7c1f987d107c64eec1c4830122d24d243c687010d3101ee5368bc9173d005e00083b300320af4221807b0da6005c0b6808b01260c045fe91750a2e074ca25934881270064a1a82bc8117006415e801702da106c1f987d108121e3425183e3060245d49a485a10b3e022c257856c80ff001c5ed407b80320af40009169294605b418092a7053a16da011c007047e1a5c83740178756110c10181ff0916145a00ac0072311000601180350756005c00a80a90001009602a906e800300540118019057a17a42eb85fd006a069c012878f0dfe0444000830d00f6027a012c0150596008c00c82bd0bae00d40d38443040607ac3b1942f0a5250d425880cb0e7a1cec135839f069e009c26693cb0126009c2218763059607ac1cf85ab00fe025401283dd07aa2e9204ac6790cfe2f72049ca6d178501fe2218763059607ac1cf807f0126009407f83d7191d024e33c886a80ff29b45d74025804a12dc85f4015804614bc00a4055a08a418c04a907a802b008c00a80398bae006415e85e90f1e17f200ac019057a008c01a81a70886175c10187db03d61d8c2d58015286a09d42a48039040e4eec17381f48073006415e8035034e175c2219109285e1f6c6c682750b6212c4a1a852909f209f4911831100d2518c09a83eb27a5008e00380930f22008c1658019057a1fec107805502d61b8c64286b50da6433c1fa84930072061c204807f0615024e10780070046006415e82cb08861fec3cd83cb0d7e23e437193250932191c01c87310e22061a048c0070da61ad43c890828047001c12b820f0f3614ac1918c5f0b1a31ba00cc0070032529c011820a80ab001c129401980320a3a01bc33b039d006601b81e900320244982815b023a0154049842d0e4215f46648b65068a0f0c1b18dcc81230a5c3c48dcb044250f41bb40558872525c14b9491131e0fa436980930e4215f469d8bcf00aa30ba01bc0190a5e00da000c1eb08861f6c0718000806f07a4057821b01ca024401b8739169a097c66440378aae02443a180af0ed21e3c3908036815f03940488019015e1e3c05c86d116d902e621085e701e102be0f4822f030a0e642f383d50842334c131893b1992206439185290f52330433c8368812302443b4878f27e90246116809122d2024a048c0e5012200642be8c2f1a7a29940d880af017102460f48019006a024419b81b281cb15f467640af83d2155c59583eb015e039404c8ed9034a0d340b340af83d22cac223876308ba175c2ab81eb09223c041d880c70a9a120a048c12d069d006614580190aae001c1a040199356006201bc6d321f900660f48201012202bc01b82570032083c19782c6859b001c69b42c7800e2cd41ea844f17ca30a2048c0190e42083c12b8091057f0cbc11ec0071871024600381e904ae006421680910b3a0f5478f91430ed9080600c80070ed21e5ca5f4019800e07a410080910032352a100c007041e4a7c003820f03d207ac22182cb1a962da43cd83cb0d7e23e41ae8399264a08f4071808919a107a610081e9294e0a3e2be8ca4849b001c126428b800e32b213fc007004509e60038a5e84df001c673426d800e327a109caa90d521a9c60e41e9842607a4136811d0a5e033a136c00703d209362ab899b0681084e00a81e8841b001c3cd41e9849a084c0f483d5041a0c8c5f28c7284bf1724432424d84be14bc126425f84ae001c2ab89ab0681095e0038cf6849b09342be8c72849b0834193822d8afa34ea105c0070afa297a0f4c1e9041608460038c7e8417082c0f4c52f03d1083e0038a6a83d307a41078c81067628aa107c1e9064608362be8a64841707a4003832314d5081e9f982788403001c2be8d3683f3001c10541e98afa33b469e80070bba34dc3c49432811f1e1c04741d989220dc2047c51d011d073e1978c3a838f00248d441b3940a0cec5ee416b888607ac0b54089859611741d88089000105ae3fd86e300030b2c22e83b122ca09b4000808b05dd03fe3fd85dd0ec604140b58207082204b407f8bb682d71fec2ee82cb088607ac22e810507620c4c10380bf04d604b40b54007896a0d44003843e835b06b4530832f185506b619d83311421067e3a68002819717bc22540b38cce0ed200ac0b302da07a40658015060102ce1d580b30812110c0ff84150405032e2f9817302da07a404e80ca811f49e43e8840b011d003e10b80db0346003a0ccc2c708a1063e193833306722dba0c3c3952936007a0bec40107f1055e39c8cbc821b0f9408640f98a9603e2093c4e9039d04160f7840e81d7160c62140e982ae0c5206fc0e7059902ae0f684da811f1114a04407f888601fa014c1432236007a00eca1720ed001e1d3801d000e16240478029194a1b4c05583f3135634f409383c3033d02ae21c801d0e5e34f40558de881730cac5e7402981be02e4003808f0b1200a40d9878717524bd40bd8b651fb204242c140df8172023c00384390b120c6406f8c71292e0cac5e540df800e162404780b9063210e46399497065a2f3a047c1b30b122d9405c85e5011d02e60148502815732941168bce811f52cc584407d8bde027a03bd40b267e) (ReplayFast.packedGroup 6 0x148c292830b1bea07e478585770006393470b855f059d028600986a503de07c41f080a1003e014405c89930a46149408e40a183da07bc03a8c4d00261a9420b840503d61164039806913f60c2c6ad80c91b96038405080130d4a16e42d38a0f0a0e1e9c4418a0113e61aa450140c981920a1c72040c983da093c116864f044501d607980c907e60fa403a841708b204841858f0500e64aac3ff8667053201446368049121e377c0d6412181e603241f980750dc6047634b823f1ca103ce06483f307d201d420280e10d2e248c07993f1110a2f72079c40501920fcc03a80e10d2e248c20b84590616345406483f300ea1014070869707d207bc0f880732556007c0288049121d03863c5941881931164202846c80eb101422c846d02420fcc1f780130d4a07bc0f88143082e10140f580b9003e01cc03a80c901c20bbc91380ef8142535c4f940e187e60fbc0f781f1028613da064d4e5270e220c6b982891ac502e600986a500160144290899280c3018408783f680c310e42ee878723061acc3bf863f01722ea40f5801922d2018415e408188b63554040811d01c209e46dc858f06dd020608e80ef0872116c07085f108ee03cc10285a503fe04cc6dc836f02f2183410a94bd064a05ec16681970516443c0648d7b00fe02041a382711eb60842077c11d01de0dce18c823c81df0384306811d025e0842064c1eb01de03241b940e19aa20af400c836f023a03821bbc25704ba0f54145425d84fe083a120c24104b90dd67bb828721590cf6261881f10720cf21b8c28d2545001e003851e86df001c20f423f800e08fa0c9c00703250da6003935a86cb001c35a41b7800e06da1b1c00716950d7e0038ef086af001c5404355800e289a1a8c00718f90d360038a688697001c6a34343800e2c4a1a0c00714850cfe0038a56867b001c2cc4337800e2baa198c00719850cb60038cb88653001c6674325800e334218bc0071a310c560038cc48627001c6374311800e2aba182c00716a50c060038cf485ef001c67042f3800e2fe2173c00719310b7e0038a3085af001c54642c7800e322a14ec00715550a3e0038a708503001c54b4275800e2852135c0071805098e0038c2084bf001c6044253800e30a2127c00714f508c60038b9e845f001c5be422d800e2c92111c0071755082e0038bb2840f001c5ec4203800e2bc2100c00715fd07a60038ae483b3001c58141cf800e279a0d9c007157906c600389fe835b001c5de41a5800e31a20cfc00715b106760038c58831b001c6994187800e35220c2c0071a4905ee0038d4a82eb001c60a416d84360c8c622416b80b612520b3c28d22c502560cf8094825b1e3c982878c8187030c09f93d48247373c4ac41118bae44b401c40ff8dd61e3a078c0f1156a035455d40f181a2034c5bb40e587fe4d1a051c133000200641f8833d02ea0af41a594850756038c051830081b70c1416e82df1f41032e0038b14818f001c298851e8173001c297851e807302bc2978027007202ba049cf4f20de32ac822403781960392013c019057a530c06d80af0a4602bca51802703a2111c8b485d700320af40f585e90ec60004a6191bd0b761524118817b1e0203140498207018e02e401b80f481cb366c861875521e5032e38d874d1b361d6c86240c789a6112a049c00100320af405785e90462528c01381d103ae05ec8b491ef298614a405b93b1019d009e00c82bd03d602bc2f485d70ec600048b494c3237a16ec2a48231088e024c13e873103ea14042448529004d024e04980cb015e000400c82bd0bd208c4528858d0359024e06580af22d2175c223800100320af404981f50a0217a411881eb0ec6530c8de85bb0a922f5c67c8c8f19da338c66e8723090e19e486c40b9817228fc2c68a40812b02548374093815e528c04981d322d2175c00c82bd03d617a43b18001298646f42dd854929764ecc07880e50e82027c28880c681eb33b42c68cdc81cb528c00c82bd298605b42f48231088e1d8c1f580e529860d0c3e740f1815e006415e85e9000208c405c8a4681cb175c0f586e90a46048c0ec40cb8a5202ba063c00304461d4409c8f488173286c1988a6e812702bc22391690bae006415e81eb0bd21d8c00094c3237a16ec2a48bd703c2024c0d485650ac604d44658dba815f000412b82bf041d018645e817b018e018204ac7510005024e8b494c3294605b41b780c70bba1d8c0f581e1234e03d426f408b800e146c673407b800e3442029c0071e250096012800717d900d60038c09239a290a012c0071486285418b8a26802f001c66d8a4f0646317a000c0010766006415e8443002e0b2c22c94971356166c30480e3072a063200bc0010766442400c82bd002e17a42eb80350bfa08d402981a7288a1e2c3698529092a1a5c258943500f6481492a848d00d204d40128bb912b901ee4d580008047008c5e687211739008e38f87231745005e00380010766442400c82bd002e022c049849500461b4c35a809513564814146824f00f6006415e80b7015e05b40ce81da80f74c1c0d38053135617bc258809f0dbe0092011c0070126022c00b80010766006415e844303d61d8c14e8541294645a42d5828102da038c00f80b92776481414694790bda3724011824f05ce1074234807a81730fa439e81e128c61ba4037848c8127)) (q (ReplayFast.packedGroup 6 0x10e400485d710f6202c115833909c203845e185e900ca36cca4b818082af0c9c63140ff88aa045407f4143822a345c3538d02822b041c23a8cdc81cf039c35386a9181d041e08a8a530676041c03d412f8a4601ea090d42f19610456298807a820f14bc68a40ef8a46340a070cd0d0afa342a06fc9e114322b7a069c4e71459030650c8afb01a2307205ac0ef06dd023e08086cf01be3e62030c061018e31940294087886e4e4498e8637025d018606383b300020064a4282bd01c60e541cb405381960c94107827f05160a6c166404783763f247e58fcf03ae04ac7df4035820e32c2013c0d3053a05ec04e8187002e009c01a808f013a04cc0c3817b002e009c13f803500021afc2228369023a0d7447c82cb019a373c9f18047264a484408a8247089216f409082e3066a06ca01ac133006a01fc13f80530182018413582f3077e0bcc0298ad304d60d140fd825280c30cac03f40538f0e018405e40278a4a061a00bc1870a4a05ec04e818700a60fcc09983f1004e050c00b8dcf27c6021c35f84450dc623e416582a502160c32043c3f302660fc401383bb01c2021c12b83231b82067a00bc6bf07e604cc1ae82f105620acc2c9852b0a22005c05a813482870fcc09983f1004e0afc090405382f602740c3947500a5030609980c080a704cc1bb827f004e014c0a1813104ad050e09986e311f20d7411d9211061a3f24153856880a704cc08080c11f2500d60298034818328640608262828309fc090412f97d22dd2093c2c328ba0ae2092c60b1a0d041e3908106822719ec1eb875e820f1c8c69c40fb8da6025207cc5d5000d03560b4826e8183030419f80d9039d030606a80d1040101ce16c8073018103de32c92da813f027c1b740e79a021aac60c40df9432278a017c02f0a52003c057c36f0157165c04fc58f1a15021e12b844d042100be0178081013a0834295800f024d00bea5e802f013e0762017c00f06de021c055802f06ce1f5c4048721060d02ae007836f005e021c8998336813f003c043802f27ba0a3c0cb8336810f016c0f4800f05ae00bc549826c805f032c04f805b005e0b9ca5e833105360c5a017c0af01f210dc0438939025e0b2c01781ab035e037c1b0801e810f03e4057809d010e0d4419385250695021e22d805b03da1d8c2ec91470d8e041c32382f101ee039c04380ab043903e604f809d04360384292820c81d703ac19182c681c30bdc19181a4815f003c05783570b1e094a057c09d066602ba069c58f059902be007836f015e14942c7818c815f061404fc09f015e04bc04e821101870c9c0c340af813e02742f88b110419027e02d828b001e0dbc04e805b013e032c21589d70fae202405794bd018613b404e8133020210ac4eb87d301a610ac0f3821b27720cb40ce825f1b2a0662057d4bd013e095c04e800f06de032c21589d70fae202402d80af01870ca41b28306815f0dbc21589d70fae20243c3877d0e360c1c2c78314813f003c1b7809d043652f41af80cb07a6370204ec007041d016e003825c801f02bc29780af0346038404e8141014a07841dd80f9042e03ec0ad80c3285652dc224800f0a46016c3de85f10a2215cc04f8663026a049457c8a53022637042e58cfc8283085c0d185f1028103e6070809d296e102410b81a303b6526407c40e18a5202ba04ec0af042e50ac3de928b034636e42f8879f013a038412d814281c303ec01f80e0828736e410b94b708160ffc0d181db1d8a0bb43e7412b8aa20cf2092ccbf067628ea061d28b034602bca158217025613d409294b70812003c291805b0f7a36e40ab81db2932030c04e8143014a05bc0b6819102f206542c68bb104aa31520cacfa7096e14447d44191975e336451f8c53144a09542a88fa682db05b45d78a3f18a628941d4416d82da05e62c68a4119be034c577416d9f1212dc2888f8a82af068c057942b042e003c02d87bd1b7217c407d81570a5207841dd816f02da321c2c68c8882df32d42c68cb682db0d1429485230a2215cc04f8663026a336466b8a3f15da034c0fd4157842e068c2f8803f02831e7c04e40f9814a0272057cdb90f7a03e40578141297a04820a0d28b02ae050410841579b721ef407c80af01950506226842501f236e43de837708ce205c3ea832305be4e0413c41318646084207cc0f90346085c07d81da81f3085c09887bd251602740528db90239016e0d1805b01f104861638203065a0a6c13740f9842e049404e80f9297a0dc41e8411d836e0d041aa831d036104668df84950086077a089c42503ee1f5440b8485067605b2079c5d5087903be0b781c903823cda070c3f503c103262f482348173055c67840b59b060652054c213185902860c9820e812f05a418940759f1a072c7d84073873603445804069816a01a4355819080d30f046934049941e372c19f82750d560d32005c45903de01d403480970152004c352841703de07b40058c6d0172014428a80450092264c28894770a4631340398d5b24de0a0204bc06900ea07bc20281ed0226046404b805127be0114626807306dd01a6034811902820142039cdef1ab606f470b4069880a116423681ef00d2054c1d18af480d3004c35281eb01420324005807300d227ec12494e501dd032600986a500ea105c0f785af0b6a07c40f68459003e01444c985110a2a) (q (ReplayFast.packedGroup 6 0x4cc2a28033006a0ccc03b80858eb63e4a03bca19007b148c0e64033802a3e6c09b813b0bf617e47ea8f4f014a142c06b4023802a116468e914f0da6002c236840322a64a2400b813300ee018482a90350522008c2a28f9b027603c47a785351545008e82a8077206a0a440ee81e3201e00f47fe81351f35002e00b801508b234748a782f907e6011c0428437059608a404380910bd2166c369800b03b600cc5dc802301263ff2005c437059611642cd83f303a61e942b88ee128f211ec0058114810b0fcc0238017002a116468e914f0da6021400a81331e9e04ec065cf9b012f148c0804091826609a43a18003032e0ce40af408587e6011c00a8d1d229e008c19c80350f1614fc0428f52802f005422c8d1d229e04cc21c9305280a0a5c0b9891b00021b4ca4b8047002e018601183390069005e0998f4f0c2e486c29a84fd00f6418a00ac017002a0184045c187004b0ccc11e4017802a064400a83f30266005c012821108b2246c02940258266097400a80611356043c065836502f6099c11e4017802a01841b940158266097400b815701d6005401280d50405009600a813304ba055c00b80eb0646025c0cf40158172005c0998025002a097407581b702621bac099825d02ae0c14101819d021204a41808027088a1afc88e83eb06ee3a247e4401784ae04140998377017209740458091002e0d8c3b4836504ed024619d8187065e04cc12e911d1656024411e82cb02160d3a082c13306ee02e412e815704060764188833b065e0cd4227818715a606cc5f282cb004e0d0c6a7911d020a042e22286bf0215061609982cf04d202f468e83f308b20c0a00cc019057904860d78121037a06143918bb0830b0704a178723030907061978b82837b2e6419d832f196250bc5b84121835e0cd419c832b037a1c8c0908bf2837b0cac19a8185285e30120d8c4450ee64c920d7c023066a15520a0cbfd05dd005e099825d02ae050419d8016823b0fc402340b9823a14bc05c41ad86da060a05cc1ad0266003c08181ad023a50ac2ab80b8835b086c0d6837b19020ccc5f8418f831e06bc5f7832b172506be18c831f16fd06b610d8429074906ae08b8003063e057a00ac015030e0c9c0ce411d843606ac0308133023a028c1268103297a014a0d5c21b047a0c641084199806a0cec2aa40b98266040c3a1800301720cec0cbc73919a5046e08d833506720cac605411b82360ccc19d8b728237046c5da418d815a01342184185830a0cec19a8bca830b33a419c8bb0828b4f8c0c1412f828a04ba023c18d0073011c1f7803902ea329209fc175161100e601c8047032e1a5c0cc813f0356061406483ef0da605d469e872120dd06ae01c8047033203241f781d7260a0fa41dd802317be2b045d28bad0ba2511c0b48bce827f011c01c83ef032e066406486970da600d45ee813f20dd066601c8531008e00e411b816f04d104ae07b8a6e8183145ca1c4047831a011c01c85232685011e0238197031a1a5a023c047031a00e40ea8531015a0edc0018103032a15740bc9010815b0664834815b20b9011e0cb818d0d2e00e42919343034606bc0d681330376075c2ab8197031a1a5c01c8523268606ac00485e9015a0eec2ea8123018206642888047026e3e140958f9482970aec17840c18266048c7fb905d1f2e15440ad80c120d212bc92e850905e2052c2dd41af83ae00e40c685232686065c34b853114de03dc7fb905d0aa229920d6c1970f1d06ae6f78e49025639420d1d06702f241ca0ccc16302f2416a0cbc52f007106562ae9014831b14a401c41458ab6156481540ad807204440eb814524c900e60c6803907d2095a01cc039015a083c045c33500fd00e60c683e907ca001c1078039032a52f40458231041606cc116844f22aa081c197822f023a111422e8552811706341f4808b000e0cd41074195831a0fa4003816f0205063604e818d032301fc030832b0479063613f83f480f7131403d41858cfa01ea0bcc4c300f50216042807a82eb163403d416f8b0201ea0b6c4bf00f5058e25e807a82c312ec03d415d897201ea0adc4b700f50566264807a827f19fc03d40f78cf201ea039c39b00e50126352804881df1374077403d827e00f202fc05f01ed055e099803882ab159416240f981f236ba0a7c1eb029d051e31d8146828732c43858c0a826b0b6c0ae412fa1da40942b9855d020608841344115859610dc22c841c8107020c03d40df8d9e04cc0348f99143201ce0398c2681a7034c06f410783c6180c1b740ff82a2055405ac1db016903e607c85d504b903be15b8d6c81cf01ec17a906681c305840b18bf6819b0e14533409f826a01ea047c48700f7041c66e809f011e1d24070807b0192023c3698c932105023e04780e70f120334003805281cf039c3c5807a81cf039c077878c81cf033457c8d170486039c68a85e10a62294a073c06102e9023e097807b0f161e24681808f18ca306a047c2d901fe039c06680c7011d03fe066815915f10336097807b0a5e345403d80ff019a04540a186eb14a6504c367815681ff056c07f80cd260a04540a186eb14a6342ca09871f0d9e306c83a8379059252520adc1151a2d055e3698c9320e9033607f81150286055c6818d1708b24c1400481eb0b9a03343b0876b0e3e50c41508c10819b50140669305008a) (ReplayFast.packedGroup 6 0x50c36c853102e2079203ac5110a1e01d4157875b01bd01d613d830d01da024c03a908d216e42d41ad82dd0dde2fbc3858cb080eb028c054865900be01d412c886907223fa2054d0f91fce1d3c0a490fb071e21a481440a38fe61fd48cf885f0cea02348514093a1563f84870808d101e017a016c6070c16499c931802c811f43ac0b08f7e80eb196402f93791f8501a63458007000a18f431d8637217a432484a827b0cea1f9c42e8069055e01ec7b14069a1520234865850f0a2a038202cc387012500f68d48a1e801b178419d8cea800f001c03486390c6e0034002803d08724f7c051403d80d218dc0068e550d160024002863d0c7200f404780a2807b01a400680050c6e18e401e8457014500f6034800508da14c429180690c7218dc00680050c7a100421b803d00ea0164051c28d003901d600286370c72181c305873f003900f6080836f103605fc0808075007a1dc40694069801a001431b86390d121a2c3ca878f03ea10041ff801d024a0a340578059803606a415783ae801b18dc31c8007001a07d407987890d1214c420183ff0c761a2c02c80cf0fca00ca02cc689055e033c20183ff00b20c2a006c0070a4614c403480050c7a18dc31c86890f1e00341c38107025a03ac05180a90202373c9f18437028102a631e863b0c7203f440882450151028e05283d906dd0036344878f000e148c034868b000a18f431b8639001a00fc02280e301d6148c298863d0c7618e407e804901460d6c0788f3e801b1a243c780070a4614c42f580690d16001431e86370c72181c305863101c603ac06a8151029a02442848611059e1cfc00683c681ab001431e860703060604a0281fd053e00048f794972332036c15c408fa2e60892003c6370c721a24345800680d318dc31c86890d1601a4003c78d0f2a10ec0034069811e001431e86370d1203543c7848101aa148c344806881b71a24024868b280a0a7c005941681ab148c29880050c7a18ec31b86390d121a2c13e81f5046e03cc08080db01a903e627782e1184d036e20183ff0a4614c415780db184e03e437780cf2176016628a805881f313bc07c8309019d03ae3c784810cd1023e07586890d16001431d80d5055e061c2918d272096023c27780f920763f240ad82fb209a143c1868c7081f314440b2815b1f5903c603d902e81d71a24002863d0c6e18e4075868b0d1218e431d81870a6229bc078875b0147028c288861681e31d6c31c863d206a0abc344868b0c7218ec002906306b2061c29185311a4e18e40478ffd1a120f541e18ce9252a331a075ccb101c703e453c910f0f1d038686090a9212a19ac7ef40d181a23e0206fcf8100f6438a019c03300f605b482d40d59e8601ec82540d1a1c6058487740cb819605b403d90d681973dd40ad8f6a8147028c7b4815b1ee1028e0b6807b21a9001631b82b70196034400281391e95001606880cb01460ab431b850f000a0bfc17d90b0800b028c28882ad0a1e0c34002868b01aa031c0478a2281ab0354291853114410356107852703490346002868b00f6028c0658005055a0adc31e827b1e7e3d0433a87e71092017c2878f4c8197028c28882b71e521a2c03d80058146144431d80cb0c3a032c05182ad0c7a18ec31b905f205e40f416e80050a1e4182065c2b70c763d12051c0cb0c76028c82d40cb8c76028c15b8f450d1605b205cd0990cea43a2051c68b00f60ab415b863d0c6e182c13d80b91eaa3d747b680a30ce902e6345815a81471f9c424885d011a3dbc28a8f2b029237f41c6865d22ae3dca046c6ef0d3a0bf432c86d8805b019c0464007800e00b42a3409783260272049c199146902462fd82328113434c0b68f66810f058483640859efa43a40b090de80ef01dc7b6815b1ec901de03d816d21a101860a688ce809f065c6a1403d81c22b4a013c1631e8d009601e8f48804300840c38025041d00862f684470ed207ac01086eb004e45a4071821111f2191c044402192160844a3785ed088e07ac16982cb00b61d8c22c811503621c4402780bf1b6a008202cc3ff252d01567bd81791ed500f60bc8f44806b3dec0b18f7480673d1c0ad8f44805700ac7dc815b1f6d00ae0b181791f6900361ad812e80170054006800b07e600cc01580238046000a015c3db005614a40b3402b87e602f43a183e3242e0a343c483db02663c5c160802b01624a8c05688690cde07743a085230c321c543648035294e387408080de806b0fcc0998251014605149a44033802a00341f980bd0f1200cc77480028067005400683f3017a1e241ed800b0e6e00d401983f3002d00d60998269022e0c9c0cb403387e602f43c483db07c61b4c8e18465233202c4880837f057100360058015001a000c0198035019200f400b92cf004500f600a80c9017204cc1f780470da601847a7861702760eb47cd4035802a003400581ab030900ce2978014801b0054297800b04e600543a1828d24aa2e440649185001a1a641f7846900c2420a006c18f086e02e4099914f08da0184023904520de3d3c30b805900aa00348d540238e9a1d5482a401780061d546dd400b802a11640059153002e34748a781330da6008c0199101006a032c04b8084806b4a2401a833301a205d45824035a2a6286422c8d1d007900ce00a84591a3a453c369846d080e02f48a99289002e)))) (q (q (ReplayFast.packedGroup 6 0x15c0aa803680c701c40318697015a02ec01c8081093a1424007809103da104c2068a9500c901c605d803900c61a5c0ee949300de02b2035c07b20b9009e0ac802680cb01ac17580b68097022403d8f6e802f003c00b80b1014a007e02d8494801f01f400b80b10132031c04d801f00ca003c6cc856b03ba016c00a85090556012c04980cf02a60352007c093018e007c03280b10132006c0528071023a0aac39980e90b6a152c00a800f009603ec23184e5019d01c605880a503ba0e540f885630126142406a406581620fcc05e863103ba02140e3401f80ca16842a48561003e024c050808703ae02c400d84af00e20364395949725ad01c60eb8036803f003c052809300ca16cc2d885a1018e030406b80870ac2152c2da80c70182029404c801f03a2075c058850f0036016c00a84af0a221e3c038804b05a20c3c1538575018501c6722846306fe090416a81ac80cb07440eb80b10132006c05280930ae20e4c28480db003e05dc032807f00e1036e05880930a1207c406ac0910345026e03e8017016202b203ec015002e02c4002868f0cca017c15b80030eaa413200bc01701aa01ac037809b003601f40564017808e036c01f81dd014e037c2b5801701cb1994071c0150075037e05380df01c3005434b40df808e029c0c640db818e011405b40d986fa1dda06ac0d9018e0354023904c81b306d406380d50eba41a206ac04300de133c05b407d8ae6198c03e40c394b613d406186e481a7024c01d805f0279034601d805f098d032638085ff263602c401d40c58ad600da061c101018a442a016c2eb0929000601680008123024400040c18222000205fc0c9000102e6a1c800081670dac00040a9852a0002051c1650001028611a8000813f4c14000409d8442000204bcdcb0001024e2f48000811f17ac000408b8f120002043c5fd000102162fd8000810317e4000407f8baa000202ec5d30001016e291800080a70174000405180a2086479e4051839207147f6404b8a1e19c2022c5290001010626f809e80771a5c002868e8043115c88886a08003027400a8001026602843ca878d0876061c19c93df00fd000609980a10f2a1e340298133004200ec3c4805b0002053a010c7890f0e061c09980410ee60c9c01040418f1202040998041087217743c18045026601042ee843922d2140477e4045a946016c0008380808304cc3c487870082030c010404180761b0c3c48787030e1d8c19c832703d6084403f87fb231e045423f804106a602fa020c49304c2007a01dc7890f0e022a016c44528aa460c15d870d09ad006e01681a900760fac00d8d6f014a010405e85fb00121a844d5940d02fa060c02587fc8083011401d802d003602941f581a90a5e02140048051009617ec020907280a300b40d4852300760fac08c80ac809714242b389551f6501160168087022200ec00d80a507d635bc04c85230bde06a406085732962145c6b385110a5e019406b80450f1d01060168179007606a429183eb02320102022c01f23660d242058a9f220d01063ae904a807700b42918087035200ec1f294a703424b040f0852f007e524c0918a49096201b46e3848d0dae099491480e50f9d00ee0168523010e06a402081e11ade2a8ca4985d7022200ec21c858a808300b404381a907d2011c0ed852f010a148c8df809f0a1212bc29780090a4646fc08887a50bde01042ea943901ae012c0228051012215240a5808d8236286c0c48a6e80831b4c3c7804101bd021e298802d818e00b2042c69707d60014034407582b201ec86e406980be02cc347406787d6011a02fc697000a458a020c1211469001e5378a5d0d4e07cc0038a1b02021b3c06c831b14ca28ac2e38a37281a0fbc6d98a3d1f620f34502400794de297411388790f5229940208a3728e2001c51583211409010638f81f302d215f453382a9147a010402f8a050e6e044a02fc45707d206a40cd8d6f03c200fc8d94059a04e157487840158a6614bc107801506de14ac055403ba94e0002016c015041d001e21a83ed221e08e453c818b284100160038005017a01a434580070c7a18ec31b863904f600b486f90f7214200ec9c787e7109201647f285110a2a021487490f5055e4d5c8594059a1be09ec02c808521d20abc859865f1bf9016613d850f21ea017c85982af00f63df2016c0a30d12001c03486370c721a2c31d863d000a01d401680871ea500b601680a30d12001c03480970a6218dc31c877b0d1618ec31e800500ea09ec1579049207219d433587e721de21240a4838f204e342402c402d81461a240038069012e148c34586390c6e18ec31e800500ea09ec0338d2709de02e43f3884910ba00b428a808f055e05947d5808d1f79023e34580070d1218e431b863b0c7a00140348075012e148c05180671a4e13bc13d80b90fce212401680a905ba145442e80d1011e0d6c049906c815342647d28161015102e605c867502c23f6c7d280a982ca3d62033c0070c7a028c13d86ef00ce1fcc8cf86751fb61454851406781461a240038069012e148c34586390c6e18ec31e800500ea1bbc0168515011e428c0b280fd01f23ef2016c0070c7a1a2c13d8fe31fb6058433a8f2d0fce0abc8ec8fdd00ce070c0168fe88147001c03486390c761d6c8714093800a18dc31c86890d3a1bbc32b81871962) (q (ReplayFast.packedGroup 5 0x11c05e808b002a50343698faf25322fa4010401b800e00240638047017a022c00c801500e610dc9a486a1019200c43a180368023002c0038009008e049430380b108ae066c01080290dca3892004c01100120fa4a0689ab03c601840f040098012001c3a140098012001c00d8045018e00f400580cc8037016c008801b03b601148df401b80361444922401b8022016c00380450059004600480070082006c0408085008a142428880651b7a0044119924503c203fc4348079004206e200dc045017a004600a8009018e0fa4005812b000e173c06690db00f63de2004c015003600241f480210cce01b2004c011003a0fcc02d8045018e005401c80570011007600a80450d2d006e00a804500bd004626880e4801300240058a6e800f001c00a80450d2e0fcc06985b50b42034402f803900a6016c174801b0146004200dc007002a0114069869707e6168405c805b004600ec05f91c300be006c06393490016012400e4007808a001c0268017093a02b2026c05b09b24d0a023c3f3008d001e03a805b00ba0fa4003809f016601340e984cb0ae5001e00a8077018e29bc02e83ef07e601d43f1805b017e01f44ee8007140501f633d86d3146a426c1498f7680eb01dc02e80bf07d20fcc1f7801500e901de02e83e9001501d636980c700824aac5378a35140a19ec1ba405d80fa01d402e8077017101d60f181e1034e01f40bb81f100a60114a648075002501f60f081e3017e016c3698045237e0314020407780b6078c0f081a702ee07c4029804500eb5324020808523510136026828d093501c65848d3d1a76178468f4027804e3d240b69068806700cc7e5406d808a00ea035c0c702050196032815900f63b22032cd7302f235aa031c57d0b0a0dbc531800713c9015e0a3810680ab016c142404b80b621a48df80b4807b00f47b981631ef100f60b6815921c9003e036930a8013032c00480770dde003a01cc661007500ce7e6815d1f9d004e03a8054801f012c0ad80888013005401180af1b0602b40048d83002500266c18015093a00240078099096617fc3b9849d001e0edc04a4023807619945098022804b2f048e94023804603bc0194023807617fc3b9863722c6008a009c01300d60092009c1590049002606386970072284c0208509010a0204352801300c600243b986b70d86037404a40098f1e015c34b80391426018c352801300820214004808b086e1a842ff940f2556002c01e80b503c20fbc23493f3140a0b9414140638d9e022c046405786de00e434b80571e92072403594111fed015e1b780390d2e031c09580831426009201cc0c70d2e018c03880bb0072) (ReplayFast.packedGroup 4 0x127a00bc0450155004e063804502ea2992007c04502dd002e0038ce28013031c00380c0800b031c00b8a6e8007000c00280c70036004c80d81bb0176002400582ab037602ec13d80e70a1e01bc6879073209240e483f811f1f3d00260dd8005018e006c0098009007e11ac0734009803a406a002c0c70026406c0028003037602ec15b801c8007004c001836e800b004c004836f0026031c00480bb056e001415a803f08d63bd40078015003602f482c906720da41247ec9039223e01a465d83330b85007682c81bf2001002e00582b10175006e0098043003d004e00d801d002600d40ac816d21cd004e0258012803b006c00980550e95006e00d849d019600748ef8050803b006c00a80c72036156c06880190205006e00a80c7203603947ba81c501a20064081805f00b10066003836e802f30ec1978cf88023367c956400b83aa000a004c1d100070114004849d002e36f41db800b018e01bc90980070206000c0ca801501ee013a005c0670769002600a800900be031c00385730496040a004c05b02d602b2003c009008e002c00380c7017a0b3c0458019002a016c031400b80b6004400380c70032040421b86a1001500460038009018e011c05e82cf0022029c0b74011800e00240638047017a0b3c0b780090162004400d800b0012))) (q (ReplayFast.packedGroup 3 0x2a404e808b0022000400a4011800e038407194bb07da08e42378011007900560038027008200dc00a401b8026011407a4013803601140f981750025006e0158763003a0f241ea801f0046006c0868030803b113c01c801f003900ae227836f07be00e410f4015805600d40194001895e01fc3b191a90001001600a80048027005403880128023031c0084025818e0092000c08f0001010606384f0801b0034009403f8106004a01ec015024d00ee1518012807337040094037818e4d3201ac137002500c600a8cd2805b00546744029802a2daa011c015196100861998012803f0cec009401d802a349a00dc013002a) (q (ReplayFast.packedGroup 2 0xc0008b550002007c0144003802e0062000c0450002002405740018002011409f4001800201140018005003e00846064001808a016c0008013000602ac0ba836f001600340164003800e02ba000c0450036027414280450036001c1b7803f011607cc10480011ea6001c10480250005000604b803b0d86) (ReplayFast.packedGroup 0 0xc01780008007000c007806a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34506 : (runProg 6 (evenMask 217) (s34506,get4 s34506 0) p34506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z4795,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5445,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2491 49),Z6198,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z158,Z3881,(R (R Z7486 u16 16) u80 80),Z158⟩,⟨Z992,Z4961,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5583 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,Z6388,Z2651,Z2651⟩⟩,⟨⟨Z297,(R (R Z4250 u63 63) u127 127),Z297,Z297⟩,⟨Z1160,(R (R Z5164 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u104 Z1966 104),Z5759,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2877,Z6662,Z2877,Z2877⟩⟩,⟨⟨(R Z509 u106 106),Z4476,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1354,Z5325,Z1354,Z1354⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6020,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3208,(R Z6882 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7323,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4817,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),Z6244,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z179,(R Z4024 u106 106),(R Z7560 u64 64),Z179⟩,⟨(R u24 Z1008 24),(R Z5037 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1788 u39 39),(R Z5634 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4298,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1208 24),Z5197,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5806 u63 63) u127 127),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z2959 60),(R Z6708 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z544,(R (R Z4550 u63 63) u127 127),Z544,Z544⟩,⟨Z1391,Z5348,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6060,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z6948,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R (R Z7418 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z924,(R Z4852 u106 106),Z924,Z924⟩,⟨(R u93 Z1533 93),Z5515,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4094 u106 106),(R Z7704 u64 64),(R u1 Z195 1)⟩,⟨(R Z1040 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,(R (R Z5671 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2776,Z6528,Z2776,Z2776⟩⟩,⟨⟨(R u104 Z383 104),Z4350,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1224 24),(R (R Z5234 u63 63) u127 127),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u104 Z2074 104),(R (R Z5856 u63 63) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6780 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4671 u63 63) u106 106) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1416,Z5380,Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z6106,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3378,(R (R Z7053 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R Z7449 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z968,(R Z4885 u106 106),Z968,Z968⟩,⟨(R u93 Z1593 93),Z5547,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4154,(R Z7765 u64 64),Z276⟩,⟨Z1114,(R Z5120 u106 106),Z1114,Z1114⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨Z2820,Z6578,Z2820,Z2820⟩⟩,⟨⟨Z471,Z4402,Z471,Z471⟩,⟨Z1328,(R (R Z5284 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2229,Z5976,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6817 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4755,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1440,Z5418,Z1440,Z1440⟩,⟨Z2382,Z6154,Z2382,Z2382⟩,⟨Z3462,(R Z7136 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7284,(R u1 Z18 1)⟩,⟨Z724,Z4800,Z724,Z724⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6214,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z163,Z3988,Z7495,Z163⟩,⟨(R u24 Z996 24),(R Z4972 u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,(R Z5601 u106 106),Z1734,Z1734⟩,⟨Z2667,(R Z6398 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z308,Z4262,Z308,Z308⟩,⟨(R Z1195 u88 88),(R (R (R Z5177 u63 63) u106 106) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5772 u106 106),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2893,(R Z6670 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z518,Z4498,Z518,Z518⟩,⟨Z1358,Z5330,Z1358,Z1358⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6028 u64 64),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3306,Z6907,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7394 u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4822,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5489 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6258,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z183,(R (R Z4046 u63 63) u127 127),(R Z7587 u64 64),Z183⟩,⟨Z1019,Z5047,Z1019,Z1019⟩,⟨(R u103 Z1798 103),(R (R Z5642 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2749,(R Z6446 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z343,(R (R Z4310 u63 63) u127 127),Z343,Z343⟩,⟨(R u24 Z1212 24),(R (R Z5207 u63 63) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5816 u63 63) u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2990,(R (R Z6733 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z548,(R (R Z4587 u63 63) u127 127),Z548,Z548⟩,⟨Z1396,Z5357,Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z6962,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z930,Z4859,Z930,Z930⟩,⟨Z1553,(R Z5525 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4118 u63 63) u127 127),(R Z7726 u64 64),(R u65 Z232 65)⟩,⟨Z1065,Z5092,Z1065,Z1065⟩,⟨(R u44 Z1838 44),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2781,Z6546,Z2781,Z2781⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨(R u93 Z1281 93),(R Z5251 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3051 u127 127),(R (R Z6787 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4706 u63 63) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u60 Z1420 60),(R Z5398 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),Z6114,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3395,(R (R Z7071 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7455 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z972,Z4894,Z972,Z972⟩,⟨Z1639,Z5554,Z1639,Z1639⟩,⟨(R u113 Z2612 113),Z6352,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,(R (R Z4186 u63 63) u127 127),(R Z7790 u64 64),Z284⟩,⟨Z1139,(R (R Z5126 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5734 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2835 u127 127),Z6586,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨Z1336,(R (R Z5306 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2234,Z5988,Z2234,Z2234⟩,⟨Z3158,Z6845,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4767 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1445,(R Z5424 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2409 109),Z6162,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R Z7172 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7297 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z4806 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5466 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6222,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,Z3996,Z7517,Z167⟩,⟨(R u24 Z1000 24),Z4997,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1757,(R Z5610 u106 106),Z1757,Z1757⟩,⟨(R Z2676 u124 124),Z6412,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,Z4274,Z328,Z328⟩,⟨(R Z1199 u88 88),Z5183,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5782 u63 63) u127 127),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z534,Z4514,Z534,Z534⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6038,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6933 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R (R Z7405 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z905,Z4833,Z905,Z905⟩,⟨(R u29 Z1509 29),Z5494,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z6278,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z4060,Z7623,Z187⟩,⟨Z1029,Z5069,Z1029,Z1029⟩,⟨(R u103 Z1809 103),(R (R Z5649 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2757,Z6498,Z2757,Z2757⟩⟩,⟨⟨Z347,Z4322,Z347,Z347⟩,⟨(R u24 Z1216 24),(R Z5215 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6750,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z557,Z4604,Z557,Z557⟩,⟨Z1408,(R Z5366 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z6987,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3800,(R (R Z7439 u16 16) u80 80),Z87⟩,⟨Z934,Z4864,Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,Z4130,Z7736,Z261⟩,⟨(R u93 Z1082 93),Z5098,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1850 104),(R (R Z5701 u63 63) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2785,Z6554,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z5262,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),Z5954,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z6791 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z593,(R (R Z4718 u63 63) u127 127),Z593,Z593⟩,⟨Z1424,Z5403,Z1424,Z1424⟩,⟨(R u45 Z2339 45),Z6128,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,(R (R Z7077 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R (R Z7477 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z983,Z4916,Z983,Z983⟩,⟨(R Z1655 u80 80),(R Z5568 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),Z6364,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z4202,(R Z7796 u64 64),Z289⟩,⟨(R Z1144 u88 88),Z5143,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z5742 u63 63) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u24 Z2847 24),Z6594,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z491,Z4432,Z491,Z491⟩,⟨Z1344,Z5314,Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z5996,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3183,Z6853,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4783 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1453,(R (R Z5430 u63 63) u127 127),Z1453,Z1453⟩,⟨(R u109 Z2421 109),Z6178,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R (R Z7189 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R (R Z7305 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4811,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5471,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z4010,(R Z7538 u64 64),Z175⟩,⟨Z1004,Z5017,Z1004,Z1004⟩,⟨(R Z1762 u106 106),Z5620,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2680 u124 124),Z6428,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z332,(R Z4286 u106 106),Z332,Z332⟩,⟨(R u24 Z1204 24),(R (R Z5192 u63 63) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2019 103),(R Z5797 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨Z539,Z4534,Z539,Z539⟩,⟨Z1383,Z5341,Z1383,Z1383⟩,⟨(R u44 Z2264 44),Z6046,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3317,(R (R Z6941 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z920,Z4838,Z920,Z920⟩,⟨(R u93 Z1529 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6288,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z191,Z4074,Z7691,Z191⟩,⟨(R Z1036 u88 88),Z5078,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨Z2770,Z6518,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z359 24),Z4334,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1220 24),Z5223,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u104 Z2069 104),(R Z5848 u106 106),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 Z3009 60),Z6766,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z564,(R Z4654 u106 106),Z564,Z564⟩,⟨Z1412,(R Z5375 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z958,Z4872,Z958,Z958⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z4138,Z7756,Z267⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨(R u104 Z1857 104),(R Z5710 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2810 u39 39),Z6562,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,Z4388,Z455,Z455⟩,⟨Z1321,Z5275,Z1321,Z1321⟩,⟨(R u44 Z2197 44),Z5966,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3067 60),(R Z6805 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4741,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5410,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2363 109),Z6136,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z988,(R Z4945 u106 106),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5576 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2645 60),Z6380,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z293,(R Z4226 u106 106),(R Z7850 u64 64),Z293⟩,⟨Z1148,(R (R Z5156 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u104 Z1961 104),(R (R Z5749 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2869 104),Z6654,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z502,Z4454,Z502,Z502⟩,⟨Z1349,(R Z5320 u106 106),Z1349,Z1349⟩,⟨(R u44 Z2243 44),Z6012,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3198,Z6872,Z3198,Z3198⟩⟩,⟨⟨(R Z695 u16 16),Z4789,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1464 u124 124),Z5438,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u104 Z2469 104),Z6190,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3506,(R (R Z7197 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z7210,(R u1 Z4 1)⟩,⟨(R Z720 u80 80),Z4797,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z6200,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z159,Z3976,(R (R (R Z7487 u16 16) u64 64) u80 80),Z159⟩,⟨Z993,Z4964,Z993,Z993⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,Z6390,Z2660,Z2660⟩⟩,⟨⟨Z298,Z4254,Z298,Z298⟩,⟨Z1167,(R Z5173 u106 106),Z1167,Z1167⟩,⟨Z1968,(R (R Z5760 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u104 Z2878 104),Z6664,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z510 u106 106),Z4478,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1355,(R (R Z5326 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u44 Z2251 44),Z6022,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3209,(R (R Z6886 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7331 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5477,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z4030,(R Z7563 u64 64),Z180⟩,⟨Z1009,(R Z5038 u106 106),Z1009,Z1009⟩,⟨Z1789,(R Z5636 u106 106),Z1789,Z1789⟩,⟨Z2731,Z6438,Z2731,Z2731⟩⟩,⟨⟨Z340,Z4300,Z340,Z340⟩,⟨(R u24 Z1209 24),Z5198,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5809,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z2962 60),(R Z6710 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z545,(R Z4562 u106 106),Z545,Z545⟩,⟨Z1393,Z5350,Z1393,Z1393⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,Z6956,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R (R Z7419 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z926,Z4854,Z926,Z926⟩,⟨(R u93 Z1534 93),Z5516,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,Z7720,(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),Z5088,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1832 44),Z5675,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2778,(R Z6532 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u104 Z386 104),Z4354,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1226 24),(R Z5240 u106 106),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u104 Z2075 104),(R (R Z5859 u63 63) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6782 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z573,(R (R (R Z4672 u63 63) u106 106) u127 127),Z573,Z573⟩,⟨(R u60 Z1417 60),(R (R Z5381 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2332 45),Z6108,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3382,(R Z7067 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R (R Z7450 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z969,(R Z4887 u106 106),Z969,Z969⟩,⟨(R Z1604 u127 127),(R (R Z5550 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2603 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R Z4162 u106 106),(R Z7767 u64 64),Z281⟩,⟨Z1127,Z5121,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5724 u63 63) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2823 103),Z6580,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z472,Z4404,Z472,Z472⟩,⟨Z1330,(R Z5292 u106 106),Z1330,Z1330⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4758,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1441,Z5420,Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6156,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R Z7144 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7291 u64 64),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),Z4802,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),Z5460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6216,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,Z3990,Z7498,Z164⟩,⟨Z997,Z4974,Z997,Z997⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨Z2670,Z6406,Z2670,Z2670⟩⟩,⟨⟨Z321,Z4265,Z321,Z321⟩,⟨(R Z1196 u88 88),Z5178,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u49 Z2895 49),Z6674,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z519,Z4506,Z519,Z519⟩,⟨Z1359,Z5331,Z1359,Z1359⟩,⟨(R u44 Z2255 44),Z6030,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3310,Z6908,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7395,(R u1 Z37 1)⟩,⟨Z883,(R (R Z4825 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1506 29),(R Z5490 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z6260,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z4050,(R Z7596 u64 64),Z184⟩,⟨Z1023,(R (R Z5050 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1799,Z5645,Z1799,Z1799⟩,⟨Z2750,(R Z6448 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),Z4314,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1213 24),Z5208,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5838 u106 106),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6739,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z551,(R (R Z4588 u63 63) u127 127),Z551,Z551⟩,⟨Z1402,Z5358,Z1402,Z1402⟩,⟨(R u109 Z2319 109),Z6078,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z6970 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R (R Z7434 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z931,(R Z4861 u106 106),Z931,Z931⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R Z6312 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z244,(R (R Z4120 u63 63) u127 127),(R Z7729 u64 64),Z244⟩,⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1845 104),Z5693,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2782,Z6548,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4366 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5253,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),(R (R Z6788 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4707 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1421,(R Z5399 u106 106),Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,(R (R Z7072 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R (R Z7459 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z979,(R (R Z4897 u63 63) u127 127),Z979,Z979⟩,⟨Z1645,Z5555,Z1645,Z1645⟩,⟨(R u113 Z2613 113),Z6358,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z4190,(R Z7793 u64 64),Z285⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5736 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2840,Z6588,Z2840,Z2840⟩⟩,⟨⟨Z483,(R (R Z4418 u63 63) u127 127),Z483,Z483⟩,⟨Z1337,(R (R Z5309 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R Z3179 u64 64),(R Z6847 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4768,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1447,Z5425,Z1447,Z1447⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6164,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3491,(R (R Z7173 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7298 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z767,Z4807,Z767,Z767⟩,⟨(R u93 Z1494 93),Z5467,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6224,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3998,Z7519,Z172⟩,⟨(R u24 Z1001 24),Z5007,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1759 u106 106),Z5615,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2677,Z6414,Z2677,Z2677⟩⟩,⟨⟨Z329,Z4276,Z329,Z329⟩,⟨Z1200,Z5185,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5784,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2933 113),Z6690,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z535,Z4516,Z535,Z535⟩,⟨Z1370,Z5336,Z1370,Z1370⟩,⟨(R u44 Z2260 44),(R (R Z6042 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3314 u127 127),(R (R Z6935 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R (R Z7406 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z906,Z4834,Z906,Z906⟩,⟨(R u29 Z1510 29),Z5495,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),Z6280,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z188,Z4062,(R Z7626 u64 64),Z188⟩,⟨Z1030,(R (R Z5072 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1815,(R (R Z5652 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2762,Z6500,Z2762,Z2762⟩⟩,⟨⟨Z353,Z4326,Z353,Z353⟩,⟨(R u24 Z1217 24),Z5216,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5843 u106 106),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R Z2997 u106 106),Z6751,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z559,Z4606,Z559,Z559⟩,⟨Z1409,Z5368,Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z6989,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R (R Z7440 u16 16) u80 80),Z88⟩,⟨Z936,(R (R Z4867 u63 63) u127 127),Z936,Z936⟩,⟨(R u29 Z1565 29),Z5532,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z262,Z4132,Z7737,Z262⟩,⟨(R u93 Z1083 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1851 104),(R (R Z5704 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2786,Z6556,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z446 65),Z4382,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z5263,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),Z5956,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3061 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,(R (R Z4730 u63 63) u127 127),Z594,Z594⟩,⟨Z1425,Z5404,Z1425,Z1425⟩,⟨(R u109 Z2357 109),Z6130,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,(R (R Z7078 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z984,(R (R Z4920 u63 63) u127 127),Z984,Z984⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5571 u63 63) u106 106) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4206,Z7840,Z290⟩,⟨(R Z1145 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1948 u40 40),Z5743,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u24 Z2853 24),Z6596,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z496,Z4434,Z496,Z496⟩,⟨Z1345,Z5316,Z1345,Z1345⟩,⟨(R Z2239 u108 108),Z6006,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3195,Z6854,Z3195,Z3195⟩⟩,⟨⟨Z671,Z4784,Z671,Z671⟩,⟨Z1456,Z5432,Z1456,Z1456⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6180,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3500,(R (R Z7191 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4812 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z4012,Z7554,Z176⟩,⟨Z1005,(R (R Z5020 u63 63) u127 127),Z1005,Z1005⟩,⟨(R Z1763 u106 106),Z5621,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z333 103),(R Z4288 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1205 24),Z5193,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2021 103),(R Z5798 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,(R Z6698 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z541,Z4536,Z541,Z541⟩,⟨Z1388,Z5342,Z1388,Z1388⟩,⟨(R u45 Z2303 45),Z6050,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,(R (R Z6943 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z7412 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z921,Z4839,Z921,Z921⟩,⟨(R u93 Z1530 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R Z6292 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z192,Z4078,Z7693,Z192⟩,⟨(R Z1037 u88 88),Z5079,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5659,Z1822,Z1822⟩,⟨Z2773,Z6520,Z2773,Z2773⟩⟩,⟨⟨(R u24 Z365 24),Z4336,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1221 24),(R Z5228 u106 106),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u104 Z2071 104),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3041,Z6770,Z3041,Z3041⟩⟩,⟨⟨Z565,(R Z4656 u106 106),Z565,Z565⟩,⟨Z1413,Z5376,Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z6096,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R (R Z7444 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z959,Z4874,Z959,Z959⟩,⟨(R u93 Z1582 93),Z5538,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z268,Z4142,Z7757,Z268⟩,⟨(R u24 Z1107 24),Z5111,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1860,Z5712,Z1860,Z1860⟩,⟨(R u103 Z2816 103),Z6564,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z459,(R Z4394 u106 106),Z459,Z459⟩,⟨Z1322,(R (R Z5276 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u44 Z2198 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6807,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4744 u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1430,(R (R Z5411 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u109 Z2364 109),Z6146,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,(R Z7094 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R (R Z7483 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z989,Z4947,Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5577,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2646 60),Z6382,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z294,Z4230,(R Z7851 u64 64),Z294⟩,⟨(R u24 Z1154 24),(R Z5158 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1962 104),(R (R Z5752 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2871,Z6656,Z2871,Z2871⟩⟩,⟨⟨Z506,Z4462,Z506,Z506⟩,⟨Z1350,Z5321,Z1350,Z1350⟩,⟨(R u44 Z2244 44),Z6014,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3205,(R Z6873 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z696,(R Z4792 u106 106),Z696,Z696⟩,⟨(R u29 Z1473 29),Z5439,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 Z2475 104),Z6192,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3517,(R (R Z7198 u16 16) u80 80),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z7243,(R u1 Z8 1)⟩,⟨(R Z721 u80 80),(R (R Z4798 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5457 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z160,Z3980,(R (R (R Z7488 u16 16) u64 64) u80 80),Z160⟩,⟨(R u24 Z994 24),(R (R Z4965 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨Z2661,Z6392,Z2661,Z2661⟩⟩,⟨⟨Z299,Z4256,Z299,Z299⟩,⟨Z1186,(R Z5174 u106 106),Z1186,Z1186⟩,⟨Z1969,(R Z5768 u106 106),Z1969,Z1969⟩,⟨(R u104 Z2880 104),Z6666,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z511 u106 106),Z4490,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1356,Z5327,Z1356,Z1356⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6024,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3304,(R (R Z6902 u16 16) u80 80),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7367,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4820,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5479,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),Z6254,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z4034,(R Z7565 u64 64),Z181⟩,⟨Z1017,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1017,Z1017⟩,⟨(R Z1791 u39 39),(R (R (R Z5637 u63 63) u106 106) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,Z6440,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z4306,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1210 24),Z5203,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5810 u63 63) u127 127),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2965,(R Z6712 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z546,Z4576,Z546,Z546⟩,⟨Z1394,(R (R Z5351 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,(R Z6958 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R (R Z7420 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,Z4855,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5517,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4106,Z7721,(R u65 Z226 65)⟩,⟨Z1042,Z5089,Z1042,Z1042⟩,⟨(R u44 Z1833 44),(R Z5688 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2779,Z6534,Z2779,Z2779⟩⟩,⟨⟨(R u104 Z392 104),Z4356,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u29 Z1255 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2076 104),(R (R Z5862 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3049 u124 124),(R (R Z6783 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4690 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1418,Z5385,Z1418,Z1418⟩,⟨(R u45 Z2333 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3384,(R (R Z7068 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R (R Z7451 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z970,(R (R (R Z4888 u63 63) u106 106) u127 127),Z970,Z970⟩,⟨Z1606,(R Z5552 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z4170,Z7785,Z282⟩,⟨Z1128,Z5122,Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R Z5732 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2829 103),Z6582,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z475,Z4406,Z475,Z475⟩,⟨Z1333,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1333,Z1333⟩,⟨Z2231,Z5980,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6843,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,(R Z4761 u106 106),Z618,Z618⟩,⟨Z1442,Z5421,Z1442,Z1442⟩,⟨(R u45 Z2386 45),Z6158,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,(R Z7166 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z7294 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4803,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6218,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z165,Z3992,(R Z7500 u64 64),Z165⟩,⟨Z998,Z4986,Z998,Z998⟩,⟨Z1736,Z5606,Z1736,Z1736⟩,⟨Z2673,Z6408,Z2673,Z2673⟩⟩,⟨⟨(R Z323 u39 39),Z4266,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),Z5179,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5778 u63 63) u127 127),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2921 113),Z6676,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,(R (R Z4510 u63 63) u127 127),Z525,Z525⟩,⟨Z1360,(R Z5333 u106 106),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6034,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6912,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R (R Z7398 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z894,Z4829,Z894,Z894⟩,⟨(R u29 Z1507 29),(R Z5492 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z6270,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z4054,Z7620,Z185⟩,⟨Z1024,Z5067,Z1024,Z1024⟩,⟨Z1800,(R (R Z5646 u63 63) u127 127),Z1800,Z1800⟩,⟨Z2754,Z6494,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),Z4316,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1214 24),Z5211,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5839 u106 106),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R Z2994 u124 124),(R Z6747 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z555,(R Z4594 u106 106),Z555,Z555⟩,⟨Z1406,(R (R Z5362 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6080,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R (R Z7435 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z932,Z4862,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4126,Z7730,Z247⟩,⟨(R u93 Z1076 93),(R Z5095 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R (R Z5697 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2783,Z6550,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),(R (R Z5871 u63 63) u127 127),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z6789 u16 16) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4708 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u60 Z1422 60),(R Z5401 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R (R Z7073 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z980,Z4899,Z980,Z980⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5566 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z6360,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z287,Z4194,Z7794,Z287⟩,⟨(R Z1142 u88 88),Z5138,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1924,Z1924⟩,⟨Z2841,Z6590,Z2841,Z2841⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1341,(R (R Z5312 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z5992,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3181 u64 64),Z6851,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4774,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1450,Z5426,Z1450,Z1450⟩,⟨(R u109 Z2412 109),Z6170,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R Z7187 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R Z7301 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4808,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z5468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6226,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z173,Z4002,(R Z7521 u64 64),Z173⟩,⟨(R u24 Z1002 24),Z5015,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1760 u106 106),(R (R Z5616 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2678 u124 124),Z6416,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4278,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1202 24),(R (R Z5186 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5785 u63 63) u127 127),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4518,Z536,Z536⟩,⟨Z1380,Z5338,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6043 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z6936 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R (R Z7408 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z907,Z4836,Z907,Z907⟩,⟨(R u93 Z1527 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6282,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z4066,(R Z7629 u64 64),Z189⟩,⟨Z1031,Z5073,Z1031,Z1031⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨Z354,Z4332,Z354,Z354⟩,⟨(R u24 Z1218 24),Z5217,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 Z2067 104),(R Z5845 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6763 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z560,Z4614,Z560,Z560⟩,⟨Z1410,Z5369,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z6090,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,Z6992,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R (R Z7441 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z941,(R Z4869 u106 106),Z941,Z941⟩,⟨(R u29 Z1567 29),(R Z5535 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z263,Z4134,Z7738,Z263⟩,⟨(R u93 Z1088 93),Z5105,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R (R Z5707 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2787,Z6558,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R (R Z5267 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2156,Z5958,Z2156,Z2156⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6797,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z599,Z4735,Z599,Z599⟩,⟨(R u60 Z1426 60),(R (R Z5407 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2358 109),Z6132,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R (R Z7079 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R (R Z7480 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z985,(R Z4930 u106 106),Z985,Z985⟩,⟨(R (R Z1657 u80 80) u88 88),Z5572,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2626,Z6368,Z2626,Z2626⟩⟩,⟨⟨Z291,Z4214,(R Z7845 u64 64),Z291⟩,⟨Z1146,Z5148,Z1146,Z1146⟩,⟨(R u104 Z1954 104),Z5745,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2867,(R Z6598 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z497,(R Z4442 u106 106),Z497,Z497⟩,⟨Z1347,Z5317,Z1347,Z1347⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,(R Z6855 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z692 u16 16),Z4785,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1461 u124 124),Z5434,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩,⟨Z3501,(R (R Z7192 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z7311,(R u65 Z28 65)⟩,⟨Z776,Z4815,Z776,Z776⟩,⟨(R u93 Z1499 93),(R Z5474 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6238,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z177,Z4014,(R Z7556 u64 64),Z177⟩,⟨(R u24 Z1006 24),Z5024,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u24 Z1206 24),Z5195,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2022 103),(R Z5800 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2952,Z6704,Z2952,Z2952⟩⟩,⟨⟨Z542,Z4538,Z542,Z542⟩,⟨Z1389,(R Z5345 u106 106),Z1389,Z1389⟩,⟨(R u45 Z2304 45),Z6052,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3319,(R (R Z6944 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z7413 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z922,(R (R Z4848 u63 63) u127 127),Z922,Z922⟩,⟨(R u93 Z1531 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z193,Z4084,(R Z7696 u64 64),Z193⟩,⟨(R Z1038 u88 88),Z5083,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z1826 44),(R (R Z5662 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2774,Z6522,Z2774,Z2774⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4341 u106 106),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1222 24),Z5229,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 Z2072 104),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3045,(R Z6778 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z567,(R Z4666 u106 106),Z567,Z567⟩,⟨Z1414,Z5377,Z1414,Z1414⟩,⟨Z2329,(R Z6098 u64 64),Z2329,Z2329⟩,⟨Z3373,(R Z7033 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R (R Z7447 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z960,(R (R Z4875 u63 63) u127 127),Z960,Z960⟩,⟨(R u93 Z1590 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z4146,(R Z7758 u64 64),Z270⟩,⟨(R u24 Z1108 24),(R (R Z5114 u63 63) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1863 104),(R (R Z5716 u63 63) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2817,(R Z6566 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z460,(R Z4396 u106 106),Z460,Z460⟩,⟨Z1323,(R Z5278 u106 106),Z1323,Z1323⟩,⟨(R u44 Z2199 44),(R (R Z5972 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6809,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4752,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u60 Z1431 60),(R (R Z5414 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2365 109),Z6148,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3458,(R Z7106 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R (R Z7484 u16 16) u80 80),Z139⟩,⟨(R u24 Z990 24),Z4952,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6384,Z2647,Z2647⟩⟩,⟨⟨Z295,Z4238,(R Z7852 u64 64),Z295⟩,⟨(R u24 Z1155 24),Z5159,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1963 104),(R Z5754 u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2872 104),Z6658,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4466 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1352,Z5322,Z1352,Z1352⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6016,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3206,(R Z6877 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z714,Z4793,Z714,Z714⟩,⟨(R u29 Z1483 29),Z5441,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6194,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3545,(R (R Z7199 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨Z722,Z4799,Z722,Z722⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6212,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z162,Z3986,Z7490,Z162⟩,⟨(R u24 Z995 24),Z4969,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨Z2664,Z6394,Z2664,Z2664⟩⟩,⟨⟨Z300,Z4258,Z300,Z300⟩,⟨Z1193,(R Z5176 u106 106),Z1193,Z1193⟩,⟨Z1975,(R Z5769 u106 106),Z1975,Z1975⟩,⟨(R u104 Z2883 104),Z6668,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨Z1357,Z5329,Z1357,Z1357⟩,⟨(R u44 Z2253 44),(R Z6026 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3305,Z6904,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7369 u64 64),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z4042,Z7582,Z182⟩,⟨Z1018,(R (R Z5046 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u103 Z1796 103),Z5638,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2748,Z6444,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z342 103),Z4308,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1211 24),Z5206,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5813 u63 63) u127 127),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2979,(R (R Z6716 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z547,(R (R Z4586 u63 63) u127 127),Z547,Z547⟩,⟨Z1395,Z5353,Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z6961,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R (R Z7421 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z928,(R (R Z4858 u63 63) u127 127),Z928,Z928⟩,⟨(R u93 Z1536 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4114,Z7724,(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z5090,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5689 u106 106),Z1834,Z1834⟩,⟨Z2780,Z6536,Z2780,Z2780⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4362,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1267 29),Z5247,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 Z2082 104),Z5864,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4702,Z579,Z579⟩,⟨Z1419,(R (R Z5389 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2334 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R (R Z7069 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z971,(R (R Z4893 u63 63) u127 127),Z971,Z971⟩,⟨(R (R Z1629 u16 16) u64 64),Z5553,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6350,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z4182,(R Z7786 u64 64),Z283⟩,⟨Z1131,Z5123,Z1131,Z1131⟩,⟨(R u109 Z1906 109),(R Z5733 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2832 103),Z6584,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z476,Z4408,Z476,Z476⟩,⟨Z1335,(R (R Z5302 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2232,Z5986,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4763,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1444,Z5422,Z1444,Z1444⟩,⟨(R u45 Z2395 45),Z6160,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R Z7169 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7296 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4804,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),Z5464,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6220,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z166,Z3994,Z7516,Z166⟩,⟨Z999,(R (R Z4990 u63 63) u127 127),Z999,Z999⟩,⟨Z1737,(R (R Z5607 u63 63) u127 127),Z1737,Z1737⟩,⟨(R Z2675 u124 124),Z6410,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4272,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1198 u88 88),(R (R Z5182 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5779,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2927 113),Z6678,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,(R (R Z4512 u63 63) u127 127),Z531,Z531⟩,⟨Z1368,Z5334,Z1368,Z1368⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6036,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z6932 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R (R Z7401 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z904,(R Z4831 u106 106),Z904,Z904⟩,⟨(R u29 Z1508 29),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z4058,(R Z7622 u64 64),Z186⟩,⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R u103 Z1808 103),Z5648,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2756,Z6496,Z2756,Z2756⟩⟩,⟨⟨(R u103 Z346 103),Z4318,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1215 24),Z5212,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5841 u106 106),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6749 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z556,Z4602,Z556,Z556⟩,⟨Z1407,Z5363,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R (R Z7438 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z933,Z4863,Z933,Z933⟩,⟨(R u29 Z1556 29),Z5528,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z4128,(R Z7731 u64 64),Z256⟩,⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨Z2784,Z6552,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),(R Z5261 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),Z5875,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z3056 60),(R (R Z6790 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4714,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1423 60),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2338 45),Z6126,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R (R Z7076 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R (R Z7476 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z981,(R (R Z4900 u63 63) u127 127),Z981,Z981⟩,⟨(R Z1654 u88 88),(R Z5567 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),Z6362,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z288,Z4198,(R Z7795 u64 64),Z288⟩,⟨(R Z1143 u88 88),(R Z5141 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u24 Z2844 24),Z6592,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨Z1343,Z5313,Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z5994,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3182 u64 64),Z6852,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4777 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1451,Z5427,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3496,(R (R Z7188 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R (R Z7304 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4809,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5469,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z174,Z4006,Z7537,Z174⟩,⟨Z1003,Z5016,Z1003,Z1003⟩,⟨Z1761,(R Z5618 u106 106),Z1761,Z1761⟩,⟨(R Z2679 u124 124),Z6426,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,Z4280,Z331,Z331⟩,⟨(R u24 Z1203 24),(R (R Z5189 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2016 103),(R (R Z5788 u63 63) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2939 113),Z6694,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z537,(R Z4526 u106 106),Z537,Z537⟩,⟨Z1381,(R (R Z5339 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z6044 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R Z3316 u124 124),(R (R Z6940 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R (R Z7409 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4837 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1528 93),Z5499,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z190,Z4070,(R Z7631 u64 64),Z190⟩,⟨Z1035,Z5074,Z1035,Z1035⟩,⟨(R u44 Z1820 44),(R Z5656 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨(R u24 Z356 24),Z4333,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1219 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 Z2068 104),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2999,(R (R Z6764 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z562,(R (R Z4618 u63 63) u127 127),Z562,Z562⟩,⟨Z1411,(R (R Z5372 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R (R Z7442 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z957,Z4871,Z957,Z957⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z4136,(R Z7740 u64 64),Z265⟩,⟨Z1091,Z5109,Z1091,Z1091⟩,⟨(R u104 Z1856 104),Z5708,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2809 u63 63),Z6560,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4386,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,(R Z5270 u106 106),Z1307,Z1307⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6803,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z605,Z4737,Z605,Z605⟩,⟨(R u60 Z1428 60),Z5408,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,(R (R Z7080 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7481 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z986,Z4942,Z986,Z986⟩,⟨(R (R Z1658 u80 80) u88 88),Z5573,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,Z6378,Z2628,Z2628⟩⟩,⟨⟨Z292,Z4218,(R Z7847 u64 64),Z292⟩,⟨(R Z1147 u88 88),(R Z5150 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R (R Z5746 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2868,(R Z6600 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨Z1348,Z5318,Z1348,Z1348⟩,⟨Z2241,Z6010,Z2241,Z2241⟩,⟨Z3197,Z6871,Z3197,Z3197⟩⟩,⟨⟨(R Z694 u16 16),Z4788,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5436 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6184,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3505,(R (R Z7196 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z7318,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z6242,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,(R Z4022 u106 106),Z7558,Z178⟩,⟨(R u24 Z1007 24),(R Z5036 u106 106),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1787 u39 39),(R Z5633 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4296,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1207 24),Z5196,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2029 103),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2958 60),(R Z6706 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z543,Z4546,Z543,Z543⟩,⟨Z1390,Z5347,Z1390,Z1390⟩,⟨(R u109 Z2313 109),Z6058,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7417 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z923,Z4849,Z923,Z923⟩,⟨(R u93 Z1532 93),(R Z5514 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z4086,Z7699,Z194⟩,⟨Z1039,Z5084,Z1039,Z1039⟩,⟨(R u44 Z1827 44),Z5668,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2775,Z6524,Z2775,Z2775⟩⟩,⟨⟨Z380,(R Z4342 u106 106),Z380,Z380⟩,⟨(R u24 Z1223 24),Z5230,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u104 Z2073 104),Z5853,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6779 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R (R (R Z4670 u63 63) u106 106) u127 127),Z568,Z568⟩,⟨Z1415,Z5378,Z1415,Z1415⟩,⟨(R u45 Z2330 45),Z6102,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R (R Z7038 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R (R Z7448 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z967,(R Z4884 u106 106),Z967,Z967⟩,⟨(R u93 Z1591 93),Z5546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4150,(R Z7762 u64 64),Z275⟩,⟨(R u24 Z1111 24),Z5118,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1868 u108 108),(R Z5718 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2819 103),(R Z6568 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z465,Z4398,Z465,Z465⟩,⟨Z1327,Z5283,Z1327,Z1327⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),Z6815,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4754,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u60 Z1432 60),(R (R Z5417 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2381 u106 106),Z6150,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3460,(R Z7127 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R (R (R Z7485 u16 16) u64 64) u80 80),Z141⟩,⟨Z991,Z4957,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5580 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2648 60),Z6386,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z296,Z4246,Z296,Z296⟩,⟨(R u24 Z1158 24),Z5160,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1965 104),Z5757,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2874 104),Z6660,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z508 u106 106),Z4470,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1353,Z5323,Z1353,Z1353⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6018,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3207,(R Z6880 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z718 u80 80),Z4794,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z6196,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,(R (R Z7200 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34506 ok34506)
