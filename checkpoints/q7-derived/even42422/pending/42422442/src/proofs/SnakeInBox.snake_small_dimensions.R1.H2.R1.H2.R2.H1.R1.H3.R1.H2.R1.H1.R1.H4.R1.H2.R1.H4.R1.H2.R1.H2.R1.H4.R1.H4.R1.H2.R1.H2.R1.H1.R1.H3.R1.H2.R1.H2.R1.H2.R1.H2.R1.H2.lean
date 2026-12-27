import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s22340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138327379996) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 9371909845535072895004) (lf 3825524745) (lf 3825524745)) (node (lf 130306155323589) (lf 1130537658029604902) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211053) (lf 8560226106682844512324) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268778631) (lf 918844288233209928) (lf 10268778631) (lf 10268778631)) (node (lf 31339638464533) (lf 9371729710346070769708) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 7231790284410349322248) (lf 48934106603545) (lf 48934106603545)) (lf 16510681272)) (node (node (lf 117108525703317) (lf 6641539518842936737816) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 9372026952319524274228) (lf 2056383) (lf 2056383)) (node (lf 106390194929471084095537232) (lf 7674584201973245181964) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3277089)) (node (node (lf 101715094446217) (lf 9371909843336049639448) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 1130533257969762312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 9002758787979561713686) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457393))) (node (node (node (lf 1204363) (lf 878300893987373086) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 6715398556030482104350) (lf 11611234443) (lf 11611234443)) (node (lf 1513271053890756680) (lf 1130531062973005892) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192074449) (lf 936857580050448454) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988683) (lf 1135019269370642508) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 738665111585325064) (lf 2056413) (lf 2056413)) (lf 9335178535360133824700)) (node (node (lf 47832447049751) (lf 7895981166252251250712) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 131954818023496) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9076861011850404134926) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 121506572181645) (lf 8855148809891132719132) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 8707610890496253411364) (lf 68727060930637) (lf 68727060930637)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 900827139401121836) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 9297978755151535980574) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 1130531063778312272) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300565) (lf 1044949469739286608) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 783713206178758790) (lf 1144030866671910996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 8265042160611307880494) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (lf 3187075)) (node (node (lf 118208171532423) (lf 98966247473176) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 9298239989218691383372) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 9002749779680795328532) (lf 7852564549) (lf 7852564549)) (lf 3244369)) (node (node (lf 6509813785) (lf 8264925057125391384604) (lf 6509813785) (lf 6509813785)) (node (lf 57729796874249) (lf 1130512368053829652) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091597) (lf 9076734923155465437220) (lf 139104396091597) (lf 139104396091597)) (lf 774708756306296856))) (node (node (node (lf 4764852231) (lf 1144009973803499566) (lf 4764852231) (lf 4764852231)) (node (lf 855780147877691534) (lf 7896161313535881281566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 1130538761970434152) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783987) (lf 130850474541144) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 5829873772398985314328) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 8265096203806836424750) (lf 12416639129) (lf 12416639129)) (node (lf 6510338079) (lf 1044909887320686600) (lf 6510338079) (lf 6510338079)) (lf 3260685)) (node (node (lf 31337759301641) (lf 9298059816646293913624) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663171) (lf 9372026971011221946454) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 8781713109969049321492) (lf 7449927751) (lf 7449927751)) (lf 3162467)) (node (node (lf 1026919682161262724) (lf 112160655638556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249747592) (lf 747687708499165220) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203907735787) (lf 1044926379995103270) (lf 140203907735787) (lf 140203907735787)) (lf 1008895936929988632)))) (node (node (node (node (lf 155655) (lf 954870333855924252) (lf 155655) (lf 155655)) (node (lf 303113) (lf 9372080982320913285148) (lf 303113) (lf 303113)) (node (lf 8707854109071898132676) (lf 1130512370469748792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8657969263) (lf 1044942872669519940) (lf 8657969263) (lf 8657969263))) (node (node (lf 13490135177) (lf 963880284506996808) (lf 13490135177) (lf 13490135177)) (node (lf 93089501971846011145191444) (lf 7527172396562072010796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332425) (lf 8559955857719852957704) (lf 53332287332425) (lf 53332287332425)) (lf 2089211)) (node (node (lf 117110136348821) (lf 7822131139562495524888) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 8265060179407863906358) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 936825696897597452) (lf 123709958095056) (lf 123709958095056)) (lf 3391797)) (node (node (lf 828746454143238280) (lf 9298239960631389061144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736542807803314182) (lf 137997837139976) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145189) (lf 1071939182068957206) (lf 16175145189) (lf 16175145189)) (lf 3309941))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 1130538759554515012) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 936857582734803014) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13758472325) (lf 14362894422) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 98967723868206) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 7231871349203642138632) (lf 2056415) (lf 2056415)) (lf 115457138711704186097745982)) (node (node (lf 84023517546408279848181766) (lf 9371720692151699734552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16980091053) (lf 9298113886230101524552) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 6789077440436839301140) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 990895282651873420) (lf 7379472334386467536924) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453641) (lf 1130485979371716622) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824881924623630630956) (lf 7674674287159932289060) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 1008900885470511148) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 7822338308443889827870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 1130538760359821392) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 8707908152260916215888) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026907785) (lf 1080987066810892384) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651925142) (lf 112161863598126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 8781532959386884407304) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 9371756720948718764056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 9002758786880050085908) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 303139) (lf 7527082315773431414812) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 1130533258775068692) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 1044925282094219300) (lf 139104127590573) (lf 139104127590573)) (lf 878300893584719896))) (node (node (node (lf 10134560903) (lf 954862087988478004) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 8855401012569777553438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 1130538762238869612) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783927) (lf 1071984263253835880) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515673) (lf 9371954891426951331886) (lf 1515673) (lf 1515673)) (node (lf 15101321431) (lf 74775381344264) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 3825410069) (lf 9371864807339775852568) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115943860034904130) (lf 1130484879457419272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 1098959681529741332) (lf 16040927463) (lf 16040927463)) (lf 3228009)) (node (node (lf 819750800901554310) (lf 116558702215196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053954476615417994) (lf 1044925283906158628) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735727) (lf 1044926381605847078) (lf 140203907735727) (lf 140203907735727)) (lf 1135014318682636312)))) (node (node (node (node (lf 1138821) (lf 1080953531236483100) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 94568603549726) (lf 7046733833) (lf 7046733833)) (node (lf 8707854107422429315212) (lf 1130533261190987832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194665) (lf 107760730177604) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624254603) (lf 1135017068199903304) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 8855337969871575646252) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438565960) (lf 675614716802023432) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 70926889558125)) (node (node (lf 7822230220957885309074) (lf 9371657641756916432920) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107765) (lf 138550679928886) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 6124994650483552600078) (lf 876645) (lf 876645)) (lf 3359031)) (node (node (lf 253979) (lf 6420178592157042720796) (lf 253979) (lf 253979)) (node (lf 1035945575462789314) (lf 1130494775330652172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 8781695096670051434518) (lf 16040960235) (lf 16040960235)) (lf 3309943))) (node (node (node (lf 1409359877) (lf 1008895937332641822) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 7527082316872943042590) (lf 3020201997) (lf 3020201997)) (node (lf 15101206729) (lf 138001997561926) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 108860241805382) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046286980775231620) (lf 16913031292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 8560036922513145774088) (lf 2056395) (lf 2056395)) (lf 1148555360443547838)) (node (node (lf 87421443301511) (lf 7527055291976643887128) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523341879) (lf 9372026963314640552008) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 8707538824106122330132) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 86441664369572064459407374) (lf 8264916049926136627228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933703852101) (lf 1130517865209397262) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091627) (lf 882795692824231972) (lf 139104396091627) (lf 139104396091627)) (lf 3506559))) (node (node (node (lf 13221666949) (lf 1144008874291871788) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 9298077834343338311710) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726246480931749908) (lf 138004682096728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549813) (lf 9076861048134287851600) (lf 16980549813) (lf 16980549813))) (node (node (lf 13959807112) (lf 1144037461594194016) (lf 13959807112) (lf 13959807112)) (node (lf 31339772813337) (lf 8855355985369596788782) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353237) (lf 891787498916200456) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 8264961083723387158552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752224440) (lf 138554572243056) (lf 12752224440) (lf 12752224440)) (node (lf 16443547845) (lf 7674728321559367811092) (lf 16443547845) (lf 16443547845)) (lf 3277145)) (node (node (lf 1400995) (lf 9297969746852769595420) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1130504671606538262) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855504637150434525356) (lf 1107975676877520932) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 900827138058944536))) (node (node (node (lf 11208351879) (lf 1135014320561684532) (lf 11208351879) (lf 11208351879)) (node (lf 925741) (lf 9371954882630858309662) (lf 925741) (lf 925741)) (node (lf 135804116066455) (lf 138005084897396) (lf 135804116066455) (lf 135804116066455)) (lf 16577896681)) (node (node (lf 83418980840614172431630340) (lf 7822122132363240767512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 8264961099116549947444) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8781713103371979554824) (lf 14967038111) (lf 14967038111)) (lf 3424537)) (node (node (lf 3825410057) (lf 131951596797976) (lf 3825410057) (lf 3825410057)) (node (lf 97926681115943859833552900) (lf 828747552714588168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 8560027923010472411158) (lf 16577847527) (lf 16577847527)) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 138548935098396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 1130511269750145062) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 9076861034940148318264) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878288799225069596)))) (node (node (node (node (lf 1138823) (lf 1144021518205829148) (lf 1138823) (lf 1138823)) (node (lf 7046897673) (lf 8855211861385427648542) (lf 7046897673) (lf 7046897673)) (node (lf 62127843418185) (lf 1130512371275055172) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 8781713136357328388164) (lf 7584161873) (lf 7584161873))) (node (node (lf 42334217805837) (lf 954875284275494988) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 123156845821996) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 6789140484234552836104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 7379472332187444281368) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 112163608428616) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 747675609374965774) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 1269899) (lf 86871887822876) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 1130517865075179532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 6789149506826970382372) (lf 16040943787) (lf 16040943787)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 1144003926154002462) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7527091324072197799966) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130537660177088582) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 8781713137456840015942) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480971) (lf 1008922877850550356) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957927) (lf 9371765740242601426990) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 7305739390291907379208) (lf 8389402717) (lf 8389402717)) (lf 70927023841377)) (node (node (lf 118209782161559) (lf 8264925054926368129048) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564855) (lf 139651667968076) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 6789140490831622602772) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 999903581552459918) (lf 6715398554930970476572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166948361) (lf 1130538755930636302) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 936838888352776228) (lf 139104127639725) (lf 139104127639725)) (lf 734172511369134104))) (node (node (node (lf 1543577607) (lf 954870335063883822) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 123155906297886) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 16845373528) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 127551939608664) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1144046257687216240) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 123156980039726) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353181) (lf 891787501600555016) (lf 16980353181) (lf 16980353181)) (lf 3260681)) (node (node (lf 48929945346069) (lf 109961363914776) (lf 48929945346069) (lf 48929945346069)) (node (lf 565315) (lf 9371909876321398472788) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1071938082557329428) (lf 7449944167) (lf 7449944167)) (lf 3375457)) (node (node (lf 88255274414894044026257412) (lf 109961632350236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249747652) (lf 137998776336406) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 9002893904764476096550) (lf 1957999) (lf 1957999)) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 1008906383028650038) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 7527055302971760164908) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553853078) (lf 5534689829625983565832) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16510779624)) (node (node (lf 99516339626131) (lf 9297861658262689251352) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 70925010280529) (lf 1071931486695702536) (lf 70925010280529) (lf 70925010280529)) (lf 3522845)) (node (node (lf 84628054252196339615170568) (lf 8855392002071987912728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 117111747289221) (lf 1130517864806744072) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 7674593214670058078230) (lf 16577781927) (lf 16577781927)) (lf 3162479)) (node (node (lf 7046750245) (lf 8855392004271011168284) (lf 7046750245) (lf 7046750245)) (node (lf 100344827885064449117683724) (lf 1044926383417786406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974385) (lf 8707755023276515573828) (lf 1974385) (lf 1974385)) (lf 810737553593761820))))) (node (node (node (node (node (lf 155653) (lf 918841536836894748) (lf 155653) (lf 155653)) (node (lf 7046897703) (lf 9298167905236374257692) (lf 7046897703) (lf 7046897703)) (node (lf 114912724033677) (lf 1130538757541249062) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926084202601) (lf 8707800059272789360708) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 13490004103) (lf 13423370312) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 7305577260705321746440) (lf 53332287348809) (lf 53332287348809)) (lf 1024123)) (node (node (lf 117110136316053) (lf 6715326495137909162008) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466539) (lf 9372080995515052818484) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 7674674273965792755724) (lf 123709958095056) (lf 123709958095056)) (lf 3326245)) (node (node (lf 828746454143238280) (lf 8855446045267516456984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8412670172895966150788) (lf 1130534357481406472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 9076545764274534137878) (lf 16175145191) (lf 16175145191)) (lf 3482023))) (node (node (node (lf 1335435) (lf 819744752982736926) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 7379481342685233922078) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078755400) (lf 1130533261996294212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057856721) (lf 8560226107782356140102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472331) (lf 1144026466477916236) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 84022336846697872777953286) (lf 8264916047727113371672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058205) (lf 139651399532616) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1071934785230585870) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 9297870667660967264284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 40136939708425) (lf 1130537656284774412) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 8781397866791225835556) (lf 68727060930605) (lf 68727060930605)) (lf 3473789))) (node (node (node (lf 10000343173) (lf 918841537910636588) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 9371765731446508404766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929188018558074372242) (lf 1130533262801600592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 1062963868517204048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9597722761) (lf 1008923975214694486) (lf 9597722761) (lf 9597722761)) (node (lf 135801968320663) (lf 8855337970971087274030) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 882780299661443080) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 118209782210711) (lf 8264952076524132401176) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 117661971955796) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 738671711339446292) (lf 6778560549) (lf 6778560549)) (lf 3375445)) (node (node (lf 6509797401) (lf 8855220867485170778140) (lf 6509797401) (lf 6509797401)) (node (lf 57730333745161) (lf 1130517865612050452) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091565) (lf 936838891037130788) (lf 139104396091565) (lf 139104396091565)) (lf 878296495538143256))) (node (node (node (lf 4764917767) (lf 900818892459933748) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260774) (lf 8855392005370522796062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1130534364192292972) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 8781713156148537688168) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 6346382606463792283672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 8855392014166615818286) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 1062924286098604040) (lf 8523604055) (lf 8523604055)) (lf 3162383)) (node (node (lf 48929945346057) (lf 9371846792941266337816) (lf 48929945346057) (lf 48929945346057)) (node (lf 1728707) (lf 9372081014206750490710) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 9076861015148939018260) (lf 7986798663) (lf 7986798663)) (lf 3195235)) (node (node (lf 8412526040113556504708) (lf 8265060165114212745244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 828752501791981604) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192090799) (lf 1062940778773020710) (lf 132507192090799) (lf 132507192090799)) (lf 1008913529116033048)))) (node (node (node (node (lf 155659) (lf 963859940924637212) (lf 155659) (lf 155659)) (node (lf 860197) (lf 6420241643651337650206) (lf 860197) (lf 860197)) (node (lf 8117504253868195217548) (lf 1130517868027969592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211025) (lf 1062957271447437380) (lf 7584211025) (lf 7584211025))) (node (node (lf 900803497552822404) (lf 1008916278633300040) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337380) (lf 109962706092076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 9002677715489687502856) (lf 53332287332377) (lf 53332287332377)) (lf 2056435)) (node (node (lf 117110136283269) (lf 7895918115857467949080) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 8855355989767643299894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101313232) (lf 1044912087954685964) (lf 15101313232) (lf 15101313232)) (lf 3424565)) (node (node (lf 101165338640520) (lf 9372026936926361485336) (lf 101165338640520) (lf 101165338640520)) (node (lf 98531217821732469624815622) (lf 1130481581190922252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145161) (lf 1098960780235833366) (lf 16175145161) (lf 16175145161)) (lf 3162487))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8855220868584682405918) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 138001863671876) (lf 15101206733) (lf 15101206733)) (node (lf 132507124990160) (lf 1044943972181147718) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11611119757) (lf 15033983072) (lf 11611119757) (lf 11611119757)) (node (lf 65424633159703) (lf 7896017207143898185774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 7305658325498614562824) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718)) (node (node (lf 87421443301523) (lf 6641611576436974796824) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091037) (lf 9371900862525073948744) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 7231799298206673846292) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745223) (lf 1130494775464869902) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016382146554406048989228) (lf 8560118002699601379364) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 1008913530458210348) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 7896125284738862252062) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 138002668978256) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 8781695128555888640080) (lf 16443662549) (lf 16443662549))) (node (node (lf 9530605704) (lf 1080987068958376032) (lf 9530605704) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 7822338317239982850094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9002893888271801679880) (lf 16980386013) (lf 16980386013)) (lf 3449251)) (node (node (lf 7896026205551489900690) (lf 7379517368183718068248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325151) (lf 131956428636256) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 747678910594203668) (lf 16443613413) (lf 16443613413)) (lf 3490135)) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 1130537656821645332) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 9003074047650059616292) (lf 139104127393965) (lf 139104127393965)) (lf 819744752580083736))) (node (node (node (lf 11208302727) (lf 963877534721294388) (lf 11208302727) (lf 11208302727)) (node (lf 385069) (lf 9371909846634584522782) (lf 385069) (lf 385069)) (node (lf 65426780905495) (lf 1130537662861443182) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 9076870070726705397868) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 7379400274593406222360) (lf 46732801155093) (lf 46732801155093)) (node (lf 499763) (lf 9298239972726016966702) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 8707908112678497615880) (lf 17114603743) (lf 17114603743)) (lf 3162391)) (node (node (lf 5972893717) (lf 116558433779736) (lf 5972893717) (lf 5972893717)) (node (lf 97926090784102505085681668) (lf 738675560167014408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 6125057705276382412822) (lf 16577798375) (lf 16577798375)) (lf 3260777)) (node (node (lf 1035927981531652258) (lf 117658213859356) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 1130537657895387172) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 9003074048749571244070) (lf 140203773485231) (lf 140203773485231)) (lf 1144003925751349272)))) (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 466953) (lf 7822194193255813709854) (lf 466953) (lf 466953)) (node (lf 8707854109071898083468) (lf 1130537659237564472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8657969261) (lf 8707908145663846449220) (lf 8657969261) (lf 8657969261))) (node (node (lf 11476787339) (lf 1135017070347386952) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 8559964864919107715080) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 114852675792889672658288700)) (node (node (lf 7822230218758660702340) (lf 6420241640352802766872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 8265096208204882935862) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 8781325797102559870990) (lf 942181) (lf 942181)) (lf 3408183)) (node (node (lf 1286299) (lf 6641539521041959993372) (lf 1286299) (lf 1286299)) (node (lf 963880284776317062) (lf 1130504670935449612) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 9076861016248450646038) (lf 15906726091) (lf 15906726091)) (lf 3342711))) (node (node (node (lf 2483101701) (lf 1008913529518686238) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 8264952079822667284510) (lf 7315234853) (lf 7315234853)) (node (lf 16174948553) (lf 1130531063107223622) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 8707908146763358076998) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 7896026214343152943150) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956932425629850) (lf 9002758780282980319240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555359906676926)) (node (node (lf 100615985504407) (lf 95667712540696) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 117661435084876) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 8781325800401094754324) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 855771350710796430) (lf 8855211860285916020764) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874309) (lf 1130531059349127182) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873101) (lf 9002893903664964468772) (lf 132507057873101) (lf 132507057873101)) (lf 3539327))) (node (node (node (lf 13221798021) (lf 810743601377476654) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 9371864810638310735902) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 138005084799064) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 1062963869859545168) (lf 16443547861) (lf 16443547861))) (node (node (lf 13959790728) (lf 1144037463741677664) (lf 13959790728) (lf 13959790728)) (node (lf 3825655833) (lf 9371864819434403758126) (lf 3825655833) (lf 3825655833)) (node (lf 14832803997) (lf 8560181037701221892104) (lf 14832803997) (lf 14832803997)) (lf 3178761)) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 1556668) (lf 139654083887216) (lf 1556668) (lf 1556668)) (node (lf 16443547813) (lf 882786899415564308) (lf 16443547813) (lf 16443547813)) (lf 3342681)) (node (node (lf 1466531) (lf 9371756723147742019612) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 1130511268676403222) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368015970476) (lf 8560118003799113007142) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 918823944382414872))) (node (node (node (lf 13355835527) (lf 1144013272338382900) (lf 13355835527) (lf 13355835527)) (node (lf 167133283991596) (lf 9298239963929923944478) (lf 167133283991596) (lf 167133283991596)) (node (lf 1108007568553951430) (lf 138005219115126) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577896633)) (node (node (lf 86321931657363) (lf 7895909108658213191704) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 9003074032256896827400) (lf 17114587295) (lf 17114587295)) (lf 3375389)) (node (node (lf 5972893705) (lf 138548666662936) (lf 5972893705) (lf 5972893705)) (node (lf 117111747322053) (lf 1130504670667014152) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 8707601875600417259542) (lf 16040911047) (lf 16040911047)) (lf 3260781)) (node (node (lf 319525) (lf 139648446742556) (lf 319525) (lf 319525)) (node (lf 44535388872717) (lf 1130512369261789222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374702) (lf 7674737355146901635140) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 774708756574732316)))) (node (node (node (node (lf 1204359) (lf 774708756708950046) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9297933719155262193694) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1130517868833275972) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991999184976) (lf 9076861041537218084932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997285959254020) (lf 1008918477656555596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322458773) (lf 131952938975276) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 7231862342004387381256) (lf 1827037) (lf 1827037)) (lf 1139548161054703804)) (node (node (lf 30238650343447) (lf 7527046284777389129752) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548461) (lf 8855355999663247949896) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 747675612059320334) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 85221547114508) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 7674593222366639472676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 783720904101576748) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 7822239229252087496734) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 1130538759688732742) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 9076861042636729712710) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 1080980471888609364) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 7527172397661583638574) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 828737104132898824) (lf 6510321693) (lf 6510321693)) (lf 70927023743073)) (node (node (lf 100615985488019) (lf 8855220865286147522584) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564847) (lf 8265096220299510841420) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 7674584206371291693076) (lf 7047258181) (lf 7047258181)) (lf 3457357)) (node (node (lf 8191210140077751713934) (lf 7379481341585722294300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1130493676355878932) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 8560226089090658467876) (lf 139104396091621) (lf 139104396091621)) (lf 878287699444989976))) (node (node (node (lf 4764803079) (lf 1008901984982138926) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 131951999451166) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364884) (lf 1130533264412213352) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 1071986461069115480) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 1144046259834699888) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 131953073193006) (lf 12416639157) (lf 12416639157)) (node (lf 9298167940976408625308) (lf 936823495189987336) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326217)) (node (node (lf 1677910025) (lf 7822320290746845429784) (lf 1677910025) (lf 1677910025)) (node (lf 581699) (lf 9371954912317672259668) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 81372451110932) (lf 7986815079) (lf 7986815079)) (lf 3408225)) (node (node (lf 810742502000967812) (lf 7896107269240841109532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 936859236700815496) (lf 1130531059885998102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574827) (lf 891803991590617126) (lf 69826572574827) (lf 69826572574827)) (lf 954852741401444376))) (node (node (node (lf 1122313) (lf 1135007172595253302) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 95669054717996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 6051198663690790535176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135256306679992)) (node (node (lf 117108525670547) (lf 9371648634557661675544) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 8265105214304626065460) (lf 1564851) (lf 1564851)) (node (lf 6510288977) (lf 5534689831825006821388) (lf 6510288977) (lf 6510288977)) (lf 3440927)) (node (node (lf 84122774184073) (lf 9371900836136794882072) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172896167502018) (lf 137997836812296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 747680007421476886) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 466983) (lf 9371900838335818137628) (lf 466983) (lf 466983)) (node (lf 100344827939109294114897932) (lf 1130531060959739942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 8781541999571487998020) (lf 62129856946281) (lf 62129856946281)) (lf 878300893853155356))))) (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (node (lf 7046750217) (lf 9298239962830412316700) (lf 7046750217) (lf 7046750217)) (node (lf 130306155323533) (lf 137999850405926) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 8781587035567761784900) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268778629) (lf 954873083104755784) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864341) (lf 100067101294636) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 7674512142180183867400) (lf 53332287348761) (lf 53332287348761)) (lf 1040507)) (node (node (lf 99516339626117) (lf 7526983234382605828120) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 8265042165009354391606) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 8781587004781436207116) (lf 123709958095056) (lf 123709958095056)) (lf 3244337)) (node (node (lf 84122707067016) (lf 9298167903037351002136) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630279) (lf 1130537656016338952) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 747680010105831446) (lf 132506789404873) (lf 132506789404873)) (lf 3195253))) (node (node (node (lf 1597579) (lf 900827138461597726) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 95668115193886) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579145) (lf 1130534361507938372) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 8707800060372300988486) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537246853) (lf 1144026468625399884) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 9002749773083725561864) (lf 1827027) (lf 1827027)) (lf 70927023792239)) (node (node (lf 84023517438318590189256710) (lf 8855211858086892765208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091061) (lf 7896161336625625464904) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 6051207677487115059220) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 9371657643955939688476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852103) (lf 1130538755796418572) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 9002758795676143108132) (lf 62129722466349) (lf 62129722466349)) (lf 3506557))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 109961766567966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 1130534362313244752) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 1071971067906162768) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14026924173) (lf 1008923977362178134) (lf 14026924173) (lf 14026924173)) (node (lf 7010591510958326464662) (lf 9298059828740921819182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 118209782145159) (lf 8855247886883911794712) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 131955623329876) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 747678907909849108) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 158331687895064) (lf 9297942725255005323292) (lf 158331687895064) (lf 158331687895064)) (node (lf 114912455614661) (lf 137998642118676) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057627309) (lf 1044925280483475492) (lf 132507057627309) (lf 132507057627309)) (lf 783715955561054232))) (node (node (node (lf 4765048839) (lf 900827139937992756) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 9298113863140357341214) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 1130537662727225452) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 9076861061328427384936) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 6420169582758764707864) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 9371900848231422787630) (lf 1515701) (lf 1515701)) (node (lf 6376054815) (lf 1071931485487562760) (lf 6376054815) (lf 6376054815)) (lf 3244303)) (node (node (lf 48932092846103) (lf 112160387203096) (lf 48932092846103) (lf 48932092846103)) (node (lf 1613893) (lf 9372081019704308629600) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1062930884510711828) (lf 7986798631) (lf 7986798631)) (lf 3178857)) (node (node (lf 1368103) (lf 9298077833243826683932) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1130504672546062372) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 1071947978161979430) (lf 140203907735783) (lf 140203907735783)) (lf 1080953530968047640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825508361) (lf 6641602572536254922782) (lf 3825508361) (lf 3825508361)) (node (lf 8707800064226900869260) (lf 138001058037816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084186217) (lf 1071964470836396100) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1006739467) (lf 1080973869248479267) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 7896107278036934131756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972287513) (lf 6124994647185017716744) (lf 48933972287513) (lf 48933972287513)) (lf 2056427)) (node (node (lf 6641530511650192507012) (lf 8855148807692109463576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 123157516910646) (lf 4094074925) (lf 4094074925)) (node (lf 15101296848) (lf 9076861010750892507148) (lf 15101296848) (lf 15101296848)) (lf 3506485)) (node (node (lf 101165338624136) (lf 9372080980121890029592) (lf 101165338624136) (lf 101165338624136)) (node (lf 12027736550504384708614) (lf 666609718919331852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461640) (lf 1107967979624792086) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3252619))) (node (node (node (lf 1089541) (lf 954852741804097566) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 9297942726354516951070) (lf 3020251173) (lf 3020251173)) (node (lf 16174948557) (lf 1130517868967493702) (lf 16174948557) (lf 16174948557)) (node (lf 132507124957392) (lf 1062958370959065158) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13758603405) (lf 16107462768) (lf 13758603405) (lf 13758603405)) (node (lf 93694038668630720082395158) (lf 8855247898978539700270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403)) (lf 1148555360443678942)) (node (node (lf 100615582834835) (lf 6715398552731947221016) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 9371954905720602493000) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 675621313871790100) (lf 1925315) (lf 1925315)) (lf 3260741)) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 1130511268139532302) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623630434348) (lf 7305793448880598712356) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408255))) (node (node (node (lf 13221601413) (lf 1080971124496269356) (lf 13221601413) (lf 13221601413)) (node (lf 3154468879) (lf 8265060166213724373022) (lf 3154468879) (lf 3154468879)) (node (lf 64327135043605) (lf 138004279394392) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 1044949471350030416) (lf 16980549861) (lf 16980549861))) (node (node (lf 114358739894408) (lf 1135030262339436640) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515577) (lf 7896125293534955274286) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 882780302345797640) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12752224440) (lf 138553498501216) (lf 12752224440) (lf 12752224440)) (node (lf 15906676933) (lf 828743701202665492) (lf 15906676933) (lf 15906676933)) (lf 3178841)) (node (node (lf 1351843) (lf 8264952078723155656732) (lf 1351843) (lf 1351843)) (node (lf 114912455614601) (lf 1130538756333289492) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007368016167116) (lf 9076861023945032040484) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 878301993096364056))) (node (node (node (lf 13355786375) (lf 1008905283517022260) (lf 13355786375) (lf 13355786375)) (node (lf 7583686701) (lf 8855446048566051340318) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215151126) (lf 1130538762373087342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 1071986462277091436) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 7526974227183351070744) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 9372026949020989390894) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 8781695088973470040072) (lf 15101321375) (lf 15101321375)) (lf 3277079)) (node (node (lf 48929945329673) (lf 117657945423896) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681079912863791333380) (lf 747682759421771784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 7674584207470803320854) (lf 15638257863) (lf 15638257863)) (lf 3309929)) (node (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 828753601303609382) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 9076861025044543668262) (lf 140203773452463) (lf 140203773452463)) (lf 1144021517937393688)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 860217) (lf 7895981169550786134046) (lf 860217) (lf 860217)) (node (lf 1712209) (lf 1130538758749208632) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 8781695121958818873412) (lf 7584194641) (lf 7584194641))) (node (node (lf 7453250302387237781643) (lf 1144024269602144328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 8855355984270085161004) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 8781325793804024987656) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 114852675792889672121417788)) (node (node (lf 7822230220957683957892) (lf 6641602569237720039448) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 8265105215404137693238) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 6125057700878335901710) (lf 942183) (lf 942183)) (lf 3424567)) (node (node (lf 1302683) (lf 6715326497336932417564) (lf 1302683) (lf 1302683)) (node (lf 1035937878814244998) (lf 1130511268005314572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 1062931984022339606) (lf 15906726059) (lf 15906726059)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 1134996726899245086) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 8855247890182446678046) (lf 7315234829) (lf 7315234829)) (node (lf 16175079633) (lf 1130533262130511942) (lf 16175079633) (lf 16175079633)) (node (lf 16443662515) (lf 8781695123058330501190) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961448981879698046982) (lf 963886881576763476) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407757334) (lf 8264961095818015064110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 747672313524437000) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 118208171548823) (lf 7822203197156533583896) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 131955086458956) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 675621316556144660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975)) (node (node (lf 999886538786652302) (lf 9297933718055750565916) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120437257) (lf 1130533258372415502) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 7674737337554715590692) (lf 132507057873069) (lf 132507057873069)) (lf 3211649))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 116558836432926) (lf 7449468943) (lf 7449468943)) (node (lf 121510330671253) (lf 138005219033176) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 1062977062656868440) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 1135039058432458864) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 116559910174766) (lf 3825639449) (lf 3825639449)) (node (lf 16980353229) (lf 8707754990291166740488) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 1677910037) (lf 9297978751853001097240) (lf 1677910037) (lf 1677910037)) (node (lf 1556664) (lf 139654889193596) (lf 1556664) (lf 1556664)) (node (lf 15369543845) (lf 7674737328758622568468) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1130512368188047382) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 7305793449980110340134) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918841536568459288))) (node (node (node (lf 11208417415) (lf 900827140072210486) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 9372026940224896368670) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 6051171642093026263048) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577798329)) (node (node (lf 99516071190675) (lf 8264843990133075312664) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 8855355988668131672116) (lf 1548459) (lf 1548459)) (node (lf 1144037465621446814) (lf 9076861008551869251592) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473693)) (node (node (lf 5973155865) (lf 139648178307096) (lf 5973155865) (lf 5973155865)) (node (lf 117111478853765) (lf 1130511267736879112) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 6789149499130388987926) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 3825524773) (lf 7896161312436369653788) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162573) (lf 1130517866820010022) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341934) (lf 891820484265033796) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 878296495806578716)))) (node (node (node (node (lf 1335431) (lf 783715955963707422) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 9371720695450234617886) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 107762542116932) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1062957272789778500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797121270128132100) (lf 1008918479804039244) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 139649520484396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 7305649318299359805448) (lf 1810643) (lf 1810643)) (lf 1139548161054572732)) (node (node (lf 47830836387863) (lf 94568200896536) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548445) (lf 9371864833728054919240) (lf 1548445) (lf 1548445)) (node (lf 1990885) (lf 1071934784022446094) (lf 1990885) (lf 1990885)) (lf 3440955)) (node (node (lf 1946329101) (lf 7895918118056491204636) (lf 1946329101) (lf 1946329101)) (node (lf 44535120453701) (lf 137998105247756) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 747687704002871332) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 810742501865848876) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 8264961087021922041886) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 138001997889606) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1062958372301406278) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 1135023667417153620) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091751) (lf 109962840309806) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 8560117987306438590472) (lf 6241820749) (lf 6241820749)) (lf 70926889525345)) (node (node (lf 118208171532435) (lf 9297942723055982067736) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 8855392030659290234956) (lf 1564831) (lf 1564831)) (node (lf 7852630117) (lf 738671708655091732) (lf 7852630117) (lf 7852630117)) (lf 3178833)) (node (node (lf 2080612377) (lf 95667980976156) (lf 2080612377) (lf 2080612377)) (node (lf 57730333810761) (lf 1130494775867523092) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057823949) (lf 8781587017975575740452) (lf 132507057823949) (lf 132507057823949)) (lf 734173610880778264))) (node (node (node (lf 1543626759) (lf 1135002774548742190) (lf 1543626759) (lf 1543626759)) (node (lf 131404458746023) (lf 138549069316126) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098995421161226388) (lf 1130534363923857512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386390102) (lf 1108015258624950360) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 1144052854756982908) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 138550143057966) (lf 12416639129) (lf 12416639129)) (node (lf 6510338135) (lf 8560226073697495678984) (lf 6510338135) (lf 6510338135)) (lf 3195149)) (node (node (lf 3825410071) (lf 8265042148516679974936) (lf 3825410071) (lf 3825410071)) (node (lf 1614019) (lf 9371954913417183887446) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8781695095570539806740) (lf 7047274567) (lf 7047274567)) (lf 3490145)) (node (node (lf 1026919682631049378) (lf 8265042150715703230492) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8560226109437932765320) (lf 1130534358420930582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 8560226090190170095654) (lf 69826572574767) (lf 69826572574767)) (lf 954870333587488792))) (node (node (node (lf 4899151881) (lf 1135014320695902262) (lf 4899151881) (lf 4899151881)) (node (lf 1482805) (lf 7895990184446622285868) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 6124985639985762959368) (lf 53332287348821) (lf 53332287348821)) (lf 16510779576)) (node (node (lf 117110136283283) (lf 6346391613663047041048) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 9371954894725486215220) (lf 1564843) (lf 1564843)) (node (lf 8657838169) (lf 666609719254876172) (lf 8657838169) (lf 8657838169)) (lf 3490079)) (node (node (lf 101715094462613) (lf 8855401009271242670104) (lf 101715094462613) (lf 101715094462613)) (node (lf 7822338331541218279556) (lf 1044920334828765192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 8707610882799672016918) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 319497) (lf 8855401011470265925660) (lf 319497) (lf 319497)) (node (lf 114912724082829) (lf 1130533259983028262) (lf 114912724082829) (lf 114912724082829)) (node (lf 70926084202605) (lf 891820486949388356) (lf 70926084202605) (lf 70926084202605)) (lf 819744752848519196))))) (node (node (node (node (node (lf 90119) (lf 954852741669879836) (lf 90119) (lf 90119)) (node (lf 466981) (lf 9372026939125384740892) (lf 466981) (lf 466981)) (node (lf 130305886822541) (lf 1130511270958104632) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211049) (lf 936856483223175236) (lf 7584211049) (lf 7584211049))) (node (node (lf 13490004101) (lf 954873085252239432) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 666607517547266056) (lf 48934106505241) (lf 48934106505241)) (lf 2072827)) (node (node (lf 117108525670533) (lf 86871619387416) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 112162400469046) (lf 2056363) (lf 2056363)) (node (lf 15101313244) (lf 9076734909961325903884) (lf 15101313244) (lf 15101313244)) (lf 3375413)) (node (node (lf 101165338640532) (lf 9371954879332323426328) (lf 101165338640532) (lf 101165338640532)) (node (lf 12027736550504451858498) (lf 1130538755527983112) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257865) (lf 1062931982679998486) (lf 15638257865) (lf 15638257865)) (lf 3277173))) (node (node (node (lf 1335443) (lf 918823944785068062) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 7895990176750040891422) (lf 15772016811) (lf 15772016811)) (node (lf 14027432137) (lf 1130537660042870852) (lf 14027432137) (lf 14027432137)) (node (lf 132507124990184) (lf 8781587036667273412678) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988677) (lf 14228676692) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 9371954890327439704108) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 6789149491433807593480) (lf 1827019) (lf 1827019)) (lf 115457138711704186634616894)) (node (node (lf 84023517546404981246148614) (lf 9297933715856727310360) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 8855392028460266979400) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 6124994653782087483412) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 990895282651873428) (lf 6715389547731715719196) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874311) (lf 137998105575436) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 747687706687225892) (lf 68726792233005) (lf 68726792233005)) (lf 3539325))) (node (node (node (lf 13221568645) (lf 963877534184423468) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 112160789856286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1130537660848177232) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 1107999865461997648) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026924169) (lf 1135024766928781398) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 9371846805035894243374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 8707745983091911983112) (lf 15101305045) (lf 15101305045)) (lf 3318163)) (node (node (lf 6715326495144419672198) (lf 9297969744653746339864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226783) (lf 131955757547606) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 8707610881700160389140) (lf 15638241477) (lf 15638241477)) (lf 3539285)) (node (node (lf 1297089471254331416) (lf 9371729701549977747484) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 128106595147973) (lf 1130531059751780372) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 90168544133156) (lf 139104127590605) (lf 139104127590605)) (lf 810737553325326360))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 8265105202209998159902) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 1108015261108060268) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 1062977063999078504) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004497941) (lf 6641530511643681980440) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 8265105211006091182126) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 1098953083654438920) (lf 8523603999) (lf 8523603999)) (lf 3195157)) (node (node (lf 1677893641) (lf 8855355973274968883224) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 1130480481410842632) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1071938083765469204) (lf 6912794663) (lf 6912794663)) (lf 3211625)) (node (node (lf 3691372583) (lf 9371864809538799108124) (lf 3691372583) (lf 3691372583)) (node (lf 13758980235) (lf 936838892849070116) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 91268055760934) (lf 132507192058031) (lf 132507192058031)) (lf 1134996726496591896)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 7046897701) (lf 6715389548831227346974) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898132620) (lf 1130531062167699512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 1107993268392230980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 1080973874818842696) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 8265042159511796252716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287234073) (lf 6789077433839769534472) (lf 53332287234073) (lf 53332287234073)) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 9297870665461944008728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 131953610063926) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1062926486464200716) (lf 843877) (lf 843877)) (lf 3522869)) (node (node (lf 237595) (lf 6346391615862070296604) (lf 237595) (lf 237595)) (node (lf 127008023060679) (lf 1130484879725854732) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 8707908120375079010326) (lf 7449976939) (lf 7449976939)) (lf 3277175))) (node (node (node (lf 872488965) (lf 954870333990141982) (lf 872488965) (lf 872488965)) (node (lf 3020251149) (lf 9371729702649489375262) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353737) (lf 108862053744710) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506990739664) (lf 1071965570348023878) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13758734477) (lf 16107724912) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855654) (lf 9371756733043346669614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 747672310840082440) (lf 1728667) (lf 1728667)) (lf 1148555360443678910)) (node (node (lf 118207768879251) (lf 7379481339386699038744) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 9298239987019668127816) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 8559964871516177481748) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 2080563215) (lf 7895981168451274506268) (lf 2080563215) (lf 2080563215)) (node (lf 57729259986953) (lf 1130512367651176462) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623227781164) (lf 7674728330355460833316) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3441023))) (node (node (node (lf 11074183301) (lf 1135014320024813612) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8855355976573503766558) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 138004547862616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 8781713142954398154832) (lf 16980549845) (lf 16980549845))) (node (node (lf 13959807116) (lf 1135030264486920288) (lf 13959807116) (lf 13959807116)) (node (lf 3825655861) (lf 8265060175009817395246) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 7674737322161552801800) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 7896026202248525037592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12752224440) (lf 139653010145376) (lf 12752224440) (lf 12752224440)) (node (lf 15906676901) (lf 7305793440084505690132) (lf 15906676901) (lf 15906676901)) (lf 3211609)) (node (node (lf 1368227) (lf 8855247889082935050268) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 1130494776001740822) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368016167084) (lf 1062939680603734052) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 900809545872900120))) (node (node (node (lf 10134610055) (lf 1135006073083625524) (lf 10134610055) (lf 10134610055)) (node (lf 925743) (lf 9298167906335885885470) (lf 925743) (lf 925743)) (node (lf 135804116164759) (lf 1130538762775740532) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 9076897092324469669996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 83418980732527781374738436) (lf 85772107743256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558540946620442) (lf 9372080992216517935150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 1044909888931430408) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 48932092846101) (lf 123155503644696) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115941660810297348) (lf 1130494775062216712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 738672808166719510) (lf 15638257831) (lf 15638257831)) (lf 3195245)) (node (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 1130504672680280102) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144046262788374758) (lf 1071947979370119206) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 734173611149213724)))) (node (node (node (node (lf 1597573) (lf 1144003926019784732) (lf 1597573) (lf 1597573)) (node (lf 860169) (lf 8264916051025648255006) (lf 860169) (lf 860169)) (node (lf 53331750395977) (lf 891820488761327684) (lf 53331750395977) (lf 53331750395977)) (node (lf 8657969257) (lf 1044942874280263748) (lf 8657969257) (lf 8657969257))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (lf 114852565098911132447113276)) (node (node (lf 7822230220957885309060) (lf 6715389545532692463640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107741) (lf 9371954895824997842998) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 7674584203072756809742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506487)) (node (node (lf 1269907) (lf 7526983236581629083676) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 1130512367516958732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1071939183277096982) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1135014319085289502) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898653896) (lf 1130534361642156102) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577880275) (lf 1044943973791891526) (lf 16577880275) (lf 16577880275))) (node (node (lf 1215997189164187654) (lf 1008922875703066708) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730988573316399126) (lf 8855256906177794457646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 7231952413996934955016) (lf 6510321741) (lf 6510321741)) (lf 70927023841393)) (node (node (lf 118207768879239) (lf 7895990173451506008088) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341855) (lf 138552156323916) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 6125057704176870785044) (lf 7315726437) (lf 7315726437)) (lf 3260743)) (node (node (lf 999903581552459926) (lf 9371720694350722990108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745221) (lf 1130534357884059662) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639757) (lf 891802892078989348) (lf 139104127639757) (lf 139104127639757)) (lf 1597475))) (node (node (node (lf 1006706695) (lf 900827139535339566) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 117658348077086) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 8590655515) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 1071984262045827160) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675923) (lf 1135039060579942512) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 117659421818926) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 8781541966586139164680) (lf 14832738461) (lf 14832738461)) (lf 3227913)) (node (node (lf 13745439023113) (lf 9371765728147973521432) (lf 13745439023113) (lf 13745439023113)) (node (lf 1540280) (lf 8855401042256591503444) (lf 1540280) (lf 1540280)) (node (lf 1892455) (lf 891794098670321684) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 3557138469) (lf 100066027552796) (lf 3557138469) (lf 3557138469)) (node (lf 128107132035209) (lf 1130517865746268182) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007367613317292) (lf 882796792335859750) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 918834390481076278) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 9372080983420424912926) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 6124958618387998687240) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443580601)) (node (node (lf 117108257235091) (lf 8855139800492854706200) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1062924287440945160) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 48932092846089) (lf 8265096191712208519192) (lf 48932092846089) (lf 48932092846089)) (node (lf 125908377247941) (lf 1130512367248523272) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 7305658333195195957270) (lf 16577781959) (lf 16577781959)) (lf 3342701)) (node (node (lf 2617548809) (lf 8265096193911231774748) (lf 2617548809) (lf 2617548809)) (node (lf 59928551661581) (lf 137999850078246) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 8560181070686570725444) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 783715955829489692)))) (node (node (node (node (lf 1597575) (lf 810737553727979550) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 6641611579735509680158) (lf 11745468587) (lf 11745468587)) (node (lf 1513271052884082760) (lf 138001863344196) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192107217) (lf 1071964472044535876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537246859) (lf 1080976073842098252) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 8855392013067104190508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 7674584199774221926408) (lf 1810635) (lf 1810635)) (lf 1139548160517701820)) (node (node (lf 47832447000599) (lf 7822194189957278826520) (lf 47832447000599) (lf 47832447000599)) (node (lf 2072765) (lf 123158724870216) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 1044913187466313742) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 85837127663780156267462668) (lf 8264852999531353325596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 1130531059214909452) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478797) (lf 8560036937906308562980) (lf 68726792478797) (lf 68726792478797)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 819749701120606252) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 8855256897381701435422) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 138002668650576) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 1071965571556163654) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745353871) (lf 1144030864524427348) (lf 11745353871) (lf 11745353871)) (node (lf 101717107859607) (lf 7822320302841473335342) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 7305793433487435923464) (lf 8389369941) (lf 8389369941)) (lf 1729453183732678752)) (node (node (lf 100615985488007) (lf 9371729699350954491928) (lf 100615985488007) (lf 100615985488007)) (node (lf 2089151) (lf 8855401037858544992332) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 8560027921910960783380) (lf 7315693637) (lf 7315693637)) (lf 3211601)) (node (node (lf 6509813789) (lf 7895990175650529263644) (lf 6509813789) (lf 6509813789)) (node (lf 48933703852041) (lf 1130504671472320532) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057823917) (lf 9002947946860493013028) (lf 132507057823917) (lf 132507057823917)) (lf 878288798956634136))) (node (node (node (lf 2617368583) (lf 1135014320159031342) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 1130537662458789992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 129750962896984) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 1144052856904466556) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 139649654702126) (lf 1515703) (lf 1515703)) (node (lf 8523620447) (lf 936823497874341896) (lf 8523620447) (lf 8523620447)) (lf 3244301)) (node (node (lf 5972893719) (lf 8855337958876459368472) (lf 5972893719) (lf 5972893719)) (node (lf 1630403) (lf 9298239994716249522262) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1044916486001197076) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 8855337961075482624028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 1130537656955863062) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503521126143666995246) (lf 936839990548758566) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 963877532842246168))) (node (node (node (lf 9740205143286557491204) (lf 1144014371850010678) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 29140480991253) (lf 8264925065921484406828) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 6789068426640514777096) (lf 48934106603593) (lf 48934106603593)) (lf 135256306679992)) (node (node (lf 99516339658901) (lf 6420178589958019465240) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 9298239976024551850036) (lf 1564827) (lf 1564827)) (node (lf 8657838161) (lf 6051207673089068548108) (lf 8657838161) (lf 8657838161)) (lf 3178785)) (node (node (lf 101715094462601) (lf 9298122867041077215256) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412634141899923931268) (lf 1130531058946473992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161865) (lf 8781397859094644441110) (lf 7584161865) (lf 7584161865)) (lf 3309935)) (node (node (lf 860199) (lf 9298122869240100470812) (lf 860199) (lf 860199)) (node (lf 130305886871693) (lf 1130534359494672422) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946257) (lf 936856480538820676) (lf 62129856946257) (lf 62129856946257)) (lf 900809546141335580))))))
set_option maxRecDepth 524288 in
private def p22340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4960af8124854b0cfc1a9417781ae0564224803d01e105966dd8461000636d464f86751b72370c6e08ee708ca1cc43cb874d1e71000e6da835b00aa36a4001806900d6019c6b68d9b1a2e0a942b38db902ca119c1c587370efa1bb40d78128800736a464f8f431b52015403a80711ada345c6da8db908ce327c0bb8dc30db6000c78784fd0dde3d3424a46db88ce05dc03f86db0e461d4c79a44618ec6327c6dd84610f0b0d7c2b683cf07291ca60e7814e892305ec04544618ec6327c6dd8db506aa19d433b8db91b8637046df856308ca18c42308d6d02fe3c946cd80651e3e1ccc39c87310f321d5c3cb87290f0a1e443a6865d1e46022c1ea8daf0a82111c32286b909213c8e01680471dbe36ba230c56306b6018c78a87390eae1e4432f82a305563c8a22ec45d093a11827aac1fb1b353d4e18d82409ea3125427e8dc29e9f035c224812709261bbc7a6c7230ea51b96021808a820f19b423b40f786ba151c1bf838101ee00ac11280a30176041a092c06106b6119c0d7838b024a1cd4005878d0dca02d27a5c35d07013d2605b8f0b0e693d1e28d85f09e8b00f422480d706de049c39386eb8f2e1baa7a1c2011b35101e1ae804d080d1cbe39c872f0cbd3d062c785aa9e7f0a640884f3d85760c2a203c40706fd3cee2b083889e7305cc79ac4fd09293cae33085349e533cac32f4ee780b63c7a3b1cdbb0ec6084c6d48ee703fa366a773c6771b7e36e46e081cf0ade07bc76182a31ada3cd46da835f1e52058c02c8ee69e6b058c2b18f348ec719d41098da88a2f1e643b185168e5f1d5c3c846c78d8e1cba3c5c7970f153b9e01a8edf1dce01fa79bc7390bbe1d5c3bf4f3580b60d6c233838b0e621cdc3cb877d0da61bb4799c07f0006049a798c5910ba13cbe12985de9e5b0b040f7470f86b200d41b7417d82fa1c3a795c2a303dd3ca66d783c707293b9e77387289e4f00d476f4f258ade3b0a791cd9b0ade3c860e781ee9e3f0d6c2b1846507153c761a584f3036d3c5e39c8f170b013c6e25384089e3314ac2fb4f178eae1db276fc3590a82111c1b7447986be0f2476f447788ee129423c4eb180f23ac2783c43b08e904961ad838b024a3c1c39b4f158ac611ac1c54f1380d2022a788c57700da0e5a787c05d035e0492786c6b10bed3c2e3c686e49e13004c007814687230d7c1c84f078efa1bb2782c07307291d262748504829f01e43a4414b829e006c0a54ec18cd23b02781c1cd0096076a780c0d90219175e217850a8ba7175c28d85d288a7114c25941f186860d1c0f84eff81b2052277ec0d9022539fe0ca8e7f096514362bc81f08a17143424d850a8f671ecc390c2ef0e4a1c8277dc2b11df31ebc38ac7950e2906a60c981a8887b10f431d4ef78e663bd63cc878484430744110802a9de70cec1a64ef1803a14d2777c56707130d6c1c44eed86b601941c547878efa1e1a775c1cf0aea14d2774c57500d607b2773c7990da91c163c687049dcb3b6c39e4ee3843e0982140cc1305022f2a770c7a10e8b1e543a24edf808e0e0276ec5350d1618dc259436d86b20db21c3c35b070d3b6e3cb87309db306fc47f4ed782ce056c0b88d289dab0d6429d83b306d923c60ce88f09da713cc1a586b29da30cfc34486610d611a7e18a85a70d2906de0ca81b6892f1a2419f84eb0d6215c418f84cb0d3e164408b43fb89d63b3a1fcc3f9092e0fea767c689067e1aca319c4d50d3d045e343869d0d3e18cc2a5853482230444009811686af07340228553052e07821aac35705e20d521ccc07707313b3634486610d62129431d46f18f521d62238c7950de10e661af84710aee0e62765c54706f53b262a4858c9d8f073c0f64ec3839e3b0a762c1cf0af607b2761c2bf03dd3b061a286ae9d7f15bc0f74ebd839e15bc0f647898caa19fa362c6c50ea2124a387c0d902991ad634486b48013073c0f440018012000438746e78f321b9a3bcc7970ef11b1e36387889d771554029837e9d731d5c397470f81e21c3c24943cb87961c0e2b68eb48d9311244ad41998d921c0a04ac19901293ade3be875087270d7c1c94eb586be0e52758c35f1d613ace2c885ee9d6315ec1ca4eaf8af207ba756c1cf03e13aae06c8146820f0f9c04a40fb820e03ec0154ea9843e099a080c4d302013a9e26784589d4b0d7c1cc4e9983263a62751c1cf0af607c2750c31d06a53a7e39586df8f1a1b7a74bc31f06a51dc60c98e968dd31df4374474f8f1a1dc2387c74f0dcd1b46368870e9d3b1a1c34f4e9b8f321ca23a4c57b03dd1b2e36587488e971d2c3af87169d23064c7484e9989ae3a5e18e81a89d2b124c394874f8f321d3a748c4d91d211abe34486ae9d271ca43cc87669d230cac0d44e8f9d1216442e74e8d8e161e543d04e8b843e098a744c5190a3617ba3c0c1a70f491b3636687808ec30c4c3b04e878f521e6a742c31b06990b8e17186ce85d70bac1584e8383a2074c1854e81843e091a2fac6830be939fe07081b68e131e7c3844e7d86c20d8c259446d887211b23b0c4c50b461a5213bc277043e0c8418545f5898a1a4a2f9c5f30a4617d2360c6c10ec2145a73dc0d9005506e60ca81b89cf310ec22d479d8f3e1e7273bc7b10dfb1d7c37e47a98f561ea273ac2f3058d1b3e18c834c834f1b3c37b4101832604040d34e738326069a738c3e50811) (ReplayFast.packedGroup 6 0xec3c14d3b8a820dba68bc0470a8e0b0a680c31d1ce5327e19e81b297cf35ac0ff8d70956309e407148c39b8a07fc6ce47ab95ae0484558475d8eba36ac0ff8d988f3f2c7c522879989da06d23cbc06d07251d5e03687568f2b13cc0dd450f86da143c1c443978ae60e5a3c9ce7301611e3e2ae861907123b94210478d9cea0d3a3c1c3f31da91df62a682c28edf0c740d14763813e00aa3b0c4ed0371142626485088ebf129422d475d842a07ec6cf46e98aea3b1a006c6e900191d5e2b68396824f0d7409344618c0211823aac35b1e291a7e341869e892f125c1fd46978d061a5a0ecc1c903b1067e0c7819e86d30d641b4436b86b20daa1b8c35906e106c60c881b08d571a1435546a78d0a1a9a392c6830ec11a4e3418692871b0d6c1c646958d061a52354c6850d511be639286f88e831d7c3ae47398eae1ce239dc7830e751c2e3ca870a8d871e7c36144998f561262388c7ab0e211c7e3be878e8e031df4380471d8f1a1d0236ec7990db912663aa849885df1c7c177471b8e3a0bba361c71b05dd0036361800c8ea3018479d4723875a3b9a377c35f1e0907c60e781f08ddb073c774443d8d1610f2359c0651ddd18ce34386328d630cec74246ad86ba3b2a350c0751d85065e2b78ec881c7065c071463b8d1618ea114c1d104511a7634486ac8d371a2435846998d121aca0f5c1cf03d50fa61b083e88347064c0d141a5832606920d5c1930355078e0e681e283c307340f041dd839a07720efc1cd03bd0df61ae837c87070d741c1459b8d1a166a2fac6870d39110e343869a880f1a1c34c439786be0e5a13dc1d304f50e2e1b1844283b707340ed41b5832a06d20ddc195037506ce0ca81b286ff1a1c350437b862e17d2161c35d06fd09761ae837a849301d4161424580ea3c920f7c6891da507b603c8ea283d30d7475d412788060dfa001c0030716049c03481ed1b6a101c03080651a2e366c0e78245042a36a415f81e9017e3aac69d8db902d607b46da840700c2345c1c580c31a02091409380651b36000c10a8da9057e01a40e781e9017e3aac69d819d028e03840f785751b7a181c12482c30afa2f9c239849b034a18b447b4249848a07b46da840700ca366c0308d170716049c034800304920afc64f4249839e052c05f81e8848b0e2c093800302fe327a0f6c7971b36049c07b876e824f049c3b7414f848a0bd412441298cda19fa093cdb91ada057c0018d6d024e017468b88c30716073c03580631b6a15ec0f6825f1b7a181c3c88dc108d2156c75a839b079236bc29d85810ed61df43a88f50824f35b40af8d6d0716230c3c88dc108d2073c203814f054601ac2bd81ed1b86000c6df839b079236bc7a78d3b0086156c29d81271a2e06bc09486ed0dde1df4391876b0f260972093c40706be0e2c461806b039e35b4001825f017636f4015860701aa16043b181269b87230c1c581cf080e053c151806b0af61e446e08d6d08d2000c0c08d3b1b8636bc1e48eb49d7f01b47524eaf8bf616026dfc4071b7e0e2c03680030dca022c69d80471b5e370e1ac853b076e3d126dfc35f0716118c2348f111b81327e10a8da88ef701b437bc5731d6919762c885cc880f1e5c3bd43418a9a101a13bc34104ed144e37b82ef0ebe1c7a12ec38b0f2237046e1838b00d6073c00186170cba16046de85130aea3ca212cc06b039e3ba42ba825904ba327a6ddc6070b011e4603580548ef70e2c6cd806b000636d46dc83ab0aba1dbc02a8dc108ca3c7c39c87570eda1e443bd8dbb0b011dee1c5806b00aa3704289865f05461dea6ddc38b00d6073c00186071b7a0b7c2ba81ee8edf1dbc6d44c9f83de0ae418548c39b361e5e0ff80028ef70e2c03580551b82073c00181ef0aea36f46e1865d8c061a942c085130cb91dbe10a80028587073c1618eae8ec71bac3b24753835e241a3a6c24b016d1cc60e782c10af207aa22ac7310f2e1b4c03f4055839e01521c0c35b0701114e22a845286df0d641b7472f8aba0e22286c075039e0b0c286438b8006085c64f40f7839e03da1c0c467071503de15f814e80ab15e4796400381ee36ec02a856d06be000c1cd81fd0702327a372c1810dc903de6dd80550ada0d7c001839b01ee366a38cc4cf08b51b8e2b6839586be0e06036839481ef01e41ca40559b7636d41ad80f700aa1b8c64f806900d635b46cd8567070236a433a86771b7237046df846705561c621c0c6e30702327a38cc6310cbe1e3c3be873707191b8e6da8003075a36e21c0c0f700d63d52170c7990edd03de6da8003073636ec07b86751b72370c6e083ad073e119464f8daf008e022c0bf82e11ada11dc28584fd162a230c1558ebf1b3503de6da8dbb1b5203dc2b78f5481ef000c6dc839f1b5e36ec1cd83ad193e36a45f38f5506ba151c023838106fe073c0f681ef0116163407b86e30cfa192c29a85e30b6618aa371c2c3030d1b6e2a0844d0c8d15963cb86e2892b1e343bd4461846a14fc1fb8f40824713ac284400b8016048a0b2c7ab0e320bba001cdbb08c20154001807900ee01b46cd8d6d193e059433a86771b7237046df81630556159423486310cbe1e3c3c9877d0e461b643778f3282cb01e46cd806d193e08046d4400388c201546dd8db500060594034806b1ada366c2b386750cee36e46e08dbf08ce3c7c31882ab0e5d)) (q (ReplayFast.packedGroup 6 0x1c477241d58ac2016c0178455071102de0058cf5016e07261048dcc816f002c67a80ef1be202dc0fe8dec81df002c1098cf4816f39ac0058cf518d2319c05a82171cca1524772824503c2077c0388d93052a0a4411c8d211ac60c2c12a815705ce364c49983470ea502d61498eee8073154c0f0400b98d2319c0058dcd008a00e403680b7039237b439480b50af63b1c13b81df0aa619fc01c80b5039237b416d8728816b07246f680b71cca00e407783cd1ca20f2470d806d001637340228c6918ce076c11580b50c523a8c69082151be2096411e84131a1902d605b800b1b9a01140f08553039237b405a867e839300e477380ee816b00e4036800b1b9a01140f085191d4a03bc1e48e1b1cba154c7378447079a076c05a80b71cca394430c8c6918ce03dc3948ec705720af410f830b047a34341f98b3d0876115c0e3c49b08e903be01c806d0016373402280ef03c2071628c8eb481df00e403680b71cca002c6e6804501de022a092c3211d0103be10a81ff1be237b416c8728816f1e1401c40b5815e103202ec12f01c500e601c8e5d1c7602d473283ab018603246908dc11ca100e602e800b1b9a0114686803903c20c8405b40399cba38ec05a8e650756157401c800b1b9a01142aa85531c3639bc33f803b1dbe1c9c76d838102ee364a05bc05d1d02091c05a8e650072002c6e680451dd20bf4181806b0012022c76382d90592149c0968220816b017401c8e3b001637340228e5d18d2319c2a481e1064202d46f6856700ca03bc1cf83a51c3639440f480c7019210ac6908d0d1d02094404680b715b23c2c2418735071903be6338c690016373405a8ded008a15240f08039024a348403380c3011603bc686805d064200e471d800b1b9a397414a817f1ac6068c6c98477033a119c4ed41259c76319c634800b1b9a02d46f68567008a00e472e8251024a07ec6c98df102ef01a40bf808a816b01140358ee4813715240ef405d807238ec0058dcd008a076c0ef85490aa6017404582e70cfd01760058dcd0a9239942ae8e5d0aaa386c1cf806b00d2019c6f68d931a42094409240399c76002c6e680451cba31a4633839b011200e470d80b51ca2031c06483d71a423434732803b011a01740ed81df0aa639bc76f87271db61d44735821503fe37c46f6829304b101762ae8e1b1a1a00ec0058dcd008a3974115805d03c2154c7378edf0e4e1cac76d86df0702026c6c9819b033a3c046b1405d9a1a386c0058dcd1cba0c847828357052a39bc6b1845d0346113402e40b59c7600e4041800b1b9a01146348c67082a0f6477285491bda078405a80ef83f637c205ac0391c360e6c0058dcd1cba0d5c14a8e6f1ac6150401e8d6c80bb05ac47840399cba0f4c72880391a42018427d817680730f54732855d07a6394430c800b1b9a01142aa81df03c20c841ae8083073639740618d0d048e08846d480d509f61d9c3b287690dce3b6c38e83810846364c1f580d90706358c222816b033a00dc077400b801600e41ea8f0e8073397401c80c71ca2002c06181d5029e343411881c5016a01720e2c06707921bdc3818e511cd6182c7328629077a2a4201cc03900bb3c446c940399a42002c72e805d0072394427d8177038a39940e383a50dc5071e27d81af02321e7a0e2c00b1a42017401c8e511cba13ec0bb81af02320ef43cf417787360f241ea8e3b0f1e399205ac1191cba38ec23b8467074a2a3201cc1191a42002c0ea8e5d01920f4c686814f0462057c0d780391ac602d40c082071be102d647e8919036a1e6427889230906248201cc1af011a08c401c819d01361b8438081c48017072472e8e1b1e22364c10581f3040e39946f68df100d6002c06380c907ae348468686e50cee01740468d631cde0a1c0bb400b9e22364c72e8e1b02be07cc6f6806b041639942b78f2105463b1c12582071be200fc2a181d51ca20ec40058d21018634340a7840d1e4a08c41f980891511002e72e84fb0762057c0d7800b0dfe1c9c0e38f2306de3b7c0cd8d63088a39bc0c08f3e801701742b286eb001602d2794c4a50a093c9620a8e1b03aa34340a7840d04620fcc48d4f2388920dba78ac65508b93c4610581f3040e39946f682451be13c3e1058e649e0b08546f84eef847a076a774c1ff1bd93b9e1e781ff1cc936a6033821503fe082c6f88ded1b9a3a8c1ab8e6b1cde181c6d44ee58ade152476acf211d8e078413b81de9da715540f04ecb86360d34761c2fd048d3aee2aa81de8e6f0e0423386c58d8a1cda74fc04503b505de01e835901ae00340bb46e38dc638ea3c2c06d0f0935b62248d6d06dd104e01d808d07e61e0c74f809c881b103424f841286d700f41b54ead8b8a18a212fc25f0aea3ab2751c25f0dd13a4e29d8dbd0f050e0603183808e7b192429a42dd85ba0d32287c03b07e6107c39f873d1d363b6c287476b80c21d4412a8f488e3f160432f871f0ed53a1611385348ef31de420f4e758ece160252bc1af08d6295a6e1cf1707113706030855d07121cd438e86191b5d36fe29185cc8ef3156439e871d0ef21da42ef85110b0136f674985809b730cf41a94db58caa115a6d7c4fb0841368e12a8da282b311240ac849286d711241b54da98a7216026cdc5370c1e160215dc2bb029935c62b98ea49adb1c9c76d86b29ad70d2c27981b88f07) (q (ReplayFast.packedGroup 6 0x1c04522819112b2364c547895d15822c1408d8333043a0d5415282cd05ca2cb45798685061a09d40f386c30e260ab275ec31d0f093a8e16683549d1b3a341454e99898e1bfa74ac1dd06ff154c2a7837e9cf702b474c4e6f8b4e130c34b4e6b86563a72732c4c30d3d397619581009ca3190c6e047458e8a113a71dc5bf0b6a14d270dc3110c861a4a4acc9591489319e1948c668a1310ac2844df1814e37c2707c5dd0d5137c6050802a8d4f3be43534ded8206116a6e6c4eb0a0d370618888f10d25319e2658c669b5315d40f547478f521aa2368c7470da20a3a6c9c4350a1525664dd89589adb0cfc27583510ce61a6a6b1c54f03c134ee18d87009a4302ac74842af83ce0aba686c50b051b10d41464cf589961bfa634c071005526ee174835492b326ec4ac4c678b863a72546c7a50e8214024ddc1bd03820c6c4dd8a8d13ba02ac0d1835506a60bf412382410b7e2a6e14a804f03c12a360a9843506a60bf454680ab13b12a3606780d30482019c3674a898b8a02bc12349bb963e26ec3cf89de93772a242a1870104de26ea544c4cd13b1276e03b8eaa8f3f02ac1e3474d8d0a196c13a874c8f0b0ce416f83508dcf0c7c38044b5868e1b9a177c57707210a361e78b0f0f0a2d14177831b051a12d43a98b508f0b0bbc18d82a516a60bbc25a828d085610c41aa831b16422d442fa8e9d0b92111412e8b3506ce1bfc1748673168e1e7c32d8e0e896b0a342658b50851b0bbc18d83cf0f0a12d426384cd06aa0d4c17e8757161e0b3418d8af904ea27bc5a283110c8603b4146870d0e16069c3d0819f0d2e025c2ce82468f0b0bbc18d85431b720d543c282e912e123c6746828c8f670424739479f96422d14246897085df0bbc3abc2e506a9125e32885f485df0f3c587842b05de132c18f85f51d3a152c2e8852d0a5e125c5a982ef063e10c421583cf099617d474e854b0ba214ac296852f092e2cd4291875704ba1bfc3378b470cb62c845a2879986ce11fc70746d381321b4a3c2ca5b037a27ba3abc2ef063e132c3a9c64f0be91d363d986aa8e030cec1a942ef88560bbc59a46f5899a340236cc65b0d4d0e3613a816485df2a6c2158431082a2c8457c8b51061a130c2d382ef168a0d9c32186970f461cec1fc8097078e0e32177c3cf161e1bd45a9833115362d443418af9061a09d421585d3082a1b6418e810112e20b441a9833b067a2b6c52d821d0322139c08d871b05de1c5437e82ad04a206c236ccaf9061a27bc1c684c70db21bfe27485068db3131c5878b530b4e130c5a3865b00161b8c25286d90ce60d5236cc45708b60d9407286d907f11bd654d842b0862105427586e116422cd44f7838d15f22d442d386d30dc62d12369c367097a1b4c1fc44bd861a12f404c86eb81da067a373c0bf0ec11b8e26385068dc30cfc75046d98da6067a36bc0bf04cd01fe744807e8dab15bc0f546d38e761bd2367c045011515962bb83948a8702ac0d4445588b6115c028877c88470ce416b86ce8827013c0ed43cf85be0d521e5c54903b90f1e2668770871b2a6c59a809913dd0b7619c82dc86d705bc224803d1d2a0dba16cc549057b01140ef429b879e1d5a0d0c049022a064c0d084b284bf01bc73d424581ba00aa06dc0db04f508f6038825e839313c40db402f89d61a6a016c44d1a75002e016802f0016055e0388ea2824f0594383828c81df18842c640cd8aa6077203fc5690b19015e2aa8126805b00b4005cded001607f467a402d801633d46908057019a08f473280ef1be200b412286771b2639bc0e48d6302ae08246e68197073601fc72e86d50db2112c74d8eb709263b7c233829a839308f473280ef1be2002c67a81c90443013c11042b989e206e214dce1b078e38ea13bc04f0aa60a6c0f04161809a0df206bc55500a60e0a066c5f9001633d4690802f047a39943108e5101ae07246348c6700163b9402580cc81af03bc6f882451b2600b40058cf500ae003c03c8e3b075208246e681610a9208840f0807f1ac609f414b86d50dae035c73786e70e3a03c420f8445089a0fac1c18e1a845316641144231852e0782093c0531e9500ce2a383d100630134093402d801633d40168033006237346b182218a920a540f0412580ee1c0a05bc54306d901661f2859a805f39ac0058cf5005e02dc02c8d0d0096072205bc00b19ea08246e680531c360ee472e4059847a3994016800f001633d40fe8213041237b46f88dcd048a014c0278d931c36358c02c815700fe1b5474d800b19ea075471d83cb1ca20fcc1b58e5c805f39ac0058cf5016e343401782b9044237340058cf50a9207840ef8125042637c2092c00b19ea04940fe8ded0ade0b6c0f54221801633d41cd821103ee39946f682211c7601e43814221801633d41d68e5c805f002c67a802f047a39940b08dcd03ee08346f68df1048a056c6c94161801633d46348c670a9207840b08d93046237b410082211be108c603a8ee48443002c67a82951ac605b472e4161801633d40b081571be20a546b1402f801633d401782311c760884690805700fe1b4c2b282770573085c7324277801633d4046805704ee37340fb8ded00f21d3475e4277801633d46348c6703fa37b403c8ee4844308f41108e64847b002c10b8cf48463002c0ea8cf48443002c67a8c6918ce07f41048ded1b9a) (ReplayFast.packedGroup 6 0x96c049474d865e1774271874c9f6b0cc432d8efb0db13ebe120854f1f5d3ece121804b1f6315240f0443d8c9610f27d7c04503c1394626280ed1ca13eb6021810c9da7014c7694fab80360432329c6530a693ea612382431f4f012c01c4f5986c60d7422b45eb8bd63d627d2c5750bdd3e8e007810e9cf339e4022829c9f432e143488b809d4f047c08d8a6686e70dcc7534f9f83a2073c1314e79853a39e40ef4f9d8cb61aaa7cdc5230b9d04fe09f813b00553e667c6807504c13e3613382610aea3c82114cf8d1dd1024e04982288213195426981089cf30a742a982a08213042473c48cb853e153c4654f97899e1022653c32f066a2c5a199c333066a29c2107cca7192e083c6584f95831e144a7c9c5e50d5d16ce2f085b29f2312b425084589f1f13cc73e4f8d853235b233dc5790cf53e2e3a787688523019c0358260847f08fc0d5423b86420a4411d4f898b86189a11dc23b061501be0db806f03713e1e3cd87a90db13e165b9821516fd3e0e034814685673be41594f81871612ca7bfc06902992c166d48b050d5d3df613382610aea3dee0358f209ef319a434d446d890211b20f6cb0503da002403a84768567047c32d82b28b5f194477445ad8b863c9a288c5af0a2216b22d9c5b300b13dde2b8866e9eeb17140a742ed83de178417645c18b8218ca255c49d095610427b9c68d04460c2a212c4251d593dc631886c689b7136c2594f6f8b22090a7a3c5191e8d3b1e03a8ec69edb03d401549e3836e39fc0a6495192a22c5408e8a3c8d8f1b1c01648cb853e0a8402781de9193232446585348987130c26289e29eab133c1b98f5508ad3dae1318f6b04cd3a167418e8506153dae0388f209ed3162c3164f6786ba0d7c1ec4f658042053275fc3e31d7e0f627b1c06b001117c634d85f103dd3d86148830a8d6b13cc1a586b49eb317b429a4f5789a63d623aac3230ea93d56255840892bb16844ae4f4d9d76077c02283e28c7f18fc28b45e38bc6179c29a4f2387ae3d32364c3b90d91383e19a8e0e9d5f13747ab46dd8ab23aba15dc3110db907561d481d4807b00f479140df81be0aea36cc3310db13c9e1928f54816f00fc05b4e1b897e386a475c31f11d51ece1dc8f26805b00f40164543864e150a3aac4d30f6502d602580b480c7018c3aa4761867a1d822efc6010ac209542c785de82030c740804ebb80a63aea596c31f1659345e1ea8d169ebf0cf47874f5d89da141a7adc1e9068209027acce730352023c07d46d989c61b625cdc65508b503fe05580fe806f2e745cd84b2801b023401b800c9eaf11f4236469b89e60d2c34d4ded8caa37b27aac65108853d460dc86f898d3098c133808f18d13d3e26b81a88b97172c3194f2b869217a435747958cca3caa176c34b09e607bc34d85e51e550ad61a5879485670ad417682b283e307c40db4eaf8a6e3aba7a6c56f085a163263bc06901b205ec0a64c7598ee07cc63a4f3988021732060c06f01813cd642d881d037e1fda778c0af0b992fe612a8ada97db007c77846c982da1b225f4c53b06d92f861e28b71880207a25b6c04b1e691e1e3c3864696d72f845b58b6d03ea2dc236dcbe91e722df2363c6c70db52f8e0e081bd13d92f865f1820d04022f825f1cbed03ee2f8a5f4cf4d17f207dc5f44f4d840a08445f04f3996da07e45b54f358a9e08fc0ef425784ae1eae3d58a249ddf113456a4ec5837a26f22f8c5710be108c62a98230985f003c0604c1d898a0c5c34a478f80f23b1239fc0790af61cfa23ac05508e903c61d3878e801b003407848338a8a1632333c66708e5203e303888e85ff153402383d31e690bde17b82ff06a51f8e10580028e7f03dc79c400787e6001a36ec0eb1ddd143e3368472883f1f8c40781bd1065001e1ce803b083e143c39f80070dba027260bcc17075a0e8c60e4c17982e0ee46174f498ad217ba7a2c52b0ba91dae046876a9e8701447804f3f8b223baa79dc35d06be0f7a79cc05508ea3a9279ac40105852c763528b1c9e67148c2ea4f318c46163275cc08d01391dd63ba8eb906d93c4633b863a8d8b11943628f1e8b7b16cc2de85349dcf0cac26c8ee71d3a19247884f158d1a165c259410b82163c52796ce91009235b20a0c13d028200aa792c35d06c21022788c5bb0b6214d20a1c34309e2050c0db4133868604cc0d9413589e204d40da4f0f89e204d40db4f0b868604fc0d94f058c3e3cc2777c4bf0c861a5c770844f887212042274d6d89b235b2774c4d91dcf0cac2fa4e6b89b239aa134c66709de1a6a132c26905fa099207fc32301fd1a7e25b8a8d0d3d3b7e2e084089cef13ac1a486989cdf02b47484d6d865639ca0d2c0ad03492cb62658e9c960b15e40f54af3863e132c6b685f485bb0c7c16e4ac1863e3a724acc4e7066e196c4ac4a8f899a3732522c07100111d163a287a093bf0cdc27386a891d70cfc1a840ff81fe068a37cc9bb11d50b8e19d82e286270c4c25e86430df21e9c737495d89861a52116c22d0511256609086ab1cee06c2475c95911d62574545831d04d609c41a9833b15852776172835092bb23ac4ac895d123209c44af49a98a9e07724aeca4512b223ac0de89a904e2277a475ca45151e0c744ee88eb037e364c4ae49dd948a06f40e08d9313b92a3e52289590e022a3c0e0892f923209ac4974a8f8f0a)))) (q (q (ReplayFast.packedGroup 6 0x1b40458fb906be1a3425883090952128425681cd0aaa3b4c7d3847903d2167c76e85730206116c1ab9001077a403207fc04500da022c7dc830705f20c040e68c211d7615547698fa708f207a407f859f0ae6040c0578a8917f631745e38b9f04c6091c12982ff1882182c0ce89c28ee73ee40e685550b3e15fe0fe8bfa846308c47dc81c5184207342aa859f17f60e6c02b81e91da615fc3b98c5e8aff0a5c2bf4773895a18f438c82950aff08046074231838a0e6c1e083c3200a15fc10c820504623ac45f8423186be0e1434684b1061212a425081cd00a63aec2aa8ed31f4e07a402b822b0b3e3b7413e857307d611145598bef18062ffc1188f4118021dcc31887868b57163c2fd85aaa00b07141c2839b183e3b4c02b865520092f860e28b7507363ee45bf900716f23aec2aa830705f22f847fbc031048d07167fb81c5076e403a808c1ff16dd403e0e6859f201b07fc5fb41c59fee0edc1dd839b038a01b45bd4ff79f720e6c7fb8b7f00da07147dc8ff716fe0e6c036804506be07342cf81e117f6402c62083b11899402e0e5827d0116054c1ac83070962031c0648bb3173e025402f802b042203545e3800d089231327dcc1cd0a923ee27fbc3b91899167e346868b06be3fda002c59f000a145a804c3a100593ce634686870bf218643088b791e722e02803c3bd16f51c3e29d83bb0e1d401629b853918ca311c5f08c389f731a34345835f1f712ace5fa8bf117e62f845fe446b989a0ebc5bd42ab855611ac5595003a0062dec61883a3183d400e8018b75075a3062801c39f07722dda1d9d003183e0ecc61f5003876e0ef460d4ab384a62aca800c3070602098c18282c718922fd46058c45054e181c1298ab71d5a1e240f14fff9ffe0e841d58c1e9fff30c41db8c189fcf2fd40328c2c82f705ec77e4fa78d1a1a2c0e6835d0aaa14d229ec53d088e0fc41b44eed8aba157c5f94cb98a7614e46134775863e17d2397c0610e5d125e1728ef2864b0c9426584968acf0a5c7d3449180d2010c2484493892633646fe83b91c61124e2498ce907463842249c39f075a33320b1c16308ce124a230c5671dd907661fb803b0eea118201fc03f03b132de1a581b6995713246e641f583ea3272654ccb7073e32e264eccab073e32a264dcc9b073e32726d8c3a31b61260e18e8fe692bf25e44c1848912bd3ff626784569ff719d41aa4fa380363e8a7ddc0af029d3e7e6718ce90d22339a7acc4c708ae12942834de5863e110a3a2c2751f751cf6268873d0d35170618f85c08b6f0d24357456d8ada0e4202cc5b700b108fe70d86430e8906c619b81b08477064c11d84a1047d03c603080f08c9b0ca432644c38972130a6eec4c71eb936d618d8db898d33e7c63447bf841607cc6ee437586ea1fc40e187be86eb06fc0e087ba848b26940e18910821719547ac810b1b6a091422e40fd8caa0dd407e845a9a3b330c1d98ce09207240c0e189949a33379468c82531a3904e618a8692820f04e408342c985e20b22444c0f5111211f444340198032003c05840f58906122445a405d81ea01727fcc4df09c213745354ff78af614d2190c24908e508fe1908295047d3e166ce8dab998636ac67046a78d4e33840ff8cae995b07cc1048cac9e8b07347a24f6d877637fa7b0cf850426085c6074d9d9b3a38241d18e2a9e8b07441214f339b3a330c6d5c3a119a136761d783bb1be936662a785d480bb110402e46a783fa085c6f042b786621a9c15b4cbd8a3a3d12286c50d195e07cc650450d841207f46ce42bd89ae10220f8c5790a1a07c2054c0a9005509e62a782bc80bb09e402e4ca38a323cca07ec0fd005532667108e41075e336a149c54d04b908460218f6d0115083e1498f60841b08346518c9903f208441074ca3841a0864101820e993332641028d98841b328c65e81f5041a083a65ecdd303ee32f2651cdab1b3e08046514dc59b8a3fdc0fc8211195d3fde65082051b3937166e28ce103ee37827fac06d01a1379612a82511bc93d3e0568f4e855f0cbc1574f6580323d927f9c4d30a851e3600d800f0229194e325865289a313443c64d63848e013c6b14ff19d7626a4781840c9fdf285c0de89229fdb383c743895c9fd709d47e64fe99e06104c0d149519d4e25427f3c4d303513f9626984589fc70d2c7bc826902993f8632180ed19153f7e19f8b5c8c9b172432684428e7b16dc39e46eb8ea63f1a260c30f09821baa0c1c0091ec601d40c1499f831e06444cf4fdd89a2115a7dac1211f693e761988f9c9fb70c6c3c249f781ce27da7ecc0cd1352110a7ebc01b02253f5633681489fa70c7c3c24fd1863e1d4a478c8f11f913f3e331866b1c753b762bb8edc889f03ac2274fcd843a0c343614fcb863a36e27e4c3110d2d3c662928f18896713d42594fc79ada3cb408945cb8652172a753cea712dd3f162a785cc85630b44158438d865e0e3231cc639088209ea7e1c5c31f52110a7e0c3311f3a196c08f8efa9f7f14a429785ee9b83190c25f80eb1b813ef616882889f3b138c7ce49f781d627da3c0c7811c351d4e26887529f77047c7da4b5d86360d4a39ec7950b8f13542e344e589ca2d7233ec64f0cf9171e2e3864d080d18ce26a86330bea16dc2e3873c9f7315b429a4fb785e60b223c6c64f080d1c6e385871a84b70ce4334878c8127) (q (ReplayFast.packedGroup 6 0x5ee0bd805f0cf10a9e03582bf018e3e347b1417b82161e442ae800d054e0da4223817a86d3085460342a784921e4410a8bd082f7057c39b410b82f6042c10a8c0c830308045fd417b82f6017c1c28c4d18aa15740c0867318a6307c626853b001a31641538bc5005a3a6c3b386170b010a9e626800d0d0e2a6c14a84130a9e313c3068691165e04b41ef4181989a10cc23d8c1f001a1284256804506ae115c62982a7178a1b9414a81811fad0a9e2fc853b1b7a00b2002c53b0c6216043b38e9b1dea1c3c1b783690c8a00145c040639e2e018a0bdc2a70bf2017c626836b02f611ee10b8b7a87671d9c36e436b8cb2017c34042a782160dac153800d09520c047a880c709520c040068f5118a22dec0ab820517ed0dae153805f070a00343448c4d183e31441ef804506d60d5c62986311d122a6c0f08bc504fa1b1a1b5c68d0d1230341018fa517ed05ee0228c1f0a76158c00684a1095a0d5c22b8c530b021d9c3b28e9b1db640240318bc517b20a540bd42a9976a308c030853b1b850a9e1c2805f02161964006868918b21a943018b3107be19e41ab86808217313402fc68d0d161a240e6854900be0a9c2198427086201742c385350bde042c6278c510552315462c82ab8d4a17f446d42a98d0e19c462c8c530bfa1a4446b410b839a1a2c34685490a6a00945f684a1002e3ec408586890bde016c34382ab06d60ecc15488d711b622ec464844708d71ae461542a98ac20d6c00686870552176c1c488b1114e1edc39986410c7d0ece3438c2518c6111c44c88bb0b4222f21b5c36b18da19c4635436b839a1a2c34685490a6a1a1c344836b0ce231c463285fd11ae236c35c88c886d7002c6378c2904ee2f3463984490bfa22ea155c385095212b432c846508e622a2154c6870d12229446f88c10b42308c6278449088e2f2413b8c64854f1524077805f054e0314155856f05520b2e0fe8bfe8553003434482cb0c460aa459185dd16410b2e153800d018a0c1c17c8247055209ac54542ab8a921a34183868b05f2073429a8f31002e091c0ef42a9854e003437c80bf15790a9e00684a906023d4202fc00d09520c0402f83d704af031c7a8405f8a92017c02e8623084e1524006830706021a1c34480ef032e2e0c5b7826304a62b1c5618ac50d6e2e2202fc23100be2e02118c2d9025b0c1c17c812c80bf2dd429f805f170a2dd42a4868d0d16128434384ad039a08c45c3856b0a6a2e2422b8b7b1f42111c45e4231970a2dd42a48385001a1a3434584a9094212b40e6865908ae2dec239844708ca2c9445a81bb8b0e14d202fcb75001a09dc5b48b7b0cee19c45b98b8708ca0daa02ec68d0d0e188c2e6400d80be08c47d3856b0ade3b4c1cd8057001a01742548301060a12b40dd822102060b1c2398257054e2e1c1d68c54854f0aa45bd8b7316de11940ba82a7129d0aa61d68c0d04022fda12bcb7717e608046044231801a017480140ef8ad203ba0e2c4b10942102c5b68408837712842568b9a80bf017c006805d16fe30cc1d6846a80bf0174006805f16ee0eac5bd405f875e0f0c618400d80ba011402f8fb11da600347ff8c32825b0324123400d80be3b4c0228fb1001a01ac0968183184104b61d0839f1899017e02e805f038a0e6c02e800d00be3aec7d381e906020c1c033806b04c201a417c868901022a242f9812d185a2ebc5f981bb186d04b6180830704c21a242f9812d035e2f3c5eb8ba917ba06ee305825115b506be180830704c21a242f981af17ea2eac5ff860b17f106be25486890be60c040dd81af17622edc108c60b04a62b6a0d7c6890be612a41808305095a09440d78c5d0ad60b2c23d87aa835f094425484ad144a24cc56d81fb023a182c6058ad7188219d423d412d874e03560ff8bf480bf0034033806900d6017418382f901aa0324096805f0742060c75d82ff048d060e0ff8bf080bf0174006806700d601a406a80c9025a0c1c00f82f900be2f6c16c824705fe2f4c1cf8bd880bf04b418084a903761a3434584ad039a017c5fd8bab0a9214d42b5847b14ae300a02fc12d06020c1c130868d0d1612a418284ad039a017c5d985490a6a15ac2b482cb08f62ee41558bb680bf06bc1288301060e098425481bb11fe0c0425481bb09420be40d4899103f6060c5cf805f033a0a545e341838d120c0425481bb145e1a343458305095a07342a485350ad60b2c23d8a21144e095c1548fc0825b128417c81a906020c1c13084a903762ebc5f98bd5172e09440d7899111fe06740ae81ff178230241108c3281ab0204006405f97f607ec607400d808a01741cd830705f200341ae851f0a4e077c0e280c9048e3ffc7988c4d18660e7c610400d860e12c400682310192031c04a400d808a0e6c045815300ba0c1c17c8301060a12b40e6802b01aa08c406480c7061209f410880e302fe04b473c8f8d048e060c17f800d181a07ec5fb400d87662fcc5cb8baf18322f040e5805f06b2112400643b3873e2fc40fd8c0684630e6c022808b00ba128425681c51da637b402b41c5838a08c4618839d187d08c61d8839f1859071660c8c1b074a307a02ec39b04622f84022806d01160d7c18384b1039a071406480c7012a00ac184805d0f2d0c2618382f903b607842a78246838b0e6c0e2823117c203fc1d9839b038a08c45f080ff008a) (ReplayFast.packedGroup 6 0x3a6c28a8e74800300f40308007000231040388c4701e2018a0acc215181503c60068b6d0a9e085c10a81ff16f2302c5fa80450f222a6c1848c49070e2f0a031c007007a310c0008c4100c631142fd858f070a01840388c470a7615741ad800d0c52085c10a81ff16f2302c5fa8791189218c436e87670a2e0f644464063800e00f462180610002310429d855d001a085c10a81ff0c222de46058bf50f2215d462486a100c62f5a038c217042a2de41ab8c0a8003001c030803d001a1524038827700022f0a038c03d000e00340e2854901e206ec6228b6d17321dac5d8868d0d1607340b1856f00e23c8429a801703c20b6c0ac4163800e00f462381c50a9203c40dd8c4518961674030800d060e0c042508689095a2fd4131825303f6302c1108bc308be11345728abf10b21a940b140f18a92001c030803d0d1a0c1c3458301094212b40e68249188a03c429a856f17ea098c12981fd03f62de460583570442311c5e1845f1ddd03c6003803d1896001c01e8c43002e026c18382f9048e0c040784249800e00f462185490d1a0c1c34582f9060207342b48535002e026c1238c4b01e30d3c0038061007a128434384ad0442159c5e1845f188e113434888bc800f0034346868b0d12073400380f10a9215a41b7853483771a34343861d0b9903c6030824907e20fcc0788c5b16da2e7a078c00700c209241f9868d0d161a1c344838105522db42a781bb17163bac5d380f111621ae445942a9800e018412483f3070215741f883890bf200341544389807a07140858c5b07021a3418383010d1217bc2f9857504c10e060ab81bb03fe085c0618b6e837707fc5c8417b976607fc5d5400780c200f40e2800d0d1a1a1c0e6800702f617e40dd8c6316da153c2ea8ba107e60e0462e855d1d250e0634582110b0638ea108c58b110106ee03083f10b3a05ec01e81c50c5217e4006868d0d1607342a4818882f7001c01e8061038a0034346868b039a042c63183f102f631742a48615113e06ec58d417b80c2001c01e81c50216318c1f8860f1669001e01e81c500c20e140bd8007001a08440858c5b0c0a0f64590410b8d1a1a1c7e24007807a0714030838502f60034346868b09421a1c25681cd0bf20e045b6854f0baa08ac00383891c76220c44b83dd07e608545c98a9b06ae117c0858ba3089a229a1c4c06116da00f40e2868d0d0e153c2ea822b000e003412483f3042a085c0ff8b9316ce2e4454d8357008a15e40858ba303c22e941c3c27d1ee1092601e81c5070a00341244007800e2e7a1c0c03d038a01840bd862884930f6458c417b801a1a3434581cd0a9205ec29a88830b16182c457417b8a921a34343856f0b06173410883070602098c0bd421187e217fc59a417b84222ff2030c03d038a0034346868b0d0e1a240e6817b184215240308c230b9a18746128c2b049214d42b5858518521a94591406182f6308401e8c1b0d1a1a2403085f90bfe3d246124061882630942b0803d00c205ec610854918360714006868d0d1607340c4838107ea1dfc5ca87390712016c1c3441380c216740bd8c210a921a34183868b05f207342b48535002e077c123815717e207f41c3c0c316e90e060bd8c210a9200340e683810aae15a42b78c2517e2163c79743818d1a1a2c29a88830b1622ba0c4cb351632225c2c2853480c305ec6108549007a306c00681cd175a01840c4873480c30184346868b0d121acc1c4875117e2155c6128eeb06df17bc124c58b11050626346868b0d0e1a2438e84950842177c61285690a6a22c423588b282f700f460d800d0aba05ec5d6872f0e721db40068215042e18646038b7506ae32e42c0417b8aba00f460d800d042a085c0ff8619180e2dd45f8806706ae015465c8c290b021d9476d838708ca307a000cf910d161a1c32b86710cee09f461f8c49181611240004037989e2db401b41638d1a1a2c34381cd0a9214d42b585850b9a002a085c3f107e62f245b68b8e80bf162c7b3403d8216017c1c2800d0d161a1c01e83df02f630845bf805b02c6154c13b8f91178e195c364816d08920a5c0c486c5181e3184100824917f5058e02f817b184200f45bf810b001a317c22387b30e4e1cb476d8eb70e46058c6308bdb049215fa0bdc03d02f6085c5ba417b80be00f434586871ec205ec16bc55304ee0a9e14b8f910cad05ee02f810b007a0e141ef855d1ec214ec006868b094212b422b817b0a9e2a6c10b8b8516d2111c0ff802d110e2dbc74d8f3f0ece36ec5c1417b821612b4250845700be00f41c283df001a05ec10b8b8482f705bc343844716521a4410b8b8882df085c5c0403d807a0d5c0ac400182de119400086c4807b042c02f817b1842317c01e815985f20c041a6403d8a8200340968bc7007a1c9c3968edb1d6e0a9c5ed846702b10a9e022800d060e12a418082a702fe2fec06380c908c206e4184846305ae052a0bdc10b001a0c1c180855d197205ec613841307022f7c1b782a70ac707fc600436f82f60dba209c00d0e663a6c01e8bcb025a0dbe10a8c12825b2a6c14a854f025a104a0bdccb90aba042c006817b06de0e0439c876d0b0207fc30b8c0486df05ec1b7847b83fe08545f7436f86de07fc5e7436f808a003418383010d1201a40bf808b0866031c06482610be607fc5c88bab0ed62ffa1b5c4651805))) (q (ReplayFast.packedGroup 6 0x91c769835d094212b40e680af014207a404180fd01ad01562258b44806f000475d859d060e0be4123802d1f4e155c0068fb90ad215bc30a8037015e345a01bcb7717062dbc2c782531e6e1aca01ac7891da500b62ce802d082a00047d380351f7215cc314403580023e9c2c180011d760c1c17c824700f610541f080af03d100b603d859d082a00047d382170ee6185401a83e1005900d62b5856f03fa12a4256847317e62fdc1b58b46805b00042aa84b1094212b40f48057081e3d842b3800795361c62002ca9b08b500060038415000a01ec0008fb9005a0f8c758402d800a00047dc82170afd0006000802d1866085c002402d800a000460c803500f6001c20a81c5001a1a3434581cd0a9200dc61a853f07e20db4395874f005a08ac02a8c370ad214d41ed888080ab17fc7a0402d800230640038037186a0fc40028035001a14fc1b687270a920d64346868b039a0f2c04d80170a6a15bc0e58bf31872080414b8c08800b001c20a81c500020034346868b039a00142a48fb9183200b401b8c3507e2062201bc0011f7230642a48007082a0714006868d0d161a240e68b6d021606ec5cb8c3707e630f410885350ad6161458e8c3a805b00040028fb9000e10540e285f90c2a042c61a4005800200145bb8001186605640008c33032e001c0008c19005a30d4006816f0f2230e461d855b00ba30c2016c001183214ec0038415038a00345b6810b00c22e5c2fc822b00760fcc3c1872b1d361b7c3b38eb9175e05640ab8c370ab21602002c1cd000a00b401b8b810a9e00f62cf9010806f001c20a806d006e00f4631857303fe2ff410a8c1100f23afc1cb403d86be1a3434581cd0a9e167c29a857300c500de0e680371846153c2cf8182806f15640038605001a14ec2c087671d361e0c01e84b1095212842568036807b00342ac80070c0a14ec2c087690e3a36ba016c00506be001c20a81c5001a1a34183868b0602128425681cd18b630845bf8b6d0a9e2e7c2cf853507e62fec2b98c5d04c6094c55d838f011207ec6268acd1262303c240816f08ae2b2a002c35f000e10540e2868d0d16128425681cd000a00b402a8c2118ba0fc42b985350aa6317c6268457088e313420a84a90942141401e405580e230940c181cd0d161a341af85730a6a154c60f8c27000e183c29b806d001a1ca4151836901ee01545e98c290ab618c4234871e80e301c403681cd0b3e154c394857b1d4a04a403cc4a9095a03dc23a4071800e0fc4307859d06be10540e2868d0d16128425681cd00c615cc29a855303fe30045fb8457088e18bc59e405d80ba14f2031c1ff17fd00b6002835f000e0034346868b039a2dfc5c18b750ae614d42a98b85005a366c3b38e9b0a7a2dea016cb7f0abe156c5b78b8700f201547b04005800e00b45ba83f106b22dfc2ac85370bfe17642ce835f082a0714006830706021a1c18284ad01aa07643148ad116ce2d04096826300963d8403980f700aa31a40b780e3170e2e1414a80050c862bd2016c0070bfe17642ce8415038a003401685370c5203c41f881d9025a030c0318b9d0aa601c45d1412d8bb20c1c18082670f1e2b4412a817a81e317fc2ec8307060203c406182670f1e060a078c59d060e0be41238b9507ea08d454a4071825a14f202ece9b00b9018e02281df045614dc003800d00c62e541fa86dd1f1616aa031c04503be08ac2ac8537000e00341f885ab05c201763b38d9a805b001c2ff859d18420fc4016403d89f62cea016cc210bb2001c20a81c5094212b43148c4d005a154c62f8457088e2cf2016c00d000e10540e28b1b0bb20c040e6859f1e9a2fec745825315a1001e000803d000e167402e802d00e230cc0318b7e80e33ee41188b76805b017401e800700020034346868b09421a1c25681cd00e2306461983590a7e1524078822102de2f0422f8c39005a113439381cb0a6a058c45e41cb8aae15a42b5856f186e30ec5f9858f0c62072c36040f18002084c604407180ba3ee403d8f6103fa03c45fd405d807a001c10b86110afa000402e8071032f0854604407180c63d8202ec05d01e201c202ec0070a6e00040068b7700ba3a6c3b385810ab63bb43c88c3a82df1a2c34382d682c71a4461e412d9d360eca031c00d09520c0403140f1895212b439f40d58496094c3c78b6e80bb000460c800d06ae30e4016812d1781001e000800d01aa306461a854f00ba30cc0788b77008a078413e8163186e181c10a8c0906ae0a5461c80071781058e0788b7704f208ac5b68b9700760174619800d0c3e042c1f58be90e561b7c75c8baf02ae05660ff8bf281e3017410b8c3280bb153c02e862301e22ddc0fe8bf3084e065a078c00d060e0c041eb8f2301de2fcc61b826304a62b0c3048c3c81ab07341af8fb901aa308462d854f0b3e2fec0fe8b7f008a01b41e6900b03c103560e680710b3e153c75883cd02dd01c600684a9060207fc10b8b6f00c70f3412b403d800207346168fb9188200f4621854f0b3e035201ec03d000230b47dc8c4100c6311c60d853b001a01c45fa872901ee0a8c1608bd7189218c42ad86110b021d943c5865f08d230fa038c001185a3ee40ff8c4080c700046168fb918821a2c34381cd0aa609dc2cf82a717ea080c60540618d1a1a1c6cc403d800230b47dc81591881001e29d802d0d8e) (q (ReplayFast.packedGroup 6 0x163c6508c87046616a43bb8199007e081c1438cbb0cee339a038c05d06be0d74078803d0a3e005c071862300e23c9c0f086771936081c65440e386be0d7407e80d5873e0eac662407181aa017404180e301e200f4293851f06be007c00b835d06c6188c793840703c2126c64d847300e219d479081f51951020e327812880bb0354455835f06ba124c04186b911660cfc02e80f50906123c4dd87de81eb03c401e81630c4618847cf86710d5d020e078803d010610b40b1835d198600a400b836301ea26ec1aa867705ca1174083c45709a60432041c52706be007c1ae8483091e231c3f4810705d23c8443e8ca9193a0b3c0f3887100c6217a01ec03d0105058e1af835d1b55042e29685270a3e14c408588c9119e1adc469410b82161aec35c88d68217236c35e88de81e303c40854159880a3a42096c51f0b1904a61ae83631fb9042e28f852707360d741af8f330b1a3382081c8af0d7a22c207fc8bb11721aec46040f5917a0d9c45040f18a3e149c1cd835f01ea0e7c07840f586ba0d7c1cd85270a3e32fc66183ab0b1a3312071c0f5118a11fc45c405d89de017206ac35d0736149c28f80d501c60e7c1d583ad198a163406a8435007903f665f80f7876e334a071c0d5007a10d406a835d06be0e6c293851f01c632fc078c3b70b1a334a071c0d506ba0d7c1cd85270a3e0f0c1dc858d1bed03561ae835f0736149c28f808301c603546ce40e386be0d747998ce101060e6c293851f01ab10d42c6408386be0d740418cc319a20e7466d408386be0d7404183a9076a37d2041c35f06ba37fc1d18e2080f70d7c1ae858b01120f7a03cc58b07b101c61af83630a1d01ae1a381b880cb007c00b808a807b00f41af835d00ca32fc1d28cc080cb0ec41cf8cce807b0ee401e40638632125a030c6cd0c3501761af83630ccd016e04483da80af0d2c02ac31906a5014e44b841b115d00f61af835d077e0eb46f94037838206fc47b40358a32148c2e8402d82fe3dfa006c31d0e01002e18a85a309721a52003c6df0e560dc2002c4cb0ee9000600280070016302c00082151881000600380050002002c6058fa70ade07ec5fa400b800a001c61f80011da609f47d385551d76003425084ad052e2a6c623845b1786035c225800b188214e40168c450c0e3ab4173816b12f100b62b985750ae230b47f380531891002e0008ed3052e155454d84a1095a116c02b85871f4d001e00580011da6001c200865501ad002e0008ed3000e3aec18382f90caa035c2018246800f0004003855515361284256845b00ae109c06b400780023e9c005805707a60f440038c0f16fe19ec0c040078002002c02b83d107a63e9c0038b73040619ec5b740078002002c02b83d11f4e0864003867e801700047d38ed304fa0034222802d07a60f441e2800b16e6303c6068c13181214e402d8053000e3052005c001005a0f441e98fa7006a15e401b8219001500de0008fa70af206045bf4035800200b41e88034805b000417c85551d760c1c5b88ff68017080c5b740078af208145f74005800e00047d38005001615e423d400b800a002c003857d006a0002002c00b006e00042aa84a1095a0d5c002400b895200042aa803708f212b47d3800b0af211cc75d8057000e15f406b868d06ba1a2c77584250c322d1c0168c3718da1194628402d800e000401b80d7001618641f58ed3001a00b41258778805b108c7b1400b80023aec02b80070afa035c00584250c32155401b81ff08f62fdc1ab8a9b180201545de400b800e403400085551f4e15c4003857d0016018401e8277153619fa005c4a90002155401b8479095a3e9c2b8847301ae001c01685571d76003402e800a80c300dc003844b0ac601761ab847a807b07fc5de400b801631942e2803c801714e430c803d0b0217143b28c3517fa002c76d80651e3d014e3188f1f1dee191a01ec61916ae07fc1b58bf2800f00dc01680011f4e3b4c2aa8ebb09520c0425084ad007a001c1ea8c5b186631345b68b9f00a60d5c54d823b18be116c5e380d70896171402e80610ae231842398465033a27d2030cbfb060e0c041318c5d0c16094c571405d989a30cc25484ad0af2318423984651685014e01b8001000e0f54626803d186610547d38ed30aaa3aec1ae868d0d1612a42568c0f03f62fec775857918ba3184239860b08ca2d1c756878901ad001e01b803d00023e9c7698ebb00a607a402b8007082a0c1c17c805d02061244045806700d62a240d78bcf03f62f4202ec2f9060a195415040078002015c0f480370aaa12b41ab8006807b00041b283c901fd00de0008037007a01743b980011f4e30cc2b781fd17e5017610b803d800200dc2aa81cd16ee3ee401e4037870a10540008fa71da6155425084ad006e15bc1f080571ec20a5c002403780023e9c2aa803700ba3ce43058b7f0ad22e0a02ec0370c32182c165800100c63e9a01bc00d00023e9c01b805d00c2018e2b4857e80c300b40fe8bfb17fa2ffc5b6821317222fbc0ea8221177a05b45fb405d860e0c045b78b7f0ad2098c5c18253157a161456d4037842e4042016c0010aaa0734016803700ba00f40308b76807b00f45bf4061805a00dc02e8b7f20220e1401b802d00ba2dfc30780010b3a10542aa835d001a1a343458eeb0c520f84590405d80023aec2ce830705f2) (ReplayFast.packedGroup 6 0xb42ce8625007a017a07fc59d005a18ac029810680bf210444085a5111d014e1ae835f07b2017c029816f021605bc455805300be08c41ae835f07b60b64001852d0a3e174401683631fa22b047938de5033a126c33880ff08e6060423e8e431c8a0aac723419d802e0d740128e6b1ca602c40ce82291a11042e296851f0ba222ac0b68e530462042a029c16f1156017c029423b805a18b211bc2f906020d4a114c2371085080e6568002839712fc21c80eb047d020e10481f3041632c2016c02d02de22aa03dc32b047500b612480790a5a149c2fb800d005a01ec041824900f214b42938017004a0dd40ca833d0bee0a9c05f84a9019e0344058831b04b1062619e8e96826716bc7e3407b8a4e14b412480790bee04cc05f807b026904ce01685270a5a092403c85f70106033c0688133011204d601e86f88267007c00b8025068e0a9c09981350366126c7c68c7705ea087c3c9418190d6075c423407b80f609220bdc897082e220a041c0830632092403c852d0a4e038e38085f6815b37240ff8da6810726ec0bd8249005a01e42ec8083045202b43f487ed09be038c3548331079e1f32071c7c906220d743d6879d1c361a4c3ee863d01c61172056c1c3030202b43fd4181805a020c0bd8029002e06040c4810d015b092403c80ac831313dc0e581888303020c0bd82490c42147c01480170a62195c089818110123f2c0e0882e83030d7c1ae80eb1aa6355c6af8d690742190c2198892810705ec124861f1cd6134404181810f7620243fd848b01d6356a0c0c249038600f421987d082f7092403c852d0a4e17dc3738288805b0924216824900be092403c802d02f600f444986b9112902b62968527001a17da016c02d015a0922016c249040600b205bcccd04f23362016c249085a00b41af8e2903020a541ae8e07081a3c9413b80b707360e8c66f801f002e0aa404540b7805a092414a8e5306ba381c20683eb0bf2147c00b80b7000602bc0ef40b78466082405b81f319be1cac6ef87050dda092c1394277805a092428f801704ee09241b0835d05410606016824906c20d740c08295054310b47cb42958492147c00b82778b8a187c30e8e4d03be1f8a0c0c249005a0d7c1ae82950302187413b83d910010a56216824883030d841ae84090936202440a824900f220642ec852d0a4e0602016c24906c20d7420a817b005a10247cb82bd081a0a541508804830317dc03584f70fe201744ef82e30f5a06043fd42a18936092403c852d0a4e0aa415083748553092403c849b037e025c2968527055217da035c0bf00d50aa619d82e3054e20dc41788210f021302153c0bf03710a8619e81b9017e17da016c02d052b092420a817b05130a2435c88b08513092403c88b2805b00b412485c50b3a10540bd8079116622c414487ad0f3a12e434a831510890a262ec89df105500b60168fcb100900b61248289082a01e42968527005217dc05f8347037206cc06884f106aa1c0401682f5057e0982144c19b09ee26ec02e4279874233ba0b6c16d11ae213c2d288a084ef0d7c1ae8e071c520e8472642598252096435842498a5a149c12485ee84cf0c741a6424982de22ac118c029003e26ec11884f30491095e05f8d6a846326ec118421985be0862124cfe3196d08ee2d786ea80f300f403c833f1d4210cc4dd87d103862002108c34b04d101e619f8269137608441aa82df05ca005c28f81e10a4e007c790807901162224286421193760844118c33f1d420dd2108c33f0a5a147c0ca82110d3636d41aa8e97099e175410a4229897212dc4504221868a0b7c33482199f6e1e1210ac6750c5d084e18c833f13b9049e774863d1cd6170c1958d6d001a039474b83551f960a941968339059a08a401e80791082215c44a887510ca2094186821d0d0a09d40c8812680f30d7c1ae843300f107567a78d2103a908463448f8e840b0ca42e18442840710b40bdc4d502f502b61b0835d09ae10b4056840a8403174456040838052005c04141fb8b862b020fac71b0511076663e81f318f507562e88e6a83970d741b18fe483570cac0d541c586963c3a0d2c4d7034906ee6d281fd1949067670383f71a11066619c82c4831314b428f8017004a07140c48805033a06ec05885d51a1e06640e187c30b4e1fa20ccc8cf0b4e212a0c4c1c50a5a147c0c48815037617543fa85a71ac906260e28017004a06ec0cc80b10386062467e41c5913a200c0e187d4837736d402e41af867a27720ccc84b002e009444e80b1013233f20cbc58b0c5d062604c87c2830720044408099108106063ce8e1a82ff1bc4280417b86c20d7476f416f8a1610c4032416d82da227c2d3884c82db16842d1884282c7082c0f98de080cb220c01ec03d073626ec032412d867a0ae2094c33b1dc5020e0418114820f149c09640fd89da03d6266850681e3126c739405d86ea107a01ec03d00ba0824078405d86ba0d7c01e851f0a4e017460b9003003e005c76a80f5074607f46ed40f586ba07f46eb40f180ba00f41af835d1b6236da071c029002e0d741b18107022501c633a869a80bb00f41dc83ad06ba0d7c01f8c172006007c00b81fd041237547728dac807f36741d683c3077237da01ec05d0d1e03c42fc803d0a3e00a400b835d010601c466181630c4618847358f2719c633940f081150a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x73c0e680ac824f0c7418c87f900be26ec0c3886c81d3148429981270cae03a40c6805f033205a43dc41998d0e073c0e68b6b02d21f840df87bd02070cf40fc40e9824e148429986570d0e017c0e781d103a6073433b82e901d21b6c18f830b067a040c14f87bc81d3017c17487b9101a03a424581f6830f070c3e3412780be061c0cc8867024e0b3417487e10f7206fc3de8195067a0b7c3e581f704ea13f472887e70d0e07e618f8e8283ef321c0e781cd1a7a07dc6a24127824e06343f04127824e07340fc81bf031a1ef40ca833d1d060c7c18d87e70f820aa632181d71a8107e60c687b88333061c0cc818d030e0ba40cc41d9841207cc659419985561f1a0c3c0e900be148400a81cd0332061c6458c7b190e122c223886d1902075c32183831092172c4664199839e31f40b98d44830f05cc0fb8d3c80bf14840e78015004e14cc0e6815100be0aa432b811303f206642eb81870dea0ae415880e910c601f40ec42b9802a009c02f82a902261bd40a881f90332175c0c38869110a201c03e80e7039e07340ec42b181d60ac4246807d190d0ac60e781cd1122190c1588c8a830f148400a8f4b004e044c2998657039e07343e387e70fb61f3c32181870fa60d9c6658dd903ee36ca0c3c7cf0a52007426484291a023ad40c382ab81da1ee20ccc05f0a4214cc0a882a90cae07e400a8027022606643e387db0fce190c0e781cd0556132468087b91fc203b4158cd4103ee3522155c7e50fce14bc29081cf039a17343e985a11bd6372c0fb8cf283f3005400e82790115066602f82a9002a009c08982790a5214840e78015003a07342c6808b1b8a073c0e6817182d605cc63d8c8903f231f20b4c16902d605cc0ba8c7e82d305c465d8169190d05c60b881671a99040e0ae801d004e040c16f814682bb0aac0ae815b02ce34b20aec2ab190e05546484103803a009c0cc814705563b5c081815d19210aae0b5817302be31e2154c01d1d3214a43718ea509da142c2638dcd00be05442978521002a09e46c98d0d08561be4045858d1f7e0b0c2e68493007e184c3048cf0854f14bc29085cf039a1fe440882a70fe6075c6e742a79026168c3f9420d8d6e39b202fc2e91b2614a429081cf039a0834044858d00bd08366c985290a42073c0e6820d04f21632150c4c71b9906660e7801d004e074c19c82a7039e074c0cc41a98cb60a82074c0e901d61fe20c3c187035235541da8d4e83530e8c1d48d50830f320c640839d190905462658151065639ac28581a9080a39ac29785211a42364c2e8415182a2061c15481bd0fad0aa6013801502a204341548187035a219c265801d0f72201c07582ab0dfe202c0a4811d1a590aa6265864f08b60aa479442ab891a12043ff880b08621d22154c2ab0996148400a864f08b60aa422e84a5058610bc28142ab89a2193c200845c855314bc290875309a20ca42e8415185ba132c37f8f5d1b9a0ba40a8418789963d7441441518a52005400e80270a66054433781870cfa045214fc1bf0fc10a7600a802703a6073414f829d0caa043a153cfd5058d0a8613a82b0852b16c414a86990936129c74e82f50b350a5617882fd1d3a127c2cd428981aa32fa142c16d04b215a41ec422789da142202cc22700b10a0e1a380bf0365077e0dc806f03bd0a0622d8f4308ad09e6218850a811f13ac2f94017811e012400b4277837209ce17881a884bf01cc1c942598b2215cc0b6424b8d120d2c73f42498ebe1b8a11fc59301220fa200bc01704bd08ee00b873c846f005c329413f802e04fa118c0171f9d08a600b8632840f005c2f54201802e3a120f0c01705d9077e00b8f56833b005c3ca4183802e38ea0c0c0170bc5050600b814082ff005c773417b802e16f207dc01701f505be00b8df0822f005c08b416d802e14d2015c0170055056621c84bf047d04d6023837c824f00040938be517d60a145dd412785020a0c1438bbe821703fc7f789b08153005c05180a8820f005c052876282073b5c63f8155191d03fe07f898f038623f207fc1bf0382238a06fc3470dad026e20e817f1c1d01e6278806a80bb13ac34e4053862e067a00fc4df1c1d005e4dd801f063605bc28f801706aa0d4c17282fd067a078402e803d81560902016c4331ed100a635c8e64803f007c4dd816f007a22aa012cd6702ce33e200fc52d0a3e007c09384d90402007c26c8ac1004a056400fc01f004a10cc7e58134803f39ec0b78025086e0c743c2816d02de22ac01689bb004a149c28f835f0052007c00b835d00a60f7c064876f03be3c8408982e500bd014e081852d0a3e173c00b83d70136373c1048cf6805b00b401284d30ee2032473d835d06c6014c22b8f3b0cee0d52016c4d30a5a39ec28f8fd10baa064c11b8e7d137605bc4558079063a00b41af8029003e1e141aa8fcb0c4e051c33a847709e9019606f830a80bf1d74103820b03e6374a02dc33f0d5d014e012816f086d00961af835d00ca016c012816f115639ec01ec7d903862012012c16f1156014c0bd8053005a149c28f805f004a18ac2c6402582de22ac029805f0a5a147c2e885d5024e00f400b8025016201e4016851f112a060c6828d090d4a341c33a8d0303be081c001405f8a5a147c02f823b0ba1017e02f8053005a0d7c1ae8e251c9e380c72483a10476203a02fc0ff00a6) (ReplayFast.packedGroup 6 0x87c7d441cd8b8618aa030c0bf04c9005e03087a2802b005400b419d802a09620c6c0150509060e00a81de820f005408340a9802a02a20c0c015047505fe00a8236827f005409f417b802a08c20b7c015045105b600a820682d300540f04141802a067208bc0150305040e00a818081f700540a040e9802a05fa071c01502f5017e00a80fa805700540b74027802a045a011c01502d900760158015820626ec0b4802306360bdc0e9852f0a52005400e805f0562009c04580e30059009e0fe802306363d1417b81d302d2017c15882b9039e00540e88027039a36d401e80c506aa07e4101810d031a18f40ec858b0682143422e84f901d10766011831b1e8a167417b81d302d20ac43808785057a073c0e680830c5a3cd40ec81e7192d07f6011831b1e8a0bdc0e9816900be1e1415e82b1039e07440e6812903fa36d401e82c10106034430f8f3503ce368a160c02306363d1431180d080bf017c1aa41fd98ea07f41048d14857b21ec43f86b910f1040e0818022857307440e68f5300450a3e0eb828e81d303a445b42b1856214bc29485210a66234446686b711910ac615888dd0d762352158c6bd0d722362155c5d90e8d0a9e25c8a8d1c35017e172805e853f3aec027845c853b1ca4190428b8c5a164431740f181e206da143c555153509ce0da81b3093609ca0a6c013001e053213fc9a31c36266a134ced30819092e279824a835f0c640d740d5875a035212dc2d10e89007e35d801e8363139c0d8423f87fe08fa127c3cd0ef5002e35e800a841f01bc4f140018002083a119c2df04b506ae19f82688207040c19481aa83ab02bc7ba41698046073418d8f4503aa171429081cf002a00746da89bb02d2188c2c5808b0df20b0c2868203077e0ec466641d58636040c0ea4217853e348c1288dee83a707440e98689067e0c2a0fcc31b13760b9414e403d864e00f20eac52f0a4207440e682411de23d120ddc2751f6903a600a802701d105a60e78169030f07cc1058de8820722b4373831f0376040c0c3826f1e6903a608a80e8837714bc29081d48357170c7a24187864a017a081c1950d0e040a0a8c2751b8104ce26f86a8824f34b46c582871add040613f8fcc805313640d540238eae00a43418023024e0cec19f833d065a017c0a8810110a220f440d883b10920c4413a819109ce12e435c86930f361ea40b2824f0d510406093833b067e0404014831502a2017c0118127067609ac429885b04ea075c1678e8d02650546093833b067220fc1358854826712e435c81388053049c19d833d0052206c135881c8053049c19d833f00522144080c26b10c100a6093833b005221744dd833b0f8a07040a8885a8053009c014886f00be26ec7e8886d1f8e061a014c6850046049c19c832d004e017c4dd8101037600a43f387e11fa206fc09987b8805309d41688028837707e44244029843a00a2080c2a710f100a6186819102ca1c1c0eb828a8047049c19e8023020200a441a81c113761f9a014c101024e0cfc0dd8029137607043f5402983760404093802913760cec0e087c48053040435c81bb0972049c19c833d065a0074013802913be085c4dd814704660a9e0e087ca84670c4413a81910d06073c0e68253049e369c6c2872102361e9c3e082330d290a7e12a82531a35085e0dd8217020100a60dd81010052085e4dd81c10f8d00a63d6879d0d06049c19c8217107e00a44dd88770f9639ec0e187fc842f1eb40c88127065a09d47e689bb03f307043e041bb824e0cf441441018046017c093833b06720cfc19e832d10922344418887910b621b44668643116e09d40c886851f9a1c4c0dd880d02021f8408d82d103ef079c15641bb837a26ec3f0402380be18f4093833b06720cfc19e832d05e23f442fa8ee909aa008c42488d110f2216c436880d133e22dc44d868504ea087418685130979008e31e8ee9002a008c09382f10bea135405880271fa2045419d8339067e0cf419681bb03ee21cc43f883910c2228c40b88bf061a09d40c8821d097a026407686f3171a05920fbc1f7103e06fc3fc41f78d0a0c340fb8827105a208c40e87ef097a09d410e8f9483ef06fc4dd81c10f7106ee093833d103606fc3f94127824e0be41a9412783a2074c093831f05ee0c2a0ccc4330115063602f81cf039a06ec33b80830d4e06640b587e109fa05a2093c2f71d06049c4dd818c83b3073c0e681fd042e367c30e8da0837707640dd418d8632017c013831d002a0c64086818d03f207dc14f886d0fc220340eb80e703310a7e0e781d1030e075c1358169053e06fc0e187bd0f8a02fc130429f839e074440987f70d72098c2f4881683f30c6418e818d004e005408681cd03ee162c0fc886d0fc2203444581d701ce01f463d41f9839a061c0eb81f90ffe1ee403e848f194107e60e187d6830f061c3fc412785ee3a0c18e8319024e005400e805f1376022c2c581f7831a14bc29485210a6607dc13888c883ef07dc0e1881310221af415341f784e21f920c6c1f70fe5049e17b8e8306320c74093818d0fe6017c4dd81f79092070c3e04199839e07340cc418d839e005400e8027039a017c4dd810d011606343f0880d03ae039c0cccd3703fe34fa0c6c1cd031a070c40981d702d213fc35e8003086620420c6c1cd0fce075c0b484ff0d7a000c21987e482d3)) (q (ReplayFast.packedGroup 6 0x7044d240a5838601ee0e089988083033c0688041016100560d58014809f013c48281bf11d9013e0e181c1132d005600a89650386013c00a8fcb13c1013e027801512c9013e00a81c1148d005603d80f9014a24fc57681c30382271c5178015009e13c40a18aef155e060c55c86bd02a22b92052c0f900f6042410b893309e21aec20d84df038626f40c1804f002a2b7456a80a51551085e10b80f91265085e0e080f91449042649d81c30382270c51584f1002a050c0c1804f06b62bac55b8ae302a22ab207cc26f01f201ec4b840f981f20c746dc81090382297a0bac26f14e904260e080f900f6042416e86bb1a4209ac50c41098212137c0e080f9096e348410b841b003e1ec43a0826d0a02122c7e88a128213137c0e080f9096e085c20d801f0f5e1ec438a874104da1404245815f02ea0afc50d8a1303c604241888a0c857f0cd418e854301563fcc3c2849b0ede299451d832103c619641754217838201ec52d40f980f603e40c4821681f303e415f835f11c10afe0df80f9120d085e07c897509be07b64b8897311de0c5c0f140f981f2070c0e08189096e26844d2841b003e1aec26f87b10e8214042458fd1133503e607c81c303da27bc13689aa83db0cf418d834d05ca27cc26f89ef13e2272c18881e281f307040e1826f134101ee03d80f9126607b400a81c1144907b60f688e5037e062447f41ed838607040c4899081f301ec07c8fcb1266070403d80f9063a0d143ab8353143e0bf401e8a0b05da3fa40eb82bf1b8d03e649981c3137901ee07c831f0f0a06340ec83b31cd63a4403d83070b763c1406284fd03da085a1d9c189073b13dc135810a8733239c0df8900860f076418f87851cd63a4403d85bb1e0a03140f68d1881f30c1c6da8fcb05da0e240e180f9070a0e5e13589b6870b1ae44f840f993e6137c4f889d91356105c07c43078eae0c1c1c28ea105fa00f41c4438f84d624a21c4c26b12390e1e0df88f8870b0c1c1bbc35f120d0c1e1aa82df0eae07041838ea105fa00f417686f9082e123c1bb838107071ae41358a1a86ef0ddc1c0c26b14390dde26f8a5d0d3e2842183c1c10386268c4d289950d72079c0e78de702e605ac0af8cb51a960c1c6c2437591f606fc488435f837e23ba1adc6b90d762baa1accea105fa1d5c01e42d785fa00f203dc7571fa203a403d8f2d1ada160c335801b1dfa18b437b847684330ce4336821884f7079c6a2403d863a02ac01e8d630edd088e20b89d883b30c7c10285c30b5a03ec16b82050c9207ec24d849d0c9a16b418f834f1f860764111847304f615cc01142ed88660bb2191c3350d0a3faa180c6e113310bb62c580fb19460d62162ca771cca287215fc8ff091e288a00cc01901950ac62d085a5124d0a9e18f86511e4e16b402a82e505f6232a13dc1fb1f12127424d835f038d09de13d8963091225ea124c4f712be123c1ad418d9fa2162c21980fb005a16ec78c818d033a0c041c14203838228ba0f1c6b71fd9076619482b0839f0afc0f641cb8a460b120dcc481039506a619881a8836b16b40e740018d62087c19d82f7063600020c6c591031906a608f81a88347131c12441979da6115a082c8e5127a076449d40fb8866065a07cc48f0d3d029624582a6809f13c407c804f014a027c05e80fb0369013e27880f9020a080c07d80bd009d041619181050345013e0dc82fd05da09da025ce271c960e84702402983c6013c025802886df18bc31585831f620dbc2fb42bf8f1e1cc415f847686e31efc001424383d23d6c12141eb83d636a42b7862686df088c7b74001800209021b6c49b1e350dae4b481c114a50da6023804308b10d964a281c114690ac633182b086c73ecc12342b18cd619cc15843618d722d02184c4af06110ac6158844286bf0494239435d8a3236fa1adc48b164d0d66316828b0bed0d1651786b914590d064b186b912c10c8624e81c713b611ca18cc2470a9e0902184c43f0c723dcc011430780863c02182c3c3076e3302180c04707c1045e316862b0b06045a17cc66b05f1074e18081d31e190c06292852b1e19071e24e81c684f7123c2458b2a83a709ec7b940b783a602da17cc43b02fe081c1bb8ffc85db127c04a4137887e18ea097c137025e0072174c9110d72243a171c2dd14ea1af453b42dd8d721aec53942db85b6262c35e898c85b71ae435d898885b3007c4b8415185a2054216bc2fd1f510b3e11f84b28597006c0078112858b05042f2805a858326042458b58839f0ca42e181cf04090af63268140857305042db42b58cc205b2070c63701c20e2a158c5c90b72008a078c12b01e603c214fc33b0636087c79e86b0852b18b42c18f6a850b12fc3218fc884ff1ae435e8b6083c3078434942738d761ae45af4259948a002403a8c9e84770cfc74b423781c618ba066c1db019a0a7a114c577045108c619485cb04ba0a4c2a8844284533a941cc80730569081e3358663004504f62f08294820f041c748412d9dc2114200ac4f1025a0cf47488d6d002a06da07cc441027a03e4558420384e602f605e80b9003907f605e8f0a80bf35ac05e805e83070c7419e818280bf02e402f81a483f30e441c98519001e0b0a0f0c63d0d2a16747aa41df89963d720ecc5a11839058e0b188c283a7074c70b83a31c6d074e1dd83af1bf9074613f8992839f) (q (ReplayFast.packedGroup 6 0x13ac54782130dc625cc477896b123a0c4c4a04267924a23dc4bc83131289099647780991239097e2f48f2b0cca3daa11ec92d0cb624da119c94d0cb625b2110c5890b7e18ba0e9c1d30721085e7008e4107723372102ceb50dde3fd20e9c25f03a5080e7c2803f051107ee7c2803f0c2e035466941d38ae63ac413241b78bba24ca07cc5450b9a148c41940938b12008a032c0651f960006000820280cb013c3708064809f000459c80f90312024c0008015036e07ec02786bb0382293a027c4df000207040e9804e83f7070452541b79fa603e6000809301f2137c00a81fb042e080c1108b33166e06dc10286d9160d088659f8b0b0db2096c08f865b0f5e2bd4365875508da2cf210bc0011d7a080a102c7ad0f3a085a101c1c313c107ee0e08001012603e426f8015009e292c75e81d394721b6412d811f0cb61ebc51886cb0eaa11b452440f98d760d82049c20301f2024c00086b9038208840c48001012603e435c81c1044213640fd8015040a16bc0e942219f962942102c189149503e607c820381263f2c000836a81f3024c3ab8fcb002a00040e080f914620c7412d8785147103e67e58a4a8127019400080f90386279c0c4809281f30d3403280010386279c1e781af13aa096c4e440938d722792032c04f0003024c7e5801501f2000404980579b6a0192000c0f9063e024c02b8001038636d438089ef0d7605f207cc0931f96024c02b8001038603e435e89f081f307dc12b8db5138609ac4d9409381261b8407c409381f208ec02b80010386070404986bd134103e602b823301f2080c0e086e7143a29d41368a2e81f3015c07c8001002a080c10284b70d763ba431e832b038216bc7e88a3514c6113c3a187110f0a06a4110420583820812119c0570406348407cc00100ae070407c86bb0447070c4d04221947e1aec521420594d21aec535420380ea00020fbca070d72281203ac0750d761af45aa407596a21ae45a9406f84e609fc5b1405780de01d400a80010d3607bc6da80571ad63c747bc8355047a053433a81db09fa058a0f8c275007901d603786e100e904f60bf867880eb01bc109807500de08ec00a814b044612140e181c101263f7c4ca8993131e047c2d381d703e101d603a806f827a3f2c03741b58e9611b2037c06f036a04f20f8cd87135235ba0dac001002a06d43ab81d3863a1e1400684851fd2074c7e880e91ada160c165800902c5074e0e08345070207041c141b5801a0704183413d80de04f40c481b4839b0b5469c41b5867a00040e183cf06a60bd4193838502fb26dc13589c6827b01bc27b813d0386070408586e702eb09ac4c8413d800203e435c809280df36d403741098c86113a037c06f065216b45ae82fd1f8502967ed82050c9206d42d681fb0946126c19485c30d0e07343178f771f860dbc2b482fd0026074a037c35900de024e0e181c1134501be00083590211018609e81fb040a126c32682bd0c921a742f280228003018404980a50002084c0008485002a095c279834b00de3c7434d8f7906aa07c40a6867503b6058a052c01503863f2c4f54093800207040e1830080cb13cc1a5806f1e3a35ac0ca8689063e07bc475809300c901d611986691d8208842ba8f2b1d8d01867ef8000807b0cbc16981f6800300f40528267002a0c74000833d1d7a06dc5a4848502ea02fc03582831de6126c6808c7702fa01d403082610b3217bc2b482e51fd237120bacb53153a09b456f4001896e00547fc829f08360c8424285010eb61e740ba833b0002070474b82c482eb080c0e0817486430704535426789be029401e84b7002a0704190835b067a0d7c20d81b704ce121428087590f521b64542869f1d2e2c42133c015014a0c8401e81c106b606dc1af8271152d06de19e80ab0a861dbc24d826700de05f40db435f961e2d1c36c865b04b6047c3d786cb1d5e2d143aa8af886b7137c25b801506b6106c1af84850a021d643d4801f0db2288419d8001141e1a7c74b8a4086bf00541ad835f144e00041388a1486bf106c26f84b7003e1ec43a0826d0a0228542458ff314c10d6e5878a690db2196c12d811f0f5e0d9436587551d5e298a190cebd01490a7e0e08a74814b02940e189f2814b0d34052803d090a137425b81c3053e27bc20d85010eb21ea4190429f89ba065425b89ef083614043ac875b0f521e7400f89bd00d60a0c254829f135639947e989f0869b00540e189ea85570cf410f83268447070c0e0899c807b070400a8223063a00343ab87851d423f2c17e832d1ff200f47f48307090a0aac1ad834d14ed0d6e07485831b8e082c72c434d9482096c51b42ab83820aac1c08a2e855712140e0834d0d3e399420b879b05561be21a6ca0d04b6283a183ca2704d62852111c1c1038600543ab835505be088c19d870105ea0c9c183899c864f02fc7cc8282844712dc4f584dd090a0c1c0c48db505da27cc19087b10e82088c28043218db2275a183c9a513260bae12d899485bb02fc1e782830e020bd47cc4129850601ac25480bf068e06540948ea9053e01d42f38f2085570aac016421780162a4a00ac21709e201ac00a421785ba085c48342dd802a06fc10b833b1d4223ba15fc32701563a042e68327043e02ac18c4217802a0cec75080a48003087c01e80ab0001060e50486bb1409042635c80f98386) (ReplayFast.packedGroup 6 0x25ec05180ed1ab5040605689bb020211f411b8fd10dce24d41378978820326ec4b9868504fa02b402089bb1fa2172c18f86e71fb204444998d5b066a0b6448e8c571b8e04043d640a1817e0282056c0ad02fa066402081c1038639ec122c75713250666133817d82fa1b840be80ad008226ec0e081c304e63f7c07f819902e905f60208e7b015a07044dd817d048a096c1e7890282fb02b40e1827d008207541e781eb060a096c0be4305937209ac4d342c183820aba15cce6f008108de4dd8972815b01044dd80ad1cf608dc3ab8398847b1d5c11181bf11cd08de13380ad808210b44dd827d1cf607541aa80ad033208dc07f826b1db2239211bc4f3046e1a6a056c27d008206dc0ea8e7b085a26ec05680ff03ae000c27d8dc6815b0d5416f846303d6096411f8389122608f40eb80ad0cea3742158ce6f12e501064dd8041037e06ec03286e111dd06ee02081ad1376005403281bb058a0d64006892104d624da0ddc041037e01944dd83550eae0b3416f81bb06b20034158829304d62452158c2cd056106ee47d88e7037623a2158c23f037624b41358916847f0e3c49f414d829a25aa020c9bb00ca010411f890713760194155897104e2019448e42ab9fb60aaa153c26f131509b649f812984da24a2020c23f1376019448389bb025200540068283017e0f3c020429192961b644b1423f847e26ec0328289871224ca11fc9bb00ca36d448342238eae099c4804037806e088a0dbc1d5036d042625f81088103138404041cb8a32072a027c153009d01960a980648003054c000422d818e3df2083c4dd020d089601f86f883f703b40a640e99ada03cc74884d90d0e064c73580e909ea08fc2928f8083eb0a9c5124199885a17a47958661056105660eb89d2826317a40fa81390a8a0ae2083c483051103c6241809a817b0cf418e80f11e5a041c05e8130829b11f40ac4041829a3d940fd804100d20662101c3e909b5061e4cc81c3120d04e62f4862a81773a1c09c40a3845a0b0204ac22501760f9c051809481ef0a4404540d59ce217ba056c187015900fe7c28203007e035407b4301875238aa170c2e10c02181c72a42e19cb6184472b422980ee08a2165c9550d72255a162c2c5038206fc47942c59216070c4ce42bd92fe1ae44c041f793fe1ae4500418383061af40fb408585b225d200ec08500390a9e1538a5e853f0a7c4d042b18c5618b42c180e2855f243c0e189a28447088c48642a78bba296a14fc98f0016268a149c75715510a2625c800b083a2a3213fc1c103862642139c4f30d360d5421682379d9e17947688675046d078621381e084d3070c4e54267937606bc19e8ea11396070c4a0426596021ae457f42618d76274a11cc9490d72251a114c2291ae21ad2119c01f13dd08c63ce81e0845b121423e897a8457137c4f9403d823200f20eac42d015e171413481d480933c040248043019504c60988c9e83f70344065842d016107d62f4862c83db09d419781f483d70cf416e41d9863a3fa20dbc42d1fe106364d483cb0c4d05be0048b4c8107020c077c0ef060a085a077c3b1077a0efc66240a599ba32641d58cce8107347466d405180a20b0a030ca1703ae28ca008c011185d00263ab86e7001234840c681531fa23f4c088864d1b6a05bc2e1806103b203ec052814b12a208c404189f715ed020e2e185f9065208ac3478d351a6234ac35f853f0f6a0b842d485110b1e0fdc6998cfb1f8607ac07782390192020c692416f82de27b40de826f14d906d6007810c831b00242e589bb009505b613a86ab1df20aba014c5191d123daa004c009054e05b2004c9bb153205b40c480090b82012c18f870104d605ba004cfd102da170402581891fa61b8426c800d1a0200a47748355059619dc004818d04d6058c37c848d15c1033e0678712823f138c0d4865b023e06d20d9c21b04c1033e1868709045a1b0a050c34303fa06cc05080ce82db05b45a5416f938206f4514416d84e22a62097c3370242196c77d8f9c820b079c56c40fd95d2079c58b40b788760a02050c13b0151020627384e480b30d242e3808102de0bcc050816d00b2008a050c6491d99020629185ed057100a619584d906fe00a2015c0a1005604bc040818a803b020400e404b8096364c4b7404b92de3434139804b12de02dc4b28db5031212d407e85d31d3206bc0fd40b792ca09cc4b7804b016e1e7c67a8d3b020a09bc49e40b789d233d415880b7067609e4371850b00aa003437c841512e6083435b895d12d61e8c1b3873b04ca0fe205bccf50ba602da025c96f04e6012c6da879f063609e47ed8d3b06a61be417e8243036e25cc4b881058d6e04141378930836f0d540028fd10ce634340f681b712c907b61378936836f08cc3cc896a820b241c0db84e713be1eb43ce81ed02090836188831711cd012e139896f009603f427684b503be06bc37185d304fe07ee35185f312e6099c15881b70419012e13c86f912ca012c2e98971016e0cec02a8355059a0b7c48382711242249c48a89170d6e06ea05bc2b10d4617cc0db8e6d0d6e25ca025c2790d461b9c5968fd1064a17cc2ce803510660a4c1c88971036e106402580b7123a106413688e512561b4c49a40b7878e03240fd80b684ff259c48d826d126109ce1398fdf131634ec137893e84e725bc4b2897515e6)))) (q (q (ReplayFast.packedGroup 6 0x1e740e886930d2a0a7c267843b0c7a1674057845b1ffa3eec1438eca80cb070400a89a509be0004056806513423f6c7078e87053d01ee26780b680bf015c4f8805f002a00042e081ba80bf015c4f880570dce27bc02f80150be61d5c05189bd000226ec2ee8fd10222359c0b58e6080cb00040e082ea80bf00540548757002a019400089bb11f60c7c02084d513a6172c7e8811100f63a5402f8d428153015c50440a180021214024407980f225b2042c7590f52070c119407b81d6039c4fd4071882a08c2037c01513e5019600082b8802b019469d8001008239ec03282571376005406f827101fd019611d806f00ca1d5c73d826900de019473d807100f606ac4f5407b838601ba038c00100de019473d8153002a0cfc3448463038601c40dc807b09e63de40f78db50be2165c10784cf137a09ac4d6407b80de070c0328e7b00f501c603781c300ca39ec4f8406f9fbe01bc7e5806f000226ec0388049035624da038c00113761d5c0378237041a099c0428001137600540384085809223bc0c780750356248203ac00100921a0c005821d0f360e344b68143129901c602481ab12f9015e000805680df000402b89bb06ed015e73d8040802b1b84000801504e6010200ac9bb0356000405682c480070cf40e4400186aa015c4dd801500de000c00082e501c60c7c7e885cb09aa3f642fa867700e21b9c0e7407180ae0054001800102c613e41b8842704921aec13b406f80de1b9c18f80571376005426a85f504fa172c2e381dd1cf63f44001800109fa01c433b81cf02c501c613e8351067a00dc35d808506e901be001800100e9000e02b89bb002a17042168e7b000213fc3ab81d5014206dc0e180030472075c054405780e2000402b806f031202fc73d89bb058902fe02b800100e2013c4dd89810d7625f202bc00100e2015c2e0804f137625b202bc071000226ec15e804f1cf6070c0fb400180e206ac0008e7b137602fc02b82c4817f03a44dd80011cf606ac03880bf03860372074c9bb000239ec0d5807104e60b1206ec97d0d7a25fa000c9bb0dc200040d5807112d902fe4ff86bd13f902f617d843c810b070c0744071817e07ac06e8071010a1b9c05e40df93760cec16e803681bb02fc373808500e202fc4dd80dd0d7a095c06b40dd84ae00da05fc0bf13761d5c038808501be037413089ce81d3044447d89fb00be03ac0e640df9376037c05f80e90d76021407981c3010a26ec05f80e90d760dd449f8db5025103ce47d89c70002172c1cb40e981be0c7c3c280df1fa202fc4dd8071010a03a40e18071020103a65038b0f11ee047c4fc40e384ca1af435d8b0281bf01c405f807481bb070c11e40bf847602fc4dd8071010a00dc35e80d785820e1c15740bf937601c404284631b6a015c05f80dd0d7a035a06ec9c5038624f206bc93b0386270a05fc0bf0d7a27c40e18972817f27bc0e1826b124902f60c181bf05c502ee17982c880e31d5c4dd808500e217040c4800106ed02d60df8186815324a435c89268127038c04940719376021427e84ff014206fc0e1807105d236d40f5828880e3070c0df835505be26ec19f82a51fbe0bd412f8b05044601c4216835513760a940e58fdf05be0cfc17a825f160a070c0df822300e202a42318433072224bc05a80cd06aa02a416f833f054a0bd412f8b0502c502d60b180d71d3e00fa054c6210cea016a038c071000602d474f80d280e3075c3df807101fd024e315862f0bc2024a050c4ff137602a405d8001085a06dc00181d500be1ae405040bb91f21ae447d40a986aa0b7c4dd833f054a072c7ef82f305ea097c58280a9085a06dc2d983710b1219dc766802281530004471826b11c902864da81d713a102563cb839300e701cc0654085801a021404a8e7b0dc2348402780a101521aec13640a9924a09ac49d40a1810a39ac774854b012a39ec69085d10a56136468087710dc21a1c0c9846309ee397405e80f307160b3a04ac0851cd61364343819308c613dc37081890b5e1dc468080951fa23f1c06e82ce812b397407440859cf626ec04286e1009e0b6a042ce7b001a1b841ac82ed0dc2013c4dd8fcb05d20c743c282cb0242118c0a58359001a1d5c0ec8341090635bc0f982091af63d8c648406b8cca3e4a02fc159136d01660568049038627ba024c267008226ec02c804900d6017c0d280e5029901ae024825700b2028c03581fb137625aa035c041099e01241a584f30d1202b423189bb00d63de4024406b841e0f942f84049808239ec02c83110d1e1a0c13e80ad09ba01044dd80a3031e07ec04280bf00d60a0c252849b01520aac02480950142247405d894c814312e402089bb12f624a408380a081773e1c00540a185020dcc31e891901760a4204ac0ad05561a3c02089bb01420254213891f020e256a054c283023202fc1a3898b12f202544a9827506621b6432d82b70f5a07940d986c2812b0aac03584a709360a0c04a81fd0f0a04ec09f82f501520de406f8e8f0821021602c80a3031e0c4425c80ad008226ec0be8975126602143d6879d00161a5448e859d06363f6c0578247129a086c3a6417d815a04064dd8970814726ec4774059814608dc2798195015a118c02084d500b206042f881ef0a560f9478a824b0715028e02089bb056209f423189bb0202263447d8fd10222) (q (ReplayFast.packedGroup 6 0x1be40388b2080bf364c02f40ed82ba012a000c00101fe0484076816e8247079c0244015802a060a07bc0e91f9626aa066c0cd02510006000805681ab0b5c75040a5814a06240b8818b19a100a64dd8028813718246c8402983a60cec1a982f5096a0f3c13c80290136142c215804b01aa3c240ae40d585860df42a881a28137011c07b40299b260cec1a982f51a763a5c1e78029099210ac284836d0246078406a8f6a8053074c19d835305ea12d41e7804b013600a40d5814b02ba07647be409b813634ec19d805503ba012c13c81d306a60bd425a83cf0a1608b40ae814b09d21bfc24e829d04c601fc09541d386760d4c17a805506aa3a8425a83cf0222131c74c827903a6364c6e6850b085600a40288f590cee08b411241d98a16031c0ae40a1814208020cfc4cb0011034e0cd819f01ce037a022c1db1e06011406940e381de038c35b80a881bf04b40de80de838b164465185f6815f1a1434180ae802f005c60e418b83120e9c6704189814a05c41de83a519a505c61e083bf060102960528c9907860eb4711412b82e2371208ac4e703c5040638181250036003c0c5818505ce0452079c0f30d6e0402062c1eb1b6a09bc13881b2814732ac0254071803a017a01ecced02ce357200ec26f1bba12d456a8189044e17e46da85d3096a00f40ec8fcb0ec206b400e86b7137a01c453d850b01320314687401d9b6a089c01e8fcb096a00740d780a3025608444df8a7d06262aaa095c9c715020c4c55740a395a60844566401d896a00f41138db503b2007402582bb15be084c554403d896a062456e401d803a12d456f8227025612d40518f5f03be3f2c56b8add137a138c35b803d035e2aa200ec01d096a09e455e412b835a01c200ec01d035a089c038401d803a028e25a84ed0dc62b5200ec3eb073617e40ef8f1d025635ac05c801d038a08a425a844506ce2b742d081ef0be2146c2c8825d1bf2028c70541e5801203ba066c9ab019a013c6c981bd1431033602780cd1b26377454f848d04f22a42066c9ab01ce09f40a981e5022237744d580e703ca038c13e8153022203340f583cf06aa09640b1850d0b16010c7d586e483cb34340f583cf0366096413d80f083c314647cd41d98b46168453c40d59d6603520e8c2d104ea190c47841cf84ea039c7de41cd8a8e15343174001800227da082c001020903f600080fc80130004004404b8002012a0e4c0011d4d070e0008950838300044cf41bf80020cca0ddc001194d06e60008b14836f000449141b3800229fa0d2c001145106660008938832f0004501418780022ad20c1c00115e106060008b0882fb000458b417580022cea0b7c00112ed05660008b12829b00045ad414380022a8209fc00114cd04ee0008a4c8267000451e412d800228ca094c001150504860008942823f000457d410780022bf2080c001130d03fe00088f481e700044c240f180022a1a077c001154903a60008a1681c7000455140df8002273206ec001159d035e0008ae6817f00044b740b7800229ba05ac00114e102be0008b64815b000457440a980022a9a051c3ad198d0286345868d0045026e04d802f869200ba04dc2b51ced02161788ec2807b1314341818f0079020e0008a870cb62a8203dc001169501e600089ec80eb00040b74071959212d4523406f9b262d1a01ec0ed0872386c3cd87a50932069c01e84c080cb020c0778065042e0ed4704406587823db2030c00100c1017e0008b1e80b318741b1405780022bda027c001153101260008b0c8083000452c40158002005201ec4bf0c860fb41f7812d050900de0008b4c803f000456c401583ae2a1a005cb4f000300544dd80010016070c00f804900f1007e4dd800b033602d200ac9bb0016070c4998001008226ec3ab801503aa002c0e18388802b002c0e189bb1266007c4dd800b03860004024803712da050c00a819b047a063c16c87ad007a254c1918924807b007c4dd800b038600f401b819b047a0c5c0c78075123900de6da801f9376002c0e1819b0eae000402081bf11fe007c01b81d50739007e4dd800b0336013c16281bf038623fc00a823d0eae0004020803d003e1eb43ce8c1d06f6386c392859d0c7a242407f8fbb0876133c0cb404f801606fc0e189bb11fe00540cd823d0002010401e8317097602b40fd80371212007c02787ad0df21e740f040159376002c0e187570002010400a805703aa08fa02bc0151376002c0e182a7127d013e26e800101e100f600589bb033600f40f586e701ad00f600589bb038600f40c48236807b000402081bf0386066c06b88ff0b960e72005c05f1376015c00581eb11de07040c3400b91de070400582670489002e00a88ef009e1d5c032806f001607541e78305137a000413a8059062212e4038859d0d2a1e6c38889eb007a000a038c331002a013c21680010c56176409987af0e2a01c4001811903e101c613589ae801726f4477806500de01641888015009e1d5c25c800104661eb43ce8e1b0d261a5431e859d00e227ac001807b13f2002c4d64071815e3eec76984ab1ffa09bc4fc4059800202b40508059037226f400a822b0622013c25c8001010a08cc04d85010f5a276403889e880cb0c4447781c1002a013c3ab868f04fe019416280a303aa05d407f40a3802a269426f84b90d1e00044d08e0f0f5a) (ReplayFast.packedGroup 6 0x3ba010c079000609ac044400180420004043862f0c560d5438082f3026d00861e78087000204e4031800d06760082000c087079e01fc031800d06760004010c9bb017e000c0e080790bf201d434180df037a2d7406682d501ce02d4099813f04ea0cc406781a8800301d4043800d00f2131418b80631376167417b800306aa0b34010863d0cee152c34b862d0516040c3d085e702fe1a2c31a870b000203cc085828f022500861aa83cf010e0cec17b804500420a54316830305ea16242c18675087a0282010c045079e021c006800300c626ec2c885e70c3a19e410382f902f607342a7845d00ca04340768f7b00863eb401080b1009601e4001810b01be06f40b181d701b6057c67f4045810e003403c833b00c626ec2fc8075000600040888b5d019a011404c82a90227037c09040999376000c52a81bd02dd014e13581e480830104001c09903560cf404c8f0f1b6a0f3c03a8fcb00f2131418b818f0d0607ac001818701d20a4c0d98199015a075c073833102b61c1c3868165034e08bc0294003867a02647878db5079e06ec00180c584d606da001c13b03ce06bc6da82d3000609d413581288007026400181191b6a06b403a8fcb00f20c5c0c78683018a01ec15687130d8608740774099828e36d41e780751f9601e426280c500f607ac0c3829301ae044c0d989bb0e0e1c3405f8711034e039c0d48053015a026413980dc828f36d40d78fcb018a26ec13580cc809f09ac027413b9b6a0f3c0f5818704d603c2098c9bb017d048e13580ee82273f2c03c81eb052636d44dd81b3017e075c0ad40cd819a06da083c76f13063bf2082c16700be385a07bc1df19d103a60c382750525036e07480990275021e06d826b010d036e21680db086a03dc0e9801e81ef007c0068be281df17e407b80e9033606bc06640eb879e05f2070c3cf030d036e4dd804a810f10d4027808701b60f3c07040db886a10b44dd804b06b2036c03c40e183d60962043c7570636021c0648085810a0d4a05ccdb5011306f40d2408786b210d40438fdb024610b44dd804b086a01e404480e704fa10cc7ed807d18fa04346da8eab191a057c65740898eae10d421689bb009636d406f40879a7610d400f406b842601aa03fc1470b2a04c2035c6e1079e01fc4dd81ab03c20cfc08880011fbe01d403581c30296021c2f48f2b031a19d4692820b1a5d021e0a581c3022200045828d2701be04140ac81b901d603c203fc9bb022200040d5806b079e070c0a58ea31a5101ae6b580b90d363c7407081ef0bc2002427981950d123f2c0358202802f02a40eb8106801726ec005862100fe093c03d80c501fe005c7fd83cf08ee070c6ca407f80160f5c31080698ad201a200bc00b07ae18842b4801700d3163403f8ffb005d005e005862100f603fc00480c907ae15a4764814f0afa10542ec84910ede01e400b827101dd002e0f18189042210cc218806900f6002c73340698112109c02584310866021c03480c900f603140ff8de302d6351c06c8eab0846044c7804211849e05a20c4c24f0312078e2ba83cf1ef506260b48089084e012c0c48d8f02be39520c4c18903fe35f20c4c15f03fe378a0b4c21102d2078c0c48df88423382c72a81731c59083e3008e611c7e05c470f420d9cb638e40b88e1881eb03d40c5805f1bf903d666c8171199901760c18e30803313a407a8018805f01740178f4680df13342a18a9704e201ba104ce910ba5080601f877d032d07f67068dfb031633220cbc1fd040206240cb8ce2840333540b38e2c83fb33ac72a818b1c6507ee0fd8ce3198e06d467541fb83f6382c0b38e1283f7073c02f8e5483ef07dc66a8ce302e2331a0fbc1f71c16062c6fc41f780be060c71641e382d2384a09bc6750cee162409b810282d306d40b88e3281b706f402040a38a56036c7b9409392ea028c05f406b8696031403d816900d610b428e809283c302fc285842b0095044e3b789830225077e67781b51999024604883fd07d104260f3807d191903ae18a81d705aa03ac32186d1021107760ee825504a235fa0eecd1104a6344a0edcd7d1b0a1a446c0408585fa3ebc04241d9828609ac06b41d383d6010202fc3b900bd073e1dd805e836b0edc02f41a3890e017a0cbc3af00bd062e1d6805e83130eac02f4185874a017a0c1c3a300bd05ce1d0805e82e30e7c02f41678786017a0aec005057d056e18781ce81c311bc070401d803a0312015c0a70055051e1a4825e821b006c0da40ff801601ea079c21f06360cec18540ed81b2051c3368efe81ab3e8c0764039830a03b2008c16702d63392002c00901aa10c4215879f18ce067c194828d00523f7c00283551d2e17cc17e824301e6004405389bb1d2e0ce400281df00be012c28384e90296057414c810d00360e4c2498609007205cc0af8c94807336240ad8ce480230ca406a8009000a0d5474b82fd01e600a40ef824101960a5c008803881e703241ab82408117004c00d808a80cb01941f1805e81ab142c004409b8c2e026a005c00b137603547ef8271036d038e0de89aa81ab031419f8ea11fbe2f8c13880e8801717e4004835505ca002c06a827101c5002e00489bb001603ca05bc1bd0169002e00580c500121adc05b81bd032d01f603e805e814b0f84052805e807f00fc02f40718b6a1784315405f80be))) (q (ReplayFast.packedGroup 6 0xfe0248611009200d403482e0805f185c3038e6c804f007473386091cc5009670f81731c7d007630886130c0239a200cc08700323a24008c049003600741e789bb0eae013c0f08111004a004200cc51b0a32021c01f8033005e1a641788019033e009a00cc087006600bc00d803f0d320bf41788319003200d47fd8049005a174c02640198a3200b401a86ef072a0bbc00c8eb4809b018c356813500c900ce04380291e8d00c602c8e888057021c01a80008047006c01a8022802f006c01a8016803f01440f4812a803700d4064801b0062010c00f856d007a021c014804900aa00863048032803f006c0218031019200b404380350006016c1c880090099006e0108041003e00c4064802d006a00ac00d805d0079006e010802b0082128424f849d00620324016803500a6012400d861303ed006e3818125003600e43ab81a080bb1c0c092810101a9014e015819f005a021c01a80f88057010400f819f006203240168087006a000c02d80530012174c1c88eb5014e006c03b8039021e1e34173802a80b703dc0828e59039e3842029c03500620324026c1fb0c260122019c05f03fa05c40364031806600d40168053009a03241008031006f18440244031819200d4016803302c200c428d80911376078403e8ce116fa2dfc0d1816b02be3224649845301b200dc021814b0292016c211810c80a7019c0b0403d81ea384402e8ce8804b021c014801d00a601140fa81bd00d627ca008c049006a054c008808b1f0601c40af81551ab10046012802d010e00d43098617007a00340088d6080e300b404380351b2e34cc04d861302d600346c3406f86b20822036c18319c9017e71781fd00be335a035c5dd137901a60da86071c31019e02581f880cb065c17086110c0238d40c58cec80c705a4309861100c338dc72c81711c2d0006034800080330064000402f805e000202dc06f000100a6014800080b30a8400040579eba000202ac08f0001014e37a8000809f0f1c000404b9d320002024c28d000101161fd8000808713a40004041898e000201fc4eb000100de2768000806b10c4000402d88560002010c5070001007e2668000802b142c000400d9066002601a800506b9000e1ef803e8003000400187570636002419d83cf002a064c0558e7b005a1dba004c01f001200dc00680411cf6010c03c400d8042000c098800101fe01ec020800d00f23af47f980450622012408a817d02a20532024c131000203fc0c0815102e901163ab8056808706f4098402d81460572011c573002f005c75a40219fbe000a00bc06d00e5000e001801580f2003609881bd0081000e006804f003d000600a806b00020cfc02a81cb010e01c418d822102fe05040118ecd00b60c0c02c813c800300541e780750dc201e418b8683067e015400181c1000226ec35180931d4606f409981a5025a03bc03080e7043a07b200ac757002a26ec043862b002e00b42ce8003004201d47ed81d506b2045c0bd807909860c5c0de8133025a039c0e88099017a2d72010c001003e09ac043801500a6000c0df89bb0c5600b402181910042002405780a902520c440718ea1067203c413a81f10e261c5c36186fd049a06c2016c0010059008604380150c5626ec0008021005b066402585c5018900860438015002e046410c80750c5616740168003004204cc3ab812d0622010c0ea8359022e05ec2618079087e039c0e880990c96071c22a40438006000409181a48043046408d80170432012200bc0430042005400b89bb017e018c08e89bb017e00840218063008a03aa031c00302663f6c0914045802a00b44dd80bf00fa010c00b81a3010e18b40008003079e052c36a81dd016606c437d84711d4632440bc80c3037a03943b780788087008400080e08043005401689bb017e005c0d180870c5a000400182a30392052c01080ad0cb60d5433a8d8c8043021c00a862d00020a8c36a80031376052c0e4802d017e005c0d181e71af5005e4dd80bf010e18b401680010006035c00b81c302961b540dc810903ba079c169829b00ce35e46ba8d770dca1b3c3ab8677030a049c08f40178002035c7ed826b028500564dd80010006176402280bf079e0d54166801506b201e405c8021002e06f409f40178006005c0de8132802f079c00b4021800602da00bc2b31f3900562ec8045079e0d5416682e5008600046d480031376052c0e18009010e008431789a9197a3ddc5f381d900c2005400b812f0cb6256407482511b0500861e7835505ca010c0008da9000626ec022814b038601d430e83cb0cee076c010806303e635ca010c5d9079e0d5417289bb008a02fc0108ea1065a0004001814b00ea19dc0e18da90c3a076c07e82cd01de06cc0788083025202040b6406380ea00042d3826b01b90116000804506721e1416f866d05e602ec16381450dd10116022875700c6000400481c500c605ec30e867900ea0d6403c83170986018c18d85bf1376012c2ce861d010e000c31e86970f4a069c069809700ca067404280a480cb000478c40639376021c31785890b060114025875700c6008418d836306060bf42cc8309069e081c788802280c7021c317858301f626ec000800306aa085410284771e12041c0bb809f01820342022c757008739ec4dd800103aa00840628198804301e40008021037a) (q (ReplayFast.packedGroup 4 0x10c21d8f0706d23c4a001c001000a01240168087006a000c68b804705fe0b0c018800e8007012401a8003003200b40438035001a00140208057006a01240018007010e26ec0f0802d003601bc00080c7008a00a4004800b02e6181c70f400b9cd2347c0fa82551d89002630b86090099001e00386170c0e38fa003ce350c1238da001c003000a000401680870016002402c8eb28007000406380490006184c00340038056000a003c59d000a111400d80371a16347c70b808d046a0fdc01d853f000e0272001c59d009200d400c4001809200d400080030042001400d803500960252001c001009200d400185190a8e153400b8064801f009c00e802e800726ec016803500a20014161800f0026012c01c804100ae0522000c01b019600b404380350002055c4dd81e1000600cc00f4003810e008c01a8001000500160438035000a00040084021804200f200cc019004a182410640259c7a38740b88e5e8033184c10740058032001401280490046009a00cc005006a00b400c825d00c60122002c087005a002400b8019000a009401a802d04ba012401f86091c6a013670a81711cad00fe01a802d003209740308025806a00b400c825d0092021c01b8009000a185c00b86070049001601680870cba00147824037806a00fc01b800b03f5) (ReplayFast.packedGroup 0 0x15000a010400d80350002000c04a85651376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22340 : (runProg 6 (evenMask 217) (s22340,get4 s22340 0) p22340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h24 h39 h72 h80 h84 h88 h96 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z997 20),Z5182,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1962,Z6440,Z1962,Z1962⟩,⟨(R u24 Z2844 24),Z7742,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z172 72),Z4556,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1321,Z5430,Z1321,Z1321⟩,⟨Z2246,Z6754,Z2246,Z2246⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨Z498,Z4924,Z498,Z498⟩,⟨(R u93 Z1492 93),Z5649,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2456,Z6951,Z2456,Z2456⟩,Z3472⟩,⟨⟨Z605,Z5046,Z605,Z605⟩,⟨Z1762,Z6012,Z1762,Z1762⟩,⟨(R Z2649 u60 60),Z7329,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4204,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5223,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6548,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2872,(R Z7769 u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z276 72),Z4616,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨(R u109 Z2316 109),(R Z6799 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3209⟩,⟨⟨Z531,Z4960,Z531,Z531⟩,⟨(R u93 Z1531 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z7165,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩,⟨⟨Z715,Z5069,Z715,Z715⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,⟨Z2748,Z7496,Z2748,Z2748⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4332,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z5256,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),Z6608,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2963,(R Z7797 u108 108),Z2963,Z2963⟩⟩,⟨⟨(R Z352 u103 103),Z4672,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z5546,Z1395,Z1395⟩,⟨(R u45 Z2336 45),Z6840,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3318⟩,⟨⟨Z556,(R (R Z4983 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1590 93),Z5812,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z7212,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3691⟩,⟨⟨(R u16 Z784 16),Z5110,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1837,Z6200,Z1837,Z1837⟩,⟨Z2774,Z7544,Z2774,Z2774⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4418,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),Z5292,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2188 u108 108),Z6668,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z7829 u108 108) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4904,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1449 124),Z5567,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2386 45),(R Z6863 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3376⟩,⟨⟨Z573,Z5019,Z573,Z573⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5859,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z7283,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3765⟩,⟨⟨(R Z933 u84 84),(R (R Z5157 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1869 u108 108),Z6350,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2815,(R Z7612 u108 108),Z2815,Z2815⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5192,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1971,Z6500,Z1971,Z1971⟩,⟨(R u24 Z2849 24),(R Z7748 u108 108),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u72 Z185 72),Z4568,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1328,Z5464,Z1328,Z1328⟩,⟨Z2253,Z6758,Z2253,Z2253⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z504,Z4930,Z504,Z504⟩,⟨(R u93 Z1498 93),Z5675,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7015 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3564⟩,⟨⟨(R Z615 u108 108),Z5052,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1788 u39 39),(R Z6028 u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2665 124),(R Z7379 u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4222 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨Z2070,Z6564,Z2070,Z2070⟩,⟨(R Z2889 u88 88),(R Z7775 u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4628 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1374,(R (R Z5513 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z6808,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3235⟩,⟨⟨Z537,Z4965,Z537,Z537⟩,⟨(R u93 Z1535 93),Z5772,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z7177,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨(R Z721 u80 80),Z5092,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1825,Z6108,Z1825,Z1825⟩,⟨Z2756,Z7514,Z2756,Z2756⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z5278,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2151,Z6624,Z2151,Z2151⟩,⟨(R u124 Z2973 124),Z7803,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4694,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1409,(R (R Z5551 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2357 109),Z6844,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩,⟨⟨Z560,Z4990,Z560,Z560⟩,⟨(R u93 Z1594 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z7224,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5118,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,Z6216,Z1848,Z1848⟩,⟨Z2778,(R Z7556 u128 128),Z2778,Z2778⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4442,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),Z5299,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,Z6684,Z2199,Z2199⟩,⟨(R u124 Z3032 124),(R Z7839 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z472,Z4909,Z472,Z472⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5580,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u109 Z2409 109),(R (R Z6868 u108 108) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩,⟨⟨(R u16 Z577 16),Z5028,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1733,Z5964,Z1733,Z1733⟩,⟨(R u113 Z2602 113),(R Z7291 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3795⟩,⟨⟨(R Z983 u84 84),(R (R Z5165 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1920 u103 103),Z6378,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2822,(R Z7622 u128 128),Z2822,Z2822⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4174,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),(R (R Z5214 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1975,Z6516,Z1975,Z1975⟩,⟨(R u24 Z2853 24),(R (R Z7753 u108 108) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z227 65),Z4582,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z5469,Z1335,Z1335⟩,⟨(R Z2263 u60 60),(R Z6772 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3169⟩,⟨⟨Z508,Z4936,Z508,Z508⟩,⟨(R u29 Z1507 29),(R (R Z5685 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z7055,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3572⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5059,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1812 u103 103),Z6052,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),Z7384,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4234,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),Z5238,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u72 Z2074 72),(R Z6576 u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),(R (R Z7781 u108 108) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z298,(R (R Z4644 u39 39) u103 103),Z298,Z298⟩,⟨Z1383,(R (R Z5524 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z543,Z4970,Z543,Z543⟩,⟨(R u29 Z1566 29),Z5785,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z7183,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨Z750,Z5097,Z750,Z750⟩,⟨Z1829,Z6140,Z1829,Z1829⟩,⟨Z2762,(R Z7524 u108 108),Z2762,Z2762⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),Z5283,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2161,(R Z6640 u108 108),Z2161,Z2161⟩,⟨(R u124 Z2985 124),Z7810,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4706,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1416,Z5555,Z1416,Z1416⟩,⟨(R u109 Z2361 109),(R Z6849 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339⟩,⟨⟨Z564,Z4997,Z564,Z564⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z5833 u39 39) u103 103),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u113 Z2556 113),Z7249,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5125,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z6252,Z1856,Z1856⟩,⟨Z2783,(R Z7566 u128 128),Z2783,Z2783⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5306,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2235,(R Z6708 u128 128),Z2235,Z2235⟩,(R u124 Z3080 124)⟩,⟨⟨Z483,Z4914,Z483,Z483⟩,⟨(R u93 Z1484 93),Z5593,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z6874,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3434⟩,⟨⟨(R u16 Z582 16),(R (R Z5032 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1737,Z5986,Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z7314,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩,⟨⟨Z988,(R (R Z5170 u39 39) u103 103),Z988,Z988⟩,⟨Z1936,Z6412,Z1936,Z1936⟩,⟨(R Z2836 u103 103),Z7725,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),Z5218,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2042,Z6536,Z2042,Z2042⟩,⟨(R u24 Z2859 24),Z7759,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z267,Z4596,Z267,Z267⟩,⟨Z1349,(R (R Z5483 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z6795,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z512,Z4956,Z512,Z512⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5753 u39 39) u103 103),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2506 113),(R Z7100 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5065 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),Z6072,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z7490,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4250,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z5249,Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z6592,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z7787,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4656,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨(R u45 Z2332 45),Z6830,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3267⟩,⟨⟨Z548,Z4974,Z548,Z548⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5795 u39 39) u103 103),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2524 49),Z7204,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨(R Z774 u80 80),Z5103,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1833,Z6164,Z1833,Z1833⟩,⟨Z2769,(R Z7539 u108 108),Z2769,Z2769⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4396,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1187,(R (R Z5287 u39 39) u103 103),Z1187,Z1187⟩,⟨(R Z2184 u108 108),(R (R Z6652 u108 108) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,(R (R Z7822 u108 108) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4718,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,(R (R Z5561 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2365 109),(R Z6855 u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3355⟩,⟨⟨Z569,(R (R Z5013 u39 39) u103 103),Z569,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7274 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩,⟨⟨Z908,(R (R Z5149 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1865 u108 108),(R Z6268 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z7594,Z2787,Z2787⟩,(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4494,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z5422,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2240 u108 108),Z6748,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨Z491,Z4919,Z491,Z491⟩,⟨(R u93 Z1488 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2452,(R Z6880 u128 128),Z2452,Z2452⟩,Z3458⟩,⟨⟨Z589,Z5038,Z589,Z589⟩,⟨Z1756,Z6000,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z7324,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3818⟩,⟨⟨(R u20 Z993 20),Z5174,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1947,Z6426,Z1947,Z1947⟩,⟨Z2840,Z7736,Z2840,Z2840⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4156,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z998 20),Z5185,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1963,Z6444,Z1963,Z1963⟩,⟨Z2845,Z7743,Z2845,Z2845⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4560 u39 39) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨Z2247,Z6755,Z2247,Z2247⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z501,Z4925,Z501,Z501⟩,⟨(R u93 Z1493 93),Z5652,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6984,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3496⟩,⟨⟨(R Z612 u80 80),Z5047,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1763,Z6016,Z1763,Z1763⟩,⟨(R u124 Z2659 124),Z7330,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5225,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2056 u8 8),Z6552,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2878,Z7770,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z277 72),Z4618,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6800,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨Z533,Z4961,Z533,Z533⟩,⟨(R u93 Z1532 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R Z7169 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨(R Z718 u80 80),Z5071,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨Z2749,Z7497,Z2749,Z2749⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4336,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z5257,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2133,Z6612,Z2133,Z2133⟩,⟨Z2965,(R Z7798 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z380 72),Z4674,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1406,Z5547,Z1406,Z1406⟩,⟨(R u45 Z2337 45),(R Z6841 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3323⟩,⟨⟨Z557,Z4986,Z557,Z557⟩,⟨(R u93 Z1591 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z7214 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩,⟨⟨(R u16 Z790 16),Z5111,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1838,Z6204,Z1838,Z1838⟩,⟨Z2775,(R Z7545 u128 128),Z2775,Z2775⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z5294,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,Z6676,Z2189,Z2189⟩,⟨(R u124 Z3028 124),Z7833,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z455,Z4906,Z455,Z455⟩,⟨(R u96 Z1451 96),Z5568,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2394 45),(R Z6864 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3382⟩,⟨⟨Z574,Z5020,Z574,Z574⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5862,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z7285,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩,⟨⟨Z934,Z5160,Z934,Z934⟩,⟨(R Z1870 u108 108),Z6358,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2817,(R Z7613 u108 108),Z2817,Z2817⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4166,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5208,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1972,Z6504,Z1972,Z1972⟩,⟨(R u24 Z2850 24),(R Z7749 u108 108),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z191 u84 84),Z4570,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1329,(R (R Z5465 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2255,Z6761,Z2255,Z2255⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z505,Z4931,Z505,Z505⟩,⟨(R u93 Z1499 93),Z5676,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z7026 u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3566⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5053,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1789,Z6032,Z1789,Z1789⟩,⟨(R u124 Z2671 124),(R Z7380 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4224 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5231,Z1095,Z1095⟩,⟨(R u72 Z2071 72),(R Z6568 u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7776 u108 108),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4632 u39 39) u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1380,Z5515,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩,⟨⟨Z539,Z4966,Z539,Z539⟩,⟨(R u93 Z1536 93),Z5773,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),Z7178,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z722,(R (R Z5094 u39 39) u103 103),Z722,Z722⟩,⟨Z1826,Z6120,Z1826,Z1826⟩,⟨Z2757,Z7516,Z2757,Z2757⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5279,Z1148,Z1148⟩,⟨Z2152,(R Z6628 u128 128),Z2152,Z2152⟩,⟨(R u124 Z2975 124),Z7804,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4696,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1412,Z5552,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z6845,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3333⟩,⟨⟨Z561,Z4992,Z561,Z561⟩,⟨(R u93 Z1595 93),(R (R Z5828 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z7226 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5119 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z6224,Z1850,Z1850⟩,⟨Z2780,Z7558,Z2780,Z2780⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4448,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5302,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2209,Z6692,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z7844,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z475,Z4911,Z475,Z475⟩,⟨(R u29 Z1469 29),Z5582,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z6869,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3422⟩,⟨⟨(R u16 Z578 16),(R (R Z5029 u39 39) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z7307,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3797⟩,⟨⟨(R Z984 u84 84),(R (R Z5166 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,⟨Z2828,Z7624,Z2828,Z2828⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5215,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1976,Z6524,Z1976,Z1976⟩,⟨(R u24 Z2855 24),Z7754,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4584,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z5473 u39 39) u103 103),Z1344,Z1344⟩,⟨(R Z2266 u60 60),Z6773,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3181⟩,⟨⟨Z509,Z4952,Z509,Z509⟩,⟨(R u29 Z1508 29),Z5688,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z7064,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3574⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5060,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1813 u103 103),Z6060,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),Z7390,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),Z5242,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u72 Z2075 72),Z6580,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u113 Z2921 113),Z7782,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,(R (R Z4648 u39 39) u103 103),Z300,Z300⟩,⟨Z1384,Z5526,Z1384,Z1384⟩,⟨(R u109 Z2328 109),Z6815,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z544,(R (R Z4971 u39 39) u103 103),Z544,Z544⟩,⟨(R u29 Z1567 29),(R (R Z5790 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z7184,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩,⟨⟨(R Z771 u80 80),Z5098,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1830,Z6148,Z1830,Z1830⟩,⟨Z2763,Z7528,Z2763,Z2763⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z5284,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2171,(R Z6644 u108 108),Z2171,Z2171⟩,⟨(R u124 Z2986 124),(R Z7811 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4708,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u20 Z1421 20),Z5558,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2362 109),Z6850,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3351⟩,⟨⟨Z565,Z4998,Z565,Z565⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R Z5834 u39 39) u103 103),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨(R u113 Z2557 113),(R Z7256 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3732⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5126,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1857,Z6256,Z1857,Z1857⟩,⟨Z2784,Z7582,Z2784,Z2784⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4466,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u32 32),Z5308,(R (R u24 (R Z1225 u8 8) 24) u32 32),(R (R u24 (R Z1225 u8 8) 24) u32 32)⟩,⟨(R Z2236 u108 108),(R Z6712 u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3082 124)⟩,⟨⟨Z486,Z4915,Z486,Z486⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z6875,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3451⟩,⟨⟨(R u16 Z583 16),(R (R Z5034 u39 39) u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1749,Z5988,Z1749,Z1749⟩,⟨(R u113 Z2613 113),Z7315,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3814⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z5171 u39 39) u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1937,Z6416,Z1937,Z1937⟩,⟨(R Z2837 u103 103),Z7733,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5220,Z1042,Z1042⟩,⟨Z2044,Z6540,Z2044,Z2044⟩,⟨Z2861,Z7761,Z2861,Z2861⟩⟩,⟨⟨(R Z268 u8 8),Z4602,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1353,(R (R Z5484 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6796,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z518,Z4957,Z518,Z518⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5757,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2507 113),(R Z7106 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨Z1818,(R Z6074 u108 108),Z1818,Z1818⟩,⟨Z2731,Z7493,Z2731,Z2731⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,Z5251,Z1128,Z1128⟩,⟨(R u109 Z2110 109),Z6596,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z7789,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z329 72),Z4660,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1389,Z5542,Z1389,Z1389⟩,⟨(R u45 Z2333 45),(R Z6832 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3272⟩,⟨⟨Z550,Z4975,Z550,Z550⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5797,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2525 49),Z7207,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩,⟨⟨Z776,Z5105,Z776,Z776⟩,⟨Z1834,Z6180,Z1834,Z1834⟩,⟨Z2771,Z7540,Z2771,Z2771⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4402,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R (R Z5288 u39 39) u103 103),Z1190,Z1190⟩,⟨(R Z2185 u108 108),Z6656,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z7823 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4720,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),(R (R Z5562 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2381,(R Z6856 u108 108),Z2381,Z2381⟩,Z3359⟩,⟨⟨(R u16 Z570 16),Z5014,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5846,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7277 u108 108) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3759⟩,⟨⟨(R Z930 u84 84),Z5151,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1866 u108 108),Z6272,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2789,(R Z7598 u108 108),Z2789,Z2789⟩,Z4094⟩⟩,⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨Z1304,(R (R Z5423 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2241,Z6750,Z2241,Z2241⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z492,Z4920,Z492,Z492⟩,⟨(R u93 Z1489 93),Z5638,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u16 Z2453 16),Z6901,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3463⟩,⟨⟨Z593,Z5041,Z593,Z593⟩,⟨Z1759,(R Z6004 u108 108),Z1759,Z1759⟩,⟨(R u113 Z2617 113),(R Z7325 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5177,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1950,Z6428,Z1950,Z1950⟩,⟨Z2841,Z7737,Z2841,Z2841⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4160 u39 39) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z999 20),Z5188,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1966,(R Z6448 u128 128),Z1966,Z1966⟩,⟨Z2846,Z7744,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z178 72),Z4562,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1323,(R (R Z5446 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2249,Z6756,Z2249,Z2249⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z502,Z4928,Z502,Z502⟩,⟨(R u93 Z1495 93),Z5667,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7012,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3547⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5049,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨Z2660,(R Z7331 u128 128),Z2660,Z2660⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2068,Z6556,Z2068,Z2068⟩,⟨(R Z2887 u128 128),Z7771,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z284 72),Z4620,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6803,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3216⟩,⟨⟨Z534,Z4962,Z534,Z534⟩,⟨(R u93 Z1533 93),Z5768,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z7174,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨(R Z719 u80 80),Z5072,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1823,Z6096,Z1823,Z1823⟩,⟨Z2750,Z7498,Z2750,Z2750⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4340 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),(R (R Z5269 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,Z6616,Z2136,Z2136⟩,⟨(R Z2967 u60 60),(R Z7799 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4676,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1407,Z5549,Z1407,Z1407⟩,⟨(R u45 Z2339 45),Z6842,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3324⟩,⟨⟨Z558,Z4987,Z558,Z558⟩,⟨(R u93 Z1592 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z7220 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),Z5113,(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1845,(R Z6208 u108 108),Z1845,Z1845⟩,⟨Z2776,(R Z7546 u108 108),Z2776,Z2776⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4432,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),Z5296,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,Z6680,Z2197,Z2197⟩,⟨(R u124 Z3030 124),Z7835,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z459,Z4907,Z459,Z459⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5571,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u45 Z2395 45),(R Z6865 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3385⟩,⟨⟨Z575,(R (R Z5021 u39 39) u103 103),Z575,Z575⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z7286 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩,⟨⟨Z936,Z5163,Z936,Z936⟩,⟨(R u109 Z1905 109),Z6360,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2818,(R Z7614 u108 108),Z2818,Z2818⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4170,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1003 20),Z5209,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1973,(R Z6508 u108 108),Z1973,Z1973⟩,⟨Z2851,(R Z7750 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u1 Z195 1),Z4573,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z5467,Z1330,Z1330⟩,⟨Z2257,Z6766,Z2257,Z2257⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z506,Z4933,Z506,Z506⟩,⟨(R u29 Z1505 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z7029,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3569⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5056,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1791 u39 39),Z6035,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2677 u84 84),(R Z7381 u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3854⟩⟩,⟨⟨⟨Z35,Z4226,Z35,Z35⟩,⟨(R u24 Z1096 24),Z5233,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u72 Z2072 72),Z6572,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7777 u108 108),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4634 u39 39) u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1381,Z5517,Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z6810,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z541,Z4967,Z541,Z541⟩,⟨Z1553,Z5782,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z7181 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3637⟩,⟨⟨Z724,Z5095,Z724,Z724⟩,⟨Z1827,Z6132,Z1827,Z1827⟩,⟨Z2758,Z7522,Z2758,Z2758⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4356,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1151 24),Z5280,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2156,(R Z6632 u108 108),Z2156,Z2156⟩,⟨(R u124 Z2983 124),(R Z7807 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4702,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1413,Z5553,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z6847 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3335⟩,⟨⟨Z562,(R (R Z4994 u39 39) u103 103),Z562,Z562⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R (R Z5830 u39 39) u103 103),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u113 Z2554 113),(R Z7241 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5122,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1851,Z6228,Z1851,Z1851⟩,⟨Z2781,Z7559,Z2781,Z2781⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1205 24),Z5303,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2212,Z6696,Z2212,Z2212⟩,⟨(R u124 Z3035 124),(R Z7845 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z478,Z4912,Z478,Z478⟩,⟨(R u29 Z1473 29),Z5583,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),Z6870,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3427⟩,⟨⟨Z580,(R (R Z5030 u39 39) u103 103),Z580,Z580⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z7312,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3799⟩,⟨⟨(R Z985 u84 84),(R (R Z5167 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1931,Z6406,Z1931,Z1931⟩,⟨Z2831,Z7625,Z2831,Z2831⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5216,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z2030,Z6528,Z2030,Z2030⟩,⟨(R u24 Z2856 24),Z7755,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z244,Z4588,Z244,Z244⟩,⟨Z1347,Z5477,Z1347,Z1347⟩,⟨(R Z2267 u60 60),Z6775,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3182⟩,⟨⟨Z510,Z4953,Z510,Z510⟩,⟨(R u29 Z1509 29),Z5693,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),Z7082,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5061,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1814 u103 103),Z6064,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R Z7391 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),Z5243,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u72 Z2076 72),Z6584,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2928 113),Z7783,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4652,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1385,Z5527,Z1385,Z1385⟩,⟨Z2329,(R Z6817 u128 128),Z2329,Z2329⟩,Z3263⟩,⟨⟨Z545,Z4972,Z545,Z545⟩,⟨(R u29 Z1568 29),(R (R Z5792 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R Z7187 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩,⟨⟨(R Z772 u80 80),Z5100,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1831,Z6152,Z1831,Z1831⟩,⟨Z2764,Z7531,Z2764,Z2764⟩,Z3888⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨(R u24 Z1158 24),(R (R Z5285 u39 39) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2180,(R Z6648 u108 108),Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R Z7818 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z406,Z4714,Z406,Z406⟩,⟨(R u20 Z1427 20),(R (R Z5559 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2363 109),Z6851,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3352⟩,⟨⟨(R u16 Z566 16),Z5000,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R Z5837 u39 39) u103 103),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨(R u113 Z2558 113),Z7257,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩,⟨⟨Z883,Z5129,Z883,Z883⟩,⟨Z1860,Z6260,Z1860,Z1860⟩,⟨Z2785,Z7588,Z2785,Z2785⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4476,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z5309,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),Z6734,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨Z488,Z4916,Z488,Z488⟩,⟨(R u93 Z1486 93),Z5621,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2433 u103 103),Z6876,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3455⟩,⟨⟨(R u16 Z584 16),(R (R Z5035 u39 39) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1753,Z5992,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z7321,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩,⟨⟨(R u20 Z991 20),Z5172,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1940,Z6420,Z1940,Z1940⟩,⟨(R Z2838 u103 103),(R Z7734 u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5221,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2047,(R Z6542 u108 108),Z2047,Z2047⟩,⟨Z2867,(R Z7762 u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z270 u8 8),Z4604,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,(R (R Z5487 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2314 109),Z6797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z519,(R (R Z4958 u39 39) u103 103),Z519,Z519⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5760,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2508 113),(R Z7154 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3593⟩,⟨⟨(R u16 Z682 16),Z5067,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1819,(R Z6076 u108 108),Z1819,Z1819⟩,⟨Z2734,(R Z7494 u108 108),Z2734,Z2734⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,Z5253,Z1138,Z1138⟩,⟨(R u109 Z2115 109),(R Z6600 u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z7790 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z331 72),Z4668,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1391,(R (R Z5543 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2334 45),Z6833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3278⟩,⟨⟨Z551,Z4977,Z551,Z551⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5798,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2527 49),(R Z7208 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3689⟩,⟨⟨(R u16 Z778 16),(R (R Z5107 u39 39) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1835,Z6184,Z1835,Z1835⟩,⟨Z2772,Z7542,Z2772,Z2772⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4414,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1192,(R (R Z5290 u39 39) u103 103),Z1192,Z1192⟩,⟨(R Z2186 u108 108),Z6660,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3020 u60 60),(R Z7825 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4730,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1445 96),(R (R Z5564 u39 39) u103 103),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2383 45),Z6857,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3373⟩,⟨⟨(R u16 Z571 16),Z5016,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5856,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7279,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3762⟩,⟨⟨(R Z931 u84 84),Z5152,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1867,Z6280,Z1867,Z1867⟩,⟨Z2796,Z7606,Z2796,Z2796⟩,Z4096⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4508,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1307,Z5425,Z1307,Z1307⟩,⟨Z2243,Z6751,Z2243,Z2243⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨Z495,Z4922,Z495,Z495⟩,⟨(R u93 Z1490 93),Z5646,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u16 Z2454 16),(R Z6916 u128 128),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3465⟩,⟨⟨Z594,Z5043,Z594,Z594⟩,⟨Z1760,Z6006,Z1760,Z1760⟩,⟨Z2628,Z7327,Z2628,Z2628⟩,Z3823⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5179,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1954,Z6432,Z1954,Z1954⟩,⟨Z2842,(R Z7740 u128 128),Z2842,Z2842⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4162,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5189,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1969,Z6496,Z1969,Z1969⟩,⟨(R u24 Z2847 24),(R Z7747 u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 Z180 72),Z4564,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨Z2251,(R Z6757 u108 108),Z2251,Z2251⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z503,(R (R Z4929 u39 39) u103 103),Z503,Z503⟩,⟨(R u93 Z1497 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7014,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3563⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5050,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1786 u39 39),Z6024,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2662 124),(R Z7378 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4218,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z5229,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2069 72),Z6560,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7772,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4624 u39 39) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z6807,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3234⟩,⟨⟨Z536,Z4964,Z536,Z536⟩,⟨(R u93 Z1534 93),Z5770,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z7175,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩,⟨⟨(R Z720 u80 80),Z5090,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1824,(R Z6100 u128 128),Z1824,Z1824⟩,⟨Z2754,(R Z7500 u128 128),Z2754,Z2754⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),(R (R Z5277 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,Z6620,Z2150,Z2150⟩,⟨(R Z2970 u60 60),(R Z7801 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z4688,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,Z5550,Z1408,Z1408⟩,⟨(R u109 Z2356 109),Z6843,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3326⟩,⟨⟨Z559,Z4989,Z559,Z559⟩,⟨(R u93 Z1593 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z7222,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3715⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5114,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨Z2777,(R (R Z7551 u108 108) u128 128),Z2777,Z2777⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4438 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z5298,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨(R u124 Z3031 124),(R Z7836 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z471,Z4908,Z471,Z471⟩,⟨(R u124 Z1455 124),Z5572,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2398 45),(R Z6866 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3413⟩,⟨⟨(R u16 Z576 16),Z5025,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1723,Z5956,Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R Z7289 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩,⟨⟨(R u20 Z941 20),Z5164,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 Z1906 109),Z6370,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,(R (R Z7617 u108 108) u128 128),Z2820,Z2820⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4172,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1004 20),Z5210,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1974,Z6512,Z1974,Z1974⟩,⟨Z2852,(R Z7752 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z221 65),Z4576,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z5468,Z1333,Z1333⟩,⟨Z2260,Z6768,Z2260,Z2260⟩,Z3158⟩,⟨⟨Z507,Z4935,Z507,Z507⟩,⟨(R u29 Z1506 29),(R (R Z5683 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z7030 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3570⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5058,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1799,Z6036,Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z7383,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1098 24),Z5234,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2073,(R Z6574 u108 108),Z2073,Z2073⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7778 u108 108),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4636 u39 39) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1382,Z5520,Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z6811 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z542,Z4969,Z542,Z542⟩,⟨(R u29 Z1564 29),Z5784,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z7182,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u16 Z729 16),Z5096,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨Z2760,Z7523,Z2760,Z2760⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1152 24),Z5281,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2159,(R Z6636 u108 108),Z2159,Z2159⟩,⟨(R u124 Z2984 124),Z7808,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4704,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u20 Z1415 20),Z5554,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2360 109),Z6848,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3337⟩,⟨⟨Z563,Z4996,Z563,Z563⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R Z5831 u39 39) u103 103),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u113 Z2555 113),Z7248,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5123,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1854,Z6244,Z1854,Z1854⟩,⟨Z2782,(R Z7560 u128 128),Z2782,Z2782⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4462,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5305,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2231,Z6704,Z2231,Z2231⟩,⟨Z3051,Z7846,Z3051,Z3051⟩⟩,⟨⟨Z481,(R (R Z4913 u39 39) u103 103),Z481,Z481⟩,⟨(R u29 Z1483 29),Z5586,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R Z6873 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3430⟩,⟨⟨Z581,(R (R Z5031 u39 39) u103 103),Z581,Z581⟩,⟨Z1736,Z5980,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R Z7313 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩,⟨⟨(R Z986 u84 84),(R (R Z5168 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1934,Z6408,Z1934,Z1934⟩,⟨(R Z2834 u103 103),(R Z7629 u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5217,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2041,Z6534,Z2041,Z2041⟩,⟨(R u24 Z2858 24),(R Z7758 u128 128),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z247,(R (R Z4592 u39 39) u103 103),Z247,Z247⟩,⟨Z1348,(R (R Z5482 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z6793,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3183⟩,⟨⟨Z511,Z4954,Z511,Z511⟩,⟨(R u29 Z1510 29),Z5701,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z7087,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3578⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5064,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R Z7394 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R Z2077 u103 103),Z6588,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2933 113),(R Z7786 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4654,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1386,Z5528,Z1386,Z1386⟩,⟨(R u45 Z2331 45),Z6829,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3266⟩,⟨⟨Z547,Z4973,Z547,Z547⟩,⟨(R u29 Z1569 29),(R (R Z5794 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z7202,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3647⟩,⟨⟨(R Z773 u80 80),Z5101,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1832,Z6156,Z1832,Z1832⟩,⟨Z2768,(R Z7532 u108 108),Z2768,Z2768⟩,(R (R Z3942 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4384,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R (R Z5286 u39 39) u103 103),Z1167,Z1167⟩,⟨(R Z2183 u108 108),(R (R Z6649 u108 108) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R Z7819 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),Z4716,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1440 96),(R (R Z5560 u39 39) u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2364 109),Z6852,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3353⟩,⟨⟨Z567,Z5001,Z567,Z567⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z5839,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2575,(R Z7264 u128 128),Z2575,Z2575⟩,Z3756⟩,⟨⟨(R u20 Z894 20),(R (R Z5130 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1863,Z6264,Z1863,Z1863⟩,⟨Z2786,(R Z7590 u108 108),Z2786,Z2786⟩,(R (R Z4090 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4478,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5312,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2239 u108 108),Z6735,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨Z489,Z4917,Z489,Z489⟩,⟨(R u93 Z1487 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z6877 u128 128),Z2435,Z2435⟩,Z3456⟩,⟨⟨Z585,Z5037,Z585,Z585⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z7323,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3817⟩,⟨⟨(R u20 Z992 20),Z5173,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,(R Z6424 u108 108),Z1943,Z1943⟩,⟨(R Z2839 u103 103),Z7735,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5222,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6544 u108 108),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2869,(R Z7765 u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z275 72),Z4608,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1355,Z5490,Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z6798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z522,Z4959,Z522,Z522⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5763 u39 39) u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2509 113),(R Z7162 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨Z696,Z5068,Z696,Z696⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨Z2742,Z7495,Z2742,Z2742⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5254,Z1140,Z1140⟩,⟨(R u109 Z2121 109),(R Z6604 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,(R Z7793 u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z334 72),Z4670,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1394,Z5544,Z1394,Z1394⟩,⟨(R u45 Z2335 45),Z6839,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3290 u32 32) u60 60)⟩,⟨⟨Z555,Z4978,Z555,Z555⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5803,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2528 49),Z7209,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3690⟩,⟨⟨(R u16 Z781 16),Z5109,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1836,Z6192,Z1836,Z1836⟩,⟨Z2773,Z7543,Z2773,Z2773⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4416,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z5291 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2187,Z6664,Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R (R Z7826 u108 108) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4732,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u96 Z1446 96) 124),(R (R Z5565 u39 39) u103 103),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u45 Z2385 45),(R Z6862 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3375⟩,⟨⟨(R u16 Z572 16),Z5017,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5858,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7282 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3763⟩,⟨⟨(R Z932 u84 84),Z5153,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1868 u108 108),Z6284,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2810 u39 39),(R Z7611 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4100⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4510,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1315,Z5426,Z1315,Z1315⟩,⟨Z2244,Z6753,Z2244,Z2244⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z497,Z4923,Z497,Z497⟩,⟨(R u93 Z1491 93),Z5648,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u16 Z2455 16),Z6918,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3469⟩,⟨⟨Z599,Z5045,Z599,Z599⟩,⟨Z1761,Z6008,Z1761,Z1761⟩,⟨(R u20 Z2647 20),Z7328,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3824⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5181,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1960,Z6436,Z1960,Z1960⟩,⟨Z2843,(R Z7741 u108 108),Z2843,Z2843⟩,Z4150⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22340 ok22340)
