import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s32420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 10551960965571011592206) (lf 6346382606463792283672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 8265060184905422045248) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 7674674278363839266836) (lf 778333) (lf 778333))) (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 7046766629) (lf 6420178592157042720796) (lf 7046766629) (lf 7046766629)) (node (lf 13758931077) (lf 11141341222) (lf 13758931077) (lf 13758931077)) (node (lf 8929278100447367282850) (lf 127555697705016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745353871) (lf 918820090991370268) (lf 11745353871) (lf 11745353871)) (node (lf 105015105872015) (lf 7379472335485979164702) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1071975468972752984) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1153051257985663012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834823) (lf 1008900885470511148) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 7969885227341442498568) (lf 14430134419) (lf 14430134419)) (node (lf 1711431637323710524) (lf 1153040265150922822) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 7526983234382605828120) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1071941932593037320) (lf 12684992669) (lf 12684992669)) (node (lf 761933) (lf 17181098006) (lf 761933) (lf 761933))) (node (node (lf 13490004101) (lf 711652308504789016) (lf 13490004101) (lf 13490004101)) (node (lf 128104447385737) (lf 8264898035527627112476) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964805) (lf 828752501791981604) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 127556637229126) (lf 15906676901) (lf 15906676901))) (node (node (lf 13959807112) (lf 810737553727979550) (lf 13959807112) (lf 13959807112)) (node (lf 532525) (lf 7379517371482252951582) (lf 532525) (lf 532525)) (node (lf 130305886871749) (lf 7674512142180183867400) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944145) (lf 8781587019075087368230) (lf 7449944145) (lf 7449944145))) (node (node (lf 1253401) (lf 1008901980485607470) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 6715425586424339398702) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269854691476) (lf 8781623031379431981064) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3350935) (lf 1153055658985029712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 7895981166252251250712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1071941932861472780) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 7969930271034297679894) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 864774695835664408) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 7084360458003596869660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 1071947981182058534) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 135254426697816) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 783718705078321192) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 7527046293573482151976) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730827) (lf 135249057988616) (lf 16040730827) (lf 16040730827)) (node (lf 958517) (lf 1153051259327840312) (lf 958517) (lf 958517))) (node (node (lf 101715094462613) (lf 864791194952532022) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974313) (lf 7896107279136445759534) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415303) (lf 1153051256375050252) (lf 135804250415303) (lf 135804250415303)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 7379517368183718068248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 738675560972320788) (lf 614467) (lf 614467)) (node (lf 843811) (lf 135250937036836) (lf 843811) (lf 843811))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 8265042150715703230492) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 140750642962500) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 6789149506826970382372) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6641530511650192507012) (lf 810742494416699427) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 7527172394363048755240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 8560036922513145774088) (lf 6510223437) (lf 6510223437)) (node (lf 7986815033) (lf 8560262135479863541828) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286299) (lf 918844280247222307) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 8265060178308352278580) (lf 499739) (lf 499739)) (node (lf 48934106505241) (lf 1153029266276384782) (lf 48934106505241) (lf 48934106505241)) (lf 3178789)))) (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 7084252369413516525592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532541) (lf 8265105225299742343240) (lf 532541) (lf 532541)) (node (lf 12765570287955020955674) (lf 8707800032884510294036) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541129) (lf 7379409283991684235292) (lf 3825541129) (lf 3825541129)) (node (lf 12027664485213765386246) (lf 13288824902) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 17181376568) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 6641611579735509680158) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772246155) (lf 1071986464089030764) (lf 15772246155) (lf 15772246155)) (node (lf 130307833036972) (lf 1153022670817132582) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118208171532435) (lf 810743601377476654) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564352149) (lf 9002902895471056437256) (lf 14564352149) (lf 14564352149)) (node (lf 17181884606) (lf 1153056757825585222) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 6420223625954293252120) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 698139315498287116) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 6789149499130388987926) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490266249) (lf 878296495538143256) (lf 13490266249) (lf 13490266249)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874311) (lf 1044925283906158628) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 17181491270) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 7527136360068471586846) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 6789077433839769534472) (lf 114912724033677) (lf 114912724033677)) (node (lf 893033) (lf 1153051258119880742) (lf 893033) (lf 893033))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 7896017207143898185774) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 9003074032256896827400) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 1153051262549065832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 7084333434206809341976) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 738675560569667598) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 8707836062781040951318) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10537246859) (lf 918817891967852568) (lf 10537246859) (lf 10537246859)) (node (lf 7315234859) (lf 8264952078723155656732) (lf 7315234859) (lf 7315234859)) (node (lf 99135754527527676485861384) (lf 936849887965347896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 134155988795496) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312403) (lf 900812289282998307) (lf 10537312403) (lf 10537312403)) (node (lf 101716973740197) (lf 7084333443002902364200) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 7305649318299359805448) (lf 16040730767) (lf 16040730767)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 918834384642531382) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 7084369478396991160372) (lf 101717107875993) (lf 101717107875993)) (node (lf 118211661586583) (lf 114358739402766) (lf 118211661586583) (lf 118211661586583)) (lf 3162391))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 2751782949) (lf 7379562404179991855128) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 891797948303196180) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 108862791794726) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 783712101566103580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674252) (lf 6420223629252828135454) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013001) (lf 1062958374113345606) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 864785690750451747) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 8265105207707556298792) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712333) (lf 7674674271766769500168) (lf 1712333) (lf 1712333)) (node (lf 7852466233) (lf 9003083072441500418116) (lf 7852466233) (lf 7852466233))) (node (node (lf 1286173) (lf 963880284506996808) (lf 1286173) (lf 1286173)) (node (lf 11584834534455200006170) (lf 7896071254737473241142) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288921) (lf 1153030365788028942) (lf 6510288921) (lf 6510288921)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8264843990133075312664) (lf 1335331) (lf 1335331)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 101165136543766) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335525) (lf 6346436651858344083484) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430052551) (lf 15570526312) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722761) (lf 756694358199435294) (lf 9597722761) (lf 9597722761)) (node (lf 3154485289) (lf 7527055295275178770462) (lf 3154485289) (lf 3154485289)) (node (lf 59928820162573) (lf 7305550239107557474312) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958123) (lf 8707745999584586399782) (lf 1958123) (lf 1958123))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 7896071249239915102252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836757) (lf 8560226073697495678984) (lf 14832836757) (lf 14832836757)) (node (lf 17248813248) (lf 1153040265822011472) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 7379454317788934766616) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 747682759690207244) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 7674674279463350894614) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 810731499300347928) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 8264916049926136627228) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1107975678689460260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 130855843250256) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 918821190502735902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 101164197019656) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 7674737348549831868472) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945329673) (lf 918833290969448500) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339638497305) (lf 7527091332868290822190) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426780905495) (lf 101164465455116) (lf 65426780905495) (lf 65426780905495)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 8264925054926368129048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 936833944174329870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 101166076067876) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112710479093899) (lf 963877532842246168) (lf 112710479093899) (lf 112710479093899)) (node (lf 7315234853) (lf 7896026204447548293148) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 891820488761327684) (lf 110514274869385) (lf 110514274869385)) (node (lf 860233) (lf 134156257230956) (lf 860233) (lf 860233))) (node (node (lf 10537345173) (lf 918841537642201128) (lf 10537345173) (lf 10537345173)) (node (lf 101716973625493) (lf 6715425583125804515368) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 8781388844198808289288) (lf 16040648847) (lf 16040648847)) (node (lf 16577781975) (lf 1153030369411907652) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 900825483422752832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 7379562419573154644020) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108004270019068054) (lf 135249460641806) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 3825541159) (lf 7527172385566955733016) (lf 3825541159) (lf 3825541159)) (node (lf 11953832472922519257092) (lf 10403102742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 129753513033766) (lf 1990887) (lf 1990887))) (node (node (lf 9961448981879698046982) (lf 819744752848519196) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4228243495) (lf 7379454321087469649950) (lf 4228243495) (lf 4228243495)) (node (lf 7969930299079227113608) (lf 972891879123910736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071986469458493610) (lf 1153022670682914852) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7379481350381815316524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027432137) (lf 7305793433487435923464) (lf 14027432137) (lf 14027432137)) (node (lf 1693418338862694456) (lf 8707800060372300988486) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 103914386137229) (lf 963882483530252364) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 8265042165009354391606) (lf 1548443) (lf 1548443)) (node (lf 14564384921) (lf 101165002326036) (lf 14564384921) (lf 14564384921)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 6641539518842936737816) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 882790748243132424) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 118757322850326) (lf 1810525) (lf 1810525))) (node (node (lf 11342520455) (lf 734172511369134104) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160359) (lf 7084306414808068325404) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430036103) (lf 16510050422) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 135253084520516) (lf 15638241477) (lf 15638241477))) (node (node (lf 9530605704) (lf 774706001822973982) (lf 9530605704) (lf 9530605704)) (node (lf 385065) (lf 7379508364282998194206) (lf 385065) (lf 385065)) (node (lf 100344827939109294114947084) (lf 81372987424776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 7969885243834116915238) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900690) (lf 918829986596020270) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 8265042159511796252716) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832672917) (lf 9076734907762302648328) (lf 14832672917) (lf 14832672917)) (node (lf 3219847) (lf 9003074071839315427408) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 6715389545532692463640) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581247) (lf 936833944040112140) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 7674728322658879438870) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 819738698689306648) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 7379481341585722294300) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 936839992360697894) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 127557845188696) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496389) (lf 963877533244899358) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 8265105202209998159902) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 118756383326216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019665060905138) (lf 1153035866164822072) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10330573028832560988180) (lf 1008905283517022260) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 7527136368864564609070) (lf 4362543145) (lf 4362543145)) (node (lf 103367511405016791359471638) (lf 127552744914956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195149))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 7527082313574408159256) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 1071941932995690510) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589652176) (lf 118758262374436) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13758472325) (lf 711654507528044572) (lf 13758472325) (lf 13758472325)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 1062957274601717828) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 17181818990) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339626117) (lf 783720896249823267) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 7896026211044618059816) (lf 134702322458773) (lf 134702322458773)) (node (lf 130855843971214) (lf 7231871349203642138632) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986913385) (lf 8781587035567761784900) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667656) (lf 963875879145439267) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495894168) (lf 7527172400960118521908) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 53332287348809) (lf 7674593210272011567118) (lf 53332287348809) (lf 53332287348809)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 8265060162915189489688) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758963909) (lf 936833944711200790) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 107764488110136) (lf 1925315) (lf 1925315))) (node (node (lf 1171595) (lf 864776894858919964) (lf 1171595) (lf 1171595)) (node (lf 25841409253391) (lf 6420241643651337650206) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 1098992668690514000) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 892973) (lf 8781541981979301953572) (lf 892973) (lf 892973))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 6715425585324827770924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761491) (lf 8707745983091911983112) (lf 1761491) (lf 1761491)) (node (lf 208914994790492) (lf 8560262136579375169606) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 990895282651873420) (lf 1008923970718318659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 7527172407557188288576) (lf 1466539) (lf 1466539)) (node (lf 15101272265) (lf 129752305074196) (lf 15101272265) (lf 15101272265)) (lf 3457325))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 10551960982613777399830) (lf 6420169582758764707864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 8265105220901695832128) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 8707691946493453205524) (lf 761939) (lf 761939))) (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 6641539521041959993372) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 12349300792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 129754720993336) (lf 1876069) (lf 1876069))) (node (node (lf 1302671) (lf 918841536836894748) (lf 1302671) (lf 1302671)) (node (lf 131404458746023) (lf 7527046288075924013086) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 1062977065811017832) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 1153055656032239652) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118207768879239) (lf 1008900880973979692) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 8560181037701221892104) (lf 16309182611) (lf 16309182611)) (node (lf 17249001711) (lf 8781713137456840015942) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 864795044384964764) (lf 1098963530357309448) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241755165) (lf 6789140491931134230550) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325701) (lf 878294296514854936) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 6420241642551826022428) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 882795697320525860) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 129755660517446) (lf 16443547845) (lf 16443547845))) (node (node (lf 13959790728) (lf 810734798842003486) (lf 13959790728) (lf 13959790728)) (node (lf 532521) (lf 7527091324072197799966) (lf 532521) (lf 532521)) (node (lf 112713566560397) (lf 8707529810309797806088) (lf 112713566560397) (lf 112713566560397)) (node (lf 909417) (lf 9002947947960004640806) (lf 909417) (lf 909417))) (node (node (lf 13745439023113) (lf 1008913530592428078) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 7084360467899201519662) (lf 4362543159) (lf 4362543159)) (node (lf 1098997070428668052) (lf 1153040260990173192) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3416479) (lf 1153051261475323992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564847) (lf 1098963530625744908) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348696) (lf 8707800033984021921814) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 900809545872900120) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1098969578946330662) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 17181638744) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 810740302842593320) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 8264916056523206393896) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415695) (lf 17180983304) (lf 14027415695) (lf 14027415695)) (node (lf 16443662517) (lf 1153052358839484472) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462601) (lf 864791188510081078) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 8265042160611307880494) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 91268994875406) (lf 119311441649815) (lf 119311441649815)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 7527091320773662916632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 747682760227078164) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 17181212708) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093893) (lf 774704902311346204) (lf 112710479093893) (lf 112710479093893)) (node (lf 846771849111306380) (lf 7896125283639350624284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 936857584546742342) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541313192) (lf 7231871364596804927524) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7896107275837910876200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 8707610875103090622472) (lf 6510223433) (lf 6510223433)) (node (lf 7986683961) (lf 8707836088069808390212) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302683) (lf 918844280247222339) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 8265105214304626065460) (lf 516147) (lf 516147)) (node (lf 5973401625) (lf 7969885230639977381902) (lf 5973401625) (lf 5973401625)) (lf 3195173)))) (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 87421510402190) (lf 7379400274593406222360) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1153035863748902932) (lf 1810643) (lf 1810643))) (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7046897705) (lf 7526983236581629083676) (lf 7046897705) (lf 7046897705)) (node (lf 12027736542807803314182) (lf 13959913552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 108864805060676) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480967) (lf 1008895937198424092) (lf 10671480967) (lf 10671480967)) (node (lf 1071952929991475342) (lf 6715398556030482104350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 1099008061853302892) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 7305793449980110340134) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145171) (lf 819750800632234030) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161584277) (lf 9076689871766028861448) (lf 14161584277) (lf 14161584277)) (node (lf 17181819070) (lf 8707836094666878156880) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 6641584554839210524696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 698140415009931276) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 8707610882799672016918) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261243017) (lf 783709901133471768) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 7379472334386467536924) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 1062939682415673380) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 118761215164496) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 900809546275553310) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 7896071241543333707806) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 7969669054559328321544) (lf 130306960662733) (lf 130306960662733)) (node (lf 893009) (lf 1153055656166457382) (lf 893009) (lf 893009))) (node (node (lf 48929945346057) (lf 864790088998453300) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542185) (lf 8264952088618760306734) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 1153051256106614792) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 1153052362329145452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 7379481339386699038744) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744825) (lf 747682759824424974) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 8781623039076013375510) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11610988683) (lf 918817891968114712) (lf 11610988683) (lf 11610988683)) (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 1044936279022436408) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 135255500439656) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147925139) (lf 900812295390167080) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 7379481348182792060968) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681671) (lf 7969732104954111623176) (lf 16040681671) (lf 16040681671)) (node (lf 7986667575) (lf 8560181070686570725444) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280490633) (lf 1008906378532118582) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703145) (lf 7379517383576880857140) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 127552879132686) (lf 135804116066455) (lf 135804116066455)) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174565) (lf 7527136356769936703512) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 936833944576983060) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 114360350015526) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 6641584558137745408030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 1071965573368102982) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 9002758795676143108132) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 864785697394393132) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 6641611587432091074604) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206729) (lf 8560117987306438590472) (lf 15101206729) (lf 15101206729)) (node (lf 7047159865) (lf 1153052359644790852) (lf 7047159865) (lf 7047159865))) (node (node (lf 10478164998020038606868) (lf 1008916274136809539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 8265006136212335362102) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 7969930266636251168782) (lf 5973286937) (lf 5973286937)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 6198817661073102192664) (lf 303139) (lf 303139)) (node (lf 499757) (lf 738675560167014408) (lf 499757) (lf 499757)) (node (lf 1728667) (lf 107762206408726) (lf 1728667) (lf 1728667))) (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 6420223628153316507676) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 15838576667) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026924173) (lf 878294296917508126) (lf 14026924173) (lf 14026924173)) (node (lf 4362461229) (lf 7895990176750040891422) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 7969633025762309292040) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 8781532975879558823974) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145159) (lf 900815587818102830) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449541) (lf 8707800026287440527368) (lf 16443449541) (lf 16443449541)) (node (lf 3162371) (lf 8707908152260916215888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 8264898033328603856920) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 828747552983023628) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 7969822184643240591382) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 9597722763) (lf 9597722763)) (node (lf 3154468875) (lf 6641611578635998052380) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852101) (lf 828753601303609382) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 134154378182736) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 918821190502998046) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 8265042151815214858270) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 107761266884616) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 1153030368606601272) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846101) (lf 918833285130903604) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639465) (lf 7896026214343152943150) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151174) (lf 107761535320076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 6715425574329711493144) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214430691536) (lf 107763145932836) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552835723) (lf 1008889885857701912) (lf 112711552835723) (lf 112711552835723)) (node (lf 7315234829) (lf 8264961085922410414108) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013063) (lf 936856485035114564) (lf 119311039013063) (lf 119311039013063)) (node (lf 860201) (lf 135255768875116) (lf 860201) (lf 860201))) (node (node (lf 99516071190661) (lf 963877533915988008) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 7379508369780556333096) (lf 134702591025317) (lf 134702591025317)) (node (lf 130855844004038) (lf 9002749773083725561864) (lf 130855844004038) (lf 130855844004038)) (node (lf 16577781943) (lf 7969930296323065118788) (lf 16577781943) (lf 16577781943))) (node (node (lf 972861642219094152) (lf 900827140743299136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845495992488) (lf 7527136372163099492404) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108004270018969750) (lf 7231862345302922264590) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3473693))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 2751782921) (lf 7896107267041817853976) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 738675561106538518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 130853024677926) (lf 1892547) (lf 1892547))) (node (node (lf 1215997189164187654) (lf 819740898585133084) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3154436111) (lf 7527028273677414498334) (lf 3154436111) (lf 3154436111)) (node (lf 8560226109437932765320) (lf 1044949473161969744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8781532974780047196196) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 900827139401121836) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 7527055302971760164908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206733) (lf 7674728314962298044424) (lf 15101206733) (lf 15101206733)) (node (lf 1693418338057388088) (lf 8781587036667273412678) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 846763051944411276) (lf 1008918477656555596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 7896125297933001785398) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 107762072190996) (lf 123709622509769) (lf 123709622509769)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 6715326495137909162008) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 891797947497889800) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 127553416003606) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004103) (lf 702645109250031640) (lf 13490004103) (lf 13490004103)) (node (lf 128104447402121) (lf 7379454319987958022172) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 2097179) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 17181474884) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358739894408) (lf 878296495940796446) (lf 114358739894408) (lf 114358739894408)) (node (lf 532527) (lf 7527082316872943042590) (lf 532527) (lf 532527)) (node (lf 100344827939107644646129676) (lf 6051198663690790535176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958063) (lf 8707755006783841157158) (lf 1958063) (lf 1958063))) (node (node (lf 7896026202252887867526) (lf 918841538044854318) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 7896125292435443646508) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443285653) (lf 1153035862943596552) (lf 16443285653) (lf 16443285653)) (node (lf 3260675) (lf 1153051260938453072) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 972862741059141644) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 8707745990788493377558) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7527055294175667142684) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 972868789379727398) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 129756868477016) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004497941) (lf 1008893184392585246) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 6420241649148895789096) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 127552476479496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 8707836081472738623544) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 1008905279020490804) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 7896071250339426730030) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215052822) (lf 129751768203276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 7896017195049270280216) (lf 100617059360903) (lf 100617059360903)) (node (lf 1597507) (lf 1098963530759962638) (lf 1597507) (lf 1597507)) (node (lf 140752589619408) (lf 127554355527716) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 11611119757) (lf 878288799225069596) (lf 11611119757) (lf 11611119757)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1071964473856475204) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 135256305746036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537312389) (lf 783720904101576748) (lf 10537312389) (lf 10537312389)) (node (lf 6936804533563976614036) (lf 8264961092519480180776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130855441318030) (lf 7305658325498614562824) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986913369) (lf 9002947964452679057476) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850651272) (lf 963875879145463872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845361676440) (lf 7896107282434980642868) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288983) (lf 1153022669206519822) (lf 6510288983) (lf 6510288983)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 8265105198911463276568) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369576645) (lf 1044920335768289302) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 108863999754296) (lf 1925283) (lf 1925283))) (node (node (lf 10671480967) (lf 900805692213452828) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 1107999867945271376) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 9002902910864219226148) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421443301511) (lf 963864884028997667) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957927) (lf 7084360466799689891884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 9002893888271801679880) (lf 1990867) (lf 1990867)) (node (lf 208914994790460) (lf 8707836089169320017990) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 8117414155484147122316) (lf 1008923977362178134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 7896107289032050409536) (lf 1466523) (lf 1466523)) (node (lf 15101272217) (lf 134150351650836) (lf 15101272217) (lf 15101272217)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 548869) (lf 548869)) (node (lf 10551960982613777399822) (lf 6641530511643681980440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7896125307828606435400) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 7674728321559367811092) (lf 761883) (lf 761883))) (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 6715326497336932417564) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 13153894427) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 134152767569976) (lf 7047258181) (lf 7047258181))) (node (node (lf 1433743) (lf 963859940924637212) (lf 1433743) (lf 1433743)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 1071984265065775208) (lf 1925323) (lf 1925323)) (node (lf 130307833233580) (lf 7674674288259443916838) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118209782161559) (lf 1008913530458210348) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 7084369473998944649260) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352197) (lf 8707754990291166740488) (lf 14564352197) (lf 14564352197)) (node (lf 17181884654) (lf 1153051260267364422) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 1107970729612066824) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 7969732112650693017622) (lf 761885) (lf 761885))) (node (node (lf 11342651529) (lf 774708756306296856) (lf 11342651529) (lf 11342651529)) (node (lf 828755251310133384) (lf 6641602571436743295004) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 891802896575283236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 134153707094086) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474180087848) (lf 8264961087021922041886) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 121510062301381) (lf 8781316786604770230280) (lf 121510062301381) (lf 121510062301381)) (node (lf 909393) (lf 1153049059096592422) (lf 909393) (lf 909393))) (node (node (lf 31337759301653) (lf 819754099167117364) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 7379508373079091216430) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269451923604) (lf 1153049057083326472) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3449251) (lf 8781713156148537688168) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 6641611576436974796824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564831) (lf 698140415144149006) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348688) (lf 9002947939163911618582) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887652997285959254020) (lf 900803493190197272) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020251173) (lf 7527082315773431414812) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745161) (lf 882806692436803640) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 129757942218856) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 819747495654899752) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 6641611585233067819048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730823) (lf 6125057697579801018376) (lf 16040730823) (lf 16040730823)) (node (lf 16443547829) (lf 1153055657374416952) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507017) (lf 900819991971561526) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719529) (lf 8265060175009817395246) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415255) (lf 107761669537806) (lf 135804250415255) (lf 135804250415255)) (lf 3195157))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 7896026202248525037592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 828747553519894548) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 101166210285606) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 878296495806578716) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 8265060165114212745244) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 972886381565771846) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108407095464) (lf 7305658340891777351716) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 30238650343447) (lf 810742495423397932) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 8265042157312772997160) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 9002758780282980319240) (lf 14027432137) (lf 14027432137)) (node (lf 7852597337) (lf 1153040265016705092) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 516123) (lf 7379562420672666271798) (lf 516123) (lf 516123)) (node (lf 6510288969) (lf 8707754993589701623822) (lf 6510288969) (lf 6510288969)) (lf 3227941)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 104464276209814) (lf 7526974227183351070744) (lf 104464276209814) (lf 104464276209814)) (node (lf 4094074909) (lf 698134917183275016) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1153055654958497812) (lf 1810635) (lf 1810635))) (node (node (lf 9740205143286557491204) (lf 3473789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7046766601) (lf 7895918118056491204636) (lf 7046766601) (lf 7046766601)) (node (lf 98531217821732469624815622) (lf 14496235547) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 1008892084880957468) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 7084333437505344225310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 5460875831733246869512) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 7674728331454972461094) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 100615985488007) (lf 878301994572759086) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 7379562415175108132908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836805) (lf 1153030365385375752) (lf 14832836805) (lf 14832836805)) (node (lf 16510730430) (lf 8781623070961850581072) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 6715371531134182948888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 10403020812) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1153012774138593302) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793297612932) (lf 783715955561054232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962452104) (lf 7527046286976412385308) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745223) (lf 1071946881670430756) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 127557308317776) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 900806791725080606) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 90169080578056) (lf 130306155323533) (lf 130306155323533)) (node (lf 860241) (lf 7674728341350577111096) (lf 860241) (lf 860241))) (node (node (lf 48932092846103) (lf 900827139937992756) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 7084369475098456277038) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 9003083039456151584776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 1153055660864077932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 7527055291976643887128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197728441) (lf 882790748645785614) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474265) (lf 1153040261929697302) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13758472331) (lf 918841536568459288) (lf 13758472331) (lf 13758472331)) (node (lf 59926403964965) (lf 7379517370382741323804) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 1071957876786708536) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 17181769832) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 900827139132686376) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 7895990182247599030312) (lf 103916265447573) (lf 103916265447573)) (node (lf 13624729743) (lf 8560027915313891016712) (lf 13624729743) (lf 13624729743)) (node (lf 16577880279) (lf 8707755023276515573828) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007061) (lf 1008913531129298998) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 7527091336166825705524) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108004270019068102) (lf 129751902421006) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3408241) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 7896071238244798824472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1044920335634071572) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 118758396592166) (lf 1876131) (lf 1876131))) (node (node (lf 25840603750411) (lf 810737553593761820) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 6715371534432717832222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 1107994370387132486) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 1153012775078117412) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836371475) (lf 864785690951942188) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 6715398563727063498796) (lf 65424767508503) (lf 65424767508503)) (node (lf 1712329) (lf 8707691939896383438856) (lf 1712329) (lf 1712329)) (node (lf 1693418338862825560) (lf 7969930297422576746566) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10478164998020038606860) (lf 1008916280780783688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 7527172402059630149686) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 8781587005880947834894) (lf 15101272279) (lf 15101272279)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 6346391613663047041048) (lf 319523) (lf 319523)) (node (lf 499741) (lf 747682759421771784) (lf 499741) (lf 499741)) (node (lf 1663131) (lf 108861718052886) (lf 1663131) (lf 1663131))) (node (node (lf 9740205152083657170948) (lf 98966985793588) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447402149) (lf 6641584557038233780252) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 15838961772) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 130855037943876) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026924169) (lf 774706000279396382) (lf 14026924169) (lf 14026924169)) (node (lf 385069) (lf 8264925058224903012382) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947140) (lf 8781289765007005958152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 9076680881059448520742) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 900827139535339566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7527172396562072010796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564237461) (lf 8781587002582412951560) (lf 14564237461) (lf 14564237461)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 6420241640352802766872) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 882790748511567884) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 8560117995003019984918) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 810731500307120152) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 6715398554930970476572) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 882796796832153638) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 135253889826896) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944596496403) (lf 918841536971112478) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 7896125284738862252062) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 108860778528776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 8707800052675719594040) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846089) (lf 963869282075574307) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639449) (lf 8264961095818015064110) (lf 3825639449) (lf 3825639449)) (node (lf 103366625961301253300994070) (lf 108861046964236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 7084360455804573614104) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 1044920335231418382) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709823844560) (lf 108862657576996) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10537246853) (lf 1008913529116033048) (lf 10537246853) (lf 10537246853)) (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 972885282054144068) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 17181802604) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268876933) (lf 1008898681950724136) (lf 10268876933) (lf 10268876933)) (node (lf 134702591025301) (lf 8264952085320225423400) (lf 134702591025301) (lf 134702591025301)) (node (lf 114362766901390) (lf 1153011673687425032) (lf 114362766901390) (lf 114362766901390)) (node (lf 16577650871) (lf 8560226106682844512324) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878684850667668) (lf 918839882200645667) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 7896071253637961613364) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108003719927611542) (lf 7305649321597894688782) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 7046766631) (lf 8265042148516679974936) (lf 7046766631) (lf 7046766631)) (node (lf 11953940559313576148996) (lf 747682760361295894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 135251071254566) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 878301993364799516) (lf 10671480971) (lf 10671480971)) (node (lf 7449468967) (lf 7895963155152276619294) (lf 7449468967) (lf 7449468967)) (node (lf 8560262138234951729288) (lf 1062963871671484496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 893035) (lf 1153029267752779812) (lf 893035) (lf 893035))) (node (node (lf 87421443301523) (lf 918828892922937388) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 7895990184446622285868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 7969876220142187741192) (lf 15101206729) (lf 15101206729)) (node (lf 1693417238545760312) (lf 9002947965552190685254) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 990878240020267148) (lf 1008918473160097859) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 8265060179407863906358) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 114359142055956) (lf 123709622509721) (lf 123709622509721)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 7084261376612771282968) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 936833943771676680) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 129752439291926) (lf 794717) (lf 794717))) (node (node (lf 10268778629) (lf 878287699444989976) (lf 10268778629) (lf 10268778629)) (node (lf 101716168319113) (lf 7527028272577902870556) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 2097307) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 114362497499206) (lf 16443613413) (lf 16443613413))) (node (node (lf 114358739894408) (lf 783713201077731358) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362444841) (lf 7896017198347805163550) (lf 4362444841) (lf 4362444841)) (node (lf 114912724082885) (lf 6124985639985762959368) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976937) (lf 7969930279830390702118) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026205551489900678) (lf 963877534318641198) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854691524) (lf 8560262102494514708488) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3293443) (lf 9003083079038570184784) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 7379472332187444281368) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 1044920335097200652) (lf 12819292319) (lf 12819292319)) (node (lf 53332555800657) (lf 7969885235038023893014) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1155085) (lf 864774695634100248) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 7895990175650529263644) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1044926383417786406) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 130856380121176) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 774711505823563816) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 6641602578033813061672) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 129751499767816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958579) (lf 8707908139066776682552) (lf 958579) (lf 958579))) (node (node (lf 10330573028832560971784) (lf 1008913530995081268) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 8265006131814288850990) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038389123694614) (lf 135249326424076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 8264952076524132401176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 9932333076) (lf 565315) (lf 565315)) (node (lf 843877) (lf 129753378816036) (lf 843877) (lf 843877))) (node (node (lf 13758603405) (lf 756694358065217564) (lf 13758603405) (lf 13758603405)) (node (lf 103915460010125) (lf 7527172387765978988572) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 1098986071620747332) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542568) (lf 17181868148) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12147990677) (lf 783720897659125804) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759972) (lf 7896071247040891846696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 7986913337) (lf 9076734940747651481668) (lf 7986913337) (lf 7986913337))) (node (node (lf 237595) (lf 1008911876090257472) (lf 237595) (lf 237595)) (node (lf 516157) (lf 8265042163909842763828) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 7674728318260832927758) (lf 53332287348761) (lf 53332287348761)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 3825541157) (lf 6198817663272125448220) (lf 3825541157) (lf 3825541157)) (node (lf 13490495621) (lf 1071941933532561430) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 114361557975096) (lf 1990851) (lf 1990851))) (node (node (lf 11745222791) (lf 900827138327379996) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 6715389548831227346974) (lf 96218744414351) (lf 96218744414351)) (node (lf 12175328511995280900106) (lf 140751448268880) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315497005) (lf 9076689887159191650340) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985504407) (lf 963864889196724268) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 7379508371979579588652) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 1153029265873731592) (lf 1728659) (lf 1728659)) (node (lf 208914994659388) (lf 8781623065464292442182) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 8265042170506912530496) (lf 1400987) (lf 1400987)) (node (lf 14564270233) (lf 135249863294996) (lf 14564270233) (lf 14564270233)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 6715317487938654404632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 8265060189303468556360) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 7674737328758622568468) (lf 778315) (lf 778315))) (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 7084261378811794538524) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 13154607172) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 135252279214136) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 963856087936163868) (lf 10671480971) (lf 10671480971)) (node (lf 855780147877691534) (lf 8264916051025648255006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663115) (lf 1099005862830047336) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 8560118003799113007142) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488019) (lf 810743593928343587) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 7379517379178834346028) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443449555) (lf 8781541966586139164680) (lf 16443449555) (lf 16443449555)) (node (lf 140753999085758) (lf 1153052359779008582) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 6346436649659320827928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592311) (lf 698136016963354636) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 8707601875600417259542) (lf 1843421) (lf 1843421))) (node (node (lf 13490135177) (lf 774702703288090648) (lf 13490135177) (lf 13490135177)) (node (lf 1044936279962468516) (lf 6715389547731715719196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852103) (lf 972867689868099620) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 135253218738246) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 819741998096760862) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 7379562407478526738462) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 82472499068936) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726417) (lf 8781713119864653971494) (lf 7315726417) (lf 7315726417))) (node (node (lf 48929945346069) (lf 864790088797028387) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655849) (lf 7527082325669036064814) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854576788) (lf 8781713103371979554824) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3482023) (lf 9003074085033454960744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 6715398552731947221016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 10403037198) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1153035863883120662) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797121270128132100) (lf 900827138058944536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3020251149) (lf 7896017197248293535772) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877828) (lf 891813891691561016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781959) (lf 130857453863016) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 864783498371137576) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 6715398561528040243240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 6789140484234552836104) (lf 14027382927) (lf 14027382927)) (node (lf 134706416615604) (lf 7674737355146901635140) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007063) (lf 918834384642424867) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 8265105211006091182126) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 108861181181966) (lf 135804116164807) (lf 135804116164807)) (lf 3277077))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 8264961083723387158552) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 882790749048438804) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 107763280150566) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 783715955829489692) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 8265105201110486532124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 1044943975603830854) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 7969741127546529169444) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836387863) (lf 819749701120606252) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 8265060171711282511912) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 1153012773199069192) (lf 15101206733) (lf 15101206733)) (node (lf 7852597305) (lf 1153051260133146692) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269899) (lf 963880277192015939) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 7527136373262611120182) (lf 417835) (lf 417835)) (node (lf 53332287234073) (lf 9076689875064563744782) (lf 53332287234073) (lf 53332287234073)) (lf 3260709)))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 104464276209806) (lf 7895909108658213191704) (lf 104464276209806) (lf 104464276209806)) (node (lf 499765) (lf 698136016694919176) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 91269531746326) (lf 1810587) (lf 1810587))) (node (node (lf 9740205152082650513412) (lf 3506557) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504384708614) (lf 14496784472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 118760409858116) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 1008913529384468508) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 7379481342685233922078) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 6051171642093026263048) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7969876236634862157862) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 864786796906020910) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 7527136367765052981292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482329) (lf 7969930263337716285448) (lf 16443482329) (lf 16443482329)) (node (lf 17248821441) (lf 9076770976141740277840) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7084306412609045069848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 738675560435449868) (lf 4228309023) (lf 4228309023)) (node (lf 1810589) (lf 7231952421693516349462) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 878297595049787416) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 1098968479434702884) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 129756331606096) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 900827138461597726) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 7527172388865490616350) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 91268592222216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260479568) (lf 1153029269094957112) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 31337759285257) (lf 918833285130780707) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 7379517380278345973806) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 90169349013516) (lf 65426915254295) (lf 65426915254295)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7895990173451506008088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 891797947900542990) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474257) (lf 91270471270436) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049483) (lf 963853888912908312) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020201997) (lf 7527091322972686172188) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 1098979474550980664) (lf 128106595147973) (lf 128106595147973)) (node (lf 860263) (lf 130857722298476) (lf 860263) (lf 860263))) (node (node (lf 99516339658901) (lf 918826693899681832) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859493557) (lf 8264925063722461151272) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040681615) (lf 8707601867903835865096) (lf 16040681615) (lf 16040681615)) (node (lf 16577880247) (lf 9002902928456405270596) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428007049) (lf 900825483422728227) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973658265) (lf 8264961099116549947444) (lf 101716973658265) (lf 101716973658265)) (node (lf 972895731106496662) (lf 130851414065166) (lf 972895731106496662) (lf 972895731106496662)) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 8265006119719660945432) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336097181701) (lf 1071941933398343700) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925351) (lf 127554489745446) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750407) (lf 810733699330375708) (lf 25840603750407) (lf 25840603750407)) (node (lf 1433647) (lf 7084306415907579953182) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 140750777180230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327047) (lf 900814494413422636) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633159703) (lf 7084333445201925619756) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843409) (lf 1153022668803866632) (lf 1843409) (lf 1843409)) (node (lf 1693418338862825528) (lf 8560226107782356140102) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 85837127663780156267462668) (lf 963882476215304259) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 1153051256509267982) (lf 14564384969) (lf 14564384969)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 6420178589958019465240) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 828747552714588168) (lf 12953559221) (lf 12953559221)) (node (lf 120960373571738) (lf 114359276273686) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 10268778631) (lf 123158389325859) (lf 10268778631) (lf 10268778631)) (node (lf 101716168335497) (lf 6715371533333206204444) (lf 101716168335497) (lf 101716168335497)) (node (lf 118210990497927) (lf 15973179502) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026907785) (lf 774708756708950046) (lf 14026907785) (lf 14026907785)) (node (lf 4362461225) (lf 7084360459103108497438) (lf 4362461225) (lf 4362461225)) (node (lf 100344237589254090412032012) (lf 9002650693891923230728) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958119) (lf 1153029267886997542) (lf 1958119) (lf 1958119))) (node (node (lf 7895918115861830975622) (lf 918829986595848227) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 7896107278036934131756) (lf 1515577) (lf 1515577)) (node (lf 16443449493) (lf 9002947931467330224136) (lf 16443449493) (lf 16443449493)) (node (lf 3195139) (lf 8781713142954398154832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 6641602569237720039448) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 891797947766325260) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 8707691947592964833302) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 878300893584719896) (lf 13624254603) (lf 13624254603)) (node (lf 11745468587) (lf 7084333436405832597532) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 891803996086911014) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 17181573200) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 963857187447791646) (lf 29139004465171) (lf 29139004465171)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 114358336749576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 9002947957855609290808) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 963869287243235380) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 7379562416274619760686) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215151126) (lf 114358605185036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 7379508360984463310872) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 1062934733740933134) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589652184) (lf 114360215797796) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 11610988677) (lf 734173611149213724) (lf 11610988677) (lf 11610988677)) (node (lf 90673421238057828838834188) (lf 7527136358968959959068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906183) (lf 1044942876092203076) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047028777) (lf 135255903092846) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147957909) (lf 1008913530189774888) (lf 12147957909) (lf 12147957909)) (node (lf 134702859460773) (lf 7379517376979811090472) (lf 134702859460773) (lf 134702859460773)) (node (lf 130855844003982) (lf 6789149491433807593480) (lf 130855844003982) (lf 130855844003982)) (node (lf 1112522164304265398) (lf 8707800059272789360708) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7969822186296669536392) (lf 918839882200670272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 833265998702641304) (lf 8265006135112823734324) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1777753) (lf 7231871352502177021966) (lf 1777753) (lf 1777753)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 7896125281440327368728) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940561512599404548) (lf 891797948437413910) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 17181229094) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 11745222795) (lf 11745222795)) (node (lf 7449468943) (lf 8264898036627138740254) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443769480) (lf 1071971070926241872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 893005) (lf 7969885242734605287460) (lf 893005) (lf 893005))) (node (node (lf 100615582834835) (lf 918828887084392492) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104703966975552176150) (lf 8264925065921484406828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 8560172030501967134728) (lf 1728595) (lf 1728595)) (node (lf 7852630109) (lf 9076734941847163109446) (lf 7852630109) (lf 7852630109))) (node (node (lf 990895282651873428) (lf 1008918479804039244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 8265105215404137693238) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 118757188632596) (lf 119311441666201) (lf 119311441666201)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 7379409281792660979736) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 1062934733338279944) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 135249997512726) (lf 6510321693) (lf 6510321693))) (node (node (lf 11342520453) (lf 734173610880778264) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160357) (lf 7895963154052764991516) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453701) (lf 747687708499165220) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 118760544075846) (lf 15906676933) (lf 15906676933))) (node (node (lf 13959807116) (lf 878297595452440606) (lf 13959807116) (lf 13959807116)) (node (lf 368681) (lf 8264952079822667284510) (lf 368681) (lf 368681)) (node (lf 130306155323595) (lf 7305577260705321746440) (lf 130306155323595) (lf 130306155323595)) (node (lf 909421) (lf 8707800042780114944038) (lf 909421) (lf 909421))) (node (node (lf 7896026205551422750854) (lf 1008901984982138926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 8265105209906579554348) (lf 35737953558569) (lf 35737953558569)) (node (lf 990910679371776148) (lf 8707836055084459556872) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3326211) (lf 9076897076931306881104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 7527046284777389129752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564855) (lf 1062934733606715404) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600517712) (lf 8707754997987748134934) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 864780748853870616) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772016811) (lf 8264925057125391384604) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 1062940781927301158) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 134154915053656) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182836929063844724740) (lf 878296496611885096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864357) (lf 7379472340983537303592) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 130851011411976) (lf 14027415751) (lf 14027415751)) (node (lf 958565) (lf 9003074058645175894072) (lf 958565) (lf 958565))) (node (node (lf 84122774184073) (lf 864791188308672547) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 7527172397661583638574) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 17181016076) (lf 119311441748167) (lf 119311441748167)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 7084369463003828371480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 10403086356) (lf 581699) (lf 581699)) (node (lf 843843) (lf 134151425392676) (lf 843843) (lf 843843))) (node (node (lf 13758734477) (lf 878294296783290396) (lf 13758734477) (lf 13758734477)) (node (lf 130304812884133) (lf 7896107269240841109532) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 1107993270875504708) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 17181884534) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925125) (lf 878297596391964716) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 8265006128515753967656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 7969741112153366380552) (lf 5436448841) (lf 5436448841)) (node (lf 7986815065) (lf 1153035866970128452) (lf 7986815065) (lf 7986815065))) (node (node (lf 253979) (lf 1008913531800387648) (lf 253979) (lf 253979)) (node (lf 499763) (lf 7896125296833490157620) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 9002893891570336563214) (lf 5973401673) (lf 5973401673)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 2751766537) (lf 6346391615862070296604) (lf 2751766537) (lf 2751766537)) (node (lf 15369609413) (lf 11007123492) (lf 15369609413) (lf 15369609413)) (node (lf 1990819) (lf 118759604551736) (lf 1990819) (lf 1990819))) (node (node (lf 1171591) (lf 918823944650850332) (lf 1171591) (lf 1171591)) (node (lf 131403384971431) (lf 7084324430306089467934) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679563) (lf 1044953871208480856) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 1153049058962374692) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171548823) (lf 963864884029186092) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 7674737322161552801800) (lf 16309215443) (lf 16309215443)) (node (lf 208914457788476) (lf 9076770970644182138950) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10551816850382935736334) (lf 6198808653873847435288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 855787295240175770) (lf 7896125303430559924288) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905540248) (lf 17181081620) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p32420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6c89dc4e506d544e6020812508ea05cc40f87c991021f22897c46500a244ba887d10f012144de27f8556812b085404a51358d321b7287bc6bd08ce135c87b51338ce619d4016513188ce1a5402884cf225f14cc24145318a62148c30b51258d324492896c5c70c2d416e23386bb09ae416a895c6af091544a6031848a90cf220c4338662a24f0874131436b8d321b8204ac6b506d5024e37387068003024c0008094a24b133c36d51238702098a890c6b72155447e22e9116a23b0414090511b8fa21f6a857c551024120868578820a23300dc8825117806e11d288ac2150d6a0dbc1285113842a1adc12850658d7e419285cc21503520da485c8092a2230bcc127510f8f6a204441890c2a21b1114106510b8af21752884d0271055440e88187f6a20f0bd4127510588ba1a3c23a5103902220c424551018be24172879c36f21e543fe04887b390ae1eca87ec1c500e602b21c9c6c700ee126a1c8c39107e60e4a87dc6970dc141f6109907ca1e7085487950f988723ffa439c7f10f8721cc3e150f78b86126a87ac01700260652879c6ad00d609421b2c56f0ca90d861b283ed06c143c624885cca04b020c812502f82a218bc2d04e7f888640ba6fbc4df0d321b6a0cec19d1be206c473f419d835e06d46fb4199833a007c0cc4edd9dba398c1a18dfea1df086c027823ea1db13fc2aa470d8c4e17e432a47098e1a199c38447f990e21fe2875c6a7048d43a631781f48b17162c30b50e78e621d1a083c1070059439650e8a190732286a871c43b0715438633f802ca1bf049c0cb41f983c207e286ec69f202108ae109803b05aa08aa0fcc62f03f1436e0ae835ea1b3052486750d7843a09963648264a1ab10d481b50d38c1a154a868c6270ca9201e43d8806a19f18bc7da420f8882083a866c1e103f1432e10f82b9005942ae03190aaa1933ef41e8816086d70dac12850c7886a113a414c0ff02411e563ca8829091543162bd8738a1871adc245c45f0915430602a85a0a17f01840378d88a17b0fc41fe82e2a17708743628680a173094485bc7ed0f5942d627286daa1670a5c362807504c142c604787e38fc642be44187ae8ff721cc3fd50ad8b0a185a855c45f091642a604790a7905222043d650a5856e0c1a851c6390f21428627186daa13f1ae436e509d87520eec5f248878426405c11747a3910e1e8c84dc85b0c854266203844890f3222c3b887a58f4a21e284bc4090ef5425630e877888e711742395093910220a2848d0911cde09a472d5091850209d4727508f8c1e185429b508d842608aa2c3c5870c2d422e03880770aa94226207877aa10f1ae436d508586aa167a841cc99191e1d7c64850818f761f9283fc4ff0a6d41f619e8687007e08b283dc4450f153f3e21e8fcea0f318b423c8536a0ef1d543c4507583be10bc0b28202a0e7104c37e877ea0e321844318818841b078c106506f8f1e41b621c878aa0d716dc3ccd01d0fb9116610d80490d4a0d4c14e824488af11641f584568f2f00443cc8796a0d306f442e87cd90f61f32833c4430f19419610e837f0532098a831c6870455407e233901ea0c315146e7505f887e1e1a82ec5790ba1416e2e0849aa0b318b429c505786560e3282ac4650436015c01650538af2185a828c62d0c2d1f1644187c4a09f316430b504d8d4e015c241482590ae2092825c8830fc5407e2e184d309351fae2e087568f431e843f540bb83ce02ea3ecd01f0fb1412631484ff0ace14da823c5470a8a0c323d5c7df0c8a1eac432503da07a1f62822c2650d8a1b243c65043843a0992096c12d032941060938194a07f10840fb503d9126216281dc15b029200b281cc14502aa00b281bc2b7061907de31781f6a06b18b42cf5033a0421912818c3d12005083e0f1810f041d406e0f0901aa05f1c6c3c5502d843a1b2c132502b88361152814c5790b49406641187bb90e61eea435c1e120311f1e43587c6a04f220c41050258d96098a422c8931089408e3e8885aa0433f1442d501f91262212425c863109540763d28848a03718c480cc41b03f1405e41288570fd1405620c8ffa9f6f18c47db50138e82103c3be50118dce1c12807c80110f6222a806c2b70611402e35d86daa0130adc380823505c93afe34b87470ce21b6a372c6e50eca1d9c73f46e59d021da475c46e38dc619943724e859d0a3afc3b58ec8a00f1ea4447486f817a1bcc7fd47a78f4e21ba7f2c4111fc940167e28ff6a00710642274ff7881a3fda800c3d1089d3ffe1e68fba9ffb087c11083fe9ff70adc1744ff9830a074a7fbc6250e821df27fac4271fa93fce7ec84489fe320543e8c8890fa13fbe1188fed883a0b8a3ffc8890ffd3fae234846b0c2d3fa6240802c9fcf04cc39d85a09fcb189437c877e9fc70cac7ef4fe1910e22243e54fdf856e10741ff4fdd83ba18940f54fdb826606e27eccfc510293f5e20f814f1f693f5619483749fa70f240ec4fd18c4a1df27e7c1e302fa08327e6c7e10fdb22043f6481b8f56206a7e5c12700593f260f1820e9f8f15e42d04fc59112221a7e1c8131f83224c3ec4fbf817a0ba27dec3cb1f77105c2274fb9883a0b927dbc1e101ce10840fc47a98f521f520fbc1e102a207da7dac1e103ed3ece0ee861f080e07aa7d8c1df0c6a10ac10146498156076a323c6490c02191a7d7c5050aa5) (ReplayFast.packedGroup 6 0x137c294524d80ae47b2294c0510a51492e348921ca3db0a548f652498d3248aa923c54d0c2d441e3589106a48b0a7c34d924386a2091291dc33f2475490634b86daa47f142c91ec69308e548ee348822ca3171a4c8c552398a021bc291bc32b071d1fce3e387f2a46b1a6427186e0a4674624048523189ce1b8a917c6bd09ae1b828c4d1890f5d48b635f86e0a457133c24152298d960982913c05d2256429c04651f5869647d2912c79324471edc06352218a1e2d8290fc067234d487601d82cf2119486e0209219867a08b290bc4ed00920a8487e51a78162469a90ac6a50489484e195843b071d484634d84db241f1af4370520d81be14f2905c1790261482613a82f31695481e03981c301594816150804900ea47b2901c69b04854806021869308ea0cf48ffc8270f4208b28fec0430d2646228fdc06f0d6e441a8fcd1b50fc147de14084b923dd47d616e823ea3e715f409847e78fce1f1c09f51f180920b9a8f7c693211a405c23a51ed8d7e1a6c8f5d12704c209141818242a3d31a9c12151e7a31220aa8f2c049047d2d661cb839106d22d628f1c04308e94786356827b049d477e4028374a3bb1e44225878c8fef1adc03782f50fed11c60208470860b0c148edc6c520854766093810721bd224e1828892a2b716448ad459980da16628ebc3c7089d47562198450a3a7190c3cd885aa3a301a489582f72285473e195835aa39b409c23942bf857e1a028e5c6970db9472630a8554a213442489551c7890a1562377c66f0e0502d637780b50581471621c8454a0331a2c058803d05a6031c80c8472a38710dc7e451c18d7246fe34a86dca37b10fc1ff51bb8fa23eca8dcc3550b3946de41c87cea36b424c86151b38c5214d28d8c14b026146be5188b6302ce2bc28d6c2f3049d46ae02591a98d32120a8d3c2f310e5469635d86e0a347106c7da51a1886e08228cfc0412209467610e802ca3370cc40984e859d0a3bbc13a8ee0a333442424651978b3e184429b51958d3e45ca8c9c07710d1464628180baa31f329430b518da04e11c28c5c50f08e546268138474a30f176c2f48a72a30b019c17986ad049d4596361849aa273143c238511180d241123fbc7f7218542e634f8482a14318442aa5063819200b2822d0c30d6e0bcc3fb4ff59f8a3f92439c0f310e6093a3fbc8310fee093a742c28b04e23ba2449c6c504c122263138658910711147e448818f8e004243dc43d1f9121c6365849a90d31af424d4863834e44e2430c2772171215e10e90448dcb1b94742452988ca14a242ac05d22c9214e0309110909f084c831484d8d3242820f5c1dd03d507fe0ef81fe840b077c1024229842608a2117c213045d089e1098226845b084c11641ed83ba07b20f7c1dd03dd11c622e847088ef117423b481d87323fd2103c1df040d080e0ef82028403077c100424d842a0932246c45f0919093e10a824e891f117c2474809903a20223efc81d0fbd1f5e40e87d6901b218c406484190c62182408c86310811e7e408879e8f6b20443da44fd90ae13f23cec8570f3920be42b882e8f7b215c3de483f90e220fa41bc871106d20d643d8834900321ec400479b91121e6a1f4c88907d120f6444883c9073224c41c48039126200a3dcc8830f711e4e44087928cc721a4331460990aa182241cc84d0c11203642986088f37213c30444fd907213f21f4c80d07d100463cd80108f271e4c008479d8f3a00423cfc79f0021460e33b8704a1d30784874512b80d244aa8c0c62b0ca945fe2f690d0a22701bc88950eb843643aa115c68d0455430e03790c2a0fb0a1483e517d886a400a80fc081203d04c60f281308583087c1604261843a098212fc21d04bd07ce0f081f283eb07840fa41fb83c207ea123c21b048d091610d82448483086c12042438436090a12ec21d04b9126e233849a866f088419b423f843608fa105c1e3041508260f182089fa310547e8448388ca120a2e5c6c70b95419603f9064a0ef10fc83b502d810640b2826c465209914a62948482a2f70fe41fa838ca2f300b43398260a25f15e42e642ed82ea00b2173c2e707de0bb2859c4b910a10e4e26c84670b820e4a7f1c6e70e05203e30685548fab1a7c897430388763f8a17fc7d507d2218c4074263852e01d410e90b30d8a0bfc1818262a2ef01d414b91228fef20443fb51758a0614e2131c26306f70dec1ff517389fe14e28b8c6110ba945be10e83810d92097a8b6c4ff0aa5448e10e9122a2cf0ce409f459988be459a2c5c5990b15445e10a82fb049d11d622e847487131174342911684a30854128426580fe08741c48264a2d71aac2455025843a40928b4c03303620242084c1090059459e2d6848ca20f0854883485188ba1a1423a48498c12212443d8850a04b0dfc81251658d5a44428b1c0b70c2d448e3649122a2c31c6c833515f904202428a9c1c922a5457685b808aa1ef020487b515b8b12185a2e5c4670102172c24d51598c5a16828abc4ff0c2d1efe44087bea2ab072c8a9c0470159454605780f29017224c40583e88a7b18b429e51258d7a4492888c21504e644428a7c695012545363da88111062122622f8488a29710e47de5149843a40922d3c1bf0159168e2d1860b0b4d451e34b909ea28b122c8a1c0f30f8620b28a0c697227f1aec36e51038d6e01bc881513d8d7e)) (q (ReplayFast.packedGroup 6 0x144c669539599d21394685cd0b04d209fc60a4d0b993e09cc6094ce999d20a0413a8c9e99d332a41348cbc98af0fc41fe82e9271a07940f38c3f197e342c016821b0cda32ac1678269127a315c66c927519d21adc61f821b19560b3c49e803b0cda4e44241849d215602a460f53918c2a183c2b48538a4eb1854307939124ea120a9c8c4d1099e0aa262bc3f107fa0ba465f821b195609a461f82cf0c2a183c236929b0a761f844ba87ed0a1e33d462b854519d1315e35b806f18ad342e1f883fd05d24e3465f8c3f0c2a183c23284670a763364674803d0d6e01bc6858cab059e1a4c1348979211a143c3f08cf50fda315e8d6854918ad342e65f846719d21adc2328cd9007a19ac121824704ce342c68182a1183e12948554d0b84ce32fc2338ce900de1adc2328cd90946342c9c8882f09154e463fa91850e5a315c08a8cf49a17119466c846719d2128c3668267197e01bc01e8c1f05560d4c0478d0b0f5e409c882538d8c2a079430781e7043a00b423284670cd614ec9c68c3f19b233a401e93911956090c1338293052a307c68184bd27271aac855539188ca336401e866b0d8a0b3c4bc850f19ea4e3c681938b04ce09fc36f84eb183d4e2e2328cd90d260b3c01e846719d224fc14d8c1f094a4e2a9c7c46719d2119466c84a30502213c4b9893f0fd202a43d98c1f00c6023a9c6c60f0c2a119429d93870c1e1854232853b05a21bdc4bc538b80c64a229c3c66b08ca4e1c16989790a26328c121829527131ca466b5387985e090c14a87291879257e0f281e712be256c016538585a230ba9c1c167040149a6365808324d14e0606181eca6ff11ac23385cea6fb18747f9877e8ddb1bb430b537b843e087418353798c5e02e430b53778c3e4b7a0c4c189031e00b29bac5790bde167a1acc35926b94dce15e830ca6e311942348534a6df10f40c8820ca6db05fc106536b887a063410453698c2217429abc20522e340f43214f6f8be24d5a7aad1710ab536467aa8d91094a3dba9b3c0ff093215629b2c0eb023d4d8e04c8120a6c303749ad535f8ad241fa9aec6a5048d0c3e38d830b861e0fd4185535b82a243a29acc26503a14cfe20f933ea0e7186c9729072a6831d549a0535782a2167a9aac25322f745ec18453538d36091a9a8c4430f153f5e3158fd6a69f03740fa445388721e3c22948078652201a12fc6c904bd4d3630e9012a69710e422753498b0204c2800c43520014d1e2b38654a68b106c0fb4453882e0f34229534380f609728bfc56f22fd4d060c2838ea67f053c0f952f182664bc299ec4351ffd4cee310877e86ab0d543a3533984aa096c1eb52858e6e4a1299bc41708a54cd643c8fd0a6671e3c32c53318c564bb2992c07f04b909063508240a01f403c1a241efa64a401c0f752bf8c4e4afa997c41b219d146628c86070c7d4cb62b4811ea6570fbc1f583ed04a60c243c1838ca6530ca41ce8344a64f1d243c650898e82422280dc0dd20354c9637e86210f014c8e3109072a64313fc29a43e787ce0b141a253118a0e4c4298fc25b21c5475e21991d6a63b041418352dd8c4a4b7298dc3c5089d4bfe21080db03e605040a68097014a432c97f531381ae4c4a98cc2b7020a1c6c221830ca62f08c41ad53158d7e1b6a989c0cb00594c4607c80baa61f08c415252e1855e4b8295dd2bb0a294c3606f8122a6170ca497dc40f25f5201e217863702e21d2c1038375100e1f72984c6a309054c1e12f902d0e2e1562982c6c504bd4c062109300a607206c43f53018c564aba97fc0db03e60ba4171814d25fb1a8412252fb868e2004445877ca5f3105431286f30efd4bde118835ca59b106496652f58af2173a979d01315854bc639d835ea5df04cc7da52ed8ade1962975c15706bd4ba631385fb06c94b9e2b78888a5cb223c420863ea5c7176c32352e184460b8a96fc13b03d54b76194840f0e82404c09d900f068d4b6e7e29012a5b30d8c96bc3f905c94b5622783f505c94b4e21c878f08a94b463038518a59f05747da52cd886a1152965c43506194b260b4837486770ca440542d786760b5a963c5fb258b189c32b52c387a2115a960c78f087240aa95fc5ed0cad4af635f825ea577204444752b98d4a090295bcff7256b1d04959c88b0f4a1dd2958c88d107e1462957c0db21994ab634f92ab85c64aa615d8702a54f1a743a386770e054a9621983bf1f754a8e029823ea543094c183529f878a1b8a94ec69b0481429e03084af0d6e0244853848ca5371a4c90e5299837e437a94bc69b252b01241215293a326136c0c280aca327136c8c9529180ba022a947c1af24364a363f180009f9701e47e5528b8d6e093a944d0b124394a1e32e824ea50b04a419b528380f60c12940c0352162497a8e6d1cd0f5d49fe35c927d8d361b7a8afc037036a457c882527b8d361b7293cc04f024549de01b9232912701ec44952758a8a14e2935c03324d50cf619e8226a4e709fc3488343011649c63f1822ca48b014c92251e38d26478a937c6970532427a936c49d0db549ae25d8474a4d31a9c02b91eaa4cf01fc1bf9126a4cb014c35283590489498e3429188a4c3211c2d9525f8d0e487292ec2c107fd496e01b8090a4b300c492bc05d011d409614890248b7f16fc30b47e78fce08b292ac50b08e5494e0da8000a4a3132c294524f8d32) (ReplayFast.packedGroup 6 0x1854025853b008e0b4c34585130dae31943958c6a98cb144c30786150a7613a42a28b9518d2128c63686b92482451a606cc890946324236bc09f014230345ca804903c22ab40178b41013a28fc09d8477104e1e8436b822f195130360258047228e1ae487d81e1155a011c02483f107f6028c1518a3f06b604ec5bf436b8c2a0fc430783fb181a012c02480470a7641143948c3d0d72451c1b59397167a13b487d80a3054628fc619835b076a2dfa59ec60f0c26167a1b5c6b909d64902003cc2d187e1e54003836b167a3194394854918a93196031845f05a600bc058872918ca335c02b8055195231b4109827f04561f843f287e90f261eec3d980c5026a022a632c4a520312cf62a2872919cd2136261855119cd0dae0438122800f0b4c61f8795005e0fc41fe82e90c2a078430783fb06d6088c109868d04fe48743f087e90f662cf44268539000e117c0319289011612942558cd319f201541b18c6b06862a945bf80bf026a1e4a003cb3d0d72021c0178007023a1544639400784fe1a3490e87e90f661f943dd82d32512496400380c70a223192426c36b04fe1a3490e87e90f6630fc3ca802f0a8a2134944925900c61524627484d87e22cf413f868d243a1f843f686b905a60ff41748c73094a12bc4268df719a9213635c8cab109a3372655c06304fe1ae465592310532213465a86b7235a15246264cab8c1e0fc4111861507f60d74655833f0dee2dfc426853a995721346624c7384fe1a3490e87e9104a00bc639884d19563342639c60f0c26339425d90c119a12cf613f868d243a1f943dd82d3005e2cf406380072512127434b9086967b00bc59e80550a2209fc346921d0fd21ecc2c98c6318d633c40d88001252212bc632cc510aa2338a631c6b91bed2cf628986970d1a1ae49cb86db04fe127426a928900c633421b5cc3f0d720b4c3ca802f07e20ff4174861503ca183c30981e7167a0dac639905500a61a6c11b829f0a76451c63193970db6139c2cf4c6384ce1ae45bf9241093a49bc6318c6718ca018434583b5239a022a937c1e1155a183c309813b147e17f42cf51478c1e184c2d24c7385a600bc1f883fd05d2327c0309147195e31cc35c80870c2a183c93792751bee14ea93acdf70e8201640af8b7ea28f099c34b8c7324de1ae46fb86db194612743458cf588e63286410808e98e71ae42898511194637dc72b436b967a0b4c0438c3f07e20ff41748c731a161ae430a860f0e561bdc72b8b410a7615c41b54c7398e630fa59ecc3f0f2a0fc41fe82e9194233d459e8c738d36427a59ec6b904c20bbc8938289072e0b4c1f883fb18e61ec48a387fb06ba0c941d78b3c99eb328461f86b905a6021c3ca802f052a33d42a4926f8e56395a67acc49023a02c467a87af0f72031c2898df7194533d602e8289005e023c67a9290994349bc14a8299194149be61f86b924f649ba80cc513203149be44980871942448c658811d246249bc653875b195d46760248c7e9a130dfc87a4d038a8e33da639c02f0c2a183c3098d03011e0004031805f036a463c63990f7194d340e822802f0c2a183c309849d19ea4a440458c4900c6017c8c78c730a8e21c40c285391cae144451f4cf5835e06d40d48c61194e31cc02a90f7194612946524cd98c6a4d5a65fc1350f3932ae2898476987f1c7c64b4c1f8d7e09823cac3f107fa0ba40f281e70f2a307c10d9055273a00b46558c3f05a649d261fc60f0c2a14ec1fe81e107ee30fc6848cd9061232fc17a899b018623aa66cc2950e46340a655cc9507e20ff4174860f0c2a079c0f28c1f20aa14ec10d802d04461e541fb9387061246749c24c1f8f2a0fc41fe82e903ca0fdc0f39391208a4e649c4830d061208740168c1f24ea11942898c86983f41140f088e508ca30fc6558cd90182143c9c78cf51a0604549c5827f183d4e2682281e503ce257c9c2919d1a1232ac17a803b197e08740168673271e09846818267271546764af93990c2a07940f385110a264e2467b855305ea119c8ce8cb8a71b119c2ad538983ca079c2b6938d005a19b42419388a71b11949c4c71f19b54e1661f92758e3e3102822d045270a30fa822c2cf05a632aa62bcc5705ee0bcc6604c578c2a183c3098c4b05ea413a3cac3f107fa0ba430a81e507ee183c0f3938d18ae1e5418393a124ea086c82a939d005a14ec23393891862309c61a8c3700ce411425184a5187a0a84606538985a64e944af527587ee0fc41fe82e9271a1e541838c570c2a079430781e727120b4c93a895f005a119429d93a5a732144c65a82f318994e266188c27185e0bcc168895ea4eb0fc41fe82e918ae0b4c93a93a50ad20b4c33693990a2615b42419388a74b19d433693a38ada1b6a93ac3f107fa0ba462b879507ee4e3418393a1127a19b430a860f0a7215549cc9275272d4e869c693a105a60c644af539d83ca079c9ce53a184ce4e8a3cacc5707e20ff4174938d0c2a183c2a485390f2a099c9d093a3986209a413a8c2f240630f29d0c1e503ce0b4c9cc93970a22415465c82691cad1e562a8854903ca079c9d082d327324e5c288846520aa32e4671802d1cae1adc037866d0456120c3f0849d0f294e862a4872b18714e7e85b808ea73b090c10d866b00594e6e2158448a73307940f3897512f200b29cbd3970a22143461a53979872))) (q (q (ReplayFast.packedGroup 6 0x27c016866b0e0d1b5e182896f043a30d40f281e7185a1b5c133829b052648843968cd71952339c287803d059e1a4c846849f202f405c23946d78e5a001c4b786150c1e0c1410e8c350a6e46348e08893185a0ff40f283f103ce335c28791c908ce00b4024804705c632a463682cf0d261b5a9dbc02d08ce15529cec72318814636182896f231a18542a9821d03ca079c910c467013e00b28c6c96f07fa0fdc6629229020a0c328aec4670aa542d6024939ca0ab30e41678e56967731fc13e8c8292df0c1400383fd07e20fdc82a82e3244225bc1848cc51676099c6748695231a136c3704b3b96764edc6164b3b9676257a4b7c11f191625bc85a915ca443047c4b78c8b277242d491053b9a2ba488664082f5192d45762a8872d19cd341e64f82f318912cee04f8b3a986b07940f38465009600b24b7d15d090a0fc41fe905505c6322c18280070c2a183c61a8cc5216a341c29b896f0952127c66b496f99d225bc050809f2442321a4b7cce903ca079c4b7802c9a0f33a40f281e7009600b4683896f92de31fc16780a9276925be4b793b7859e31fa683c3f107f612a42538ca919fe164c2ca82cf1a0e31b41b1834312c542d600383f107fa415417183050d2a46348a790b5211d30d62428615186230bc1348c35211e1cb461e84e524da154a61ac1e503ce4edc61a869f009600b433d8706a76f127c3fb8c41229e1cb461e515d87e20ff482a82e3000e185430784650cd619e48ae50559916079c0f290550c2a183c29b821b060a012401693b7185a079c0f2821b009200b482a8c870c1e184c287849f13ca02a44a88c8104ea09c46488c8309da49142cf53b788ce32229dac1e503ce24f449f802ca7670b8c38353b1890a33129d7cc73067944861399120a7570f3c152526d8d2a421a92fc695228b1afc36e4ccb896e332c8a251a5a34a17428aec5370e0d420604790b7220d0c1618281229a0301848ae91069997405c8c548318512332a182c3051922340400383fd03ca0fc41fb81e70d2a4204171821b1062308492f86dd04660a540168c1506120bd4936856d1329497e0f381e520aa44cc119805324622cf2418c8311a02185492f86bd0ab5497e41883fd1a020fc484082e3000e1a549d5925ea75b30c46608cb7184a312a9d5c21b03ca079c23384d5005a08cc36f483187e20ff484082e3000e1a54418849d0dc608cc9d4d1330db544a60188037186920c62a381e703ca0fc41fe908105c6415400386951a02321c644803700c644a441887b5011e09cc1448c8119064e6635f9398a253325c2a38c890d5e44a29d3cc87094a3222840c56921014e965b88321176d42062b69080a7431abc855539985321b7292fc6150ab5420600386950e0e19bc36d4fe9a102031a680c0071a02497c7f45391a72212bc2528cd4a723334425d8ce4a71f00d40188c2ea4bf1a5404986b90aca1b6a8a2c27f25353fa61828c9086b3014c1ac4d01860a324435c800707e20ff417186a12745308e14a86dc860b001c1fe81e507e2079c1828795184631f482a82e30d9d31f62a28c7d097a12c43af4c7d9836128c60c4c238f2a0c1463e8c1d0952308c60d4c7d860a1e5426184b11846338a62ccc59097a130c6694c59983a12d460c47958e46325a1aac72319b50c16608828d228a0c143ca80311fd20d549c991d086ab3fa46088355228a0c143ca81e703ca086c233802d00a60a341fe83f70a8e411c92f87ad0fda1f2468084d30e46316402e885519821b2c438901f0b5231646378c7d10aa04940d18cc102e60d9c8214d018e463402931c05d00be314c80f8c44a4bf00c40009259011e0684629805f270a31128e8c72319d53fa66089145060a1e5401881e703ca41541468fe90ebe1a142a48545189e462492c4fe9982245141828fe90f2b079c0f29055186a1c8c62080370f290c168a28c110e460c146178c41006a1e562a28795186d1b3e34f86ce860b1c8c8a28c11051a00c41828545192d463e3968c38a28b1cb46454305a7260a3436686150c1e184c8c792810e46018402e805f19d632dc6278c7711260c141bf82ac9fd300c43ca4cc58c2a154a612c0b123a1308e2a8811c982f01a48a243898502497a1aac38906a91d7e2a28cd08d9f149c04943558bae001c1fe81e507e2079c3b587650ebe0d5482a82e30d3e11940f281e70e0a1c2433d8fe886ab183c3098cc519ba0d5466f43898bae001c236876b0eca1d7c367828d07111b3e3078613182e308c61283558d3a1cc41aa859e87131d7c01b92630712207c84987230d9e1cb49c7939900c64e442f18090a73333ac9cbcced0f0633ba931c03724c54e46031848ca71f4e3c61c8cf724b21544628538f8a8a151c620925918b14e2e37390baa71315b409151b98c1e184c2cf81e503c2183c30991b902c14e1e34f9274a70b07940f185c3032d4a3611d82e2a1c307940f3867d21c1137634f84dd24eb149c24151cd80c60a0c8e6526f84ee47360da8090a26707940f39132a31b185435c86bd0aa5451e047918d0f5d430634a84e70db5411634a86da99571a64271922c98e71f8c0454c65a51a08aa3cac28d2725001e0038c9486d7017c0d1808a800f1e54003836b0c26183c02580470b3d30fe05880c686d730fc09185490231001e1f883fd05d21e5461f800718220dac0258c870c1e) (ReplayFast.packedGroup 6 0x14b42998cd28b330c1436b807b0b3230b433083050dae01ec2cc8c950f2e1b3c42686ad00624e72356c30500b6198404787ad0fda478417a86610d5a42ac675484d860a016c61e8cbd1a0a00c484046cf860a004c367884d18da339a426c4b11905166636b8549060a1b5c03d8797109a16646738c3d197a00c489045998f2e1b5c426830500f2016c3308ca90fea1ecc417808f225200c40198c37185630a42ca86ab0b3230ea654c6610f2e1b5c4268ca90d5642ac018918e995319843cb86d7060a01e403d8cb718ee43cc9cb484d909a33cc2588ce29907130c671849d097a20c46684c7b8d6e214a367d0bd060a004c36784b118db31b42558cf28d9f339c26184bd19c6334436791d098db12c425784a519fe137466b4c49989244ac6564c558eaa175261cc4cb270d30b665e872319812cf66288c79187232e459e803101620bcc8ce4b3da4b230b2463d0330efd228e810877e9063149c826482d99720bcc6284797860a01f436bc0870231198664a82670dae320c4638b3d16760c1404182670dae320c59e8b3b060a231c03d8c830c2a156c37386d704ce0fec30988c70d8a20c4933828d04fe339c62a8c7b1952117c03186a116760c1461e8023002600c405890bb048a090c1a88353058631b439c81a3024a45bc17780f30f821f0c3dc8797105a1ec461f866120aa02342858cd7093a4132418c28d10611b5e133861522461af435c86d72462154a36bd1230d7e42d4133869516760c1400982450dae30444518353248a184c30785a0914709cc451512384ce46fa59dc04f167542d636b8d0b04ce497a657c0530b45329e653859b0eca32ba841c7550729046e026811a99071b5c6084b3d98fe0a1c6484b3b8d420b8412146d7967a320403a86d704ce0c1485a8b3a967b1b5c1388c828daf099c36b81cf23722cf4891925f21052cf636b81c3039e099c3098b3d12de1a5426d91a523252cf68dc8b3d243f04441824b3d8dae073c0e491c9129a2cf28dcc26700e201d403b896f0c2a46e285ac2e1216946e68e0855a8daf1b5c845c013008a0c124a7c1e503ce253a36bd21f21161b5a674c07123911b5e93a9221243e099c05686d702224e5467484ed23714e5630a81e503ce08749db5275a442487c133908b015a30d410e9394a11718548455221a43e099c30a86a104860b8491052298c2a48868458304a43f045c182809b00ea099c371896ea34f20848b447e78d220d0c3f3519d81e21eb2859c29f245d42c613982f303520da494890b70499429e7e6908ca0ab1294245501783ca079c10e8083005933e6349804319ef42c48464cb38d3648ba439c26d011d197e17d86b110e503c610a87bf0fda093c12680f10cbe05ac3c9484d89562132618ccf7220e32e2617c625082a1dfa613cfc3089126b6041922892df324413a8c80918f09cc1468cbc91470a246594881910204fa3acc1ab0b5a429a182c007060a1b5c4a688a30152001c18286d7129a228c1fe83f107ee1d644b782e3046a08cc11886ff04360a8414e913321c21a04233844f231a26b44e98c83014a0eb4463496f800e0c1436b894d114607940f3896f04361a8402482930542091c0168467129a0ff41fb8115188e0c1c7de918d19020bcc9d2496f800e0c1436b894d190e0c1436b8007129a228c1338759185a142c01e8c7f059e4a6c3f287bb187e25ba606c0430d26405c94d496f822a311a3acc007060a1d6436b894d013e228a4a9c96f12a6128c25c8ce492df334466b84ad19a9254e4b78ce68eb307940f38759129f19ac336802c8eb3001c18286d7129a228c1fe81e507e2079c4a7802d0cf21d6415093b28eb3079c0f2894f005a19e40038707185a079c0f2894f005a119c00383050dae253445182670c2a0ff41f882e305260a74606895319a232d4355806f0eb2253465a8549234e3132606c467197a339c35b806f181a15248d38c54981b119c30a875892a7119c1fe83f712a60c2408a8c57132a128c8e8495388ce0ff41fb8549060e254c2518cb7189e1ab490f495387e20fdc4ca831b089e274a4a7c00707fa0fc410d867b2765253634f804b09c249d2451c8a30dae0c141fe83f1129a086c10e82e319d224f44a782cf022a087461883f726f6309c1798940929f078446e821b185e030c2b4894e929b33e41f883fd060a253402482e3005e254c45186d7233a30b464382cf07121fa441290b3191e13a459f8c0d0a8a1e5267cc305129a01244a9828118fd25364a981e703ca00b44a6828b0cd61b5c182800707fa0fc482a84e919f20b8c641860f0c2611642ce505584ea0a0414580ad226631fc6408c83048a0f0c893494d88ce228c36b800720aa25348c6cc0d190d415633c866b19f715c43814cf98cf219ac2b8870692df128467f49539922228e36b8305000e185434a84eb0dbe1ae435e8759822a156a36bc305000e25bc8c686d70eb233cc14d91c08eb30c144b7821d186a1b5c66981e503ce1b349109055009200b42338ce30946228c1458cc92246116467d875919f1228e23381e503c6244c4a680a709de228c2f7819712a6059c63c50558dae25bc8c69221060a087461a80070dce1854307853707fa0fc430982e320aa395c14093b5008e1c1c34e85a4a4430c144b7821d186a001c8c686e70c2a183c29b83fd03ca0fc40f3829305c6)) (q (ReplayFast.packedGroup 6 0x31c22ccc3f707fa0c1c4a58941096a20b2072c02f182203942cc8ce901cb1e5438380e5192a0ff41fb894d022e0c1403a8071060e21340388c46909b01d48c68c81013248223cac0e519211c1e26e84e90e0d16662cc83048e0f48a42ccc6150b311abe882834323fd1666088855481cb00bc07284ed1821039664a8695262a325493680e509ba026437144dd805e30421aac0430d264232072c661005e325418287d506aa011462880e486ab325434a93a8849f1854038855a81cb306c60e8c211832305424f87f6805f32541aa80e5093a49b41278cc5192a00bc072824f06aa1b3c9d3424f81ca127464a84dd06a9039664a83550d2a039412786bd0b310396072824f8d5e3222072c795005e0d543308c9508ce405c8988c29049e1c1c6438467202e079c0f2802d0436039401b808f0f5a1fb4883855110a103960728cb4849f119c0179017049e018402e8c4a849f119c017901703ce0794614802d043643843ca8355192a44c43308b3d049e313465a8ca3006a023c3d68ce10fda1e0c8d686b519bd093e10d8355192a44c4233802f202e198401b808f0f5e1eb481387ed01ca093c285923d08e6341c943424f8cc200bc233901706aa3254898821b01ca00dc04787ad0fda1af434a81e103ce03a416186db19f21244683824f049a1ad41b38757196103960f081e7193e21340728cf898530d546148c94986300dc8a34c298d7a1a5424a86da967b21443928cd3186200dc9cf485183c2079c6568cdb006a33e404782c30f5e03a4813923e909b327c65a8035194248f23cac8510cc200bc3578305109a1e5402d8c9506aa1a5461b8031011e1eb43f691c900f632dc8838fe319d52146182808700fa0472426c05b0046338c80b808100fa2cf23cad08f06aa1e5489286af06aa3254936884c8f2b423c182805b0d5e0d543308c95099e30dc018808f0f5a1fb4426879500f601e465b8c7719de1e0c88a8cec909b1c9467546af86aa21343578031006630a4894859518764e3c9228c330b361da4621484d8d5e00d463f8c95005e1abc01b81e103ce0b8442680e88d5f018c01783550cc232540f081e70d5e214462086cf0a5a044c07482c305c2023c3d69093189233e4626912b19b5310642893b0987b0a5459d4c2d810e0482428c02f0d5e32540318661011e1ebc825902703c2079c855865d0d662144074850b0a6611cc66f878319c1214664a866105860b848468c7e8d5f0c1464a8355090a30b4357879500f201ec34a86e700c6198404787ad21261c0c0318549224212248478c750b5a138c65d47958d2a1b9c30a8cfb0aa91abe0318661011e1eb484987ed192a0d5434a879510a21afc855865d0d5e31049448c23189130b664a835524da018c330808f0f5a1fb434a8795262a214624293ad18ae4a2a3cac063011e1eb43f6830500f6325c8838c808d9f137c9c340e58a161b3a017c013060a013c0268051005e0d543308c9507fa0fdc3ca80e50d7e30b461e8851061a098414c8c5900c6319c63481af18d6024463087ad21263122635ccdb244e3132634c013060a013401793a118dd319e9d08ccc98c321540d790ff0fd131666688c69194a30ac663485180260c143ca8c2d10a130f635f8013060a01449c890c1187930b664a8c6106a90396616879500260c1464a83550cc20394009830500a232d465b84a5005e4e846604c2d8f2a004c182805106aa198464a824900c231649c88c61185a315c63387ad0fda441c12786b719d5319e017808e98c3004c072830498b31e540098305192a0d543308c5901ca00bc030808f0f5a1fb48499107218633aa628c0130c2a314262cc013060a014430a8c3d18a3430435c8c2d0ab530f661e84a5096e338a61eccd10956334a616c30510a3044c66240e58d2a1b9c38180e50e091e5664a83550f2a2142615c693251d2156349921a90a3184c3078013060a0144026859e8f2b1af426b90448ebf1af434a859989aa1b6a26ec6bd20890d560438c950b32137424e87d5192212f462c8c7d06a91b5e10d804f0059137626e8c908d5b409c92a80e889bb16640438c9503c2079c26e84670e5a1d7c0178037006a00cc80b86ad0dae03a461582e11cad1d7e39684dd0b3221443ca885508ce121480b80510ebe334a3cac59909ba21442338795202e01441aa4c2b8d3e4942428c8510e5a137461588558a8a32e403086610a8a1544628939f10a930ae42887958e5a13743308c2b18ae1e5402e808f0f5a1fb48f08c2c985703ac3ca48518b3213742339017009a1cb44288c6b0e46151463748518cc21374342872d23121b2c047800100ba06c442885510f2b1c8c3ca485180ba498c62847958c2a183c3098d03209d1c1e0308c808daf328c63386a116760b841238351055513762cc8087192a1e5436b802f006e00d401984dd0aba1c1c426c533190d1c1e0f081e701d20b846518c610faa165427b44dd992a07840f386ad01d20b8472b8ca318c2137465346d78e5a1c1c36b8661192a07840f38ce30a5a044c0748c4f05860b8402e8ca5011e1f8c4274707992a1b9c06b80d9009e0134028866103c61c1c3d7808f0002018c030805f034233446348ca5196e31dc342928f1a12331a383c661192a412c3cb8c6719461a1c116870706861a7466e4797a04e214236bc66127251b3e16180e88d5b) (q (ReplayFast.packedGroup 6 0x4bc61d48a6e983308f460c4787a60a097c3c352df80ea449a1d3c3a71cc9435e03a90d6a3b701d48ed4cfb8c6233ea96bc16506e94b3e0b1820ca16b18bc85a52af8c4214443bf4f5580fe3d52950c63122e54a6685085cea52f109c1d08448a31f3f747e88133231d4a3e3c88e88a39b11148e6528b865a049c1ad528987f20d8a943c4090ef94a063aa878ca4eb08c4173527382ea041a8c4c4912312173a937c6d10ee949b624884f0a4cf02f40f65263838e083292fc4910ab1496630586110a7549568038c14821f1c6c087523d9f8a1f4420e862518a630543bf83f9017a48f291fc2bb07fd0bb60bd82eca32b039c8ca523d8de60ba2085c17523e5041e0858106a05f17c42bc902ea47302f482c52338c4a1dfa084c10d02113f7e0f2832d1fbd48ae3128415243e07aa914c5d703b1489e3c88c1ca4434d0c983521fa00e3f4290dc73b0ef9482623c9374a40718bc7f551ff80fe09820acc14702b200b22e3c1e109fe18c42e38552a3ef0eec1d18a66a3eb1cec3b850e38c5a438a8f7c42b0776309c61b50db883e436a8f4c3b9077628ca8f0c42908562c528e8c15706c1473642b807b1f9146e605e8c14857f0fe41f783fd057d46be53d8171144946b61fc83ef06b946ae234938c97ef299c5fb8167164926161978738930326044c28680a34b1be45ce519d8c421894572410f8886043c81b51998c5a11e467f859ca32b18c40fd518f8e760d8a845c7532115462e3168534a31318442a947358612457418645c7a0ce185c36387350b8e1d5a15fcffd057e0ffa8c3c04f2405451e2149146a30b09241bb515d80f6449a8a3c427176944ce2219036a26305c40ff51298cd219943ab4ceb99d60d8a891c3ff1ffa0aec340511988d24572882c23d05cd43fe6139074a1e71bdc76a50eb80ea0972871c4790a69438611d82e6a18311e42fe85a2a17b0d241ff50bb888a1e3285ac15d03f542c638c8680a1171d3c3404c578c5e315a840c2bb247141ae2b2853ca0ab109c7f9504f90361122819c1330e76168a80bc63704093dbe2b290789a1305940ff4d07887a0ffa682c3bb0891325e20f8c969a0705c431b82029a0310741188c1b06c533fe308853499f710740ae80e703f533ce37b933a99e30adc7dc4495892a1562677c6f91da933b61958cb699d70fe41754ce9883e3ed2673c2310559339624885d299c709fc9444c4b98964bfa670c03f24e50de6251837899bf09cc6804cdd80c242c266dc1e126f1335e204937c99ab01849374cd1895e47321f3c40b07cd333614092809997010c8fb486180c22182626c4ff189920b663e882c8c2b1a4430a4cc7806a332a662c43f268133062bc8f6e997b03f49b14cbb8c6e4e0a1b5c03306d532e620692de996f107497b433d807e0cf265ac03b231532c602191ee995b17948c34ca980ce46b227ec46109f9319e2088c66982b105460a49c58c522712653c043247932960409384994712ec88c4ca180e64a6264fc421255d325e31792ce9907013c8fa4c8184ea4612297c6a10a5d31f6233901698f3015c8f44c7785424a5a63ac4e5235521c6041887098df015c8754c6d886e4db212bc4430e32095c8064c6b8c3631a62b0864498cf188c9c04c618c3e10342f4864320464dda62cd04d0faa0b8a62bcfb5219a02cc81d4c53882a18943e88fc503d64bc47e84c5184a6438a627c4ff0ace155a626d1950a6d312e06d933e98931e4473f4c478f2241ea622c6330c3e190a621d06b040531061fa83eb05c930ee20f81f6910302c401c8880986f18dc0b382029867040c7e44c2988764a8260ec4450f1105f60be843d0715306e1fc83ed04620b9260cc41d25ae0d7260ac62503d92cf63a08344938b13fc2b38538932301ec86b49538c6243324a5c7ab040914be02782e1048d1486290852f0c2d24ae34e938a86f300dc34292330d5600dc34285e3233211d21bbc37907c60dda461c06123c1214635082df048521368c984db0dae46aa416c699099e48ac04188690daf18b427f90528d5f01cc09381bf033519862f585e90bc6302232fc1e503ce1b5a30ac343045903962b290ec805f00bc0728c1089bb0f4415240e581ca093e038921e81cb039464a84dd093a213403b861508da093c4a94615992a039426e884d00ee185432f8cd5129a155232fcc9501ca13744268075013201cc03b865f129a166232fc61301ca173c1fb83fd060e12743308c950d5e1f5432f8ce3105a31e42d68b4c8cbf016c24e8661192a129c25f8c4f186e32dc67380b124da197c675484d893a422c0f2860f03ce0c1408b87d50caa1abc2339017005a322c64383f707fa0c1c2598c5319760bcc2b1899e8d5f1abc6728ce309663342357c6af19aa129c66946af8942127c6784599990e323c2508c8889bb422c07286610c2a07940f384dd060a045c2cc93b7188e0fdc10e937b13220bcc6404599a11618540f281e701524edc1fb821d26f6250464082f3188d13761fe83f70c26078c03b809b00ea01cc04c8097060e173c5a591af18ea0bcc622424fa4da01dc12744d98d26010c35740e58cc21374072807709b2119c845901703ce07940168305192a1f5408b91330936170c1c983fb07ee0e542cc86150222155c9368c908f2b037c3814599860a04446438c8b03c6166405284b512562714461870782ca) (ReplayFast.packedGroup 6 0xbaa32c5e51571518e2f28a9a9dcf1a5c34d835c9abf3b9c6af82691a953b9e13f82731dcd5186204939aa8bf4bd4132c2650b9951760b18284a5b310c414250c58afa431294ac2b705c535ae10d8d6a8f5718d43d58200a41717945fd51bd95fe319c54340d981b200b28d8c32b22e310fc1c5432d865a46c2891c6a125294316196920aa17b18d48b88200a07b1d448b04f078e8a0d722c7c7432189161e2c785869ddf10748914ee980924242770c0a9024135ae10e82a49a9b1f446334d47883a4b621a5c3970891054e0a98058851f40f410142858c6a45c41014279869642f2137c32b237909ae13582791a8e09bc143828484f309ac14782790509351e6a3827b1dc109ae6a68d6b04d60a0c1424d6b9e0e09b46b54d4d9dde3ba413b8d4ca8b717a42f28a30a8b305fc2fb85cea70b01e403d9384a8af409c88f54558c3a4a1aa29c2f705e639caa28c63510714eae11893aaa89f10c42178bac92a703744a9544d8c6a10ac4a5544b8c6a41caa24c42706e5511e2188cd8a88b24d4991891aa887176c59553578c6a10ac9ab54418c22156aa1fc8410c8d50f62f48772a877176c2f28b628b6718cc2d954398cfa19cc3ab42f98862077c17c543789fe037c2b49058a7f7029409053f7887a30ca97ec103110508d621c93fb046a39fc97e93f7046a39fc18c92fca81f10c461b53f7863e2dda97ecb43062a2d3a7eecfdd20254b76174805325f94b5e03f85cea38b0f1c22b4235887240ac11a839708ad08d61b892c308721e248368e7f238a2c7c52e8bab159210c496b8a5d163e2f3c0b28e7f175610c44dc89bd0e921c5c38892dd27ee1d34340823524661f6c40281ff05e60dda919c4150fa23f1460a9233017a503a9fbc41514ba2c7c5e78be30bc6340c3ed87dd1f8a1e9491993e98e521dca96ec31517054b5e83b93f717c6106461b8b831fea1f6a8e2c371258610e43c48e7f27d250dc3a49421238a106496b8bb5157e4b7452852d7886250e45088ad315624b5c1949415100950e618a93d714851f663ec8c36a86f2a3c51292dd164950d63178c9e86e310dc61942f99f82200c40581ff05f20dc29e4c253263946be31293c91fc92fde8d78bf6a0231a548085433875206ea99bc439266d50c621c87888d4b1a943a34cc18c5e33029e1c0910fc6423219bc3c507960cda8d7d3c3235d50be070814d03e550b60e1820ca85717dc9c954298a8a41b2a13c33707fd509615382a501561b6a11bc3cf046e028c15254238e6e0cdaa10c1dd03be2a3aa0fc3eb03ed038e318814d01c54fae0bb93eaa66f0f2c99b5195884246529f8c16527e150763718ecca83701fc09654138df2504a0fac403068d038e07181f4a83310243bf54178c5e414aa0ac2b108160fa2a09c7410ef54b5e194839b25ad1e062078780a34b1bdc8d253ef881a4fbaa08c22316794ff621c93fc86eb0e6c1ba540f8de60b9a19dc42d0675503609985a485ff32e4216832905fd502e340908b0e2e1e32a04c39927a14fd6a0493f517ad50261d7839d17d51ce619483448b07160c39c54078c4a500298dc4332635501624884f6a807103c6795401875a3fc465c53ff8436087415353fd88324c6a9fdc41908a94f5e31293d6a7f31d548b05281887e4a029fbc433078a11429fac3a3179d4fce64e86d698a3314461453f1885e200c7e0837103fe0924075830698a30fe462853efa00a20549f6c3af08914fae1988c50a7d30f1422b479f826e04f43cf53e7830a1d5488053e584b60c1a9f1c69b04894f863eb889120254f7e34b86dd0ce21d1a9eec69b05cd4f6e379853ca7b3061488053d7a7923fda9eac6bf22b94f4e40a93d1884e1122437c4150c4a1f447e2886ea79f401c6794d03885e340a437cc1510de1dfa9e6c6970e8d4f2e157880aa793223c3d48cb89aaf189420a8d5718294f1e17482e52723013c90a4e81a7223a029e2c04f009a0d6a374c6e90ab54bc6316853b0c2216928fbd1f7278942c6858804906b547de8fb92f09f77110c7dd45c78e36171a9e2d1f717d53f7630185b6859b0b343bd4881882a3f744408c14a533124494c53c382d2059459c53c18cee19bc3ab53bf8bde15e481ac47920694ef634e87049013202443f53a58a0a414a858c35b274a090a38ac71521614eee2bc85ef0c5a11e42ce53b98d2a1b749dbc66f0e094ed60c6818700594ece03f8306a76318b48294f6f89fe3dba9d6cd3b1a5e09bc69652c98e964b229d4c5810c2d4e9e3ee87cd037127ce4f989f700594e961ad86a506bd341e1958d06a73f0a9c156807520854e7635f9042a72f3f647e8538f8a1a329a9c0c4ff231535861958cc49aaf1f5c9c042859aae35141428d60874f0e9c9c78d30a72b0eec46a533b8d724cea7f8cff10891310e31b8c42a72712442e7539184de399298fc181263d47a68f48b5f077a29ba9bec41d06924df29c7c28d04e63c1a9c6c4151fb91b2638d91610d921cd29c3c4a31afd36966b382751b494e16195838aa31f10548c75383892e4bd297bc0bd25ed4e064488780a6fb0b6c1ff537b841a01e47e453798c1a156a9a0d09f0dba4cee35d878ca64f12442a953078e1e4c9a97fd2ff050609dc72752ff9a5e09ac69643a7874e09e413b8d3a874f39bc1478d2e8497092c1d35273841a49cc7e452f78f52305291ec4152479))))) (q (q (q (ReplayFast.packedGroup 6 0x216c3e88fc5182a30bc05e86f320d532ee9bf8cbb10b640ce3e88fc5182a144c6174cbb837a27b4339866b08ce119432385d70ada27ee27893db09dd27c62b689f6919b06f44f68625197627b4232885910b63f0481994e70bfa17bc46689f108ce15b44fd537f837a1194746856d13d932ee233846b0c8e191497185e90c6a27c4466945912690ef61de94dd08ca193c6438fea836f27b423384650ada13c42779033010e029c05486cd0f9621dc46a81b712ad24e6099938c877b119474641bd93da32ec49c81bd26fe15741de53958c9a3faa9bfc50b139a223c3d48c150a2219e433584650e063a4a4d1c60f1345273620a8cf293474e54a578449139a10a418189a293ef119c23494e4837b53a42eb862513ee4abc42d81bc93ef53a4312937f10b627daa70c41708a94dfe31294e913ee21647e0855d08ca1f4460a80bd1f8a30bc379853d29d2119c2fe85ef29ce23344f889fb93f6203a65dc9ed29d21574312846708d21194a768939077a27dc42c885b1f821f447e28c15185e02f4379853d0bfa17bc46689f10aaa27ee0758103197624d24fbc5d7037b17bc0de49398bf253a21dec9f70c5a53820dec9390c8506de1de94ef026606dc0de81630bc64dfc4fd54ef88ce119423585a30e761dbc3ba87490bc617344fd54e98aba119423384ef09e219cc33593daa8af144474953db81521b7249cc6330c6a1574233846929ca24e2957c4150fa23f149578c14a0671f447e2903293db53a44f693db082a1894a2b885b29d619142ae94db296a2792a76c50f0a1a4952803d007185d53ae31a92fd125d53a69ed94a188ca11ac31394a10b3e538e39d813324555286232846b29414f6e2eb93db13ca538c20a86790cd61c0c37b94b5192a27b47f5864d1da9539e232846b0fa23f149c68fd102661cec2d254e388ce11a4a7194e913d217b44f6863529cd53a623384690c6e539e49794e582061552a71d3db13ca538c4f694958ca23274a4a54e38aba503620a864710b63f1467953dba7b65034a71892f03c652544f686330dae27a2a71c6350ace27b2a06c46729c218a44f68635125e040c87653dba7b61574a06949529c627b2a4ac64b1fd550362ae860f281a27b43288c9ca81b1894232846b0c86525442d873b0fa250349c653db8c4a1194a70862913da4f6c32154e388ca191ca4a885b0e761f447e2938d182a30bc09980bd0de64bc2a70c46908ca4dc429b86f329bf02f492ad255185d53762328e9aa9b711a4232846b0c5a16748c585370e761bcc05e8d56a8af3f143e8846520673f44819938ca7871a1425e945686fb1a349e1437b86fa0dea375c6e70dd60c32a6cc6952015535e03a9152a9830174261808e9093017c4244cf780c600d467b4849806a06a414180908b5b018442488210b59385620986f90c3a1dfa606c41b18ad16be2878c0c8b5b1a2ca6044bf897e3ae475584a91d3d16ae2d58e150b5e3a9a2d5c5ad0b56387a3b1ceb50ec639f2a68c68d29a13a963b38ea4a9ab413406f8c78897f12fc75684ad1d3912fe25f84a71d41218635b84ab10c1534e36986d116c95346168827d211931f602b8c7d24d1533e06f811e9fe710547f98c2ea99b073c05654cb80d245aaa60c03d298153260318033035e0242921c0532485531e35c86dea98b4534048511fa04e1a1425e911ea8af52aca2b87aea98700c404754c18a2611ca92dc4bd24b552fe0548a68a97b1adc1348ca91f9a0d52a5dc2d1211952e632585bea96f1a8c7e354b58ac21bdc46354b3883607ca143d3ad050e09ec727411b808e046aa58c4130df2231aa57c3a327a152b60b2907507364e9a828c4ff20a1221e3498886845f00fc348822ea7870b4413f93c2a7230d4c9c845a780e6011c2d347f1995230fc3dd87f0909300c44244873806a21caa55c061109309cc04745bd909216f2a54c2a11675529e849848ea94b0cfc7ad54a386863802732ce511cca09b469854a18c4e1672a4fc41b03f11836308860d0b39527620b947308a1221e4438476a937037c17354998bd2191aa4bc165085e0a127e3c6270bda3f1a675c41d046233aaa4ac6250c7e40847e853db90b61f447e28c15185e02f49ed511ba71a446c10154939972446c61b52eb86560f0c975549190f24a1aa47c41923ad522ea458448a91b078c36b548ba87e20629f6c40327d9522631985db0c85521e20681eaa7d701ec60f437980c60de2668c03519a144c62179130a7330f249f5410b828a042a8cec61d2339185601f8614a6ef1a5c9cc4583881a4dda19ac3350b0552161fe802f0de60fc41745483806a395a078c06501e12d660b18b58a3b301e48ec486388ba218a463c61d118d3fc62038ff0a8d7216c6224c198d2e30622e1c5c328d55206209877ca8ff10440f641538476054aa3ec01d002603a28bcc21d22f143166338b849fe33fc40f6414382864312a3dd007264551e62158c36a8ef1f4460a80bd083a0ba41fc8c529f7f314c60a83f91f7d42662159098a8d7020424d4d9d851e19126bacf611aea51ac6ce54758c2218342d0547387e60fac1ae4db78a2636daa36c21b28d951c62fe84f6a16b107c85a432d8afa0cb22c7c32f0b1d341e0f18d06a8df314c42d5469817a3de620381ec9ec351a47b084a51ef151b610f82e4a8d7128c6c05469896212f47a454678de6) (ReplayFast.packedGroup 6 0x16c609a890f0c8e21647e088230b6224be2b6892e8b6304d448788230c6a10c410185b1287f15b44f444ef8ce619ac233846509de02ac36e543988ce11942b684f293371bdc4cd53cf881233ca7e1d4791f864e6a9c3d38708ce11947468e9d09463ab29cac03d1139487630c921d03c23faa6dcc4651b723a6a9bfc4b11ae54d3e41f885ea0e341c42245347805e3faa6a6cd4d10b53156233846b030a315299ac03d11b54b6e96d885aa62f50fc4474f2b9e0609a479552ff83c218c47f552d58862524a7a2c7411e89487630f861b120523462f485db11a1480e15086e0a09f0ebc3a0840920264bec44883e3209d475606e8536921f00f448790a583c2480a7b0c0dd21693bae3a08ed09d4b3f649cd4e97877e475273cc0db2169370620b8dc09cd311149b64e678c624d3a732c4a51a75395677582731aa5394e1e886dc996f029c0ed4c1b983632da6e0c32b077e0d7a385c9030cf219ac00d8465004e03a438588e526461bf44478f671b82210428786469be7102494b4dcb86560efc219838a9b73119c754931709463b326dac23106c136866338cbfa046191a4f2c56113c9242644e890902ce236a4f9d2ff1cc927c63149346842b078410a49bd9f6e1c124c0c03d11f925e637b86f912f1255e20c92d491ab10d485248239046255c25688d5093a19cc33584650db63a424abc46511aa119c74548d59046128425c8467262e3a8245bc68d297522a61678d56912f0b441aa488785a252f2411c823262e3ae2411c82309461194747482388ce3a7a262cf61095e131425d8f4a8f3b12842568d768e1b010c443465b88ce11ac2e6464f8972360a2ccce8f1d3e129469c45758a92368225fc56313e223f222dc635085e36721a0ce1511c9084e317856d007a119c23284f108ce203c054810511be0c644754135807a19e4335846708ca04d4109834108b612fc2ba86290c9a18ac381890309e21bdc7498eaf0a1e36ec088880e8aeb00f409a82130682116c25f85f90682195225fc13511fa18ac9ca865488b704d4109846908d6196c2fc88fd0c56185a1dec62926e10d062b58135007a084c47e82158c563faa109c1e111fa06de2ba870c826b119c2328134807b119c23281b7007a04d609a82130b32322424f81bc8427084c234846b042a0d0432686168683119c98b84be842b11a4235864f0c2d084e09a84671d524cd425081bd1d8504d61de846708ca3a6c7458c87094e4e54747403d836e1274233846526fe4c5c01e8e8b1d1a3a4425884ad1a663a3c41183410c8e216c3e88fc5271a3f44617873b026a073c3b38e78826b1bcc01c8133017a11942338e8b08b6008c00d80ad022a37141698069016236d4109879d026e04d445b8ceb1151084e10a821313e50d06411803d08ca119c74581b726fe4c5c74884ad1d1e12c46998e8d093a116c011801b112e04546e280690162255c05688d51b6a0d046f98039197d0d0600d8023036e1274232803d08ce3a2c98b8e91096234cc2568e8f0682255c05689bd104602f42cb89809b6b1fd43f48c81071227ce73382931ca5255e23281cf014a39e41458956868300f423284671d1606dc98b8e91095a3a3c2588d3303d20ce44f98df302760d0446a81cf1cf127ce015801b039605821a0c3390cd619f423283410e8e3a5a411c03d08ca119c74581b726fe4c5c74884b11a663a3408b8db2807b06dc9bf93171b6a12942518ead1a76045c0db93171b6a128c6dc86790cd600f416182d30e0a3b1201ec1b71b6a128c9bf9317094a34ec75681151b9636e472a803d094200ac011801b004e30fc3dd88231cd2216c323856913e539a67e28fd10d1e11da72ac6790cd6142c28987031d89371e011801b039e02b408b8115053a0a5c6dc8dcb1cb639bc16794bc9b6b06dc9bf9317093a119c011801b1d3a3a8425e8685097234d474f8ea51cf6073c0568117022a099c14e82971b6a371c72a8e6919023f3490e4ea5836e119c98b8ea109723a7c232918d08d2161c0db8467262e3a94750537f836e4dfc9c3c46708ca4e1c74584a91d214e1e24f84b51d414dfe98b81b6a66b119c2328e9b093e3aa298bc49d0ce619ac36d5289897a4e1a49ac935288e266a4c0c6790ce619ac0158023003619f4013931713e64cd444787a9271a319c0998981083a08c49448feea66b19e4339866b0cfa30bc99186f324ea260298bc46908ca11ac31685a50a7604cc3799007a00e4e32835c32b083a4c5a819d47b18cd27b610b821907d1277e31292bb185d268e3d3872e837b525464593951d6d06de4f681b70bf252820dbc0231346223c3d48c15017a0c144f681b70bfa268c44787a9182a02f44ef938d026617bc2eb84691fd6161c0de49df88d2119431685710a6d268e4f6846908ca30bc37989a30ae2462a4d1c8cd082a00ac011801b004e33cc4f941bda6fe006c0158027004623344f99033102a105483593cf26fe006c0158027004623344f9903310da205446a93d7137a06f420a86790ce619ac33e8c1518ce02f428989811346277c21c878d0e1e1c0c3978ceb0da6255a835c8d50e9250e483589bd0e820ed499a506b882a19e4339866b0cfa0cac679888f0f52319c4c0841d13460d7c1df89de836f23340db4cbb8e063aba466c1bd13da32ec466906b0c8e175c2b294daa0d732ec46689ed08ca)) (q (ReplayFast.packedGroup 6 0x6224c6c00720712606003903a92f3001c9894973800e312a4a8c00723b124fe00390ca8d03001c340402d800e00b249ac4b7271d1346025807709a2126c36b84829237014c8f64913a34e49aa487c90f1a6a1284699490f897612bc7454909800e3032481c88f0f52160a47ec6f90dee2dfa47ac6950e0923ae03a829b22a9237e35f829b25bd208665a8821298521ce03088728e3b1c7430a48db852e5332411c4ab19ed1c76a5387e08b8f0b4467c410d8ace13fc38d90670b8e313c2a987530eaa043424d458b8c56078406e858b1ccd19e61d68fc28ce715e42f6859c83f707ec2cf85a100a21a8c29184828b1713fc2b4858b20fd19ae003843b056e0cac1818fdf03ce52149e2802d270a4f920f7c415018607ba32fc3f907de0d6a06cc007019a0362318c00701aa418a234ce111a62068c6f8411b800e046c01680c902c1119e00386a1271504d6003865f0609000e60b8003215500f62b684f8805700ac69d82731cdd00ae14682751a5d009e21582848047101ca57401ba376216a003c007026a243a003c639000e006c3c88db8800f00aca75801b13a618e4339866b0db6001c3c88ed91d9a1024390871d118d006e011801b0079008e09a861d121d006e21c8027083219e4339866b0036113c0118fff07a21b74122909111be036c80d870305cd00f61b888db266a119c09a890f08720dc400393950bd2525c41180eb007a1e343aa8630807b1eac01e890888cf001c23384690aba154a472cfc110b2522246dd435004d23363a483bc858310cc160489d877e415a39ac5e904250ef621c878c8047009c20c80070ce6008c21a82b720020ef439a4023804e19cc011948f2085208e00391aa8e1710d480642fb9cea3b5c17d8dd08cfb036c171464b82ca116a318c03d11e913be44788412931009e01e90a5004e13bc2ae8135121e22744729499066f216c7e28e1485830efc91b426b9d0a09f47404027804e0f4405284ef0ce619ac00d84391f7a091c9d182ac804f009c003906c84870414185402b8ada13ba013c4ef0ada13bc2ae8135121e009c411897329d652c2013c4ef0aba04d448785d7004e25cca75861d25ca3852013c66b0ce61b7c33c8705000e009c80d88df0daa3b1c38f8ec4804f13bc2ae8135121e18741b88027111e2104322863512360c7c489402792f200bc277813506e2243c2eb866b0ce61b7c2ae94450c6a0cdc00d866b048613bc003867908ce00ac01184690cfa009c21c8fff0ab6045408282c122f209ac1e3844d284d14ee2f486428a6b4d1407444c38952130c6b844ef800e446225fc9bd0e05119621e820c877b0f1c8be4341882e3a5a10aceff04ea3bb2109ccbf0b05001e01e8006837b143c2868dba800f06f448780070aba08541a084bf0426236a1a0c46908ca13ba109c1bd121e001c2ae82130bae119c38d90ed25fe03ac475843119b218647f5946726e108560de890f000e157410985d708ce11a438d855525fa48740758561126906f6003855d042608540de803d1206157c2fc88fc837b0ef433c866b0de61c0c3149346800f192c0de8213003611a42328027000e085429d80e90ae646ca003c1bd0426175c48780070c8e216c7e28340800f001c32581bd25fe25e476a4341807a0d02003c64b0e1606f410980070c9a1e42003c0230036009c7f581e10a6a03a400345358a6a18c4466464b837a192a466c9d3064225ca325c6790cd61c1229dc6790cd61c1429d86290c9625e4757453b8cf219ac382846908ca3fac29d897919291c2e85281bd042619e4339866b0e161e3c3828371119a3fac64a89790a6a2632466c90f0bae18b401e88e511b6512c481470b837a429410985d7119a189c316870b121d233646692ed121d23360de8feb214a084c2eb8cfd0ad21c2a29ac46908ca15c429a465b87a211aa19bc93f20e625420ded0a5132a27dc4ca81bd133a26042218995037a19cc335846708ca233432d84f30dba106415b802b0cfa45f4645833707fd196e20c82b70cd6006c054865b0222093c171917d04f2091232dc4191916196a466c90f0ce619ac36d9387119926064ca81bd04261c3c339866b13361b6c9c389809337243c2eb864708d2119c2aa86790cd6266ca1c824f1fd63ab4394862d1975266e42f87a710b23f0407584650d9a1cbc379920d266a18d41028431133526763c88eb6932b15b40de890f0ce619ac36d8213132a243c3c88db9119926562338465083210e422788cd0da23a447508dc71cc9233646688fc91bf00f446f498d8db6247e48f802e925f1064969491f8e5232420dec1bd042523467468db71d5d22be05381208e1700f4385465b91aa098c8be46318ce619ac23384650db646322d8c41105a607b2277c63123a911ae20d844e8427208c109846b0426159410985b109de3aaa2d8c6730cd6119c232855d13f6208c235d2ff1301084e09a890f1046084ca7489e48427084c235854909df04d4487882308ce11942ed8eb70f06196c46889e909de13c2235c82308ce11a44418555125e04d4487921d042611a42338555104611ac2ed943e88d71c6c44185b1086204d4487863508ce11ac2e781631b3916c609a890f08ce11ac48f85db0bd226744578c550b9e26340b1845a84271c6c4118467191e3aac74f8feb0a92220c76187830cb63b042d882131329) (ReplayFast.packedGroup 6 0x5fc70688f1074619b433f88d71e061d1c476874106523b74667890b0c4e3f1c2ce861702664bec31088ff0a3a1952781c8dd02fe383447882210436055c1b0835b0e760fc4795890b0af24324310905111fd237670688f1074605fc33a867f0eae24143a58e8682ff383447884090cea19b433f817f120a1d5c3a594af10263f0468188d7138223743a388ed0e823b6a46ec3cf083a237418e88e082ff383447883a3084e1024781816302fe235c86a8601184d43562048e0d11e2109c1d18f0302c605fc46b908312160704864c409295e20547e38fc52435420e31a8c269e073834781890b0c3a420c478822104363cac39d815706c60fc42f886750cda4bd42d184d103a53cae2048f2b28a93c0e2fa8f030c424632781d083079e3c0a841ce0d11e2102447690131e57224440d94ae9c1b38341e48f0386462372706ce0d21aa241276ec61d1d4b10241d78ea5202538367068fcf11ad383670683c311da1d041e488dd072e18dc2158409043a0884613939b02c6205c21f87a5072a1d24369876e9cbf4084a444e558bb60a12706d0a702c618dc21584091c1a23b41d78c269c1b088410d815706b6107419088e09b771be44b3496b8df225aa6d7d0cb1b760b4c1688dae99970b3c6654dfb8c6a41d26fcd3970891342e2f1874b0ee127060f189c0998710f410e82210322420a492c42b084e249263fc6350bd2316e30e864293e74e3447ac1331f8d110610e821f088223d2456c8ad0b06239a4e0c4451ff90b2e165880a9313262422449b18b8215624c4d3030ee50e6e1cd898892d725ac45283a112cd26264d289c1075a22ea4afc4132969256e4af895b0642263a4afc315063625aa153c439054d22a62c285308e0f1d04490456b8e8226c226ec5f90ad50a9e45482a7043e0084014822109ba0f349528417114a259c1ff81e3122e065438344dd854e1374336821d0032087c010867f044226241ff83050e8e0444183895f22f2330c1798c5a931319b433f841b089a1d1c8bc8c7f13e624f41e8898898ff006401481c902c127ce10e821b1e550a9e26e86750cda22a415393db0db50a9e10e821b054d22a637c88a892c702a436d44dd9152258c63f84570836105c26e89f30cda087433f821b0e8e243c49e82d11e0527ce10e821b22f244641688d5504e63bb226ec66d003200a433f821b09ba43243a389f322f20b4473149f384363c0c4f98e0c98ff258c22a49f385a245c24b1c8a9043e08844b183ff12c6113c10d821d1a1607843368019005219fc63f82d1127a3ef426e90c922f21d1c4c4d1711bf5258e2268963043608744f94963889a35ac37c893c921f243c72a48f582020c1a454c02f1ffa22a413386750cda087410d86dd212122a620d84170cda19fc10d8df911ea23744a1893d0e8e1d0445448f58836105c3368019005219fc47a844d2192258c3a391d491eb19ec10e821f0cfe086c9ff91ab279a23d40888e831cba39c476883071b9a0cfc179898892c7106c20b8019005211348648edd2366258a454c8a91cbd3b76336867f0e8e086c76e4df98836105c10e80190052086c8dd8963127a238415284dd219237e445251bb8836105c336821d003200a433f821b23760a9422690c90e8e47548d9d1b324a9475610d8edd11d946ce33d866d043646ca6fcc67b0cda04ec3828df8a377106c20b840111ba250c31291bb0fae22443a08780a377189433d866d043607b48d9c7052195137610e821b09b946ae33d88f50cfe086c6dd8e831cba432c9e68963067e3b42487c27f04d235922ccc90f0b310a1e1438e6fa75a39bc1368e5a938b0e644e251a799e646364f888fe987302946b549c5a4664f4a329c7d11f8a27ea265c66d003230e42659251138a120a2b5c56b0ca50e6e8c6839b073222fa8c6c8b3074226a28bcc74112c545ce3a088b2a2e3258c452813b11c144ce3a390c0a2331d044a150d584423312865c2d3059e3972853c21d044245c21bac32906e9028e05182330549265631a94b4861b0c344ca83069ae31e746b842a7854e09ac49e40e5892203927eac171073a1d2c2178fd4984f309c10150a58ad245ca845c71b0619419e0b385dd0509418e236856d24d940ee38d90d4a07310d47de50378bba190a7fdcfc926f6266a7f5c7510e9a1a027f3c5dd18893f2e05e8fee88cf0adc81b83071ff6119c1714eff8a8a1732777c78f28613a5e38d91329d0b04cc3e8938c9d033f047d84e118806501a6f8d3a70405371e3e88fc5271a3f9c3be4db9814a076a6dbc741075e52426cec7170e221a02410c4b7104134ee01a826d00c2429c12842df85b60b7c1ff4cfda14243c267bc273220d33d601b84b700c233d265fc2d3018d32ee059804d000d32d625d9252991f3f241f590cc98af019c8834c55990242dc9484c4b8dce1b0c340403180ba00c40454c17910a223c7e087a911020812606c7cf110a27ea4fbc6251fe227dc7f949fb982a30bc4fbc0bd0c831bcc4e245058c5215cc32c428f8c6a0a3c32043578a0a1c442ab42dd809e0b741ab935c8dbf1a5436f451f8a3e185a003c0071f9527a60038eee82b3001c0ac49e5800e4ed2176c00705d9274e003940a8e2b001c38a49bd800e49ca084c0070211041e0038106857f001c15f499d800e422a4cdc00718ad2656003938a9257001c4954189800e))) (q (q (ReplayFast.packedGroup 6 0x12c42548d41124b00ec75a491780de09a448b8d41236a248601a87ad011d245e8da881f0e523b4c4a691e31d311fde3fb89118e5a3b2a3fbc269222237443fb81111b79242e2cd8eda8fef09a43fb8ed70b5e3a6427291f90d72492c482d2411db500ee35b8269022e04546de8dd1059e00ec65487f1297a1fbc2858e99209631d44278eca91ff1fa441291e291ef174c2d58b6290e721cc47ad0b711651dae3b58e868af715ec82848f183c215e42988cc090f318743a08879202514961da874125661d8228ec4830a4a147485648ed86a64852004c037001247f43d7809091d712ec8af48e78ca2139c2ff48e183ca25e4a4244678dee4952199c43b07da0cc4199897908cd235e3ed8fc11f8a2164a0c872b0c8919e62038813102a3f043e88fb1034e07aa311c4030cf107be31181ee917f010423b479d895e1e7245dc4b52511137631384dc9167018467b489d88662272339c6270ce522b627688ea914b0a5ca6b489f8952532a117c343045d0afe1fa82be912b1bfc84046c988861b223cac24916b11d8620594128e8f10fc4e9470587524b2233fc03b19c519ee1418c2a8ceb1a5460c466d8ad21b5c8e481e703ca126406c802d0902423a265c4ff0ad2155a1aecfeb0f110a9e1908a90844315e42f79392843f1e4483b417fa0e2190a010c3eb186500661538019083251b4379802f043e088421c83fe80330a9c10f821b003251b41738fb9084202f4010817f06ba23da0bfc021017a05fc1aec62501cf4f8460a40198e0a0a9c07386f30436087c33e84cb083a008418d821b043e19f400c817f133e0c8c61787471282223c4c587a9115a0f241ae40e7854e19d4379867b0cda039c3814675854e087c10d82e3054e108447b86f30e0a10744d48c2f111e1ea49c681330c4a32e445f86750cf619b43814675931e19d4336821d0cfe086c18c8947014a0aa489986da81cf02f4073925511ed1d1e20389c48cfb108433e470788764f22382c21d043e1c12153c2a7043a087c4ad870588864c722b5c1711c41132e33d866d043e086c171879528d9110601d8fe92119108ea298dcf05ea370a1c5c26905023c921aec6750cda4ffc4b18d6a83eb0e6419481f4869f110c1ff434d8c22152c2e642eb8be63392108c49119f90646368898882fb1d8473e4021804226a2014c5d9188900860bf80210ad6269421388a4804305fc00c89b9004200a421e817d032245cc1e489431986087410d89b70bb6498ca168d5e832305fc00c89b90052111c10d85e9198608420bec17f003226e4014843d088e0874110821b02fa0e2c45981910bd208464db89c1188a108c919885a805305fc00c89b90042187c383842b00520e5c3b4945d214d00a600c89b902fe0084383842b1149008630f8895080e08449159455110a223c4488fc11082206ca4494af136e26946618921085618d463f82051f6201940928c16803300842f682eb004205fc1a6801911ae0874110834f06ba00a410d84410642259a220c407084e4f443828df8869f0d3c1dd83a311750d3e10e822106ba00a61f587550719006617580210cda0064014867f0e8e0d3444f817e869b0bac010866d003200a433f874700420d343a486270af244bc86884cb210a19ca1a6c2eb004219b400c80290cfe1d1c0bf8021088210941a7834d19323ff2220c397080e11246fc88150e76110246ec73b11e90d3e175802102fe19b400c80290cfe1d1c1cb84070442086c3aa834d138224942248df9102a1cec3e8893906c50d361a6834f1f8d235e17580210cda0064014867f0e8f1d1c0b08fc6914b1894203821b089237e47f98ff1102a0b4c91991788ad70ebc1d189a488831f444f9439b8bf64342010c02105d705fc223839b05d615ac2158427114a30bc44787a908823052452c6f91b763f3c48b456b880e3fcc22483210dee2054329897485d70e6c3128407043e086c4528df91fe23fcc22480bd0de61bdc40a82eb0fa23f1420e89fb0ad5229621588a5124a19d4336821d04360c8c48883c92849229621484271f9e220c080898a87370e5c1dc83af06420e6c61c8943113f10741ae439b987224f2010c17f25fa00a40108197088e229444f8397214e0e6a44fc625080e227c448877d0e0e45cc2158fc3280226da44fc40710361f5c9cd938d113e04ec49048a5843e086c46e8c15017a22947f688d6914b0e5c1ae841d0776229246ec0290042065c223821d0fae224461788dd072e46c41ae841d12d523763eb8891185e1bcc10f821b1f72235e46b842b11b9235e20388a5089220547e288d71f862376190891691af3f944be48a58642229244cc5fb13e11c1639d88151d0a0d82220c67b0cda086c382895b041e432c48b435d8442086c1adc35d29c60d6a0bfc8dd120a110466188f1084e05fc44c83bb0812112440a8fc503c61b5c67988fe88832374482844102fe22641dd840911ae4e6c40a85ed1f8a469a46ec17f1132102497e91ef11ad11060bf889907761024485861d11ba24148f7948911ae219440d84490852110447348dd82fe242c44c83bb0812087411088dd11e2330c21f875511ae0e542158163210523760bf88991216237447685e90c3a37cca4b881511ae3f140f189c1083a238499186d711fd237630e90131dba224446b881b198637cc478417f91ba39a446e85790be2) (ReplayFast.packedGroup 6 0x4194743833512150cf60068e74866b1a4401a8cd1067e0a0c93842919c3e32ec6e8422b997636f2049c0010b363b6c04980f18eca3b02049c5950001022e332848280af099c145875e80073b043b58459000500ee8618e7480071d9476d40018006374400080319d961cb475a87231271000e0008ecb0062000c6a084e10669000e018849d000639840008ecb050237f401f805d24ae333401d87af1b7a3b4c825869f0a66213c161809301e100ee00087291d9500c60018e6100023b2c0188d4100ba1ca476987d51b7a3334396872309623ad476b85451d4d00c6025803b006236f201dc2810d0e02c416784410e52142c85c8ed280631f543948ed2800700047658dfd0d4e000c01c80331b7a350401d8e7519021fd441780311d4e227c75a84e10a5100ee353805719320a4c03a8b3b23d63b4c36284e280071a9c02b80eb1932000c6a0803b052601d463e91eb1d4e1b1476b808b093a30946de8b3b018b1c7c769408b85264134a6a932c8077000c6a086a700023b2c73a8c810fde1fd43dc882f00623a9c44f8eb509c2253482685291da6142c6de80b1197d00c60008ecb0d4e326426886c301e1000e353805700023b2c6fe8c99051a00c40d781a303623a1c70f8ec1000639d464087f50f665304a558eb5093a1472001c37f0522409403f825d224e3a9c17786a90962000a018c28d1932315473a803100763a9c93484cd05221dac760403b8062127414692910f5a424c02e916a80630a3494887ad2126315473a8c99209a00c47538729113e3b4c2938eb480631b5c43840019bfa32640008dd101163a9c4268d41006600c473a800d04e6398402b84cf0102387c0d1812519ba0dac74387af053e1f148b393e2806332644268d4100660174041882d099e01447308dbd04fe0b3c058803101e60bbc4d682991d0e00ec19e87e3252100c605880330f821f0c3dc904b0f620314113813b0061022e0008dd11bfa122c75a924f09be36f401c868d1cea08ac63a904d1a8239841be808b1d8108ae3468e75249e36f405884df0d32142c2938ed3197e1ef43f4871f1dae531c133829504563982346d24f1b7a137c34c86b7001a3984418904d1da6142c16987f104ce531c271c71f1dad122e0008dd100d21a646fe87590d72122c271868d1cea00349018e608d1b1a6434644e380021574090448b890a326424e84e509c635047608033224206c473a808d0f5e1eb482590930916122432e85ab00fe41949268e871cc209f490c4759800215748e3468d853648b2000cdfd000201e4038807d00f6387c6a08ea71cea00347308033024a068c02d801304e61d64760868d1d0e0a7c91a93e30d720ce476b813f0fe6441a346c03310c23ad401d8cdf18c63b5a000c0011cc21a3476084e3209a161464c90508ebf5334743468d9932000473084cf0d1a3a9a267c057099e21a436b92488d1b0004730852d1a8232649268e7504e637f40d8803300c212bc887452d8542139437140019bfa003473a80011d6a493c2a38dbd1d4e0df4760808b022a3502045c2cf007e09fc0d8806319c2022c76d87af20960cf49bb8e8686fb0b3c01f913d1a8209fc0318cab05323a1c01d93ae800337f40068e750aba00fc34c852d1d82000424e84e5099e35040918ea704fe06c403193a106fa3b5c76986e70a661c0a000c52d1d8200046a0829b0b2704149f540018aba00fc043827f098206c409180010faa1ebc769904b116d14b62ae84e3227a3504091827f00a21f544168ed31d4e1a341688822894f068c063c1250fcd00ee0da81af1d8216546fe400d99320034753803b1a82031c74c884d094e3b2a19ac72d1d6909462a280f18e463b5a063c0c701e23ad2063c0c71ba2003475387250aa23b5a078c0c71ba200342a38ea6818f00ec6a080c71b7a011403382f3001a3a9c03b826901e23ad43968ecb0d7a136c128852d06aa1f843df80f3015e1cac76980190d2a49046258335005914b60068ea70076350426d86bd05a2411476942519d6a1c9476b40f18076350406381171b79031e0338693001a3a9c13482cf253602c43f084410fda143c88380c680770034753803504a23a642538ecb0d7a14b425d84b71d823ad480f85471c3e3744078803b1b7914b62538ecb04a23a64349803500c2003475382690cfe36f40788dd10a8e3ad44398cf519f23b5c285850d0586453c76944a7801a3a9c1c4c7230e5a031e0638ed684a301840068ea704d209447658389220e320476b85511ba10e2601a87ef0fda412c4908389116e12746de87d51da5094600691251d4d03c6179800d1d4e09a434980f1116e0d5476982c304a214b4765914f094e3b5c75a84b710e514b60308269097a230c3f68920894f00343af8ea684a3142c2968cf51d6903c603087e10fd21fb43d9910724ae3b5c25b80c78a8a3ad201dc04305e609a494d80b101e21f82006c26900de245c3fb800d1a8212ac25284af1d6a3a64760924f1b7a318c76b91070fde412c2c9924b1db500363fb800d1d32127c492400d8fee127448b86b700de09a40258c750a1600ec75a84a71d82164c2ca8edb1bfa00fc30a87e10fca1fb43dd8ca904a2374408880711b7a0b3c063800d0fce068405682a307523a1a49cc5491dad1fde49c8d410fee249249cc0352241245e76589390e5a245c75a49399d96)) (q (ReplayFast.packedGroup 6 0xec66e8e1e8077002473a806104ee000474c803700da00ec753808f0f5a1efc6e880551cc243dc0408ec1012637f4489865d10a5024e10d80091cea014c093802d015e0bcc079406d80763a9c0048e750aa222cc76b403b801239d413b806100023a6401b90a9001200ea02ed0c31d4d015619e800980023a6435f800904ce0a6c14a82991a823984743803700aa127425284bb096e3a9c7608eb521ee151c70f8dd103524a443d7904b2476241202ac0551bfa000474c8009052a3984349829b1a8200dc14c8e8704ce087402e8ea700c619fc6de80930f5e409c8258ca729a20d542858ed3058601b2049c0011d3200dc92b8849052101b68a793a11dad01760008e9900120a54730809300aa37f40008e9900120a6c6a0803705323a1c14a8e6104ce087492b88491ba2387c2a38cbb1d6a16bc6de405580023a64004829b1a8200dc14c8e87052a398413381af00aa1fa43d992911ba2017475385471d6a12dc33d405d894a532202ac28310a9002605980551a82000474c80091bfa01040b98dd100ba01b441387b52522023413f84a5097639847538cb31d8101b60b980c500aa35040048dfd0d7e000474c81b51da61b7c036849d1d0e19ec7308c3d023106d602a8d4102e6374402e80c5016600246fe86bf00023a6464c868b24d63b0427390fb1db622fc8cf8ce10a2612947308dbd1d4e013c04191ec82e7031405980551a82000474c80091bfa01042a38ea7094a018c04687af204e467c76d86972289031675a8055018a3a1c6a080091bfa000474c84b70cf6398434d9144818b01546a090651c3e017c0008e99096e02cc0048dfd008202343d79027233e3b6c0628dbd2722478c73040c5800244e474c40b380aa35040048dfd035e068c74390651c3d01560048dfd0d7e32649028e6100aa36f40598dd1023e13ac36f8ed305aa000474c8513008230fc3de87e921f608bc76d40b38d7e224c76b87251d6a13ac36f80c480ab045c0888dd1008a3ad405980551d4e136c37140559c3e01940008e991932481473086930d7e4b7c1b38075001237f4242849f02e63b0427688db00aa02b20b9c5ab10c5015664c92051cc200246fe86bf1d0e075402a84ed21f63b6a059c04500023a6464c92051cc21afc96f8075001237f48328e8725263a9c24f827d240101560008e99093e09f426c40098d7e087400485a900aa3504456807525be011c8c98ec1183e10ec2d581bf194225447e4405580aa3ad40008e99006e12dc0598e1f00be05cc730924524ca3a1c76d81a90d1e02343d7902708e614342878ed3187a36f20b9c27f00aa3ad40598e1f00be000474c84b7006e1afc04787af204e24d48df8ed28167015475a86bf043a000474c8c99024e419403f91ff1d0e246c17782891cc202cc75390f71d8206d40b98dd11976331c6de417380023a6425b803700ba20840488dbd0f5a01343df9151005902ce64c807f123639848328e870512000474c80551d6a12dc01b8063011e024e8fe87ae80ab002435f80011d3201546a0809309ce13547608ea70b56018c8328e87051223ac8e58eda8127024c9188ec0812701546a080011d3200242d488711d4e129435f86df1da6087464c85ab20ca01fc743891b02e60a240da8e611ba231941154055801216a445684eb23263b042d385aa801300249228e6100aa024c6a084eb1149024e0008e990086419470f805f00da209c3da92311d8212ec0d5827f012101b60008e9924624ddc7608ca31db501560008e99001249147308055183e26b403a8ea71a82129413f809280ab000474c8009248a3984349804320ca387c02a8d41114a127426d8ea700da479c24440559d6a000474c8009248a3984349804320ca387c35f8c9900be12dc02a8dd122ba0bf41bd827f0cfe023c67c8dbd0f5e0b0c059804d03e21ab202ac0eb1859002602a85930242164c6e8800900aa35040b9c6bf1d0e000474c8c99051205cc7538083123614fc73083330976456c76043338dbe3b4c02e80010b8e3a620b9c6bf0dbe3b4c0008e99094a00dc92b87af0f5a412c84988972256398493f8ed6801301546a08e87043a000474c8c99093a0ccc75384d709aa020c8a48ec11d6a246c1b38289036a39841b585af1b7a32d465d87ad1c3e1f2402f800902e50dae0008e990d2635040da8dd100ba49da199ce8700aa3504144849d0127350403180011d3200dc8a6808e80ab087403a8047183e0bbc02a85a7024e127426d802d01ee3a9c0578dd100d2024a02ac075183e0bbc35f92df087632649028e61008e3a1c10e80011d32387c909838f066200b40578055093a13ac26d8eb51d4e01b40498dd1016636f413e85ae8127450c2444055808e087403a86bf25be0cc40168c1f1932481473088ad1d82000474c80ad01ee0ccc02a8ea727b2464a02ac4850942174c5b18bdb044a2e5a000c0551a82024c7658001227a39d2000c36b0002024c76585951d8201546a084e50882169c2d585d31c3e003473092451d0e09c43ca444181263b2c02a8d4106ff0a841bec00d1cc10dae02a8d41193221340498eca80ab00040498ecb0b2a015473092451d823a1c2cd83358ed23b6a02ac00100aa024c76583351d4e20b419e433584fe00042ca8ec1095e018c2428035066a387c2d581ab29890cd60068e750002024c76585951d82) (q (ReplayFast.packedGroup 6 0x33ca23ac32b0786331214bc479052e1cec8cc860d0de6537c83c447385da211c2da4471a6461bf4220c88d107e146a1c4c1df08c6118430487df04050dfe1dd946086fb1d54878437b83be118c23086370bc61e6c42382fc86f31bcc80a436b8812077c23184611072204c442939b0ed24a1a1b4d3270f0643c21aec57f04550cf62488e9e866b029c0eb43338dee277a180c409250e1d749cd42fd88c6117c0b385b485f70dbc69d42d985b209e205ac17301690bb623084630f350b6e21d935485ab105446342978c5a48ac7e88133111e4bdc8cb429387460ea41ce8a548523102482a9286851715e4026915b0baa02dc041802c80e301f4434406980d201c20fcc56721d9033e0168161019e07e2141c44320190a064d1888c84fb159c8b642778dce1ba2126c2f300ce093200ccf890e461ca43988f871f0a1bb434e809280130064004426d80322382131c01906b9094600c866c845f006465d422b8032367210ec0191fd5086e00c8ffa83e3006433541c5803218c208dc0190235036600c80d8800f006400341bf803224220acc01902b106f600c89e4836b0064176418980321d1a0b9c0190e29049e00c89bc8213006408441078032041a079c019133903c600c899a81bb006461a40c780320622062c019131902ce00c8980815f00644bc409380321a02016c019005901ae0359114812309fc6b3408184e6355201fc03f018d01d62b8812280e306f46d9406d8ad20374950406991a206f4a2b405d8e823cfa02bc41d04dd0126313933280771e4476a403198f232ba004c98d2081000e09280650f2500060048ecb00023a6400184b51d6a128c1288ea68007002476580491d8200c43968eb509a63a9c35580011d32000c6a08037007642aa02ac0bd023101260048ecb0e463b5c0048001000600c42eb84f90a8a13d2006c0372785000e01880091d96012473a800d1cc2017475a84e90005012601880091d96326439187290e5a3b5c7698eb50dce13a476087651db61a7449587330e0614ac28f403b809200ec6a0404980120a34765403b80123b2c038803b1da6015c73a807500aa3b5c13380091d96326459d86a10092448c6de824523d6214416d828b0d963a1c753937d06f6309487583011ba1015e00482751d95015613380091d963264146827505020a2c6a08e751cc23a1c024885104c500ee13380091d96000474c828d04ea0a041458d411cea3984743803b1b7a406438f8dd111263b5a01dc4591db6326464182631dae0024765803100763ad427480f0807700243908eca806300c46a080011d320024765911f10561ebc0008e990062350401b80091d960a3439192571dae37442a88ea706f2018c355872d1d82123492d8eb50b5206842ff86511dbd00c60008e9900123b2c342845d006239d403a80551d4e1aac02b806d007625248aa8dfd00820204415872d0e463ad476b81170d8a224c76f8dbd224e09846e8865100d202c424685a90bfe4d6c0e781c508ea2a6c90988270f3e2d4a040c0011d3201b40188e7500ea00ec8aa8dfd008200243cb8eca807701b40188e7500123b2c1498e61052e3a1c3b38edb0076165c6fe406d80123b2c0188e751d8201b414b876a80db3b04036805700123b2c02a88f7240e1daa02bc0091d96015c038c2811cc1015e0188e7500ea0024765800100920a2c02b8e8708b222942d1406d80123b2c0008e99008a01246de8ccb1cc100c60048ecb04ea0154753803122223742018c00900610176004891080ab00241c48eca8077002476580011d3223fc83e4009801239d41be805500da00ec6a080011d321a6c02492111d4e017476084ed012237f404081cf08b202b43708edb00e21ae48cf8dd122123b5a040c03b1a82017476092171c3e13b402a806d0012020473a40918076350402e8ec1242e387c276805500da002473a924501033a1c1c8836904e22d5a02ec0811bfa491402e40818076350403680811d6a13ac37140818076350403692111d4e01540048e7500023a64861882b204e11c4286850f1da652a46de405d9d0e01b4932833480ab01b40008e99093a017476084a11d4e1af402a927d1cc101b601d8d4100120dfc73a405d893a0154730869b00ba483c753405d801239d402e8e8700aa398424e80011d32127c75a8271001200ec6a081150d36531c17d8e751d0e485c70f836907220c2c5a3405d801239d41be803b1a820a8c0008e990d3648bc753849f24623ad201dc0091cea000474c803b1d0e017425284bb1d4e3b040068e610d3642ca02ec0091cea09cc01d8e8700023a640048e7500ba02446fe80931cc20a7c036806112261a2c040409380c21a4c1368912812300ec74380091cea49141be4081a3823b4a036c0091cea09cc76b805d00763a1c0048e7500c2015473092451bfa23d48b4405d801239d41be805d1c3e00ec74380091cea01840008e99006e491414f8dfd034609cc04887af0f5a409c3f6919f11663b6c76b9391238236f42d68ed280bb00ec74380091cea017402a8e610d360a7c459909f1dad017676090f71d4e00248818e748077002473a806100023a6401b827700da00ec3fa87b3105e33540488ec10352387c87b805c80db000474c8037001239d425284bb096e3a9c7608eb521ee151c70f8cdd1ba100ee0048e7500023a6401b806d1ba2) (ReplayFast.packedGroup 6 0x11c2068c1f707d64d6c28f80e301a2176c10689368a3f176c4f74021804207da286c3990521053e0a78143267e07140c1809703a5056e2bc814902b6135466d80c7270600b226ac5790c5e07841058c8f22c6031a21ec62f0af210f2268d2db0c850f860c086fd1305041e2f88ec2816f0f8408380b6899f0f2466244898bde43c2220c75508824a02232c10d072e0e8c1d783bb139626ec6b088d28883152c2ea443d8bde168217ed3f90a1902de05b810d13f20bf497e8936816f02dc17e80b725fa110449481e1087a1b5c4994441a03624cc26c86f709a250d448c434d8d9a1dca145c7910f1102de08680b713ba18bc0868c9f0642260a05bc1e1016e1b5c10440b7821a10e420d81e10c5e15e464b90d903ee468c43586171376234c09980b70e820ed405992fb064e0ca44e587552502064c1ca828b069910f62b08488886f191c41a885c87cb1b5c12881e703ca321c07f851e87c31104086890d25fa23641b6c63507c90bf631a8464837f1024a574107821a118c22f81bf020e243431984cf05fa23e421e88d9086e44340b185b506da211c1f08fc50efa1d047ff88ee887b041c17e88f90872077c267810d121a18cc0df846308c20db40b1817111e60f1c27a88390e92221491b901311dd0db608384cf021a2434319847285fb041c086890d0c660db421e88f3099e10fc215846308be0a1432182fd02c621641cb88450b661d2426a436d820e236408384cf021a2434222863308c6117c17e8643072e216442285b30b6a1d240b1836d11e6135691b83af11dd133e0838441821a1874486418188ba11842209418820f133c0df903f03ee4d6c1f683eb01aa032408381810413043430e862113e9060605e810d08ba118c230818113ea24ec4c181df0c6e1bf441c883b0a35060631983e509a9042e0bb81810389041e0858107036a0822289c1070415135605e80d50192036c23881b5221911c622e8461123211c449944cfa6c206fa232c1df08c2118c30e91d2841b06d4106443d88c6117c28941bf837e0434469861d021a234c319843d09aa0f94450443d821a234c319847303be4bf445040fb81f64daa1f2c46308c2077c8e941bf899e059c0df88d902d223cc21e92ce85fb118c230864307ca21641f08838837f133c0b4816705fa18cc0df846508ba118c230861d0812474c1f28c85191a06942ca8c5c88cb058c49484651385165e30e8e5f20250f96231846102fe0f948e941bf8836433c0b3863308ba118480d81bf126618bc30d886b017a13642cb41bf82c606fc8d045978c864d3c28b41bf837e01f422e845f1d16165474f451d8dfa146a267c2fd08be118c31985b5203a217462d42fd821a2434267893b03be0bf431b816713ba106c08689530a3a27d2267c10d04362774441910d00f2058c26789cb030e071407a8593816643a210dc41b086e086a26cc10d0ac224ea26bc1331ccd13560b1910c821b04340db859313a2135c4ed84d91182178426a88f9192e26ac1da8741081e1b44292877512da21dc7db8fc519e6275a26cc10d0b26135447c84d713b606dc4e8903f1fae17ec4b689ab21a215742ef84d90ec23f1441944d5821a164c3138597118217ec26a4597821a164c2cb92fd1251165e26b810d0b26276c31b81dd036e27442f081670c4a11ca2c9c78f0c4e196432b906f2852150422e845f1d16322485644f588c6117c27a451d8c4211ca271c6d10ed9136622e845f09b1135e2f684e3021a06dc4e8851d0c5618a447c84d713ad1476271810d09ab06dc4e886550aba1b4426a85eb118214744f889d68a3b1bdc19984d111f240fc4b6450f90861f5c63344e38f1e4afa270d38d0c4a46da26ac45d08be138a268c45d08c2188495d932288e7118c22f8472821b135408684d106424c044bb44d5821a134426a8900821b04342eb89f0821b27c497e810d09c2165c1dd83af192e17ec45a44e19132143a1f8d33b0db50436086816309c21b4428e889911b227c445085ed126e133c1f8451d9f6e164a1f8c3bb0c520c844fb83f112310436314910d021a22644f8850f11b222841dd8321123227dc21383f18a1a0c8c1f8450f8bda147428745979f6e13842cb87410642325c4b2410d9f6e06dc18d8321021a25722cbc6d108ba117c3ba887710fa3f1441b90970e56131a2c9c919192e248c3b083af256914ce478935a89c306dc26889e313e206dc2fd88c509c20c6c496820f132514ae7e287d1271a23747e8452989fe414c2bc81e703ca14a40c1849925e914a6062802d0902167a28fc4810059147621581df08c6118431289f7181a20e41dd86370bda233a1f8c4ff036e1c6c8b08c4f04fa2254363807d09364fe4896821d128a0fc4804451382e2340c3cc85b48a1f241c17e889a8a1b10a4215891c89eb0bb493044cf88c6117c3a58df3099e16e2271ce8f1d72449474f44d189a2122622e84610911134626881b70abe4c04190897089c3175c0db82fd0bda279a17ec63705fa1e64a3c44d1836e134426fc31b064223a498c88e289b31b44263433388ba118419944d78dee134a268c6f70642134c18d84d089ab0c6c19081b709ae1bdc26a44d786420c6c26884d309ab266498c897689a71174230855f13bd13464c9931912e1133e4258818891310243108488891b11f49ba448b87be1c12244c6f72576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b467981250072489200cc23f257200c2007cd4d18d5002ea378c7e800b4bf40a78019034e00142ed8936800b069c0a780b91252006405b80050bd2008c45093e7124d00160a780b9125202dc00c88150fa23ecc4098803034e175c30f81dd001e002c002846308be11842f485e50af2228449693e721e21244493874925ea058c40e856d014e04fc41c87c50c761ebc0468d7e834f053c17e81a7126d0bf605b80190c3e077423184610c66474a0d3c14f0032069c19a85611265069e0a780b7017224a420380190c8e219440d8023124e4f9c45083bb05fa112205cd2fd003202dc30f846308c2077405c91d30c660c040a7845f126e069c49685f70679069e00c845d08be1b442b18437098d02e621c8301029e00642eb81a718da15e42f2892d21e21d3405c878b08ba117c248822b08f63d4205cc5d7034e053c00c830118da15e42f2892d21e202dc3c180b90665069e0d3814f06e224da180c347003217a4180436b8bde0d2e2b28296868f006405b861f08c611840ee91d30c66053c1b88937066a0cce49984d906650cd622e83e48603053c1b888a085db1d54160414f816e006430f814f06d9069e2ed8018829f02dc0ee846108c6006430f8635101a223c0a781a70e763f420a7c0190c6a04cc0a741a7816e105405b81dd08c2118c00c861f0c6a203444792f9016e006430f863508c2118c0ee86090fae07b405e85d728ea0bb442d86450aba20344479059185e02dc00c861f0c6a118423181dd0c121f5c0f682ed10b61914406888f0a220c044eb81a7085e27246e08334834f02dc00c861f0c6a118423181dd0c121f5c0f5880d111e175c1c48163034e232c0ea83cd066b3fdc4d94301816e006430f863506d508462fe833484131cec97541fb8e22098a0aec0bd0de642920a7c0b703ba118c23084e0821b101c0b88637184d03462bf8984818f17c40684019a5fa043400c89dd016e105422e893b0856031c31b89f908ca11246fc8ff3102a1cec3a086f30fa226ec9c6813307ca27d481989831a024c644aa83171341031e05b862508c2118c0ee8839110a204c086801913ba10541b5939b0602119427a89f88033043405b8625003227e406388d306f60dc449d40c7821a00644fc843902ba272c063863702e2053a0aec10d003227e47e7893b0c6e0f1c05b862503ba04342318461107222140a7816302ba1d2427a85d70bbe076405389ea82bb02dc312810d0582404c4dd414f816e1894230846303ba20e44428415029e11cc3ad877c829f02dc31281dd08c6117c23085bc81a318b42944019821a006446980b7021a117423083e501a227d44ef84d324aa15744f580bd014e048a00cc10d016e117423080190e761d044dd814f271a04cc6e089cb02ba22147e083e506e203444fa893b13be134c0b2842f0aba27ac0ff85ef092203aca3a855482bb02dc20a86250efe0346086845d01a1053e08680b7082a189422e87d711221dfc068c6f707ca27d200cc0b7243e043421c8019018f30cc49d4019821a02dc31284150efa22147e08c15017a4e3409980c70f4a15e422e845f07ca27d46338333130615742af9319290a27ac4d085ef092210c487892f50e921d543a88163139607fc1d480eb0ede15542ac880f28ea1e0c00c40c7816e222c7e840b9892213fc2b28552816f0344086890d016e02e44fc85e311a64d144ee80c713ea08249ad903f017a0f82063c10d01a2243405b80b913f2178c9b088d281730434068890d0c5e078405b85d70af2185c05c8151205e3304351814f21ce173406381fb07d6152c3c640c7821a034448680b9205e3304351814f21ce15e405b85d721e102e6068810d0af202dc2eb88d30bd627ac1be810d01a202e449d81df016e234c2f589eb121a078431785790c2e175c4e5842f02ca0ea4063841b08720844099815d13760ca43a0840f068e1ff4401880b06ea0abc3a483ff26d2173424b812c84230344086932f1219031e068810d11a6272c1d480b70bd627ac486862f13ba031c21e92090e760842063c10d01a2234c05c893b13960ea40b280b70bd627ac48681e10c5e15e430b85d708ba117c0ae83d5018e02cc24b8e7a818f0074284904120ba38bc23d821c8173034408680b711a617ac4f5890d03c218bc2bc8617221a031c00a80b909a908461048290829f0434068890d016e175c0a7418f8aca438a068c0d1069623e40c780d1016e175c2f285db042223ec48380ff01f2029c2b684910af2031493684f721e2076c23d86bb1ca508460c780d1016e175c2f285db11f6241c053856d092208443a6926d0ab211ec115434b81a2137a106c57901ca13fc81a822f20f1063e06880b70bd2226a0c0c4990b9d056e23c85710c1a14da063c62f031e031c059848c81a302dc22e84610c3a03443178c970bd222d40ad85e50bb6404c8748fb5118a233c44680bd0842482441f88a70a3a232a0adcc970c3a175c2318461116a17942ed9013118a233c442815b1142077ca2840e38e820a42068c0b701c61cec068861d08ba11840fb935b080202f43be888d107e1bdc28d40e381a218742ed903f268a4d6c81780bd13b625fc37e818081a34d14068936113ad03460fb840102a218742eb846308c203440ef863508560e2441c816310260d2c0ea40d1a6b602f40fb83eb207e1874068936d0a66) (ReplayFast.packedGroup 6 0x20e420484ef0f220eec22488131f8208842f781631d863ec431d88328f03158c56e46c58d8a1e02106c5ef04190436217810c82b718b40ad46798c3e19e2410c50b10411a8639586a083f707ec83646318c2218c21c2c3852835214615b8c288d1f1a3c45f4279a2fa0adc21a9485083209e2427c42b184d21361d48d0a83e310740f8484b8ac6212618d8bbe908f10a42138bb09087158c538483b885210ac588483990420cf441ac31b149920b630e882c90672884588861d085220b2417c61d105d20c6215814e905f10240bf482d8812053e2f4814e9057187c203817e8f8b4abc40a47bd87421ef219ed2fd09de18e410f87c50c3a1584594833d17cd20862b084ee8f8b1f1427747c78276446a373c28519b2058c07586e68f8b158453547b78dee50622f0c4071f6606949cd4441892215b422044ef8bc213bc3db87c708561f123e3c6350c3a1914432881b10b63f14526840909aa1df451a873b28c20e5c2048edd295e0ee45228a4719da28a2277c5e125fa13bc18d8b1089df178497e87b7142e10242778cf28f6f0c6c2f0d2fd0c3a17845248b0d0c6a191442c8fc120ea2eb485190768bc318e410f861d0bc210c431a87b70c8a03bc07688591f82080c41087c70c6a187432288591f82208442d8fc50fbe41d4411d32317092086535907517cd1f1e161861d0c6a191442d88591f821f1c83a89bf01720dd45658e7917911f1e16186350c8a216c45e80b906ea282473c8a5480231f1c00845e18c3a4bf450e8b290bd2191c42d8fc526462bfc7e285e10fe239e454347f1883a48cc3f8848c903b0c5451d48198ada497a406c31515fd1fde2a2910a8feb0c6457747f382423ac48ed8e6a8fe308c41ec47e78dee335a3f1c4d526461bf430392b08fbf29ac26a8a3a8fab431456547c9946a40cc50147c588121f0e2f483bb29151f064e68a028f7f0c8455147bd880e4f423ddd34d15811ee6a1a8afe8f6f1954a26944e8f6b0784a0b47b18bde4172132d02d04ca173a246cfc509190a2620a94b484e309c478482731add09c614482708f5703ac0b187aa8ba717bc2e942759d5a09d473547ad9cda1b0c134933b24f63962362c25d135a4a0436291ff0dc1123697c848c84cb40b4132479fa09a3164172479b88324d2a244c57909111e6614682731e491e5e1eb825d074d1e562cd942a8f2724fc171469d8d3a0d8a253ce0b1c8e3e842538d9a8f131adc24741fb887207ea147c3812215070688585cd02c6175c14740598386070402c859a8f0341dc12e44df867e528a096c4192002137a03cc07902591dbe69382731c1d1dae06281da84f309e417144e989d2139c01547678eaa22723b2cae91bf62d1a3afc69527b91d6e1fc8131127d1d6669b82731cd51d1e2f78eaa8dcf12443734733892213dc936933b22691c863918eb08e1717042a283bc8d971b2c385910a8e3b08c438ac65f1fdd1c2e4c882ab0d7619aa377d34d16111bb660a8a028dd7404c55946cba05a1b2a374cfc50fa2305497944418aaa428422046e78ab24284370c7830ba91b7e248880e8d9719ac35e82aa8cd70aac33582a48b0f153c941858722b639ac7598df500de1c72364c4bb19611b1e42b902d25ad1b0e75c82751cd91ab634e8692833b067468c8d31036634e2355c6650ddd1aa6587845b175d1a9e21a82b70832405434886eb0e051a8e3508f930e463e5a350c71f0e523e52349d2ab05cd097e11891ad1fdd09768169343260a097412f8f5484ef1a4417482770e0509c61388d668d230ba435082e28d1b403c3c0466d8cda3b32345c60b19fd1a1e0ab93be8d0b08743c246818c72312233fc5b9220919ee23187b68cdb128c754466b8d361b6a331cebf0b45152e2a585be897b198c25e84a31cc912f675084bd1a69198e7458e91096234ca1b7c36706de40b473545b383ca4ea2069c5b301a600b21a7c2b7069d197621593ec8caf0e8c14846558c6a252a17dc6b50d260bea318c19308810a4e14985c68bc3404c58b429385261782304c193031600b22f0c3bb075e294a1cac8930729171e1498a5f076a2f222deccc1261240ba1cac32b072916e638086ff012516ce2d9802c8b6b364445d937f1e8d16ce49f91908b5f100ca0445ad90ca206c9f6459b8306166a2d5d30504be0ef22d3c70f1199168699d91be8b3705e4016457f892e13c2299c2e305ce1a54954409181223bb2294c5110b45137e15b84de8a3f10340f6451d8cd2460a28dc6f324b1144695393c68a131e3c9634127888a049c27ac421285d138670a8aae89bf1c6c364870a89b31b4ca0e44d58c3a1914269d021264512363e88fbe829b1b4c1d9877481c3053407094b288e704c4016447186262aba002c0f31839000e002800288cb00144404011800a0042231c0050f251186002866288bf0014433445d885610a4589443d8b0a414221bc6d10ee501a603488d087d741bc8e1854900910f863288e8e8713189465c419b9fbe0c0c0cd437d88f217fca3a437b8bd20ed443c4375881e52d21b6c3a121fd0d6e099932e868f404c563433d8bd2525a19ac61d25b631fa199c7410e190c0621983c508d50bf620e823106560d6a11fccf30ac24c5a0d3c6290ace4cca0a7c3bb02fd02e63e88fc5006102de4098859110a112462d876928a902363c78e7e8063001420a8625271a)) (q (ReplayFast.packedGroup 6 0x4b6408a800d1192385451f8031286a283208ac5e9022901e614e80f901fe01e4003826d13d211ec3a285a2853b12442bc85cd0e9a15b440c86df045611ec3a2859c822b525c31a864310b63f143e892d902c6511c07780ed01d610c4006833d1c2a04542ae8563053a271c5f6843900621b9c8158ace853b3f149a6844105da2f6208acfc51c2a1f440068115138e2e240189435159d04567e2934d1c2a1f440b1800d067a10cc3aa928105821fdc4d78031158a11ac180811484d72e9c65c8aba801b1584006418b8c361f8a006c33d04d6062c006856d06e220cc3a342758ada3aba135c33d04ea106c0f0800d04d6175c2bc943521b218bca4f87090dee07147578113092e185c6e6945f0a82514a13ac18b001a0cf413583710bae186c2bc85e913fa273420a86f7111a223ca5a84910ada43c441f87a90c0e4e3428a813308da4dd4869878309dd09ae006833d087215b42bc85ef21e220843c18f9082fb05f4679418b84d6186c31a864510b63f140c585e90f82325c14e418b84d6186c31a864510b23f040fe800d067a062c17884391f7a16ac1a687ad09d209d42768758869b1d9451442f18c6a0a7483a837517410a761ba8a44851f18d43e09075139a2ad20c5c61b001a12442b6828f02c6064c0c590bd01d61554283802d01420482147c7550ba509ae006826b0c3618d432288591f8210c432a80eb0406058c2eb82778ada4a62135c61b086200342b686e71d6d07062f285e9143d05f620a86e0822b05f4425400d8c360cf4006837104d604542eb81c10af2058c2e794291d6d045619e8439001a045422a426b801a41da0bec9ad051d0456323885b1f8a1004679400d8c360cf400685d710aa0454371945b02fa16ac135816306e20702135d05d25ea1e0c13a8547084505f62bc8755250217344d6854504e9045619e8371001a15e442a85d70c360cf408a87830ba2058c0be81c18bca17a450f845b14c105f62eb833d10aa04543c185790b9a15141e28762822b15e421c92810d8e04542e2411b8c760bdc17a8dd8822b10e43c687510e9a4a048a5842301f203fc2a3811525ea002408d82a91bee198a08dd04d0d4a168a006c33d001a09ac37181c10f06000408d829d1d5a325c1eb817c8237106c0f08277053a18bc86c9053234643342a786310235070620d843925021e3464b81c084d70cf420d81e104d60bc431790d920a643340e2854f26c50bc6135829d8a821ed2135c33d08721e3419e83011f7a106c0e0c1e10c5e50d486c87b5274a508c430400d867a0dc4135800d0dc615e4323833d03820a742d5885b1f8a186c13a8e6b06a60d3417882f30ca90d3642d8fc510b23f043b287c0853b1e0c371864710b63f1430d827710fa1b1413a8e6b06a60bc41798cd884ef10e443341c184d61e0c00686e30af2191c42d8fc50c360cf42a485450fee1b1414e886b0326062c43e81c1069a0d4c20c80af04ee24fc7748118853b058c2e686e30c8e216c7e2861b21ea43f414e81c100560d4e4e68a7c853b191c42e87cd10b63f1442c8fc10c361f04354876501120e9c1cb81ba84d70cf400692810b561b8c323885b1f8a10e430d829d06a60f5c1358797089e10648f24353a02628ac575949716a10a761a9800d0dc6186c19e92810b5615e414e85c508462204089811501fe151c2a183050c2e163425e8af11462525c5ab4353867a003494085ab0dc6191c42d8fc510b23f043e0887d0eca0a7620b85790872113c13a802b0d86424408a870b209a0d4c1a893790b49003619e8371067a099c2bc864710ba1e9442d8fc50c3616a4006855b10fa3aac35687830d9607041a6879b072e0f1427d8c8b00023a7405e86b3023e048c2c3829d1cad1b862078a828d970cf4006864710b63f142ad887d0d5a1c3c2a886cb078a372417987f28d970cf4006864710b63f142ad887d1d561ab438b85c30aa21e0c38784391b92113c17983ed071e1fca356c43925024d9c42b85c59d620bd4735455ba2960cf228bc231015e49d4356825e801b0cf42bc864710ba1e943e6885b0872186c439870b1106452c00687830a921b840e08163069a1064227839709f602f408c8087053a06ec91989fc89f71f443748c1515061b443a08774869b0c5457d8a7f04262852006c33d2296220c2bc88730e16191c42e87a508724a043c687490b8a1b2c1cb834d09f6044c08a85431322521430b858d0ee61c8c74a8e73001a34fa27dc3970f1a1d24323885d0f4a216c41e861b26f2156c21184fb21ae215c08c801f002602f40b0851708da47d42d2434d8f1a1d24323885b1f8a2254089811501fe150c18286170b1a0c541a68a371fee28021a6c64710ba1e9439a834d09791cd65be873515551b2e21c92810d96400c21c88948d97045436548958f1a108c86b885728fa0462449c9cd1401220e323885b1f8a10e47de887c90e7191c42d8fc510e6452c43e88810f063bfa440ce6d05ea3af243ec61b139a1baa439c26528be1514940486b88721d5494088678ece0efc91b88638e2e47fa410d2810f1a3e3441082f513223c72430c50724b921562f485e51495070621881c090970bcc73548398da20bdc39748338bd2285a410cf8d05ee37aa31dcf2105e637b2277c56d1d6d06962b18b2e8037069400d433d867a2084277884b067a208497e883b0c72) (ReplayFast.packedGroup 6 0x116c30d85dd0c66190c42d8fc5051e185c0b4800d033221743e686390c760a341d485610c610a3630b819906a60e9414681bb0aba09cc9108e288c7706641cb83cb03760d4c70c80870ede17fc2b692208c6306ec7198e31010e239c673428d874a06ec7198e31051a239c71a4617939a2a1222dc371001a116c2e9c3a715190a3e30d85dd0c66190c42d8fc510b23f0423d828e82fb2a3458e890302f9116e31a845a86c718e41098363060632741b7879086c7084c64b85d3042600342f0861b0bba18cc321885b1f8a107431c83951a0e057c15c814b8656052c1b18c470e861d1411545139f8a1f448c743958c36273430b415f84620e520a5c15f029606f42894395883a341c15c843f0656078c91f823d047603cc0de90bb072a082a30bcab708f62a1a2f0c3a715b1174e95282128b1b273455e4213a63250d41094347962e11ec5d142898c3618cc2ee864310b63f14a014213801a0a2410982890bba186c319864310b63f141b889cd0f75084e1b88ad917aa17a42b0821285130a241a3835b8c3618cc2ee864310b63f140be43478c3618cc2ee864308f6216c7e2887c85130d6c42d87d11f8a0a2458e858315190a2631a861b05120d1a0acc0db078208c47f7865f0572056404c8259261d161e214814e8aef2dd48198abc8ab73f2c0f6453b97661ef455e45159f8a1024a2a877f02fe1cec3798397183651dc54b44fb8aee474a277c6f3114513a6595864b17d1066e9d9819a88b7186c27481650ac2116a274c28915a1060607f8180897b4c8c9a68b8088f710c48334455864228fa1b6c5630c8d0706213842b164506b6215836c834b0af461440cf8c3a525c5f3401b880e187c31a842b035a190c0bf801b050902162b18bf880f310142038aac801b003431c8c4900f20214067800d09d2210a042c0cf00f2115451f800d041e288431a94b080f3003410780cf001a11ec03c808516061c6c25e81a4810b0034067847b00f210d42358105010a1574090830f22ee4582042c6352932021442c8fc12962070223dc00d020a033c277871b207612f458181a5834a11ea277c00d020a17a4067861d0c6a190c42d8fc5292e00349fc8acf20763f945c444d5866e31fa042c61d0109070658190751711064e5e68583159d06465458cb9163500c60188aac819f003410780ce82531024a5a40cf832604a40678a1d001a4c6450a840503824fe48b0871b097a286c3a48a1f084e0e8c0c842ed8152048a067c1290326003422a8a150df6158421a8e15063e284c7de82ed0186033c4fe42ed911e0704176447b9c2a223c42084fa8303026c0904129832604a42b0845503010da651d831f145d060630d86350c8a216c7e287b70fbd04a62b0863508aa003430d864510b63f141b48181025106fe0df8a3886d313544494193801a13bc0c98514838313a40e0419390ca206c42c880303260604277800d020a4c648b0874906d20c3c1d093d104920f7ca24436986422bf20c9c19309de11ec2f4836910b63f1499187b889df186c31a853b10b63f1430d87b70326060423d86350c36216442d84ef1f823f1485a907501b6208a277c85910b63f047e2907520262f220d9c321154d06b620381b30cf24e6c3e781ad1d0106ce7d984070cf206cc9cd447b8326003422a818108f613bc28a4519864229fa28ac56109f7041438d864710320702277c85b10ca1f4440d91bd064229fc0118afc88f7186c31a847b18d113a638d84bc88f718d430d885910b621947e087d1103617a483a87d5004e0c842f08aa686b71584a4c425b86422a92056c2b70e0d011602280ac83270d6c0c0800d025310d42358c97025106069fc800c8253033c1eb40858c6a10d423583970af218bc24b91a304b6064c07e8133030212642eb80850c86021c83440cf886a11ac0f085790c5e125c30b933901fa32f42a0830a80f3106c0f082b701b611ec1a7867d00f21a9ca598129046603f406744bd820a206224bc41b293e43640e2447b81b609e222ad319001911060b2842f0f8d0e9e2f4856128190dbe1df8fba86b7003498c85e906b60da62b0864686b7216442d8fc11f8a4c8c9a689cd14fe2a9431a9075254a2a9a1a6c6f705a90cf62b0907285e34acc80942ed8c362104408851885af05941d48df083f7104c37e8c6701861f3c3e98d5710161fe416b411582c6446a077c09f055101e620d80db0cfa4b74a59403199722dfa006c61d001a0cf41b88031162218d452685e9292e190c5d8885b1f8a38549a68b73174e10643b3886b077e0bb412c82312516145a018c61d0062003419e8371144201e4077822102c643d408a8b1b092215b42bc85ef053a173407c80070e9a1d440fd874504563ebc04941fb8bde15e4a3a85a306d211ec0fd4115a0263f8408a40ef86e210e4110816301de1f2c08a8b1b1f7a21aa08ac5e9076a4f5c0dc835b151503be7e2934d254a2c6a03cc00d067a0dc451085e9165e0694368949910b621747e287cd0f4a4d3470a8b1b160601e49528b23075206e40dd87750266022439d8af3079636d203cc3711442058c1768b2307521dcc3a483bd22161fdc1b74031867a0dc400686350862045421c80310bae179453884910af208842e681630eaa1d343a8820321ea1f6c7e2934d1c2a296403c8a3e806318d4321885b1f8a1f44a2380ef01da))) (q (q (ReplayFast.packedGroup 6 0xc6451780cf14da18dc0608204819f15bc940870f0e5e1b343688a690be6033a05fca6b0dee2734442903314764c64524856f08623f0492a80bd14be340c53680bf0abe29a42f9849101f602a408e926d09ee03ac34c81ff02c646241ae939281f7292418c8a2e817f27344428fc114be15bc218888d0f4e222c40086f724aa02f48198a3b082a22f418c8a2f01f602fc060c0eb107252fc08e40bfa4aa02fc060820503fe181c0b5816f13be118c3f0929a81f7297c72b823114aa171c1948b3c819f02a4a02403394d64c0451d9323110a4bf450e803314be033c146836880673f049808a3b1a0629b401980cf862a2922019c62b0e3645842b78365020a26c2018ca51260228d2005c00b192e015a005c00b02fa003407d8031019e0ea40b4861d030e219440d885d0f4a1f3442d8fc510b2211440185dd0c6606e40dd8033109a06343a58ad713aa16eca1e8377185e1cf439f814a819f05f4005861d01f6003402b8031019e061c42d8fc50fa217743198be7159e50641dd882b108e16c40808b88819f177431980cf081207040a740318c722fcc5718bff082a37cc01883a9084e205c2228ff30f861e9414587490e4e50f207dc3710c3a00340be800b01f6061c42e87a50f9a216c7e287d110b2211440185dd0c6603c4087949712622a2c20a938d0efa30bc3a583a902721cf439f83770b7650f40dd814b8d6e01bc258827b011e1ebc37a845e821f18740c3885b1f8a1f445918acf185e11ec60a86f3176202f480a82d3171103ee5f985e9292e03ea07ac74b10f1015e97e805681e305a40b38b22819f033c594405781e2002c006819902fa18e407a86330bba015c0b381910296043a0c8c63302bf10ac416414b8c5e125c64f91a300b6386438481330b2a17fc70e8e13093a026c47e8d27295a30c418f8b8881e3002c0be800d0c3a03c42ee818710b61f440c89497032503c65f98ae3166a03c45ef410f8b2e2f4a005c10f0166002a087c00b192e00340be800b01ea18740c3885b1f8a015c83383dd0efe165ca1a88fc81eb2cd419a8bde80af165c58d403197fe006c59a400b82fa003430e800b00ae061c42c885b1f823f140188ad728f22a2c0f180f51c2a0c6c5568303157500c630e800d02fa002c02b8187029600c442e87a510b63f1431c8c2f021e057c1dd8791183a1d24394943c82bf38545c7410f8656057c20e851280631874006817d0016015c0c3885b0fa232e47e28bd3283210240a58633029e10a42d8826b021e00c20a5c61d001a05f40058057082a18e4624818710b23f04319814b165220ec0a7414ba8f211ec5dc40578c722ffc571801b166a4f5c5ef81e317fe0c845cd815f00ae0ae420e814a80170dc430e800d02fa002c1058271151611ec1b78aba84e30cac1df841728de061a105c61d001a05f4005818710b63f143e8819120ce11ec1ee826b041607b405e8e150efe0de4018420b82fa03d2005cae301f618d46308bdf082e0efc195800a837b10bc3a58c4281f70dc459a40f58b2e2b12078c635088102ce07d887b01ea03c42c980b307da03540e281bd23e5061e319903682fb4bf40c3817d04e2186c2ee86330c8621647e0947910b63f1422386390f2239fc18d820a84e305f4223800d0c721e4473f834684270c8457c420b992e1bba0cdc56106a6003a0c3c18702fa102430d800d0416084c13886330bba190c42d8fc50b0e083c0cd4271888e18e42388c491579084e1098fe710b63f1430d87b68427111c31c8409042631242bb4213877610a422487c50f85082e204861b041609c431985dd0c86216442d8fc11f8a51e41094271951a18d4418420b8416111c31c801b04e23f9c42d87d118ce312457c4271803640cc582420b8812186c214820b08e218cc0a7420b8852006c1898b050c6620b20cdd32315450636213848b295d040622281e30201061e0be8187025318cc0944187801a05f41ad81030416111498c819b083a111c31c828b051e0c8c138853b169a06340c383830a2d09c62148270851f186c147435ba6320d1e30d845d04e20a3e40a82899f8a1eda138c4091a09066e18d858d1752223c3d48583157905f697e817d033609c464b861b0bba18cc321885b1f8a0a241d382128513186c83383dd0c6652d2138c17d0336003464b82710ba505f697e828f033605f41ad86391892186c1448346851f066c0be835b001a2e44147831f16ba0a3418a8bba851b0414146435b84360034384835b0bba18e42b086f71d5e3aec2b685fe86b7106c1ad90c70e3604141859339092d0d6e006835b0c6a2c1418a8b1286b717a430d864310b63f1425e417da5fa05f21a9c6fb25a10a36129830e82fb066c30d800d02fa18cc1ad906707ba52d20bec17d04e318d4635885b1f8a27342704213a64629fa0cdc2131cf20d8c109828d06a611140f1800d04e2040615b81010336082a138c353239a00342f4861b0c721e4460e907b278244a436080930e06040c39887370416058c2f086330c86216c42e87cd04e208c460d8d47072e3f6a138c41d07b20e541af86af04e10e563f88a9886a7003498c861b051e18cc2ee864310b63f141ca428f8c361584274428d992e0dc498c800d0332186c22d85dd0c66190c42e87cd10b63f1421c841d051e185c0b4828d08a20e5c1e581bb0f0e0d4c1398e2c851b) (ReplayFast.packedGroup 6 0x4a45d4861d18fe1354833885b16d60f747e2877f0de650da094c01b148a015c97e8b0909aa2dac080c0df290a1b5a011c61d0f4638545b7401ba5fa006c0118a170c6a325c0808a4d18d6216c7e287c08203280c080885506d61252080ca030c3e4bf450b86350036105c321885b0202291c19583bf18a5040630f92fd142e18d4321885b0fa222ac217828519b205ac0b784648047002c08085e92036187463f949710b6008c9528fc52036110455a402398fe216c2f4861d292e105c011832b077e314c29d41018bd2406c540810115f2037ca4284390252311428941298bd2406c540810115f2037ca42841710b61234919937d286d040637c8fe524aa223c2b484ff017a210483c86470ac62c3a011c4d516d9006e97e801b001a14540058a4f0252293200dc6390f22006c16180df020233ec6df815f142e22ac50186350856187446b8fb1040a019405880b9102a216c0118c5b148e41dc245415f86a218d40af4351993a0eec74483510c66144e36b8b1286a320b4213832316160f0457441018036037c20e86390f222c3452485e90c3a31fca4b885b175a3f141958cfb156e3f446298513185e1cec1e083510de62d2497886d308f2507200dcf610a6e084c080801b0a7713545514537961a292426a8b6e8a374d145d14515949205f45dc418f89fe063a23fc47f0b490df631687d11f8a4e3460a8fd1185e04cc05e873b0de614e4308837c89ef05a43a585b689d308e478344e1982a30bc05e851a86fb18b41be85a48997158ca5844bd8bb6482a110cf6f15a908362b2820d044112c6a1a8a36892b17a42ed8a4e8917122c2b884b1092a293a258c5dd0bce2f02245c5d70916293c14b84958bb2292a245c5d70bba179c14b8bc08903027c09144738cfe024a104c2090a2911c6099919488c7175c3ba445f8be21daa22ec329085a50548ef440b8e821dc443a8877108a3f147ee42cd8652102c40a82cd0ffe1ce2085d35b02a2042a184c2bf06110b36409881510163f1416641c9813a0724239445ba86e15ec2dc445589fe18b482c90dd20fd056e23c90790a0214f49de815a82bb30bc60a862d02b911166178c150de648e2220d2f9286d067e00b8013033d0dbe1b78b06886f028404d802c85d7035c870427784ee0baa0b0c01302c10fe635e855887eb029c9c440038006488a164c1d1014a42c2163c331028a47ca162c2c705920b146d88e830a5e3942189c31d06262d3a1d3d0ef23ca0462169c0a705a50e961df832b1dce1b748a286bb11390e7e2b88ee086b702a41ad43958302125a1c1c0a51fa50de62b48123037203621bbc5710bfa46621b7c22515ed0da62ef843686cb03e407f802d01b2120429b4353820a0d4a10cc3af04310d4e38d84ca865f4bf458f417582ea02741a9430d87f20cbc1864363818a074a1aec0ff0059042e08581d086b715b409041b5820a05ee2b688ae82eb30cc88683f502ea05ec0da80af26210d4e886810302ea05ec1a3c0af02310bae5de831916bd0b4e2fe81da8147094c9cc88510792028a15cc0970059028e07e80f7014600b20c0c56d03010a3e21f9057246e218c3c6427b87923142068c21d01a109e611883cf0e2909de191831b169d09c615c931084d717c4897425f8bee09da086c3a3021908661dc8b54842f085c10c880a841710542098a0083e3103c20a8a0483c702bc8f881228383157c0dfc6d10e5d06ee18d881c837303fc9b1419380e2155a0c8c4151b8d06361188fef04be538c32f4147883e33a40a381c52199053e157814b886a0414845413981fa1c6c2b68494821f1c9476340fb9aea13146b840c189f21af427840318062030453c80fb0e12290c37b903314224c8c4458801110a10e4649841b0826113c18a831f072e29445198301041e40e45338a2514ba0ca4217874107ce202a07dd435018229e40188a1101f60dc451240fb882a1bdc92a80bd139a222c400802f01f6294421c888503ba10c408783191465043e20c844f072e3ef41e28a5d14ce1d04194834525c2202a07dc4390832113c1cb82b7069e09e4171832728222972060c031125e1c24060878f19de28fa060c031125e1c243c790f2817f1a4c1fc869c806706642b54031806600c418d8c4914a100c60198031017e03049fb8a20818311549808a0d0c4a3a9452c80c11069033e09284648183107443781f1102a0e5ca3040bf817e4bf451040bf88aa4c04506862514c61024a578ea5102a1fc452c4031806600c405f80c101f6033a080c321146903ee10783211429030698c831b27ee285a05fc0bf0182033e190831b146903061908323051a289a05fd301263210ac310840919e6223c448831b06461ea440d8a03145207ac2248ea502660e5c8358a44806300cc310840919e6223c44887a910360c6c01880bf295e291a05fc20f14364f44190839f21ca2854509841d04624c0494a926713f900c6448881b0636223c3d4840906420c8ca308397017e291c51a8031145216bc50186ed148a07ac05e823102661c5205fc891103606fc20488911036518444787a926020adc1d18293140e156c516403394de00cc50480bf25fa287205fca6b139a22343d388851f821bdc92a80bd206628ec98c8a49086215bc05f80c10abe29a418c8a2f01520474075820503fe18dc0b18a6d0eaa0baa060c56f0862)) (q (ReplayFast.packedGroup 6 0x18cc42c885b1f82080c0b18dcb065a314c50694b504160c644ff82590a2d06ee08a861d11ca006c08a8089030e0a4497e815d08620efc20b86330406405c0b180eb1b960b04195856906ae43b407984e9135905760ae81ba8523061c08a801b25fa0d9430e81bb0862325c14881711ca906ee3198a21296a10540dd4365830e022408a801b25fa406c0ae8431052206f668181711f82216497194890c0618f40de42919172281c2ed861d03ad057680d861d13fa522442d87d11f8a057212fc62d09fe0d920c3c1150112006c97e81870c3a11ea0c3c61d030e097c195841710b60efc629800b1f8a0a440058cfb0656105c42d83bf18a610e47de831914f90a467b0810684bf097c0058cfb0c3a061c42e87a510b63f1442c88030bba037c18c836b150a0a44576436b885a0ea43a587050ee60f7c394877e85ab15a41be425f8c3a061c42e87a510b63f142ee8c9704be2bf453f83a90e964fa4617425f8c3a0cdc0c3423f8ea61d3c23941bb992e27f2044c11500364bf40dd8089063618cc50e88bd192e282405c84150bae1764a5a8a69069629aa044c31b0bba002c11f861d08f6061c543885b10be10543e88fc5106e07ac0f6877f0efa04cc05e86f30e7633ac9788aef08da11e4593856301121b54264423f9f6e002a0ddc11500364bf40dd861d08f6057a0beca3b296215847b08a6a822b006c97e80e504be045487c823f0c6a0dac285817d0ac21bdc16a8c97141d0dae11f82110c3a037c218836b07ca3364075932c86d7406c50784ff0ad217a466c8285292e03ac0b18ad10aae0b043c18340822b006c072825f022a43e4285817d062a290208ad2fd0036039412f823f06d6045418a8b9a822b406c1e684310c6a0c544bd8aaf0172175c08a85e5172d0dae97e801b01ca097c11f821106d60f744bd8a410172175c2f38569052e2e5a1eec3e508620f721f2c5d7069632b21eec61f0c6a190c66c885b01d60ee63e8947f017a13fc2b484550aad0dae80d8315155d08fe1b58b3521f208fa1bbd3070ed90dae80d8315160a037c546829106322bd21a8c121023e025c06c425f81ca43e412f434d8ada1cca15cc09d05710c762b18eaa849716ac125429d845e0762148c3cb0319097e00682518ad213fc31683e504a21b5c2d9846d01fe0364847423f82fa288a108c00b14ed08262f2816d17f1075e20a863519b20a143219023019d06462f2816d1601062e052837882d7002c51141079c2a29fa072c01b192e05ac072831b0c6a276456c8415296a2ffc2b480b90bae0a5c25e40b98c3e10c431a828519b2190c03280ed10b63f1405c40e5803605ac64b831b0c721e4431a80e50bae041c9f9800d0bca05b4042834d17f105b62bc84910ada029c278847d0f2a141c07c8554820f175c2f485e514122b542bc84910ada029c278829d08fa03e43ca40e58c721e4400d84310c6a05b430f828519b2190c03280eb01da216c0728107001903962b480e50316158c75b418b9f8a273c05ccfe5017105b631c8791086218d430e828519b2190c0b180eb10b2217c7e087a7043e2b2c6fd8a0904be2b542b1816d15ae1bdc41c416d8ad23ada042c561010905ae97e801b02d60c6c595416ba5fa006c64b831b0c721e44543841502d605b42eb85e502ae15e459380a7206a2ca42b086f7296a181c83189de82db1054063823f165105ae9f9800c82bf0c6c406401ba5fa008c58489870036062c161816b0832475c5d0816d1566075c5d381911752176c0af41d7804605b4559841525fa2654584416d831640fc00d416b80464bf45848635130e006c0d08ba30856187420480b71f823ec4102806502d62ea42ed94891a0605b40bf885b17420e5c1dc87d1168a1194052810b156505ae0328409130e06849f38ba1295e0e8c0b5881505221f4439d8465205e2aca0c5c02316d6062c559861f20662e9c0c88ba929123fd442d41918c5a187c97e8023161218d400d836b0be215e45d281910bca426a0c5c0230036146c00d802316d64bf458486350856101405b8fc1040a4d849ad80eb174e02f40c5855d063a4fec5a24075814e01d20b7c55d023d045665b80a7026604540ec415f885e18d430e8643050a336442d816f0fa202e40588c14825319ec61f40d38c3a38542b192e48047006c87c8022819f019406781ea80474bf400d8c3b06a218d430e80230bae176c2f28129083a057c215840911ae080c10294b502c603ac0ab832d04120f0c8e7821103ae08ec5df809701a508260d0837704122af41a58bc086ef01942048abb1762265ca57816b102a1f4423242098af2055c3439159175e1cec32b415f82be2adc5db841506d652d45dc41298c6a04a42048321296a2dd45b8868716e504a6094815f0d0e2eda011c6350c3a190c42d88650fa23f1440d8023083a0ddc215840928aa0c8ca57820886ef18e43c8861d156e10540f681eb139a30bc7e880bd02662ee4379873b04f20ddc26c8b48804718d430e864310b63f1470a87d100462a8c4ac840926ae009c0f68065016202e21a8cb0d18762a041a885db0bca2c4c587847506d62c2c58883a3084e1f9a1a8cc3b15020c8457c841d06a22c2c195847507862c4c629946a86a30e8c2138cd710561bdc3198b11018e2c4a0afc5db177504a65dc8ab700af003c5b7401b8036291402b92fd1612) (q (ReplayFast.packedGroup 6 0x3f42de4085819e4bf401c8057016e187404284d30c8502de30e8b2917a618d426840858c6618d4595405780ae0c840018edd019e10242158635016e3f040a890e91f62058c0428b81037a176c5bc882f01860e5c0e280970215015e190803925fa2c0c30d80cf15f6015c58280ed0e82413c580850d0266029c2fb8ff915f903f60a88cc1010a43a423e80c90b3503b697e8321019e2bec00180391606186c31c85e51b6e1d24a0f828a80af0c8497e80391606186c0678afb0c72176c07a8db700ae2bf2058cb030e121bdc2b08274810b05442f8857903ee43a40ea81d307da032404b81c880af1d2421f828a80734d84001c00325fa03b407e80b1020a066c31a80eb00ae10c430f8cd90bae195404285610071015e02b8bb8826f15a412f41298bfa076207ec0ed01fa2b5c2b092fd150e186c00180eb020a2adc218865481fb4bf40768a87000615a412f80c70186080a008c0a507924e6412980fd0cd61c6400840ed800603ac07681050c6a10ac1028fc110264fb4092c31b003503b600192fd020a057a061c177058d02c600180278ad218b40eb40118ea60b6a001c0030162009c008812901862e3c31a80cf0249030e31a800f062a2ee201cc16d026d000e00180110ad2094489b80c30979000e28580b1004e0044094813d0c6a187c321885b0fa2033c4b48b7b16de147ca4384310072336414280ed000504f601386350252187c32183b910b504a6058801115520c5455b40c3814e11e42fe818f202200f2058c0c30162009c31a8011019e0d4c09485d70c6a003c2ed820917fd04de2ed8bfe81870d4c05880270c6a004406780c302532e3c092c37516f5030e30f8635066e190a058c0cf00222b0455480270c6a0d4c56b8c6b10b2200c18f8a99051a0c3c8b08acb04921d242178329073a0dca032cfd510120b22013c01125fa2a1c57f861f004e0194594850f018501961289442804f4bf40088a870c3e2bfc0dd862d0ad2094489b8b2b0e1e311442d885f0fa21e9ca3f80bd1ede429459386f30ac606fa008c0110162009c2eb8125064204a42ed85e500ca0c6c5b841298bae176c2f2834b04a22e5a092c635019e0c84552812518d62ab41288128802302c401381a106a604dc30f832100220c8421586350bae176c2f28065172a16b46354065814e05b42b68b9b0c3e18d4635806510b5004631a80cf16fe1584635944d10b2216c7e087d100223ec209bc635019e0c845568aa5024a31aa094c5db155d02c697e80b102bd047618d8a808163009c97e8353016209ec19092fd1606175c08e81911609047697e86330bb231ac580885b014e15b4032c7d128d20472013c0270c3a019431a864310ca206c42d87d108560a149ab81a106424fb40084065a5fa0194058c61f0c362a2a032d2fd06422c0c2b086470512216a013c353027e142c013861f0569009e31a81a126ae009c321806510b61f44190801102fe3ecc7bc831b027a04dc0588959025104fe1a992fd02bd049642c88651f82206c7d885af064606ca008c065019e096c4b08fb31ef200e4092813f016200420cdcaff062a2c32061caff1652030c0cd41b382c606ca0afc15f042506ee5438aff03762ca2153c353162509ee97e851882ff10ac31a8403050a05fc0b18399075606ce15a82a704f606ca164c39d0e960da215ec2d11e6903d62ed839d01e90ad618d87be8567055c1694291820a04620ebc25f02fb07942be9156819f0a44067833903ae187408a83372911033e19c81d725fa033c30e8115004629fca44885b1f8a30bc0be86890e761cf4159831b15fd0ace067833903ae4bf408a948910b63f1461786f3082a1f440f680bd0046217c41b85db03ba245401d81570c66105c1e68dc106be2bf419383fb085a0fa415982b5139a2c0c31690c125e22c0423685630da2131c243846122ae13f427d40cf8672075c08a85db019d0a4661d803a819f187401d8c3b0672075c08a86330c86216c7e287d1004610c4142885905223854218833900760684067831b1551033e20a80ce85230ce40eb81150bb6187419c803b079a105c0eb80230862055c142816305920fcc227423794fe4d1457f41a5910a223c7e087a90349085e3e880ce84072b2c0de8ad8834b080c067cfc103be081410b80ce81ef0f3c195825327324c7c11b802d01ee06920ebc03b267a1a020ddc5611b41061e31a864310b6077c20a89ed03ad05f67e8948114fd00ee01d8339263202220b5c4431fbe107406f816b290a0d3a0b5c41d056e037c05d81bb05d21a44186802c819b10dc2bf403b830e0dac005861d019a18cca44885b1f8a00ec0b5817d06421edc51f403b86d6002c30e8187019a522442d8fc50e1218e414886f7007605ae1b5800b0c3a061c066948910b63f140b588591f82340c9528a63264628e20b5ca2126462852066c00b001a05ac53b8a410c6a257a060c0c109f21b7434b8695233102ee15e80f70a06033405d40fd8ae210dc090812301fa0362186c0fd06190dae19c835301110d9637c9254858300bc36b42158716085207dcd7501f613143ce864e852328fc7f28a0c84b31e646d241af9bfe06bc6a1420b8b1e024a0f5c4110c3e07aa0ddc2b7083a4a320c3c339041e02220aec5db0171022614881870112045400d92fd192e057430e81bb291210c41df832b082e) (ReplayFast.packedGroup 6 0x10e420c844f2062523c31a80750c3e031c2188ff7110a223c7e087a91082081428f864501d602f40b740c781ea2d2c3a085f10af21b1c369802b1d921164848405780ae006c09289cf17a202e42ed80e480af18d420680571dba52d40638bf8829b085c40a40579dba165c5fd40298046000c014843920624bf4587831915e100a6011802925fa006c18d8b268053008c97e8b27025a2c3a011c0032632008c03a861f034217940148057029a006a02bc0750046015c014c003087240c47ff802925fa006c0a0c31915d500a600184190872113c1cb85e500ea1b4495b402380ea187c0d085e502820ce407280230052216c3e88145029b10c40c3414580064bf403a831b182a055c05e82790fe905062f2807525fa05040a2814d0036269c05c414d80ea015e30f85e50c6a015a0a0c5e506da216c7e281411fee2c5a0a0c1410249051630f86350c86219440d840727360ebc0924141a00a216a07acbc101ea2eba096c429023b4fb47ec934c822b1544a3840e18bfa0d8a03ac1150006106403a897301b607cc07080fd82320504007835c80eb04740018115291e01d455a8319152e10e4818407580ea04b408a8003028a1d049a680f50dee222c44687a50f4e0c6421c9031153e03f454d80a70bee0d320a2c12d073a0ca403a861b0a160ce408e8003022a523c20c86eb081e1d0407a86f7110a222c4468abd0d1a1e943d38c6d01fa088c21c8a81157240c40ef842f014e2a4c2d5880b121e0abc2884075825a000c08a948f028a2b3c06f8741269a01d44458acd0f4a17940a68a97014a04fa0a2c145025a000c08a8419065210b421c9031081e1d049a680f5110a222c400932904460c6454e815101be077c9e582e282a329f46368a9e828b04b408e8003022a523c55a8abb0e824d341ce80df111601d43d2946524de2ae209fc569261904b608e8003022a006c21c90311ffe0c6454a411d80060454a47812c822b000c81f8003022a4bf45438635027e1874207837515ae04741288ad8823b037c08e864309de50da09fc11525fa2a1c31a80031582107409f8ad718d6216442d8fc11f8a1bdc84a873b263200f468192eb159504fe560800301be05ac00d803d086218742b4811d19b20a14075816302e20d5c56583c3087e08fc91b411d8bb2088208ac13f1dba045497e811c827f0454092413d87ea06040574115a632000a076c5e309ed035621d917a81a3105c1d240cb801a0842060c66901a102de316817c8163106c863408980362eaa042c339011100f619c811480470ce4011400f819609c2005c1a10015000e0588635001e000c9a280cf018202142fe800f007a033c5bf859702da2e6a058c085001e00f497e80b0810b003c00192fd268a00f40428635016e033c060cc6b10b63f144e68375154902de0078003268a00f405b80cf155a2dfc06a8b94810b2c040678afb14fe2c0c4e686f7111622343d287a70bca1d0404240b78c3e186c556403d8006003c06780b7018e00f45be8597172d00f606780c7018218d401e861f001e158c322885b1f8a03b47fb8b8081db00f430f80c10c6a158c322885b1f8a1f442b48c8b0c5a03b48ab843d09c103b62ec831c81834bf400780cf15f6031c2cb8b04807b003c0019345088e4bf40678237154a18d430e8597269a2abc44788410c8617941068aaa801f003c01e86f924aa02f41fa403d8006003c05b80a70c3a17f401e8635268a3854447884102da15b488e80c10ac20c5455d40c18c7e176c18a8abc816f029c2fe85710182056c1e880b7073d03062b88479018103562f280578f463fda007c003007a18d400783d1014a015c30f80d50aba048c09080bd01d651fc3e787d11f82216c100864302c648a206ac61f0c6a191442d87d103d651fc09980bd03a21eac08c40578006003c21c83d1089e100401e8635268a033c09f8ac3296252d42cb878104a22b7a00cd00b210e0ef2007c6e3007a015c30f86350342033c007813f01aa006470a888f1082190c09e82250da6396a00cc0cf18de090487792a32572006407692f10bae2efc4f080b881ab104430f863517b238541a980d5034904fe01e86350995015e01e863500064d1418f946300ad04f65b080c72875041e061813c807b000c97e80cf020e029c2fe814507a219240ec8155007a04fc152403d98de091c36c803c828b17f49a2831f14fa40cc1a58af2820f000c21c934525fa05441e880a5089e18741f78145055a0a9435f86db0d321a546d790cb020e216c0af81db03b208bc09081770b320d94544417780fe126c82385c927ce09920afc5d70be2190c32386330ac62cc2083c61d0fa23f14a3f8106828b000c0a880a507a2033c0a281db02aa0d64123869b0dc9051697e80cf0be2051458c8597166105162eb814482a34bf40a885e50289054618f8af0828b158c19b8646827f05540a2807f005a03e41ad413d84be0d4207ec5e5010903b608283a6807300e486340d58862006a069c29d03b502de053829d196d00e61f78038810b1b442b1876d0b4e1cba02bc0d3153500e608292ca8007015c04280030072176c2f28b9101fa2e3201cc057019e02145bd934d111e210497e8aff0c6a00e45c7861b0c85021602b8039000618e404280b70e121e4437d8ed4816f176c2f28bff01fa2fe2042c0030072054487480d5010a))))) (q (q (q (ReplayFast.packedGroup 6 0x54202cc1c30b3605e40c180af02a6061402c82e70d561a7c13590430d260cd420c83d282a71074175823b255a054a19bc6e3053a3b320a1c143001e17c40e983370932031219bc5f125e90cd6a6c82a8865f12642a38346863b1d6c1f682e4828702dc00780a7012e027405282b922a6073c0a1858126921d6c1f683138f3e14a2186c5f100790b6e083831902a10b2606f948508b502de06f85690246003c05b82b8858f022408e825b0c46097a001c00323c109de0018276856b000c18942a780060dba018c00300610a7600194d2852f000c5fb428b80065082144c00323490a1e00193f4850b000c8fb427b800647a213cc003228d09d60018a2484e3000c521426380062dda12fc0031629096e0018a508493000c5da424180062b4a11fc003179d08de0018bf4846b000c5f8422f80062faa112c003173d08860018c088433000c57342178006302a109c003180508460018b32841b000c547420980062cda102c0031649080e0018b1e8403000c59641fb800629ba0fbc003180107c60018bfc83d7000c5c141d780062f820eac00314b907260018be2837f000c5eb41bd800629ea0ddc00314cd06d60018a108367000c53a41af80062e2a0d2c003160d066e0018b9c832f000c5c94191800628ca0c7c00316d1061e0018b5482ff000c5a7417d80062d0a0bbc00315ed05c60018b5a82df000c5af416d80062ac20b5c00315b5057e0018ae082bb000c572415b80062b220abc003154105560018b6682a3000c5b2414d80062f120a0c003157d04960018bc6823b000c5de410d8006301a084c00317b9041e0018bc281eb000c5cc40e780061e3c56940e5835e3a22071c6951fc5035e34d8c2281ab19ac37140cf80ee126a065c54d0b7d028e001800d15b6032c0678b93177a2cb40ee8c0317ae03545f593f501450356001800d177a2b6c06580cf17260ac4596843103ba2f5c0fd8c010ad2041a067c003165a2f5c60180cf17d63f548028804819f000c6018003087e2f5c3a0828b0e923fdc44587a5018604f45fe85df09c5032e006820f00062ef40ba800327ee2fac5eb8adb081a07745c982b101cd02e635c80d4801b0c8400640a38e9605c422e400d800602e41d7800d25d22b9c7fb92fd11222ce440d90988023029c371400d81724ba497e8003075e00347fb889110360c6c84c8b0726322c52006c00315622a3c0068003002215b4570401180060194569831b06462afc0518aa0801b000c0068ae1014e000c1d78121024603ac06b880715a6030c18d8109157d00360018741075e100c032800d15a621dc7e2940320261dec18d832315ca18643798abf1542037c8ba8010817302e400192e917c502e600192e915920cbc0018b83034218dc086831b179e0224051803b085618942039099109e0534409408588861c6c084937280af000c1438b648077000c10c8bd707662d7a011c6212615006e0018089178a2ed431080e2801b177c937400b8df21bdc5c74005846a000e065800500060492002c00300364bf405c86390046021458b8a550bd2187423d949717aa087c5e44003800602e431c837b0e92489c00183350b2e00140f0800b01721b5c02b82a6800b000c00580b90c72165c9eb833506f61d24002811d084a0a2a002cad9291a2a1a001c023001a165c001803b01be103c30e80b90c721d049a68ea5023a0ebc286888b084a0f8c400834504460b9c3c887010dfe098c511800514c9003601d80b90b2e0944536400380761874006800309ae413a001d34d110a165c01d840f000602e451d8a6d06a602e431c80e5143a4dbc3c88c9b019d03960ef821f019d003606592fd0019033e524814114bd02e606580cf0342002c042901b01ca4bf400d861d01722a0c21885690bd2135466c8aa501d6533a05cc00b01ea094458e89b50bd202e207ac1a10c7216a47f382d510b503961b880e50b2e033c005901b04a20cd454640e5a7ae033e1b881550046054450b801b0c6a03d406780df290a006c36b80e482a3008c04280cf0c3a054401d80df290a055c36b8a5a82af00ec9a6888f1082055c36b8a2282af00ec31a86450c8615742b185d70dae283c14b8a7282a3165c5028a1911620572073c1511fed033e1b88155001b000c00681570036039c12880e4801b000c0678a190b2e00341288a2282af000c30e80cf0c6a10c40f88157140a28dc0d28fe482af000c06781f10c6a0c54a5a8597147e09445204155a03600ea0a8c33b1109051635f839082830ac419d412d80e6065a006c00d1445032e1a9803b8046002c006812d0c6a0504065803b06ea296a0a0c00b004600ec0a0859714b10506011803b025a18d40058597296a07c42ed833d096104b6011803b001a002c97e8a2114462864319837481eb0dd452640e78f922932072c597149d00f60ea81d9012e0312011c023036a00f2063c56d223901d69a8871304c500f601180a700ea031c00d803d086205ec07586350c3e081432a87db0aba1f448dc8122807b031c00d800325fa00f421c8fff2062050201ec0c700364bf403a861f024a2c5c01e948910b61f440a240c7804615b403a80a70c3e048c05e80e680af04b4595402380064c6401140298f061742011c0290c6a01d4011800300ae523c21c8fff20621b8c0638bcb037a247c20a94b517b61b5c5ec40c78006) (ReplayFast.packedGroup 6 0x2dc407b8b3e815b04941908b0106360c8c58780ad15e10496092812706fe204c7e0947915be4c041908b96824f282c9808321147904961908625024a00c451e80df290a0c6c52583031d4a295a092c42b0642384409287db102a51e4a308323172e2f6c1cb82fd16c5049621584091f8a4f3c1dd8fc313ee3012059c235024e2f9420492fd1642049453080b317de51e47e1862306421f6c1db8bcb170e2d5c980823124662b32059c235024e2f9497e8b21024a298484e9461102a3f1429585ed279e02cc2b98bec824f049c5f68235258224bc5669033170d049e0d38234824b08d42b7839b0469042ea5b84828167460456640219a06084200dc3390046008405982c7024a087c00d40b38166006e011811d04f20924010825b27ae05041d78741081e0ce494b850d0036205430287ff059a07d4238826281674dbc092802104b6008c08e93d702821d04059824904f20ca442688090e090086011811d075e1d0419c81cf250e224440d81c100420ce4011811d075e1d040e792871122206c0e088851006049c052825f03be04947ea82490792042a0efc023023a073c001825f03be1d04943888b1002221409383af081e00ac13183e710160c9c19484cf0491070608e8141001a4264734825e824f07041318023023a0ce4093825f1d4a073e31281cf0281070601182b50239008e0e0833903de0ae4124874127ae050480d862f23460534099802283df07bc0e0c1c104b507be9eb814106020914a1a8262838300ac0e0824504c5073e3109361029907061e8843908d6050401582631fca2214401862506e23ef412f80890e82070412482b91faa4c2c09281330be2073a0e0c4391f7a02243a083d108d6050401582631fca22343d3888b0f4a1be4061818b029a07bc09981cf05a6175c08386d106ee0702184c20306260832176c1eb27ae09c215cc249073a0222033c0670fda0ae212cc42f03be202c15793f082e7110c0b98308831b02bc0c6421585461b8a0e7c3d11b71045604f9278817702ec65e80d9090200b2078c1cf01e22fca046c08d007102060828258807300e422b803922c24b3421a902b0ea60cbc9528381238a0cf4176808123ca045410a4039a2c21e0c01c838104850cf6176831f028500e68b0878300710cd637c81ea865f0f1498d932b08ad09662b7811e822b0f1494f93df227613b41a585a301230a2408a408184b24a74048826901010c4e9eb8274861b1be437b8b40860f05f40ab903302a90bb60be819102ae46bc0c342eb83d6056c81981d685c71c241448f3485731ac488b42858e820422140c6d703ad02fe20e82e7017e0b8a093c1271cd2028a13dc57105d909be09d900684d707541d5819084bb0a046174245863e05fa11dc6f329350786079838c838f071c2da88bb098502de65280b683a717e482641cf81e2059459a41c78b6a071c25b849f1b05071e6bb84ab1e95070e7eb8f610061067e02c8323063e065a0bac175032e0c6c131418584b6060e18a827082eb0c54190811c82db0c6418a817c8287050c97e8a7e828705b42b7814314020e6c0b640d38222034a0a1c143155205d455586d102da41bc387878f0a0a2ab438486210dee07047d4886d0dc63f1499b9013154905d60a18aa902da1e3c26e414382ea050c5574175881247ba0a1c16d0776518440a85ed1f8a4f3c55690d10ace05b208ac133200d03f62b389f109fe4164454918a81cb19949db40e18c524c8205bcc5f1822068c63840b5a5661de2053c065006207ec1d781d51ec201940fd83af03aa00c413d8397036a02741908270813b037c0c6406583420a141dd83b5037e09ec1cb843f0f224bf43c5879120ee084c2f19077042608040b3806502d6099c0d08e211d8617fc24e80a901ca350c099859521be401c74d805b0dee30c2032c32b03c2056420f90b521b609bc2748743016901660b7832102f9015e11a93290211013e18d81408057013c02b903f00564c64051402b80b200ac032809d19ce4eac33a9314813b4c64027827680cb00ac1594059809e029c0528791066d015e015800f061a00ac00781830b36027422f404f8f3600ae0a18059263200ac05283d1014613d406d842101fa07ca015c05902864c64015916f00ca523c002930523b900ae0a18059016e003c0278065005610640538097013a0ae48a981c3039e0c4c2be875a809f0adc08288d5060e10ec1e9402b828605d402c80b701c20194a4780050056045402b804f09ea091208ac05902860384032948f0056001405b856d022a47749e0870301cf1a8435187250e5a3e92027c397053a015c9218245009e067c091811903a603ac2a485d723ba1d243b988771f8a063c0c280e7139a08da0c7c20d139a08220c2c87510ee3f047e291310432273410b4065a86a028a015c0e1028605d402c948f000a44a4225878d022a00ac032815082f31bdc0a64057853a015c7378065831e05dc0c3806502e104562b6811502f503860a1817500b2003c37181790d321a5c3af80db0146523c0c085fd0b46002407041798dc615b40a180590dba427c89f849321a6327c05191dd0009054e082827682870f341e7813da63209da07dc15f042204340f886f708563fca02cc0b7001e050c0c181850386071c2cd8179015e04f40918119065e041402c904d0466097437180fb0056)) (q (ReplayFast.packedGroup 6 0x8dc08081ae80f73eec97e8ce7261e4e7403d8119017a037c92a86f7046e059410442cba036036c29942c78482059410641db9d3a3a340ed8eac837b15e431686250e823fdc1ce930b111604cc3d293bf0b3e071c23140fb858e03ec018901b06e2037c0da8275290a00c406f8569037a18b4a1b837d189a1bfc3ed8d03037615ec0c442c781f606160c2835300610ae603e816681f71e3c07d41f583ea07da15bce7b1cfa07a469842b58406340c11f42a19eba3ddc0ef8d98811336240e78d968047008c044428f8a8a0a240158c410bfe0a362e0878c83eb01e4146823703ea0e8c2138409088e112440a8e7902ba48f4919823100560f620fac3a3084e10240eb874108924fbc286881502ba18643ff842125de07d2146c079051a50d40ae828f27de075a147c079286a057498c814d062e057c0aa428d885610a4104820f029901e603c803125d2066a03cc07907760a3a03cc14307760a8440a8079051a066c8f7852b17350a860a1909905190a3e0cd8c97036e2dfc0e382350e821dd443f881b25fa1974581428da5fa2c0a142c749038e1db213cd345006109ae128822484bf029c74442458cc207c40de420b882a104c0a140f381e6082a0f6c1ed1d423ae40e88e9083db097c0f682451d15097e74f81db1d1d096e2d1857922b231d2125c02b03d63fdc9a28142811f1274047400d89760032122c4b9001908d62f5800c844312dc006421b896a0032108c46f001907f6260800c83e3177c00641ef895e00320f6c4ad001907a6255800c83c312a400641df894a00320edc4a300190746250800c839f127c00641c78da20032042c43f03c1005600a808481af1afc06b40c18cee03020b0c40f0d19007e00f8160838712cc00641c1840609d4708820c8037006c04441b38a0e03120d8c43903623ef40bb41b1a6320c6412f41ad834a023418a825e835713ac10a41a79c7a3d246c08f7f05f63c620cec2b7083210d41ff41678d7a0546065849a824f027c04c802c81fb076c0ce8030816303f405840af815e1e4a092c1ab04fe1b2471c410f83a200c41498468821b35b470181b11e7504262af800c820f13b410a40fd8e5a1c8207ac2a10dc502ee0598eaf0e5a3b12059c7290e563ab2058c10f1d5902b684383f90db5025e04b8828813b00343368e9a80af049413581fa8073148485c403389e6071c006c039001a00cc09381f08067003401c81f100ae027401986f7139a40cc92a8885171a4bf405e8fc1263215bc5938bb708624d9480b4057807200345fc800d007207c42b3809d006627c402b87d7112230bc37980fd0e56322a02bc4ff001a00e40f885670c5202740198625082a07b405e90490a72519c21e403980721e3c01c86270cb215bc01cc0570366027401992fd042200e40598165085e4f5c08480ad0fb630dc0ff822101d6094408690330dee03d480392551d2e04cc05e80bf04620b6a056c0570366027401993d702121f447e28c151fca30bc05e80f50de649d480a82da8073027401992fd042200e4083843100ae06cc9eb8109082e0efc1958c530fb630dc110875525020a3c2c784e90455015e284805725860cda02bd2fd015a02cc04e8033082a1e3c10880b1085e1be47f29255110a222c400843900ae0f3499e8fbd020e092c0a840578166027401981dd02120a1402b8329059502c601580f4815b1e3c01580f5011a0c54083409d813a406c006809d0b1607c204ecc97013a042400681f10436084408686f72112221420780ad007210d405880b3072e0ca412c9345036502b600681f10836041c21c844f072e0b6c00681f104360844180865b016606cc194816505f10276960800d013a2edc98083151719027604e93010e1215bc38d8eaf0e4a3b3a04ed3310f1e003437b8bf880431ca4766400da5fa02ec0108033001a4f3c81986f7112202b492a9007103602f4099831b161e0c8ca30865d16960e5c38e8ba4801b003405d884880434bf40109301064202b2006c31b02ce00cc97e80bb00422c3c215800d0ca627dc40a83970cba0c8c5d2809d1695059e2c5802081770c8405d40ad9602008400680ac8177083c010816701764c0458040bb8042059c0f49301015b008405688151f8a02ea0b3c20f02ce4c6458041678066008410793190019057e1e082fc81f714140184021804200ac19080f4804306cc20492fd0422057c010907700db111c3c84021a5fa06cc036803301660e843de88131f82111c010822104a203ea036c1b301660e8420492fd04224f440d688150c023f14a0c86f300da4f3c086415fa3de0882093d17f17f5049609283b7076206fa092c16f075a061a019c12515aa057c01983eb151100ce0938adf024a2b540af81670166340c3ed8fc5006617ec22989f11586500c56e4033824a2b540af81fd024e2b7c0b380b30f1e00ca0b3c12715be049456a815f1dde1d240d38ac302ce142450541678c6e059c2f183b50815069e0928ad502be1e3c1a0412782be17b40af812515aa1e3c962412586420c6c5559319157102ee9e7832106360c8c5558b9516e22cfc2b98e67029202ea056c31b28c20c8c1908b71167e2aac056828d016502b61cc8df303862df2006c00d064220543e88fc5182a4f3c61780bd0c822e52006c32106362dc40f49461074602cc9fc80ad088e0034190831b0646) (ReplayFast.packedGroup 6 0x49424280b50bae1a6c0248e570d2a1a5c36c866504ce057c0f88f9902ca00fc70441f180921a6c151869902d6395c0e0c68304ce06fa0afc125016a1a6c02482a31cae1a5434b8d931b2e3484168834300ce1c32092c69b00920a8c34c816b1cae0a6434a86d90d06099c092815f1b2606fe45b87e9104a059a0afc125037e003478e8f8b116e1f843f688b31f1a15446f58ca90d6a3e3c3c1815e824b06fc7a98f571ae63c3445b82d10fc21fa43f687b311663d642a88ddd19524a4435a8f5d0b9604920dfc1bf1ea635cc0f78f46837f06fc00681df1ed906fe6bf81d11b1d02d605a869b0092395c13382a30d3205ac36c869502ba22dc3f087ed053206fc6698d731e1a3d1c4598c7b019637742a7915a837f1a6c0248e5704ce0a8c34c816b0db21a540ae81b5916e069e3f4882503471a0c0b3c06708ed05760b38f56819706fc7ac40b58b2202d40248c8a816b1b6415c82a3024102063459050807f068c01f4067816a019c34a86d900921bdc04040b58ade019e36c80b507961a5419c821105320a8c024869b0d321a0c133879101961bdc78081b11e5208b42a385450fc237bc0338faa81971bdc7cd40b58db2084415180490d361a6434a869704ce05740d38e57016a032c2d181b50b8243dc25390af23b9032e36c869500920a8c0d381b502ba1bdc64a8d93001a3e2c0908591019506d637b8166816b02d40ae41a7834e1bdc0da856f0a8e0a642a2830b03821e442118022838300140ba41b58ebe036c05e856f24aa013a0d3c6f7031b0a8c34c86950db206d2040c2a31b26059c006808082cf3dc40ef8d9282bb05740b386d9028e05740b386d9054601242b78d3703be3a720b7c18d1b0a07446cf41678a160a8c02486990d2a1b6433286690f22059c01883c90eae1bdc7cd81b10a8a1e120b3c791034219842ff86f71f45057628582990546012434d86990d2a1b64332866906e20f441e280310eae06640ae85ff0cc20a5c7268e411c923894695844b0df6077c3c68545034d05761e286690cca1d5c7774147838221a2076c74105e102d634c86970ce5024677d81df1aa5020664a82a31f363e2c32681210372059a03cc3931da5012634c8695009215749c040498db20424024807903ee0c840fa407980921b64084855d0d321a54395809100f2020401880a50242076c2a880710bea05bc3928da6810304242ae86cd046a14941908bd30372051c18a8ad71772537c04040918e561b64084869b0d321a5434b82c31cba3b441998e9280f301e45c740498db204242ae869b0d321a5434b80490ce6024204bd4731f790246366809101da467404b8289083200ac172803127ae075c1e591ac812f025c1f6841703ae00149eb8741089a00c479f8cc5073a08da04bc439012e113c11a83d10061025e7de844f03ae0e5c3a080b4812306e424b404986e21b64084869b0d321a54048804902ba085c04b841b06020b2c0f880310bfe03c40cc82891c91024636c81090d321a5434b8049012e00c42ff93d703ae168c1e586750121025e2ae802b014a025c144886903b501262ae804883d31cac0edc1db039e07a46bc41db9e9a08846c241c3891e1adc6ae81df1e1907062b781b8837f077c1108f72828f18ac0a3408981123dd46cb81df1eb506d669e8e9303be3a8a0d8cdab1f0a077c7b3418f831e36146cf81d11af1063e0c68f6303de3d320c6c00d03be3dea0b7c22103fa3d8a0b5ce572906010c6b9408981123d3c0f48d7a81130884044410b899a1654085849a82cb3e2c7b885c31c85057e0af8f651f2208846d1415f82be3d7c0fe8d7c82bf070c0068d9a82b7076c0ad8e91039e3a820adc21b03c23a2a0abc341009e057c0ba40f3865613a4079414383be35ba0a0c101026700ac07bcc4902e9028e07b8101043e1e4473f80a281ef0404099931901ee065c18f816e8267040408e802b062a065a080cc4925fa0404027821f0266080400181c082671894099831b003504ce0fd811d037e4b541094101809e05d40af8276809f04040a180ed02d64c64027410181da0c840b540ed820209040c68143041606c40a0820f041a055c0ad933d036a05941d48133110a1be401780ec826710bc7e0880303fe03ac8b0818f061d03b621793230ef61dfc0ae873b0c32180430190750fba40740768219207a15e406093bb276208d428082d7012604cc23f41578202090419481b10282083c1068435031a082c0a1839d02ae06d412c820282af0404120818d041606c40a0820f041a0e741948339085e0a2c0a1831f0ec2055c44283d1058a202a0d8c101048206c40ad818d02860ac4105837105160cec101c8850ec106c621c8417089e06340a183cb0622055a0c6c371031a4c640a0418d820200ac0da82c7041a09041d4818d02b60ca4207874105f21ff4442873920261dec111823b233906360c683cb0f35063e3a49184820304040468140820304040c6c31902ad040621983c5062a400c0a1407ba5fa01ec10282c703420a5c1288209031e1bdc8198891200e069440d813b1be6080c0d88200813302f40998231017d01ee0b292fd058e068414b807b04924c640d790330df20b0411b407b82ca4bf40b182c7020204ec11f832d059a0c6418a8171035e0f2c03d809903190b3618d822e8203059497e82c703420a5c80386f70df2))) (q (q (ReplayFast.packedGroup 6 0xae4038855107ee0a3200ac0090ade005200fcc410f19005686880098012000434d86990d2a1a5c36c86650f2210e400a8025200615a4144846b0b3a168c2bc801f022e51f408940258002012434c86950d2e4c8480182e30512009200ac0010f2210e400480490d321a5434b80152006020479a80259f321da47c540158c1600043c8843908d6002434d86990d2a1a5c36c86650ad2400c14485a3003e045c026818f0cd603a42a28871004a00549408264803f11ac027844f1f7a0fbc988801f0062029401e80c500fe19aa00fcdaf27ae07aa004c0010d361a5434b80370f2210e42359003001216441b0856905123bac17540098f22000434d8697012e1a543c880370ad20a2464a8439000211ac1b886d900921a6434b86cd0cca00fc2f8902920a600c400f85410a0e4a0400482eb00f60ed471b403f8ad20a2464a843908d6013c2ff80a50cd621c401f811928fa017c0d9915a80bf1694a20870f04b900fe2a48543020a1e348ad9358806f1e4434d80491cae000434c86950d2e099c03c8037053600fc79b8f5b1e4601b438f87e11f3a1fb43c18f9f012a01ac0378e4521ee3dd201fc0790d36012472b80010d2a1a5c36c803f06c2137c19a841900560b9437b85ff07fa0a0201fc0010d361a6434a85912642255c14440378d36012472b80010d321a5c36c8267006e332479b8d6900ce43dc718803f1c020a9421c88710b8216442a5878c806f1a6c024869902d601e472b86d90d2e099c01b8d97011243dc722805f0352018a01bc69b0092395c133923b0fd2209401b4081a7020a2201bc69b0092395c19f807900021a6434a86830dee010401b867519a602040eb40798d36012472b85d700021a6434a86970db2199434182671e6a3d5c7cc804324761f843f49093104a00dc28580790cd6364c0ae81df10e2020c87b905b02ca44040d4803080f30a6c78f80790b5202942ff4079816a1d7403c8f70822721a40c740cb81963652048c06d04525294796406d80860d5415e923b05a23e62033cf2d1e62077c6b440619e663c2477888871bb50106000869b0d2e199c33286f90e8207ac8e88271014e0ea420b80f3035d00de021847680030004048804100c20a6434a8545006e0bdc1798f26806f0184020854705321514185806d00ce15bc2b4814c80030244036804105320a8c34d8267022600dc6968d2f112e3f34000403782260184020869b0d2a1b6401b8e630ca215a4147403780da00dc0e040018cca19a4654824d0d6a0d9c3f58000822701b402080610db2044c006871f0a8a3af2089c06100820244036829905461a6c1338d2d1a5e225c3f087ed18ae151469f409180c2010404885470e3e4182048c5470d2a3732036c04100c21a6434a8e930e3e151474a4063806a31cc45b404180c61a640208e8a80c71a640318041054634ca031c18d0db207bc048869900c201041f0871f0db207bc04886950d321a6c030804100c60e5c1338791079601b477987830a9245846e982f3004501b638f86990d2e1b3401a82d1116e1f843f68c7b00da3714089875f03d61ddc076409180820a8c34c8d7d1ea21a5434c80411ece010434d86991dea1b6434a86990d360184020806304ce00d445b87e10fda22cc63d8de10a923daa036cddf0a923da2031c2990546099c7888d591dc600d445b87e10fd2424c3d98f1705323c2c1518d5903de3c3c03182670e3e3c4c3c185491e2a375c3599291091e06842d488e680830a6434d86950db2099c02081df006e01b477281b51e3501b60368041006e1b640ef869b0d2a099c04887ef11663e0c0d388970e3e3be2036c06d0fde02468138041006e068a036c0610a921b6402081df0d2a01b42b78f851bd20bcc033856905124c640a6406d8122010401b86d903be018434d869504ce19443c1806d0d6a214c6ea81b51bc901b677e8ed31bce0b4444b82f30fca1fec036832481231b6402081df001a018414c82a30d361a54133816f1e323bdc44b87e10fda22cc7be8f810a92378c65486b50f063dfa020c06105320a8c34d869504ce01046a48d5b1b0a070c44b404185320a8c34d86950db21a0c13381d1008202446a28d63008606fa020c04100c20a8c34d86950db2207c0af8d4f1a9607340928c130bfe1c7c2c890530a8235420afc6830086059a048c2670db20a8c03081d100821fb435b8ca900de441c048815f1a2a30842a1915a82bf15242a08c0f22b502462ba8d128083018414c82a30d361a5434b86d904ce07c4020815f012236246b28da9116e221c85f87e11a2e1fb488385491b5907c668f8d1d1a36348c0378043116e221c3f08d0d0fda441c2a48d2482bf057c030829905461a6c34a82671a92356c6c2861503871f843f6871f1b0e15246888ca90d6a362c3c18d8c82bf0104030829905461a6c341826700ce11dc40f88270fda1e8430a8d4500de1adc65491071a1e15246a841258ca2355205ac06f0f11018614c82a300921a6c34c86950db2099c72b816b03e2057445b87e10fda424c030815f04ce1b6434c804905460a6434d8e57024a02d40f88697011205ac34a815d116e1f843f6909300c21fa441281df1c0e019c34740619ae63c347a3806122260d9c0e185a922521d2c15041f1824a02d434d80491cae0a8c34c869704ce43dc0f88d731eb6381401f8e3883e3) (ReplayFast.packedGroup 6 0x19d40cf400d84ee003400186bf01ae46fc678819e801b0f6c002c0030d7e00340088005011a094c015819e80231b8c00086da800b004400680030d7e00141e3801323fe04a2009c00d000a0f1c1ad83f50bfa034a006c00311be1afc00680010db60a6400980c72085004e03f8014801b04cc001802b11be1afc9ea91270dc6048408c801d002615c429a4005805605d2001c00300b20154002800d0dc61e6c29684ed08b249142d14059800a006402c814100b20014006800308664a9480186e327be06ac08384db09ca16841738111101e42842ce4059800a01540158419001a000c97e84392006085408383d709b6028404d80af00b216042d085cf0b9a41048a08d4680b34bf40cc832c80ab0014006813c8033108406d8fb70a650036000800301521b6c35c866f00920294151800525fa01642ff8245001a006402a8084801b4bf414b81991c661e6c053400580064bf40088005001a000405486db009219bc35c80e500b20a5c0cc85ff048a392438f8e4a80b31a141de8790801b4bf40028003002200340cc86e301364104276819f08724d0434b825a801b067c00186e309da026c27284db09d64ee4002801118ee10e402c80310512067c0068e2b1c4e09a424b8306801b4bf414b85cf00f61604006949e80b34d0434b9198800b000c0028019033e02346e5816d0035006600082a301520142002c003000a1e4402c80010152006202cc0050f22000c97e86e301a213ac26d80a109ca13b49ef80591942168a02cc7550c12173407c90a0800b0164002800300020a8c05486db009202e2002c005033d0046052801080b305d4002c34100090156198812c80771be41679254804b4f5c0eb40038d9a019c012803b0006016402a841b00d60a7c165901b00da188418a819a80db406c1e8803107960e5c0368395046901b6076831503d501ae80d815500da1bdc64b818727be3baa02ac00300ce009401d80750056013c97e84150c4a01e40bb86e303224f5c0c392a502e201ac442888f1f821ea401f8c1501d60152035c77f19e61bcc037806b02a901e60018067004a00ec03a802b078a0f2c14f804f00b24bf403c830924664f5c3ed823f007e03aca29835b001501e601580fb037600c40ea949b261a149c0de4075809e01d402c405d80ba05f203ac16d062a01761e583d105d901660bf83cb0035000e01d8175004a1e4401d839725fa0164379805d009e30bc4428fc10006047410080a3045e39dc01582f3007e07ea001d2fd00063fca02ec6950842036c02e924503e501663c8813f00b23b5418d817880b343cc0fb4053888601d201dc71b0485009601d8695004a014c072805880a7009402982a500761a5417082570506035413d8fe280b314740b9402580b2014c152803b0de600bc34a807905c24c3c119812302321b3c2a387910036009413d84e701c60204053828703b2417c21f838705bd02067a182f51e1100963c886db0092009435c905f050d01e60ba805980a60a9401d879b0e1203948a580d50a5e09ea029c03b00b22cec08c805302a5016601d869500ce014c02c86f300ba013c92a80bd052209da02ec4bf057619f2029c79b277200ee0338053054a01bc01d843900f2113c20b818727be017203cc79b02fa10e42278417030e0e7418a8171011a05fa037c6f70df20554a4d817c8077014c15280670dc61e4401d8e890566029a01dc791030e00ec9ef8f4480a7014c09f806f00f202048a586e281031e4403c869b0db61ae476a871f1db101e6029806f0ae201ac8a587911daa1cac75b40718f22097a037c0530d364a74123801706f1014e34d806f00e210e42278417253a091c029811501fa139c020407181ee01be161879b0f2243cc0fa406d8d5646fa035c5710246037c8c3406784ce1b8c0358d2f04d234b434d909f0dba34fc38f87251a7a019c69b406b84ce1b8c13f82731c9e1a6c84f86dd1ce61c7c3928e711cd6019e2b886aa80cb42444b782d88087012c0214063813e010a030c3b5075208fa029c2a50556014c9a9405f833a1c22028c049028a1b6a024c6e30002402a021c051024501061f880010dc500fe2178d08807b08d4a19403783ba075c17f8236804b3ccc0a18f2e802b02ac094400d819203340e2400b8dc60004843400983b60572000c0090016000422b400b802a1b6400580090d361a6434a869704ce00dc7b38fad1e02010c91d87e10fd21fb43d9800d1bde151c2a481b11f0a3eac14d91fb1e5100367b38267001a06c47c2829b1e521adc654400d992a099c2a2853f1f56315c794829b10e236ac0069291004a3e8a01bc00b002a15bc053856900560a22012d4b900c9005636c800b0012000434d86990d2a3cbc7a08015053635bc0ef8f330a8a1c7c7a140158e3e3d0c2a2854900c1002e00580091111002e34d80490012000434a86971f363e8479c800b014e00ac020400ba93a0012004c00100921a6c34c86950d2e1b6434180090f1e0054328864d0372009404f894f1d5e0384052803105364bf472b8267006e0b443f087e50fda424c3fd800b1d3a0ae40a3854b02360c941dd8e7c801700c4133800b1e0a444c05a836702d216a40cc8e308017099c01e83b5001500f61d091131cd5002e37b800b18362f4a012c121004a057404480670e3e032c3c1875d054100de1688090804b)) (q (ReplayFast.packedGroup 6 0xc200fc01d0c260ae401080550175001e2c48595002e040c07c80ff003a008402a801f008e093c08881cb22aa001c92380bb004700c4024821500021754028806901e2385c3958e3f039e38ea00fc0f901fe048c026802d029203a200bc0f901fe0074010805504da005c016801f00b2013c095924700560154010859500660cb401192451882010202dc1e900be032a011c0210066004433280510046016a02fc71f0011016e14982b6809f015401080ff00b2005c00f80f9005a09b400e805b009e01742a980330c221b8c8cd813104620a7c1f99003021d01762be924680b715f418e91f280b3044417380f50175005e00b81e2803f03fc07c801d00aa001c016812f00ae012437191a900b208c400f40599d7e169202bc02101ce015601b802100ae016401b802100aa056a02cc6ab006e007401086f3005e016c02c812080b703fc0a84059800a033a01bc00f006d015e02190b880ab1aac0084053a1220c32001c10b0005013e0e98002807f06dc001403d84fa000a01dd2e7000500de8688002806b4bb4001402b8bf6000a014c5f500050096313800280471e3c00140218ca2000a00ec64d0005006e31480028033000c4f88015209200640889165189d0066001862926be04440fc4015800600540fc824f0879005603b80dd0879004e2fc8002801f15bc001400d8cb2000a002c5ed00070034001800503424bf4009804f02020234011800f061200540e4940f0fb63f144e682d5003500569eb8004801f004c006800525021c3c3aa804f00060944244800f0276075c00a81c702120972007c013009e0054803400d800600140d08061001a0f54947400d801a10e40079002802b013c37b82510035003e007800d0026013c00a86f30dee006c06f80188037000c01280048033000c0028625082a003420c901505d2008c1578251006d0056001800503424bf41eb804f061201ec617900724aa2214445813b017a3f043e6823f007e03ac08c835b010e00f2009d4350019003e006943525fa00140d08199052e00540278729185e22144478fc10f52000c00292fd07120ad40e44003801a39e40078791001e013c00c8013001a000c010827724aa0264803400f8032004c00680030872452c00d92a50f364c9400780bd01b6013c032846702a9003e00d800503424bf495290f50032003c006801d017e001c820807302310076006948525fa10e48a5801b254a1e6c00281a1033243d4a70841d047a23b41a480c1247e024c10e871723b9006e0068e7922964a94002807b002a0a74396856d1c2d0066006856900321c5c1644019800602c200ac0031c35003e007800c80274c64006c01305120d4c0064013801a000c38d83530e12039c2b687090006071c762400d82ea003418f831502fe452c011400d8026065c001800d20360a243848ec50e5a3abc2b681c6801b098c97e81a50862004c0cb80050006013c1058625002a0a2438490070efe04ec44281eb1f8230dc112801901ce4a040d78319075215b402e81c7001900660098197082e10e413180030e221c5c18c817d00ba1144079939f0f0608e42c7822a802b4bf40d280050ad213fc00a87db186e09aa00ac04f0fa23f142224013888e03da002c013006200147db8185002700149b080130006005401582890e121e447d587231f51005601580130e3605d2009c005203609e2002c005002603ec128803080274bf40028275009e000c0fd80a70f2210ac0108ff2800b04cc87c804f25fa0a2c099802b000a023400a81a5035e07ac20a824b085e0ca40098884802b04cc002801500320c7c0c34015826600140468015063e05c400cd00107de052a00ac005009e04cc0018329073a189437c874102c2088c00a80a507a20ab200ac329073a013c31287410df205847f28885082200ac97e828b054e10bc009c14f1015003600182890e123cf2002c1330006008c002800d014a0f4415682230872113c2008315005606bc0f5824b06521d041ce900e801b008c015816c800b04cc011802b02da04cc8eb83ed27ce10cc1e3802325fa00ac00180a5055a0c540d2822503d6092c21886370e8222144458fc10f4a030c002800d02c6081c075837902f6046438481c705ba3e9a006c383071e175c2fe8284800b030c015818b0511000e001800d05320a5497e8013000a006c0cc8297002a006407d80611c460a6c6948035087211ac02786bf0022111c133803b003a1f943f487fb0f660c9404782ef00b6410a00ec8b704de089a00dc0030d7e004400c80150026003414d8299000a4bf421c85ef0af21b1c12a801b070a065482081e5277e067401882890e120184086401b801a000400c84390026000c35f8011002a17bc2bc86c700a61ec497a80290e9a08748739125057e4eec2d1859d0c1a4a14307805f0de1005600a80198006003414c800500e100568a5800c8027004c9528013001a000c129879102ae05640ba4013801a000c129801302ea0034001829500320504009c00d27fa0034001825300361afc0088301009e001497e81ad0862004c2f780fb002a04ec19a81c90fb230ba00ad00724561d0419a40138036000c35f8011000a060c027834b27ae0baa006c0030d7e004400692bd0272449a006c0030d7e0034046826103020042006c005001a004c02b928e8027003400186bf0dba) (q (ReplayFast.packedGroup 4 0x1e002803b006e0074001800f03ce03e428380090aad0016001800f024201f409180050036008c02e80d8800b000c00781210aa200dc01280010069000e00280370006002c00790d300020032002c0130007003c0ad80370022001401b80070032000c00f4005806e0014003904d00320aa4438801e800f00dc00a800f000e048c2918021002e14c2010c585006d001e01b800f000a001c013812080331b8c007801900c646a200fc00f004200440318585005600e4059801e8057322464881e1191500860f6815b0042027200bc017004500a600880368047079406c8304803344940094017801e03fc2aa4013801600f2008c011001e004c87680270021004e00980110056009400b813703ca017200bc00f0242047c03b80448023004c01d801100aa003c05d401180261b8a004c0770a964592001c0770096000a003c07700310006010800700ae1b8c00080ac8007022c001400780ae008400380432351001e00886bf020a005c003802100aa0024011811100b5008e091806918ee36bc39585c516e5002637180070042154c308802b1f5e040c02a80090222008c00886710dc6000400281890331007e7628eaf03c23a8a003c007002e03e407f801d0042153400f924703ca093c0178135005a00c40148871032603bc0294031816e) (ReplayFast.packedGroup 0 0x3f006e00a4001800500760074003812703ca15f400490510001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32420 : (runProg 6 (evenMask 217) (s32420,get4 s32420 0) p32420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s32420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4906,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z5720,Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z7240,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1002 24),Z5059,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 Z1756 106),(R (R Z6298 u16 16) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2521 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4155,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1191,Z5212,Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z6638,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z7560 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z6849,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7781 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4928,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z6014,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u72 Z180 72),Z4055,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1031,Z5083,Z1031,Z1031⟩,⟨Z1820,Z6358,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4202,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5248,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1956,Z6756,Z1956,Z1956⟩,⟨(R u56 Z2846 56),Z7608,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z565,Z4403,Z565,Z565⟩,⟨Z1419,Z5509,Z1419,Z1419⟩,⟨(R u106 Z2185 106),Z6865,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3328,(R Z7816 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z4960,Z931,Z931⟩,⟨(R u93 Z1593 93),Z6086,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2457 u16 16),Z7370,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z265,Z4079,Z265,Z265⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1836,Z6434,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z4258,Z486,Z486⟩,⟨Z1323,Z5318,Z1323,Z1323⟩,⟨(R u103 Z2006 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7726 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z594,Z4470,Z594,Z594⟩,⟨Z1441,Z5545,Z1441,Z1441⟩,⟨Z2223,(R Z7030 u64 64),Z2223,Z2223⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,Z4992,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z290,Z4130,Z290,Z290⟩,⟨Z1140,Z5152,Z1140,Z1140⟩,⟨Z1857,(R Z6566 u64 64),Z1857,Z1857⟩,⟨(R Z2678 u124 124),Z7490,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z506,Z4317,Z506,Z506⟩,⟨Z1357,Z5373,Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z6812,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3061 60),Z7748,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4553,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z5620,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2251,(R Z7136 u64 64),Z2251,Z2251⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),Z4910,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5774,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7267,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u24 Z1006 24),Z5063,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1787 u39 39),(R (R Z6314 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4168,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1196 u88 88),Z5222,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1917 109),Z6674,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7587 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z551,Z4370,Z551,Z551⟩,⟨Z1406,Z5445,Z1406,Z1406⟩,⟨(R u106 Z2166 106),Z6853,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7796 u64 64),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z4938,Z905,Z905⟩,⟨(R u29 Z1555 29),Z6034,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z7321,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z186 72),Z4064,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1038 u88 88),Z5091,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1824,Z6378,Z1824,Z1824⟩,⟨Z2575,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z5259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6768,Z1963,Z1963⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7626 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨(R u60 Z1423 60),Z5515,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,Z6875,Z2189,Z2189⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4968,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6114,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7378,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),Z4085,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u24 Z1099 24),Z5122,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1844,Z6502,Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4273,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1335,Z5329,Z1335,Z1335⟩,⟨(R u103 Z2013 103),Z6797,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2999,Z7734,Z2999,Z2999⟩⟩,⟨⟨Z605,Z4479,Z605,Z605⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2230,(R (R Z7074 u16 16) u80 80),Z2230,Z2230⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z990 24),Z5002,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z4135,Z298,Z298⟩,⟨(R Z1145 u88 88),Z5194,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1862,Z6582,Z1862,Z1862⟩,⟨(R u113 Z2713 113),Z7495,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z4325,Z522,Z522⟩,⟨Z1368,Z5403,Z1368,Z1368⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6831,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u60 Z3068 60),Z7763,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z671,Z4568,Z671,Z671⟩,⟨(R (R u29 Z1483 29) u61 61),Z5657,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2261 60),(R Z7144 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,Z4916,Z830,Z830⟩,⟨(R u29 Z1508 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3879,Z165,Z165⟩,⟨Z1017,Z5073,Z1017,Z1017⟩,⟨(R u103 Z1796 103),(R (R Z6326 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4190,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 Z1202 24),Z5226,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1940,Z6739,Z1940,Z1940⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7592,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨Z1410,Z5458,Z1410,Z1410⟩,⟨(R u106 Z2175 106),Z6857,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7802 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z4942,Z920,Z920⟩,⟨(R u29 Z1567 29),Z6050,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z7345,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4069,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z5097,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6394,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z4217,Z455,Z455⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,(R (R Z6782 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u113 Z2921 113),Z7697,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z580,Z4434,Z580,Z580⟩,⟨Z1427,Z5523,Z1427,Z1427⟩,⟨Z2209,(R (R Z6935 u16 16) u80 80),Z2209,Z2209⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z4974,Z960,Z960⟩,⟨(R Z1654 u88 88),Z6138,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,(R (R Z7400 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z282,Z4100,Z282,Z282⟩,⟨(R u24 Z1108 24),Z5132,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1848,Z6534,Z1848,Z1848⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7480 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4280,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1347,Z5340,Z1347,Z1347⟩,⟨(R u103 Z2022 103),Z6802,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3042 127),(R Z7740 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4515,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,Z5598,Z1456,Z1456⟩,⟨(R Z2238 u111 111),(R (R Z7080 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z994 24),Z5012,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1734 u42 42),(R (R Z6234 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2512 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4142,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1153 24),Z5198,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1866,Z6602,Z1866,Z1866⟩,⟨(R Z2731 u125 125),(R Z7521 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z531,Z4331,Z531,Z531⟩,⟨Z1381,Z5421,Z1381,Z1381⟩,⟨(R u72 Z2069 72),Z6839,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7771,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z714,Z4600,Z714,Z714⟩,⟨(R u93 Z1487 93),Z5667,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2272 106),(R (R Z7191 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4924,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5990,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R (R Z7300 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u72 Z173 72),Z4050,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1024,Z5077,Z1024,Z1024⟩,⟨(R u103 Z1809 103),(R (R Z6342 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2551 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4195,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5237,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1948,(R (R Z6749 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u127 Z2831 127),Z7598,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z561,Z4387,Z561,Z561⟩,⟨Z1414,Z5468,Z1414,Z1414⟩,⟨(R u106 Z2180 106),Z6861,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3320,Z7809,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z4954,Z924,Z924⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6070,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2435,Z7354,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z4073,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5105,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z6418,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨Z1974,(R (R Z6786 u16 16) u80 80),Z1974,Z1974⟩,⟨(R Z2942 u125 125),(R Z7711 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z588 u16 16),Z4450,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),Z5533,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2213,(R (R Z6940 u16 16) u80 80),Z2213,Z2213⟩,Z3373⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨Z970,Z4982,Z970,Z970⟩,⟨(R (R Z1658 u80 80) u88 88),Z6154,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7404 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u72 Z286 72),Z4123,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1127,Z5142,Z1127,Z1127⟩,⟨Z1853,Z6550,Z1853,Z1853⟩,⟨Z2670,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z502,Z4313,Z502,Z502⟩,⟨Z1353,Z5357,Z1353,Z1353⟩,⟨(R (R u103 Z2028 103) u111 111),Z6808,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z3054 60),Z7744,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4529,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1464 u124 124),Z5608,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2247,Z7099,Z2247,Z2247⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z5024,Z998,Z998⟩,⟨(R u106 Z1749 106),Z6262,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2516 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4147,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨Z1870,Z6618,Z1870,Z1870⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7535,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨Z1385,Z5431,Z1385,Z1385⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6843,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7776,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4675,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5708,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2279 106),(R (R Z7197 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z4907,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5738,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z7243,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z5060,Z1003,Z1003⟩,⟨Z1761,(R (R Z6306 u16 16) u80 80),Z1761,Z1761⟩,⟨Z2522,(R (R Z7439 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4156,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1192,Z5213,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z6654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7565 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z547,Z4351,Z547,Z547⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R u109 Z2128 109),Z6850,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3242 127),Z7787,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨(R Z1552 u126 126),Z6018,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2338 45),Z7309,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z181,Z4060,Z181,Z181⟩,⟨Z1035,Z5088,Z1035,Z1035⟩,⟨Z1821,Z6362,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4203,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5249,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1957,Z6759,Z1957,Z1957⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7609,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z567,Z4404,Z567,Z567⟩,⟨(R u60 Z1420 60),Z5510,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2186 106),(R Z6868 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3331,(R Z7826 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6090,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7372,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z4082,Z267,Z267⟩,⟨Z1095,Z5117,Z1095,Z1095⟩,⟨Z1837,Z6438,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z4262,Z488,Z488⟩,⟨Z1327,Z5322,Z1327,Z1327⟩,⟨(R u103 Z2007 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u106 Z2982 106),(R Z7729 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z599,Z4471,Z599,Z599⟩,⟨Z1442,Z5546,Z1442,Z1442⟩,⟨Z2224,(R (R Z7069 u16 16) u80 80),Z2224,Z2224⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,Z4993,Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z291,Z4131,Z291,Z291⟩,⟨(R Z1142 u88 88),Z5159,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z6570,Z1858,Z1858⟩,⟨(R (R Z2679 u120 120) u124 124),Z7491,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨(R u56 Z2047 56),Z6813,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3062 60),Z7749,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4555,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5638,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2252 60),Z7138,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4911,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1505 29),Z5802,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),(R Z7271 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3876,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1007 24),Z5064,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1788 u39 39),(R (R Z6318 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4170,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1197 u88 88),Z5223,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,Z6678,Z1924,Z1924⟩,⟨(R Z2785 u126 126),Z7588,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z554,Z4374,Z554,Z554⟩,⟨Z1407,Z5449,Z1407,Z1407⟩,⟨(R u106 Z2171 106),Z6854,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7798,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z4939,Z906,Z906⟩,⟨(R u29 Z1556 29),Z6038,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z7327,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z187,Z4065,Z187,Z187⟩,⟨(R Z1040 u88 88),Z5092,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,Z6382,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4214,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5262,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,Z6772,Z1964,Z1964⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7631 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z574,Z4427,Z574,Z574⟩,⟨Z1424,Z5516,Z1424,Z1424⟩,⟨Z2197,(R Z6877 u64 64),Z2197,Z2197⟩,⟨Z3339,(R Z7845 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z4969,Z941,Z941⟩,⟨Z1639,Z6118,Z1639,Z1639⟩,⟨Z2472,Z7379,Z2472,Z2472⟩⟩,⟨⟨(R u72 Z276 72),Z4087,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1101,Z5127,Z1101,Z1101⟩,⟨Z1845,Z6510,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4274,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1344,Z5330,Z1344,Z1344⟩,⟨(R u103 Z2015 103),Z6799,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z3009 60),Z7735,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z606,Z4495,Z606,Z606⟩,⟨Z1450,Z5588,Z1450,Z1450⟩,⟨Z2235,(R (R Z7076 u16 16) u80 80),Z2235,Z2235⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z991,Z5003,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6202,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨Z1146,Z5195,Z1146,Z1146⟩,⟨Z1863,Z6586,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z7498,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z4326,Z524,Z524⟩,⟨Z1369,Z5418,Z1369,Z1369⟩,⟨(R u103 Z2061 103),Z6833,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3072 60),(R Z7765 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4571,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5658,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),Z7145,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4921,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5974,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2324 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3881,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1018,Z5074,Z1018,Z1018⟩,⟨(R u103 Z1797 103),(R (R Z6329 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z383 72),Z4192,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u24 Z1203 24),Z5229,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,Z6741,Z1943,Z1943⟩,⟨(R u127 Z2828 127),Z7593,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z558,Z4383,Z558,Z558⟩,⟨Z1411,Z5459,Z1411,Z1411⟩,⟨(R u106 Z2176 106),Z6858,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3317,Z7803,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z4947,Z921,Z921⟩,⟨(R u93 Z1580 93),Z6058,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z7346,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1056 29),Z5102,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1829,Z6406,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z4219,Z459,Z459⟩,⟨(R u93 Z1293 93),Z5272,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,(R (R Z6783 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R Z7704 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z581,Z4435,Z581,Z581⟩,⟨(R u60 Z1428 60),Z5526,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2210,(R (R Z6936 u16 16) u80 80),Z2210,Z2210⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,Z4979,Z967,Z967⟩,⟨(R Z1655 u80 80),Z6142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2482 u111 111),(R (R Z7401 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z283,Z4103,Z283,Z283⟩,⟨(R u24 Z1111 24),Z5133,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1849,Z6538,Z1849,Z1849⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7481 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z499,Z4292,Z499,Z499⟩,⟨Z1348,Z5342,Z1348,Z1348⟩,⟨(R (R u103 Z2024 103) u111 111),Z6803,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u127 Z3043 127),Z7741,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4516,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1461 u124 124),Z5599,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2240 u111 111),Z7085,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z995 24),Z5015,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4143,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1154 24),Z5199,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1867,Z6606,Z1867,Z1867⟩,⟨Z2734,Z7527,Z2734,Z2734⟩⟩,⟨⟨Z536,Z4332,Z536,Z536⟩,⟨Z1382,Z5422,Z1382,Z1382⟩,⟨(R u72 Z2071 72),Z6840,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7772,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4602,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z5674,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,(R (R Z7192 u16 16) u80 80),Z2273,Z2273⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4925,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z5994,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z174 72),Z4051,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1025,Z5078,Z1025,Z1025⟩,⟨Z1815,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4196,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5238,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1949,Z6750,Z1949,Z1949⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7600,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z562,Z4388,Z562,Z562⟩,⟨Z1416,Z5475,Z1416,Z1416⟩,⟨(R u106 Z2182 106),(R Z6862 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3323,(R Z7811 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4955,Z926,Z926⟩,⟨(R u93 Z1590 93),Z6074,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2440,Z7357,Z2440,Z2440⟩⟩,⟨⟨Z244,Z4074,Z244,Z244⟩,⟨(R u93 Z1077 93),Z5106,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z471,Z4235,Z471,Z471⟩,⟨Z1316,Z5313,Z1316,Z1316⟩,⟨Z1975,(R (R Z6787 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2946,Z7713,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),Z4451,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1432 60),Z5536,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2214,(R (R Z6941 u16 16) u80 80),Z2214,Z2214⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z979,Z4985,Z979,Z979⟩,⟨Z1659,Z6158,Z1659,Z1659⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7405 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u72 Z287 72),Z4124,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨Z1854,Z6554,Z1854,Z1854⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7486 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z503 106),Z4314,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1354,Z5358,Z1354,Z1354⟩,⟨(R (R u103 Z2029 103) u111 111),Z6809,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3055 60),Z7745,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4531,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1465 u124 124),Z5611,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2248 60),(R Z7127 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5042,Z999,Z999⟩,⟨(R u106 Z1752 106),Z6270,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2517 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4151,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨(R u56 Z2750 56),Z7536,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z543,Z4345,Z543,Z543⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6845,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7777,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z722,Z4676,Z722,Z722⟩,⟨(R u93 Z1494 93),Z5711,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2281 106),(R (R Z7199 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z748 u16 16),Z4908,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5755,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z7249,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1004,Z5061,Z1004,Z1004⟩,⟨Z1765,(R (R Z6309 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4166,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6658,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7580,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z548,Z4352,Z548,Z548⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨(R u106 Z2164 106),Z6851,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7790 u64 64),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,Z4932,Z894,Z894⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7313,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u72 Z184 72),Z4062,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1036 u88 88),Z5089,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1822,Z6366,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5253,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1961,Z6760,Z1961,Z1961⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7622 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z568,Z4422,Z568,Z568⟩,⟨Z1421,Z5511,Z1421,Z1421⟩,⟨(R u106 Z2187 106),(R Z6873 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3333,Z7833,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z4966,Z933,Z933⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6106,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7374,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z268 u8 8),Z4083,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1096 24),Z5118,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1838,Z6494,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4267,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1329,Z5327,Z1329,Z1329⟩,⟨(R u103 Z2009 103),Z6793,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u106 Z2992 106),(R Z7731 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z600,Z4474,Z600,Z600⟩,⟨Z1444,Z5554,Z1444,Z1444⟩,⟨Z2225,(R (R Z7072 u16 16) u80 80),Z2225,Z2225⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,Z4996,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6190,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z4132,Z292,Z292⟩,⟨(R Z1143 u88 88),Z5160,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z6574,Z1860,Z1860⟩,⟨(R (R Z2680 u120 120) u124 124),Z7492,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4319,Z518,Z518⟩,⟨Z1359,Z5377,Z1359,Z1359⟩,⟨(R u103 Z2057 103),Z6815,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z3066 60),(R Z7753 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4556,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),Z5653,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2259 60),Z7140,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4912,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1506 29),Z5954,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z7291 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3877,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1008 24),Z5067,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1789,(R (R Z6321 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4171,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1198 u88 88),Z5224,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z6731,Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),Z7589,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z555,Z4376,Z555,Z555⟩,⟨Z1408,Z5454,Z1408,Z1408⟩,⟨(R u106 Z2173 106),(R Z6855 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7799,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z4940,Z907,Z907⟩,⟨(R u29 Z1564 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7331 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z191,Z4066,Z191,Z191⟩,⟨(R Z1041 u88 88),Z5093,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1826,Z6386,Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,(R (R Z6779 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7689,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z575,Z4432,Z575,Z575⟩,⟨Z1425,Z5521,Z1425,Z1425⟩,⟨Z2198,Z6878,Z2198,Z2198⟩,⟨Z3351,(R Z7847 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z957,Z4970,Z957,Z957⟩,⟨Z1645,Z6130,Z1645,Z1645⟩,⟨Z2473,(R Z7382 u64 64),Z2473,Z2473⟩⟩,⟨⟨(R u72 Z277 72),Z4088,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1102,Z5128,Z1102,Z1102⟩,⟨Z1846,Z6518,Z1846,Z1846⟩,⟨Z2628,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z496,Z4276,Z496,Z496⟩,⟨Z1345,Z5334,Z1345,Z1345⟩,⟨(R u103 Z2016 103),Z6800,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3037 127),Z7736,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z607,Z4496,Z607,Z607⟩,⟨Z1451,Z5589,Z1451,Z1451⟩,⟨(R Z2236 u111 111),(R (R Z7077 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,Z5006,Z992,Z992⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z314,Z4138,Z314,Z314⟩,⟨(R Z1147 u88 88),Z5196,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z6594,Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R Z7500 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z525,Z4327,Z525,Z525⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6834,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7769,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4572,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z5663,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2269 106),Z7148,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4922,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5978,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2326 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3923,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1019,Z5075,Z1019,Z1019⟩,⟨(R u103 Z1798 103),(R (R Z6330 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4193,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5230,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1945,Z6744,Z1945,Z1945⟩,⟨(R u103 Z2829 103),Z7595,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z559,Z4384,Z559,Z559⟩,⟨Z1412,Z5464,Z1412,Z1412⟩,⟨(R u106 Z2177 106),Z6859,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3318,Z7804,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4952,Z922,Z922⟩,⟨(R u93 Z1581 93),Z6062,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z7347,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z4071,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5103,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z6410,Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z460,Z4220,Z460,Z460⟩,⟨(R u93 Z1299 93),Z5279,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,(R (R Z6784 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u113 Z2933 113),Z7707,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z585,Z4445,Z585,Z585⟩,⟨(R u60 Z1429 60),Z5527,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2211,(R (R Z6937 u16 16) u80 80),Z2211,Z2211⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,Z4980,Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),Z6146,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7402 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u72 Z284 72),Z4104,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1114,Z5138,Z1114,Z1114⟩,⟨Z1850,Z6542,Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u106 Z500 106),Z4295,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1349,Z5347,Z1349,Z1349⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6805 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z3044 127),Z7742,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4517,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1462 u124 124),Z5602,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2241 u111 111),Z7086,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z996 24),Z5016,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1736 u42 42),Z6242,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2514 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4144,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u24 Z1155 24),Z5202,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1868,Z6610,Z1868,Z1868⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7530 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z539,Z4334,Z539,Z539⟩,⟨Z1383,Z5425,Z1383,Z1383⟩,⟨(R u72 Z2074 72),Z6841,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7773,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4603,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5675,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,(R (R Z7194 u16 16) u80 80),Z2275,Z2275⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4926,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5998,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7302 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u72 Z178 72),Z4052,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1029,Z5079,Z1029,Z1029⟩,⟨Z1818,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4199,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u24 Z1212 24),Z5241,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1951,Z6751,Z1951,Z1951⟩,⟨(R u56 Z2841 56),Z7605,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z563,Z4400,Z563,Z563⟩,⟨(R u60 Z1417 60),Z5476,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2183 106),Z6863,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3325,Z7812,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4956,Z927,Z927⟩,⟨(R u93 Z1591 93),Z6078,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2446,Z7363,Z2446,Z2446⟩⟩,⟨⟨Z247,Z4077,Z247,Z247⟩,⟨(R u93 Z1082 93),Z5109,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6426,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,Z4254,Z476,Z476⟩,⟨Z1321,Z5314,Z1321,Z1321⟩,⟨Z1976,(R (R Z6788 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7718,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4452,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1433 60),Z5537,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2215,(R (R Z6944 u16 16) u80 80),Z2215,Z2215⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z983,Z4986,Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6173 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4126,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1138,Z5148,Z1138,Z1138⟩,⟨Z1855,Z6558,Z1855,Z1855⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4315,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1355,Z5367,Z1355,Z1355⟩,⟨Z2030,Z6810,Z2030,Z2030⟩,⟨(R u60 Z3056 60),Z7746,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4535,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5612,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,Z7129,Z2249,Z2249⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1000 24),Z5057,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u106 Z1753 106),Z6278,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2518 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4152,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1186,Z5210,Z1186,Z1186⟩,⟨(R Z1894 u39 39),(R Z6626 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2754 62),Z7537,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z544,Z4346,Z544,Z544⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6847 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7778,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5712,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u106 Z2283 106),(R (R Z7200 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,Z4909,Z750,Z750⟩,⟨(R u29 Z1503 29),Z5756,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z7257,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1005,Z5062,Z1005,Z1005⟩,⟨Z1773,(R (R Z6310 u16 16) u80 80),Z1773,Z1773⟩,⟨(R u49 Z2526 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4167,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1195 u88 88),Z5217,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6662,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u120 120),Z7582,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z550,Z4369,Z550,Z550⟩,⟨Z1402,Z5444,Z1402,Z1402⟩,⟨(R u106 Z2165 106),Z6852,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7793 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,Z4937,Z904,Z904⟩,⟨(R u29 Z1554 29),Z6030,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7315,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z4063,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1037 u88 88),Z5090,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1823,Z6374,Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4207,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5258,Z1254,Z1254⟩,⟨Z1962,(R (R Z6764 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u56 Z2852 56),Z7623,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z569,Z4425,Z569,Z569⟩,⟨(R u60 Z1422 60),Z5512,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2188 106),Z6874,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3335,Z7834,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z4967,Z934,Z934⟩,⟨Z1606,(R (R Z6110 u16 16) u80 80),Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7376 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4084,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1098 24),Z5121,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1839,Z6498,Z1839,Z1839⟩,⟨(R u113 Z2615 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z4270,Z491,Z491⟩,⟨Z1330,Z5328,Z1330,Z1330⟩,⟨(R u103 Z2010 103),Z6795,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7733,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4477,Z601,Z601⟩,⟨Z1445,Z5572,Z1445,Z1445⟩,⟨Z2229,(R (R Z7073 u16 16) u80 80),Z2229,Z2229⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z4997,Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6194,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,⟨(R Z1144 u88 88),Z5178,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1861,Z6578,Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z7494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨Z1360,Z5385,Z1360,Z1360⟩,⟨(R u103 Z2058 103),(R Z6817 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3067 60),(R Z7762 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4567,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z5654,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2260,Z7143,Z2260,Z2260⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4915,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5958,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2317 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3878,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1009,Z5068,Z1009,Z1009⟩,⟨(R Z1791 u39 39),(R (R Z6322 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4172,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1199 u88 88),Z5225,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z6734,Z1937,Z1937⟩,⟨Z2787,Z7590,Z2787,Z2787⟩⟩,⟨⟨Z556,Z4378,Z556,Z556⟩,⟨Z1409,Z5455,Z1409,Z1409⟩,⟨(R u106 Z2174 106),Z6856,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3300 127),Z7801,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z908,Z4941,Z908,Z908⟩,⟨(R u29 Z1565 29),Z6046,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7343,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z194,Z4068,Z194,Z194⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨Z1827,Z6390,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5268,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R (R Z6780 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7696 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z579,Z4433,Z579,Z579⟩,⟨(R u60 Z1426 60),Z5522,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,(R (R Z6932 u16 16) u80 80),Z2199,Z2199⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z959,Z4973,Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),Z6134,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2475,(R (R Z7398 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z281,Z4099,Z281,Z281⟩,⟨(R u24 Z1107 24),Z5129,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1847,Z6522,Z1847,Z1847⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7479 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z497,Z4278,Z497,Z497⟩,⟨Z1346,Z5335,Z1346,Z1346⟩,⟨(R u103 Z2019 103),Z6801,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3038 127),Z7738,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z611,Z4513,Z611,Z611⟩,⟨Z1453,Z5593,Z1453,Z1453⟩,⟨(R Z2237 u111 111),(R (R Z7078 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z5007,Z993,Z993⟩,⟨Z1725,Z6218,Z1725,Z1725⟩,⟨(R u113 Z2511 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z317,Z4139,Z317,Z317⟩,⟨Z1148,Z5197,Z1148,Z1148⟩,⟨Z1865,(R Z6598 u64 64),Z1865,Z1865⟩,⟨(R u113 Z2720 113),Z7516,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z529,Z4330,Z529,Z529⟩,⟨Z1380,Z5420,Z1380,Z1380⟩,⟨(R u103 (R u72 Z2065 72) 103),(R Z6838 u64 64),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7770,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z696,Z4599,Z696,Z696⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2270 106),(R Z7166 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4923,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5986,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7299 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u72 Z172 72),Z3954,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1023,Z5076,Z1023,Z1023⟩,⟨Z1800,(R (R Z6334 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2550 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4194,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u24 Z1206 24),Z5236,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1946,Z6745,Z1946,Z1946⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7596 u64 64),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z560,Z4385,Z560,Z560⟩,⟨Z1413,Z5467,Z1413,Z1413⟩,⟨(R u106 Z2178 106),Z6860,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,Z4953,Z923,Z923⟩,⟨(R u93 Z1582 93),Z6066,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z7348,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5104,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6414,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z4231,Z465,Z465⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨Z1972,(R (R Z6785 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2934 113),Z7709,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4446,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,Z5532,Z1430,Z1430⟩,⟨Z2212,(R (R Z6938 u16 16) u80 80),Z2212,Z2212⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4981,Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),Z6150,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7403 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u72 Z285 72),Z4122,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1120,Z5139,Z1120,Z1120⟩,⟨Z1852,Z6546,Z1852,Z1852⟩,⟨(R u60 Z2648 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4296,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1351,Z5353,Z1351,Z1351⟩,⟨(R (R u103 Z2027 103) u111 111),Z6807,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z3049 u124 124),Z7743,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z615,Z4519,Z615,Z615⟩,⟨(R Z1463 u124 124),Z5603,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2242,Z7097,Z2242,Z2242⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z5023,Z997,Z997⟩,⟨(R Z1737 u42 42),Z6258,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2515 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4146,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u24 Z1158 24),Z5203,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1869,Z6614,Z1869,Z1869⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7532,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z541,Z4335,Z541,Z541⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨Z2083,Z6842,Z2083,Z2083⟩,⟨(R u62 Z3175 62),Z7774,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4604,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5693,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,(R (R Z7195 u16 16) u80 80),Z2277,Z2277⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4927,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z6010,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u72 Z179 72),Z4054,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1030,Z5082,Z1030,Z1030⟩,⟨Z1819,Z6350,Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4200,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5242,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1953,Z6755,Z1953,Z1953⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7607,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z564,Z4402,Z564,Z564⟩,⟨Z1418,Z5494,Z1418,Z1418⟩,⟨(R u106 Z2184 106),Z6864,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3327,Z7815,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z4957,Z930,Z930⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6082,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2456 u64 64),Z7365,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z256,Z4078,Z256,Z256⟩,⟨(R u93 Z1083 93),Z5110,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z6430,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4256,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1322,Z5317,Z1322,Z1322⟩,⟨(R u103 Z2004 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7724,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z593,Z4469,Z593,Z593⟩,⟨Z1440,Z5542,Z1440,Z1440⟩,⟨Z2217,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2217,Z2217⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z984,Z4991,Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4128,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1139,Z5151,Z1139,Z1139⟩,⟨Z1856,Z6562,Z1856,Z1856⟩,⟨(R Z2677 u120 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 Z505 106),Z4316,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1356,Z5368,Z1356,Z1356⟩,⟨(R u56 Z2042 56),Z6811,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z3060 60),(R Z7747 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4536,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5619,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2250 60),Z7134,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1001 24),Z5058,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z1755 106),(R (R Z6294 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2519 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4154,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6630,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z7556 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z545,Z4347,Z545,Z545⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z6848,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7780,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4905,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5719,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2293 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32420 ok32420)
