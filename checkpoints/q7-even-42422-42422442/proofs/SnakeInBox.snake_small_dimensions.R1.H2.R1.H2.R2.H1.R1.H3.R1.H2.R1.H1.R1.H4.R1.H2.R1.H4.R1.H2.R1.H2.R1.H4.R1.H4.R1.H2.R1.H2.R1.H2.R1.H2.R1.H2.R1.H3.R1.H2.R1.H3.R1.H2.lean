import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007731) (lf 8781695096670051434518) (lf 57349)) (node (lf 1368227) (lf 98966985670684) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 963875879145439260) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 140748629434406) (lf 6510321741) (lf 6510321741))) (node (node (lf 1122313) (lf 3514795) (lf 1153056755543883812) (lf 1122313)) (node (lf 11068532857727317475340) (lf 918844288233209928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1108004265991782488) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3473723) (lf 1107993268392165444) (lf 9731956871)) (node (lf 16308936883) (lf 7379508356586416799760) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 738675560167014408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1153022668803866632) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 7379562404179991855128) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 828747553519894548) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 1153049057351761932) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 7305739405685070168100) (lf 1335435)) (node (lf 1026919682161262724) (lf 123158389325852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309039) (lf 1008923970718318620) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 1098979474550980664) (lf 778327) (lf 778327))) (node (node (lf 684626317392527492) (lf 3162391) (lf 140748629082150) (lf 684626317392527492)) (node (lf 130303739076749) (lf 1144026463994478627) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 8265060178308352278580) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 1099008061853302892) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 3211591) (lf 9076843028238220197958) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 9298059812248247402512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528078) (lf 1071941932593037320) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127590605) (lf 140746615816200) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 9371864807339775852568) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566579) (lf 9076536752677232869390) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 10000343173) (lf 9445881521099734106334) (lf 9076680879959936892964) (lf 10000343173)) (node (lf 3825524773) (lf 1080958479508570156) (lf 3825524773) (lf 3825524773)) (node (lf 141300197744825) (lf 8264952087519248678956) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 1130538759554515012) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 24740152582155) (lf 3211559) (lf 8707755016679445807160) (lf 24740152582155)) (node (lf 16040452263) (lf 6641512492847125954576) (lf 16040452263) (lf 16040452263)) (node (lf 99135754527523827993837576) (lf 9371954895824997842998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 1152998479547695112) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182836929063844724740) (lf 3424599) (lf 9076861052532334362712) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 774702701744455704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755344) (lf 828739305504964620) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13503584177088541573222) (lf 6789077436038792790028) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1946329101) (lf 79169333723152) (lf 1946329101) (lf 1946329101)) (node (lf 105565532897432) (lf 963864884028997660) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272279) (lf 137999715794980) (lf 15101272279) (lf 15101272279)) (node (lf 8523800631) (lf 7231862348601457147924) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 1157564759124345024) (lf 140748494864420) (lf 2617368583)) (node (lf 3154485291) (lf 963877534855512118) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512800755778) (lf 7527082325669036064814) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892547) (lf 127553751547984) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3506479) (lf 9003074058645175894072) (lf 112711552868493)) (node (lf 16174653585) (lf 963849490866077712) (lf 16174653585) (lf 16174653585)) (node (lf 1044953874296242312) (lf 9298239987019668127816) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 109412288176133265261412394) (lf 8781388844198808289288) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84023517546404981246148614) (lf 3162467) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 8264916047727113371672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564237461) (lf 738675560569667598) (lf 14564237461) (lf 14564237461)) (node (lf 62129856946281) (lf 1153012773467504652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 794689) (lf 89620398440472) (lf 794689) (lf 794689)) (node (lf 1564827) (lf 864790088797028380) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1130504672680280102) (lf 1827037) (lf 1827037)) (node (lf 7986913369) (lf 6789140491931134230550) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 286739) (lf 2056435) (lf 1153052356557783062) (lf 286739)) (node (lf 3557138469) (lf 105564055535644) (lf 3557138469) (lf 3557138469)) (node (lf 12953559221) (lf 1144019866924613660) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 891813891691561016) (lf 6241755165) (lf 6241755165))) (node (node (lf 1677860873) (lf 3227913) (lf 8707691956389057855526) (lf 1677860873)) (node (lf 11611234469) (lf 1008916274136809539) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 9298239972726016966702) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445))) (node (node (lf 783705509597364358) (lf 3408193) (lf 9003056050843736145988) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 7379517363785671557136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 1130504670667014152) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 8560172030501967134728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5972893719) (lf 3277173) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 8855301930079440338968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1062934734143586324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 1153056753933271052) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 138549404860444) (lf 6912598055) (lf 6912598055)) (node (lf 8523341871) (lf 1080987063388209180) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 891820488761327684) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803498022609030) (lf 3473693) (lf 1153049059096592422) (lf 900803498022609030)) (node (lf 61026049810447) (lf 1080987066810892384) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259986953) (lf 9371954894725486215220) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 140754334613612) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724123619464) (lf 3342663) (lf 1062968266563715152) (lf 79724123619464)) (node (lf 101716973740181) (lf 8855355968876922372112) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 1107970729612066824) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 8781695088973470040072) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 119309428007063) (lf 3506557) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639449) (lf 8855446045267516456984) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 140754333909014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798452) (lf 8560117990604973473806) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 7046897703) (lf 819750800632234030) (lf 7046897703) (lf 7046897703)) (node (lf 17248559293) (lf 7527172396562072010796) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 972886381565771846) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3375401) (lf 1071957873766563896) (lf 42333143965709)) (node (lf 96218744414351) (lf 7895891089861657165840) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 9298077853035035983936) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 8707502788712033533960) (lf 7584161865) (lf 7584161865))) (node (node (lf 12147925139) (lf 3277145) (lf 9076861061328427384936) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 864774695634042904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761491) (lf 1130512367516958732) (lf 1761491) (lf 1761491)) (node (lf 16175194347) (lf 7305649320498383061004) (lf 16175194347) (lf 16175194347))) (node (node (lf 188431) (lf 810737552788455440) (lf 188431) (lf 188431)) (node (lf 499755) (lf 1144008871808172060) (lf 499755) (lf 499755)) (node (lf 123709622509721) (lf 1130531060825522212) (lf 123709622509721) (lf 123709622509721)) (node (lf 113039213249465437307715638) (lf 8560027921910960783380) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4765048839) (lf 1157563658807279808) (lf 9076770951952484466724) (lf 4765048839)) (node (lf 7181033515) (lf 900825483422752832) (lf 7181033515) (lf 7181033515)) (node (lf 11953940561512599404548) (lf 8264961095818015064110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 138004682096720) (lf 1925283) (lf 1925283))) (node (node (lf 7527046280383705464964) (lf 3391797) (lf 9076897063737167347768) (lf 7527046280383705464964)) (node (lf 131953073684624) (lf 1143993478645252112) (lf 131953073684624) (lf 131953073684624)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 747672310303211528) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879239) (lf 3342691) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 7084333434206809341976) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482261) (lf 1130511268139532302) (lf 16443482261) (lf 16443482261)) (node (lf 13577312605488510992464) (lf 7969822179145682452492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6509797393) (lf 864774695835664408) (lf 6509797393) (lf 6509797393)) (node (lf 2056371) (lf 1080962874132037660) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 137999850012710) (lf 1810587) (lf 1810587)) (node (lf 7986683961) (lf 7969732112650693017622) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347516) (lf 747687703466000420) (lf 1204357)) (node (lf 29140078338053) (lf 109955995164700) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091061) (lf 1080973869248479260) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 972878684984377400) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 1153022670817132582) (lf 79791760533807327459983364)) (node (lf 12684992677) (lf 1135017070347386952) (lf 12684992677) (lf 12684992677)) (node (lf 15503777927) (lf 8264961099116549947444) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1099005862830047336) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3547567) (lf 972886377069412422) (lf 44531361898509)) (node (lf 64325255864371) (lf 8855256889685120040976) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 85221278613512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 7969885227341442498568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825410069) (lf 3408249) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 8265042148516679974936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 738672810515529750) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896691) (lf 6789140487533087719438) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 14093884496544902398014) (lf 1153022670682914852) (lf 2483101701)) (node (lf 100617059360903) (lf 139646432993308) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 1144046255204073500) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 972885282054144068) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3490079) (lf 1153055656166457382) (lf 2885804043)) (node (lf 11142328842320922066958) (lf 1135030264486920288) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333745221) (lf 8855337975369133785142) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 140754334679156) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3391821) (lf 1099005860212703312) (lf 10134659219)) (node (lf 103916265447589) (lf 8855401004873196158992) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 1130481581190922252) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 9076861008551869251592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119309428007049) (lf 3408255) (lf 119309428007049) (lf 119309428007049)) (node (lf 466969) (lf 9372026936926361485336) (lf 466969) (lf 466969)) (node (lf 53332287348809) (lf 828752501791981604) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 1153049057485979662) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 9076689887159191650340) (lf 13221798021)) (node (lf 7046733833) (lf 1008913530592428078) (lf 7046733833) (lf 7046733833)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1062958374113345606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000833945388945089052676) (lf 3375405) (lf 9002983986652628320312) (lf 81000833945388945089052676)) (node (lf 12953444525) (lf 9371630615761105649680) (lf 12953444525) (lf 12953444525)) (node (lf 119310502109321) (lf 9371954901322555981888) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 6789077433839769534472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12147925125) (lf 3490139) (lf 1153056760107286632) (lf 12147925125)) (node (lf 31339772698647) (lf 1008889885857382424) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130531059214909452) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 8707601870102859120652) (lf 16175194287) (lf 16175194287))) (node (node (lf 237585) (lf 918841536031588368) (lf 237585) (lf 237585)) (node (lf 11585104751533025017898) (lf 900815587817930780) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14564270233) (lf 1130534359360454692) (lf 14564270233) (lf 14564270233)) (node (lf 140204310323383) (lf 8560117993903508357140) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 15772000427) (lf 1008911876090257472) (lf 15772000427) (lf 15772000427)) (node (lf 13490495621) (lf 8265042160611307880494) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 17181925456) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3408183) (lf 7969885260326791331908) (lf 1171471)) (node (lf 3691421747) (lf 8264916043329066860560) (lf 3691421747) (lf 3691421747)) (node (lf 15772246155) (lf 9372026976508780085344) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613))) (node (node (lf 819738705199775878) (lf 3162479) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 9371729699350954491928) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691476) (lf 1062934733740933134) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1657386792527921232) (lf 9002839847275296391180) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6510092305) (lf 1008889885857701912) (lf 6510092305) (lf 6510092305)) (node (lf 9224227824150015983770) (lf 900819985864507420) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1130531060959739942) (lf 1826971) (lf 1826971)) (node (lf 7047159865) (lf 9002749780780306956310) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 9002758795676143108132) (lf 1204359)) (node (lf 125906229502117) (lf 112163272884252) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 1008918473160097820) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1062950677531951160) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432581) (lf 3244303) (lf 1153030367398641702) (lf 84122371432581)) (node (lf 15906349229) (lf 1080976071694614604) (lf 15906349229) (lf 15906349229)) (node (lf 48933166964805) (lf 8265006135112823734324) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 140753058881640) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3260741) (lf 140750776565830) (lf 1140957193)) (node (lf 64325255864341) (lf 8855301925681393827856) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 1044920334828765192) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823917) (lf 1153030365385375752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972893705) (lf 3539321) (lf 5972893705) (lf 5972893705)) (node (lf 3825655861) (lf 7896125281440327368728) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 891797948437413910) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 7969732108252646506510) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630618117) (lf 141304358953183) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 1035927981531652258) (lf 918828892922937388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1144019871287656622) (lf 8264925065921484406828) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738600517712) (lf 1062957274601717828) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3195173) (lf 8560172056890246201400) (lf 11476787339)) (node (lf 11745452175) (lf 1135039058432458864) (lf 11745452175) (lf 11745452175)) (node (lf 48933703852041) (lf 8855401025763917086774) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 3244369) (lf 140753326932048) (lf 29139004465171)) (node (lf 134702591025317) (lf 9298167898639304491024) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192721) (lf 738667312957390860) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929839) (lf 6789041407241773760524) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878684850667656) (lf 3539327) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 819749693805658140) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288969) (lf 891802896575283236) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 6051207677487115059220) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543577607) (lf 141304224686273) (lf 1062939679261327396) (lf 1543577607)) (node (lf 10920940896786177097736) (lf 1008905279020490804) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3506477) (lf 9003056044246666379320) (lf 112709673787531)) (node (lf 16174817455) (lf 819734300642738192) (lf 16174817455) (lf 16174817455)) (node (lf 972888033719779464) (lf 8265105225299742343240) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957033582792) (lf 738665111048454152) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5838675991) (lf 3440993) (lf 1153056760375722092) (lf 5838675991)) (node (lf 65424633258023) (lf 6420241640352802766872) (lf 65424633258023) (lf 65424633258023)) (node (lf 14161584277) (lf 1130538755796418572) (lf 14161584277) (lf 14161584277)) (node (lf 16040911023) (lf 6789149493632830849036) (lf 16040911023) (lf 16040911023))) (node (node (lf 532505) (lf 1008913528579162128) (lf 532505) (lf 532505)) (node (lf 1548443) (lf 1080959575597105180) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 140748495216676) (lf 761939) (lf 761939)) (node (lf 1144050111280234678) (lf 9076861015148939018260) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 9003074047650059616292) (lf 11208417415)) (node (lf 1417261) (lf 1144019869408149568) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8855355985369596788782) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1130533263338471512) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448974183116652550) (lf 3522871) (lf 1153030369411907652) (lf 9961448974183116652550)) (node (lf 7717969971) (lf 7895990169053459496976) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162629) (lf 698136016694919176) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662957) (lf 7969822176946659196936) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 963870386017198214) (lf 3375473) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669463) (lf 8855247886883911794712) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 140747891392526) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 8560181039900245147660) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 319523) (lf 94568939094044) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 1080963973643681820) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 1130534359494672422) (lf 2056395) (lf 2056395)) (node (lf 1693418338057388088) (lf 8560036930209727168534) (lf 1693418338057388088) (lf 1693418338057388088)))))) (node (node (node (node (node (lf 90117) (lf 1007723) (lf 1153049058022850582) (lf 90117)) (node (lf 1400995) (lf 98960543219740) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 1008911876090232860) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 140754334040102) (lf 8389402717) (lf 8389402717))) (node (node (lf 1140924423) (lf 3547567) (lf 7231952430489609371686) (lf 1140924423)) (node (lf 11068532865973856059404) (lf 963880282359513160) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736550504384708614) (lf 8855446057362144362542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1130538760896692312) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745239183) (lf 3522875) (lf 140750642348100) (lf 11745239183)) (node (lf 12282388627) (lf 7527082309176361648144) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 747682759421771784) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 7305793433487435923464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346069) (lf 3506545) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 7527136356769936703512) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 972862741596012564) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952557) (lf 9076861010750892507148) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1597579) (lf 9445872513900345131196) (lf 828752496758816804) (lf 1597579)) (node (lf 8412526040113556504708) (lf 131952334995484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516151) (lf 1080981565829988380) (lf 516151) (lf 516151)) (node (lf 1040479) (lf 1130537659237564472) (lf 1040479) (lf 1040479))) (node (node (lf 7379382255801213173892) (lf 3277079) (lf 8560262118987189125158) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 9371864822732938641460) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1130537662727225452) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956877) (lf 3227975) (lf 1153049061244076102) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 9371846788543219826704) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 130856783495310) (lf 1130534357481406472) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127590573) (lf 8560262102494514708488) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 8265105198911463276568) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 1107970730551590934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679221) (lf 1153011674090078222) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 11074084997) (lf 9445881521099734106302) (lf 1153029267752779812) (lf 11074084997)) (node (lf 2617548809) (lf 1080971124496269356) (lf 2617548809) (lf 2617548809)) (node (lf 17248559295) (lf 9297969755648862617644) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668572) (lf 140754334285892) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42333143932939) (lf 3227943) (lf 972878680488017976) (lf 42333143932939)) (node (lf 12819226767) (lf 7084234350616960499728) (lf 12819226767) (lf 12819226767)) (node (lf 119310502125765) (lf 7896107289032050409536) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 6051171642093026263048) (lf 1908841) (lf 1908841))) (node (node (lf 10182836931263069331460) (lf 3490135) (lf 1153051261475323992) (lf 10182836931263069331460)) (node (lf 9002857885867424759972) (lf 783709901133414424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078722576) (lf 1130504670935449612) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503521126143666995246) (lf 6125057699778824273932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6241361933) (lf 107212047613968) (lf 6241361933) (lf 6241361933)) (node (lf 105565532881048) (lf 1008900880973791260) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564384969) (lf 972867689868099620) (lf 14564384969) (lf 14564384969)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4764852231) (lf 1157564759124213952) (lf 8560262117887677497380) (lf 4764852231)) (node (lf 3020251147) (lf 1008906378532118582) (lf 3020251147) (lf 3020251147)) (node (lf 11953832472922519257092) (lf 8264952088618760306734) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892515) (lf 138004279394384) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3277107) (lf 9076861034940148318264) (lf 112711552835717)) (node (lf 16174817425) (lf 1008885487810871312) (lf 16174817425) (lf 16174817425)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9002749773083725561864) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 3195235) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 8855211858086892765208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449493) (lf 747682759824424974) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946257) (lf 7231952416195958210572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946361873) (lf 83567380234264) (lf 1946361873) (lf 1946361873)) (node (lf 2056383) (lf 900818886352863260) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 1130511269750145062) (lf 1810643) (lf 1810643)) (node (lf 7986913337) (lf 7231862349700968775702) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056427) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 3020201989) (lf 105557613084700) (lf 3020201989) (lf 3020201989)) (node (lf 12953559213) (lf 918844280247222300) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1130512370469748792) (lf 8389369885) (lf 8389369885))) (node (node (lf 40133852274697) (lf 3326217) (lf 8781478932684030279718) (lf 40133852274697)) (node (lf 11611234445) (lf 1008916280780783688) (lf 11611234445) (lf 11611234445)) (node (lf 127008023060679) (lf 9372026949020989390894) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 3440961) (lf 9076843027138708570180) (lf 1187857)) (node (lf 1482805) (lf 7527091316375616405520) (lf 1482805) (lf 1482805)) (node (lf 1062970472097464516) (lf 882790748243132424) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 9076680864566774104072) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759301641) (lf 3252619) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 9298023787849274884120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1130533258775068692) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 6051198666989325418510) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 2089087) (lf 8781478931584518651940) (lf 1089541)) (node (lf 3691307015) (lf 138546787147804) (lf 3691307015) (lf 3691307015)) (node (lf 1040447) (lf 1135030259721961500) (lf 1040447) (lf 1040447)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031))) (node (node (lf 900803498022609028) (lf 3490077) (lf 9076861025044543668262) (lf 900803498022609028)) (node (lf 61026049777679) (lf 1080987063388209219) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852101) (lf 8265006136212335362102) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 1099009161364930670) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3375433) (lf 1108004263508508752) (lf 1204243)) (node (lf 134702591025331) (lf 9298077826646756917264) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 1130538755527983112) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 9076842994153359736840) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 9298167903037351002136) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061472918) (lf 747687708499165220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549875) (lf 8781478919489890746382) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221601413) (lf 141304359002353) (lf 8707755005684329529380) (lf 13221601413)) (node (lf 7046750217) (lf 864786796906020910) (lf 7046750217) (lf 7046750217)) (node (lf 17248559289) (lf 8265042159511796252716) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 1130522267014070342) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3424553) (lf 1107986671322398776) (lf 42334217707533)) (node (lf 131403384971407) (lf 8264825971336519286800) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 860233) (lf 6789068426640514777096) (lf 860233) (lf 860233))) (node (node (lf 99516071190661) (lf 3359067) (lf 1153051262549065832) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 900803493189877784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990867) (lf 85221547048972) (lf 1990867) (lf 1990867)) (node (lf 140203907735783) (lf 738667310071709708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 778255) (lf 819744752043212816) (lf 778255) (lf 778255)) (node (lf 516147) (lf 810743593928343580) (lf 516147) (lf 516147)) (node (lf 119311441666201) (lf 1062939682415673380) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310421719) (lf 6789149498030877360148) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 1153040262869221412) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 918839888039215168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758963909) (lf 8265006131814288850990) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 138005084799056) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401546) (lf 3424565) (lf 1153055657374416952) (lf 918828891648401546)) (node (lf 131954281660560) (lf 7379472327789397770256) (lf 131954281660560) (lf 131954281660560)) (node (lf 13758980235) (lf 8855446079352376918102) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7969741112153366380552) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 3359083) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8264925054926368129048) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 137998239399950) (lf 16443285653) (lf 16443285653)) (node (lf 1657386792662171752) (lf 8560117989505461846028) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 4362280977) (lf 878307490654584856) (lf 4362280977) (lf 4362280977)) (node (lf 1400987) (lf 1135006070465789980) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 972868789379727398) (lf 1827027) (lf 1827027)) (node (lf 7852597337) (lf 8560027923010472411158) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1335429) (lf 14020088513050675216444) (lf 7969741127546529169444) (lf 1335429)) (node (lf 55528894341157) (lf 109964249595932) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 1135017065582231580) (lf 16980091053) (lf 16980091053)) (node (lf 1810637) (lf 1130522266074546232) (lf 1810637) (lf 1810637))) (node (node (lf 84122371432583) (lf 3260685) (lf 882796791798988838) (lf 84122371432583)) (node (lf 11611185293) (lf 963882476215304259) (lf 11611185293) (lf 11611185293)) (node (lf 8486466154191170060422) (lf 8855256909476329340980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973577) (lf 3178821) (lf 1044943972181082182) (lf 1140973577)) (node (lf 64324987412517) (lf 7527136352371890192400) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097415308) (lf 137997836746760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 8560181037701221892104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5972893717) (lf 3424633) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 8855337958876459368472) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 747682760361295894) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630585349) (lf 14093884496544365527102) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 127005875364007) (lf 139651063988252) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 1144052852273938460) (lf 12819292335) (lf 12819292335)) (node (lf 6510321753) (lf 1130522266879852612) (lf 6510321753) (lf 6510321753))) (node (node (lf 9597722763) (lf 3522847) (lf 1153056755678101542) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1144037461594194016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933166948361) (lf 8265060179407863906358) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 140753998405750) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3490125) (lf 1108013059601662032) (lf 12013723795)) (node (lf 103916265447573) (lf 9298122862643030704144) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 1130484879725854732) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 1153051256106614792) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 828746454143238280) (lf 3441023) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 9372080980121890029592) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 828752499644497956) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 9076861011850404134926) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 1153030367264423972) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 1144009973803499566) (lf 7046897673) (lf 7046897673)) (node (lf 614467) (lf 9298077842039919706156) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130533262130511942) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3391789) (lf 9076770962947600744504) (lf 81000834017446539126980612)) (node (lf 11745468561) (lf 774698303697944592) (lf 11745468561) (lf 11745468561)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582820) (lf 8707538817509052563464) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 810731505810817156) (lf 3539291) (lf 9076870070726705397868) (lf 810731505810817156)) (node (lf 65424767508519) (lf 1080947480969052184) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564352197) (lf 1062934733606715404) (lf 14564352197) (lf 14564352197)) (node (lf 17114718443) (lf 8781388846397831544844) (lf 17114718443) (lf 17114718443))) (node (node (lf 532509) (lf 1008885487810928656) (lf 532509) (lf 532509)) (node (lf 1564861) (lf 918829986595848220) (lf 1564861) (lf 1564861)) (node (lf 123709622395033) (lf 1098968479434702884) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310192311) (lf 8707691946493453205524) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 9076843009546522525732) (lf 10134610055)) (node (lf 11745452171) (lf 1008913531800387648) (lf 11745452171) (lf 11745452171)) (node (lf 15369609413) (lf 8855337970971087274030) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 1044953871208480856) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154255887) (lf 3424567) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 3557187603) (lf 8855211853688846254096) (lf 3557187603) (lf 3557187603)) (node (lf 1679437) (lf 9372081019704308629600) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 7231952413996934955016) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 963853893275631750) (lf 3285391) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505339063) (lf 7084360455804573614104) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070428668052) (lf 1130533258372415502) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507192107241) (lf 9076626823570268815372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10625756967207180632080) (lf 1008913529116033048) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1548349) (lf 918834384642424860) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825560) (lf 9076536757075279380502) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 9076545771971115532324) (lf 1335431)) (node (lf 810742502000967812) (lf 117653516083228) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592303) (lf 1080976068271767580) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 1130533261190987832) (lf 8523620447) (lf 8523620447))) (node (node (lf 110510650499205) (lf 3260687) (lf 1044926379995037734) (lf 110510650499205)) (node (lf 15906218125) (lf 1080976073842098252) (lf 15906218125) (lf 15906218125)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 140754334580840) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 3293509) (lf 8560262136579375169606) (lf 44531361882121)) (node (lf 64324987297813) (lf 7896107262643771342864) (lf 64324987297813) (lf 64324987297813)) (node (lf 130856783528134) (lf 1130531058946473992) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091597) (lf 1044909887320621064) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5973155865) (lf 3187075) (lf 5973155865) (lf 5973155865)) (node (lf 4362543159) (lf 8265060162915189489688) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 1044920335768289302) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630683653) (lf 141304358953151) (lf 8707745998485074772004) (lf 4630683653)) (node (lf 1035923583015338118) (lf 918841537910636588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 8855220876281263800364) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 1130533261996294212) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624270987) (lf 3260709) (lf 8707746009480191049784) (lf 13624270987)) (node (lf 16040452267) (lf 1135039060579942512) (lf 16040452267) (lf 16040452267)) (node (lf 57729796874249) (lf 9371909859828724056118) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 7231754255613330292744) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 3342673) (lf 9076843038133824847960) (lf 29139004465157)) (node (lf 134702591025301) (lf 9371954874934276915216) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 747682759690207244) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856897071) (lf 8707502790911056789516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 972878684850651272) (lf 105564055560256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 864785690750451740) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 1130512369127571492) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 141304224555201) (lf 1071946878650286116) (lf 2617319431)) (node (lf 1333122668064718856) (lf 1008913530995081268) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 140754334302278) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3359023) (lf 9076843020541638803512) (lf 112711552835723)) (node (lf 16174669969) (lf 864770297587531792) (lf 16174669969) (lf 16174669969)) (node (lf 1044945627757707400) (lf 8855446071655795523656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957033566408) (lf 7969732104954111623176) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5838659603) (lf 3473761) (lf 5838659603) (lf 5838659603)) (node (lf 34638307581975) (lf 7084324427007554584600) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443400341) (lf 140747891376140) (lf 16443400341) (lf 16443400341)) (node (lf 17114718383) (lf 747674509326467084) (lf 17114718383) (lf 17114718383))) (node (node (lf 794649) (lf 1080953530431176720) (lf 794649) (lf 794649)) (node (lf 2056381) (lf 1135002771930857500) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 140754334023716) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 1153051256911921172) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 9076861023945032040484) (lf 13355901063)) (node (lf 59926403915789) (lf 918844280247222307) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504451858498) (lf 9371864819434403758126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 1071975468972752984) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 3359035) (lf 972885277557784644) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 8264925050528321617936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 8560117987306438590472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870385950048390) (lf 3408241) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 7896026202248525037592) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 140754333843470) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194345) (lf 1044912086343876620) (lf 16175194345) (lf 16175194345))) (node (node (lf 352291) (lf 107213926793244) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 1135007169977434140) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1130537658029604902) (lf 1663131) (lf 1663131)) (node (lf 1693417238545760312) (lf 1153012774138593302) (lf 1693417238545760312) (lf 1693417238545760312)))))) (node (node (node (node (node (lf 155653) (lf 2072827) (lf 9076861016248450646038) (lf 155653)) (node (lf 1466531) (lf 100060054863900) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 1080969471201902620) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 882806692436803640) (lf 6510321693) (lf 6510321693))) (node (node (lf 1140924421) (lf 3178761) (lf 828753596270444582) (lf 1140924421)) (node (lf 90673421238057828838834188) (lf 1008916274136809507) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430052551) (lf 9298167915131978907694) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 140751984877656) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3350935) (lf 8560262135479863541828) (lf 11745222795)) (node (lf 16308953267) (lf 7896017190651223769104) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 882780299124572168) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1677910025) (lf 3539313) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 7896071238244798824472) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 1044920335634071572) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952553) (lf 1153051256375050252) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 7969822192339821985828) (lf 1335443)) (node (lf 1368103) (lf 131948912074780) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 1135024762163740700) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1130538758749208632) (lf 15101321431) (lf 15101321431))) (node (node (lf 900799099506311300) (lf 3375389) (lf 8707908129171172032550) (lf 900799099506311300)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 8855446060660679245876) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1108015261108060268) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 3260743) (lf 9076861042636729712710) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 7896125277042280857616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978770662473870) (lf 1098963530357309448) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307497500845) (lf 1153040260990173192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094462601) (lf 3441021) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 8855401009271242670104) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 140747891458070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 6789149494732342476814) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 891802891542118436) (lf 13221568645)) (node (lf 7046750245) (lf 1135001675037114412) (lf 7046750245) (lf 7046750245)) (node (lf 12953559225) (lf 8264961094718503436332) (lf 12953559225) (lf 12953559225)) (node (lf 140752589668568) (lf 108862053679174) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 42334217674763) (lf 3309863) (lf 1044936275599687736) (lf 42334217674763)) (node (lf 16040583343) (lf 7379382255796850196496) (lf 16040583343) (lf 16040583343)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 6789041405042750504968) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190675) (lf 3539287) (lf 9076897081329353392216) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 810731499300290584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901350691461164236816) (lf 882790748511567884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503584177088541540398) (lf 6789140486433576091660) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 6241624093) (lf 774708755769425936) (lf 6241624093) (lf 6241624093)) (node (lf 516157) (lf 1080958476085461020) (lf 516157) (lf 516157)) (node (lf 14564384921) (lf 1130522264732368932) (lf 14564384921) (lf 14564384921)) (node (lf 7986667575) (lf 738671708118220820) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 9482770506746634698944) (lf 8707836070477622345764) (lf 2617434119)) (node (lf 7181017131) (lf 1008913531129298998) (lf 7181017131) (lf 7181017131)) (node (lf 97926681079912863791333380) (lf 7527091332868290822190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 129752774836304) (lf 1990891) (lf 1990891))) (node (node (lf 774698310208405636) (lf 3326259) (lf 1153051259327840312) (lf 774698310208405636)) (node (lf 105564794618000) (lf 1080943082922541072) (lf 105564794618000) (lf 105564794618000)) (node (lf 7181279307) (lf 8855446073854818779212) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 1153011673687425032) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 3260771) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 9297933715856727310360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443482309) (lf 1130494775464869902) (lf 16443482309) (lf 16443482309)) (node (lf 62129856913489) (lf 7305739392490930634764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4362313753) (lf 107212584484888) (lf 4362313753) (lf 4362313753)) (node (lf 1466539) (lf 918833285130780700) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1130512369261789222) (lf 1810635) (lf 1810635)) (node (lf 7986815065) (lf 7305649325995941199894) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 7231871364596804927524) (lf 1106053)) (node (lf 6778363941) (lf 107215269134364) (lf 6778363941) (lf 6778363941)) (node (lf 16980123837) (lf 963880277192015900) (lf 16980123837) (lf 16980123837)) (node (lf 1843421) (lf 101165472284728) (lf 1843421) (lf 1843421))) (node (node (lf 4899086345) (lf 3178765) (lf 9002839861568947552294) (lf 4899086345)) (node (lf 15906218155) (lf 1080973874818842696) (lf 15906218155) (lf 15906218155)) (node (lf 15503909063) (lf 9372080992216517935150) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1071984265065775208) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3473729) (lf 1153049061109858372) (lf 9346855575561)) (node (lf 31339638579237) (lf 7896026197850478526480) (lf 31339638579237) (lf 31339638579237)) (node (lf 990904631520952460) (lf 1130511267736879112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873069) (lf 1153029265873731592) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346057) (lf 3309943) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 9371810764144247308312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 140754333892628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 6051207674188580175886) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 872488965) (lf 14093884496544902529118) (lf 9002839860469435924516) (lf 872488965)) (node (lf 6912663591) (lf 138551552344092) (lf 6912663591) (lf 6912663591)) (node (lf 12953575607) (lf 1144037459110920220) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 107762542051396) (lf 17114587351) (lf 17114587351))) (node (node (lf 1138699) (lf 3359007) (lf 1153051258119880742) (lf 1138699)) (node (lf 11142112669538808283150) (lf 1080987068958376032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874309) (lf 8855301946572114755638) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1108016360619688046) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3408201) (lf 140751984590928) (lf 1543675923)) (node (lf 99517816152213) (lf 9371864802941729341456) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 140747891343368) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1153049057083326472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (node (lf 532537) (lf 9371954879332323426328) (lf 532537) (lf 532537)) (node (lf 9076798001593970114710) (lf 747687706351681572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576181) (lf 9002839848374808018958) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 141304359002337) (lf 8781541981979301953572) (lf 11074183301)) (node (lf 3825508361) (lf 1008901984982138926) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620231151800) (lf 8855337969871575646252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1044943975603830854) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3457321) (lf 140749837041720) (lf 42334217805837)) (node (lf 131403384938639) (lf 8855121781696298680336) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 8855446067257749012544) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 7969660047360073564168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876933) (lf 3391835) (lf 9076870068527682142312) (lf 10268876933)) (node (lf 1499191) (lf 918817891967795224) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 137998105182220) (lf 1728659) (lf 1728659)) (node (lf 16175194343) (lf 7969732107153134878732) (lf 16175194343) (lf 16175194343))) (node (node (lf 1288081174635397134) (lf 864780748316999696) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 516139) (lf 819750793317302300) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 1130533259848810532) (lf 15101272265) (lf 15101272265)) (node (lf 140204310421687) (lf 8560036929110215540756) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 11745468587) (lf 963875879145463872) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 8855301942174068244526) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 138005219033168) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3473717) (lf 1153056756886061112) (lf 918828891447050372)) (node (lf 131954281644176) (lf 7527046280379342618640) (lf 131954281644176) (lf 131954281644176)) (node (lf 1925323) (lf 9371954913417183887446) (lf 1925323) (lf 1925323)) (node (lf 15772246187) (lf 8560036922513145774088) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145171) (lf 3244397) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669491) (lf 8855220865286147522584) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691524) (lf 1044920335231418382) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1657386792662171728) (lf 8707691942095406694412) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 6509764625) (lf 963853888912908312) (lf 6509764625) (lf 6509764625)) (node (lf 2056363) (lf 1144013269854748700) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 1130522264866586662) (lf 1827019) (lf 1827019)) (node (lf 7852597305) (lf 8707601875600417259542) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1597573) (lf 14020088513050138345532) (lf 8560036937906308562980) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 112161125400604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1135012671898681516) (lf 1144024264971190300) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2072797) (lf 1044936279022436408) (lf 2072797) (lf 2072797))) (node (node (lf 110510650499207) (lf 3326221) (lf 8707745999584586399782) (lf 110510650499207)) (node (lf 15906218149) (lf 1008918473160097859) (lf 15906218149) (lf 15906218149)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1108013062084804712) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 3195205) (lf 1062958370958999622) (lf 44531361898505)) (node (lf 31339638464533) (lf 7896071233846752313360) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 972862740790706184) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091621) (lf 8707754990291166740488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48929945329673) (lf 3449251) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 9298059816646293913624) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 828747553654112278) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 7305649321597894688782) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 115457101795695841518534718) (lf 882795692287361060) (lf 1409392645)) (node (lf 127005875298439) (lf 864785697394393132) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 7527055302971760164908) (lf 17114325175) (lf 17114325175)) (node (lf 6510321745) (lf 1044942876092203076) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476770955) (lf 3244321) (lf 7305793459875714990136) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1144037459110920259) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729259970569) (lf 9371864823832450269238) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 140754334695542) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 140753058463824) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 9371909838938003128336) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750363153) (lf 698140415009931276) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 1153056753664835592) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 3473791) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974297) (lf 783720896249823260) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401673) (lf 1130504672546062372) (lf 5973401673) (lf 5973401673)) (node (lf 16980549813) (lf 1153051256509267982) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 972867685371740196) (lf 1105927)) (node (lf 1333096278577676296) (lf 864790095440904244) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 680003) (lf 8265105209906579554348) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1130534361642156102) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098436) (lf 3440941) (lf 8707908139066776682552) (lf 81000834017453136398098436)) (node (lf 16174669997) (lf 783705503086903312) (lf 16174669997) (lf 16174669997)) (node (lf 128107668906121) (lf 8855355999663247949896) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 6125057697579801018376) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 3318163) (lf 9076897092324469669996) (lf 1237015)) (node (lf 65424767508503) (lf 1134990677302804504) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449555) (lf 1130533258238197772) (lf 16443449555) (lf 16443449555)) (node (lf 16040943791) (lf 9076536751577721241612) (lf 16040943791) (lf 16040943791))) (node (node (lf 794653) (lf 1008895936393117712) (lf 794653) (lf 794653)) (node (lf 1548467) (lf 963865983540641820) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 1107975678689460260) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050111280365782) (lf 1153022669609173012) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 1153049058962374692) (lf 11208351879)) (node (lf 15772016811) (lf 1080969474624847936) (lf 15772016811) (lf 15772016811)) (node (lf 13758931077) (lf 7896125293534955274286) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 1130531064315183192) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154239499) (lf 3473719) (lf 8707755023276515573828) (lf 3154239499)) (node (lf 7717953587) (lf 9297933711458680799248) (lf 7717953587) (lf 7717953587)) (node (lf 44535388921925) (lf 698134917183275016) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722712109) (lf 7305739390291907379208) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 963870386017198226) (lf 3309935) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 7896017195049270280216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 1071941932995690510) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419363565) (lf 1153022669072302092) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1335331) (lf 1144003925751349272) (lf 1335331) (lf 1335331)) (node (lf 4362575925) (lf 963870381587218460) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1130533259983028262) (lf 2056403) (lf 2056403)) (node (lf 1693418338862825528) (lf 1153011674626949142) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1597575) (lf 141304224522429) (lf 1153012775078117412) (lf 1597575)) (node (lf 1026919682631049378) (lf 123156241842204) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 532543) (lf 1135019264605519900) (lf 532543) (lf 532543)) (node (lf 794719) (lf 1071957876786708536) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3195157) (lf 1062940778772955174) (lf 110511187370117)) (node (lf 103915460010125) (lf 1135019267223158860) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 8265042163909842763828) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1071986464089030764) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957261) (lf 3342661) (lf 1153040265150922822) (lf 5435957261)) (node (lf 93089501971846011145191444) (lf 8265042144118633463824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122059348295822) (lf 1062934733338279944) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091565) (lf 1062924286098538504) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846089) (lf 3219847) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655833) (lf 8855355973274968883224) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1130531059885998102) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 8707601871202370748430) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 141304358887647) (lf 8781532974780047196196) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1008900880973979692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047702584) (lf 9371729710346070769708) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474265) (lf 1130534361507938372) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7453250302387237781643) (lf 3309861) (lf 891813886658396216) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 684626310076760080) (lf 12819226791) (lf 12819226791)) (node (lf 57730333745161) (lf 8855446061760190873654) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 630578719991365640) (lf 16577781927) (lf 16577781927))) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 1153049062452035672) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 9298239956233342550032) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632368042000) (lf 1130494775330652172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826572574767) (lf 6051198665889813790732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 734170311808974864) (lf 1269907) (lf 1269907)) (node (lf 105565532897460) (lf 900814488306286620) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973286937) (lf 90170356006948) (lf 5973286937) (lf 5973286937)) (node (lf 7986896983) (lf 6125057704176870785044) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 1098968476817162276) (lf 4764803079)) (node (lf 1333122668064702472) (lf 864791194952532022) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 118757658394704) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3408175) (lf 1153049060304551992) (lf 95117487743109)) (node (lf 12953428113) (lf 900799095143366672) (lf 12953428113) (lf 12953428113)) (node (lf 8560262138234951729288) (lf 9298167929425630068808) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 8560027915313891016712) (lf 1925227) (lf 1925227))) (node (node (lf 5838659591) (lf 3490145) (lf 5838659591) (lf 5838659591)) (node (lf 65424633159703) (lf 7379472332187444281368) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482329) (lf 140754333827084) (lf 16443482329) (lf 16443482329)) (node (lf 9372026984762366017710) (lf 8560036924712169029644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 532497) (lf 1134996725959720976) (lf 532497) (lf 532497)) (node (lf 1564851) (lf 1144009971319816220) (lf 1564851) (lf 1564851)) (node (lf 1007699) (lf 828753601303609382) (lf 1007699) (lf 1007699)) (node (lf 1144050110474928310) (lf 1153052356423565332) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1153051257985663012) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 918844286085726280) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027664485213765386246) (lf 8265105211006091182126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 1130534362850115672) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3391803) (lf 1044942872669454404) (lf 9731956875)) (node (lf 12282405043) (lf 8855220860888101011472) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 8707691939896383438856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 3441009) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 8264961083723387158552) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232775721031) (lf 738675560972320788) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952559) (lf 1062926485121794060) (lf 17248952559) (lf 17248952559))) (node (node (lf 417827) (lf 95668450738204) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 900825483422728220) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1130538757541249062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8560117995003019984918) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155659) (lf 2089211) (lf 1153051257046138902) (lf 155659)) (node (lf 1351717) (lf 105557411520540) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 1135012667535654940) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130511270958104632) (lf 8389369933) (lf 8389369933))) (node (node (lf 1677795333) (lf 3211529) (lf 8560118003799113007142) (lf 1677795333)) (node (lf 11068532865973856010252) (lf 1008916278633300040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15503794375) (lf 9371954891426951331886) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 140754334449752) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3375425) (lf 8707908145663846449220) (lf 11745222791)) (node (lf 16308920467) (lf 8264952072126085890064) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629957) (lf 828747552714588168) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 7969876220142187741192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410071) (lf 3359091) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 8265006119719660945432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130531059751780372) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 1153052355886694412) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1597587) (lf 9445872513899808129212) (lf 8560118002699601379364) (lf 1597587)) (node (lf 3691372583) (lf 131954482479132) (lf 3691372583) (lf 3691372583)) (node (lf 516143) (lf 1144031961552699420) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 140754334187576) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3391773) (lf 9076843010646034153510) (lf 900803497552822404)) (node (lf 25841409253391) (lf 1080987063388209187) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964745) (lf 9298167918430513791028) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1130538762238869612) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731940489) (lf 3293511) (lf 1044953867785797712) (lf 9731940489)) (node (lf 101716973740197) (lf 8265060158517142978576) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1130537656016338952) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 8707908112678497615880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119307280507017) (lf 3473789) (lf 119307280507017) (lf 119307280507017)) (node (lf 466997) (lf 9298122867041077215256) (lf 466997) (lf 466997)) (node (lf 9076798002144061571222) (lf 140747555692566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 1153012773601722382) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 3825524745) (lf 1135014320024813612) (lf 3825524745) (lf 3825524745)) (node (lf 141300197728441) (lf 8265006130714777223212) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652184) (lf 138001997496390) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 24740957921293) (lf 3326247) (lf 1062950674377605176) (lf 24740957921293)) (node (lf 16040452239) (lf 7526956208386795044880) (lf 16040452239) (lf 16040452239)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 925801) (lf 8559928836122088685576) (lf 925801) (lf 925801))) (node (node (lf 10268876947) (lf 3178841) (lf 9003074085033454960744) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 819738698689249304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1130511268005314572) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 7231862344203410636812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10478164998020038557708) (lf 783715955024183312) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 499763) (lf 1135001672419213340) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 1044925283906158628) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 7969732111551181389844) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764917767) (lf 1157564758318907584) (lf 8781623046772594769956) (lf 4764917767)) (node (lf 3154468875) (lf 1144014371850010678) (lf 3154468875) (lf 3154468875)) (node (lf 11953940559313576148996) (lf 7896026214343152943150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 138004547862608) (lf 1925315) (lf 1925315))) (node (node (lf 918813498284261508) (lf 3375413) (lf 1153052358839484472) (lf 918813498284261508)) (node (lf 131954281660588) (lf 1134986279256293392) (lf 131954281660588) (lf 131954281660588)) (node (lf 1679563) (lf 9298167931624653324364) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 6789149491433807593480) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 3309923) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 9371720692151699734552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832672917) (lf 828747553117241358) (lf 14832672917) (lf 14832672917)) (node (lf 62129722695761) (lf 828739302619283468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 4362313745) (lf 864780748853870616) (lf 4362313745) (lf 4362313745)) (node (lf 1466523) (lf 1008905279020367900) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 91269867634726) (lf 2056413) (lf 2056413)) (node (lf 7986815033) (lf 738672807629848598) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347548) (lf 7305658340891777351716) (lf 1138821)) (node (lf 6778429477) (lf 109962102112284) (lf 6778429477) (lf 6778429477)) (node (lf 12685058221) (lf 1008916274136809500) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 138001057972280) (lf 15101305037) (lf 15101305037))) (node (node (lf 4899151881) (lf 3195149) (lf 9076626837863919976486) (lf 4899151881)) (node (lf 130303739125925) (lf 1135017065582231619) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430036103) (lf 7527091336166825705524) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130534363923857512) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973581) (lf 3522881) (lf 9076861041537218084932) (lf 1140973581)) (node (lf 31339638579221) (lf 8264961079325340647440) (lf 31339638579221) (lf 31339638579221)) (node (lf 1062970472097464460) (lf 1130512367248523272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 891787498379329544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677893641) (lf 3375481) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 7896107267041817853976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 738675561106538518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 111830139851395719213236274) (lf 6125057700878335901710) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1409359877) (lf 14093884496544902529086) (lf 9076626836764408348708) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 139648916504604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 1135039055815114780) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 138001863278660) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3440927) (lf 1153052357631524902) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 1135030259721961539) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1130538762775740532) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422740499) (lf 3424585) (lf 1062977062656868432) (lf 3422740499)) (node (lf 134702322573477) (lf 8265105194513416765456) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 140754333794312) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 9003074032256896827400) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543129) (lf 9298239960631389061144) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 16443662517) (lf 1044913185855504398) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221666949) (lf 141304359002305) (lf 9002902910864219226148) (lf 13221666949)) (node (lf 7046897701) (lf 1008901980485607470) (lf 7046897701) (lf 7046897701)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 827459) (lf 1130531063107223622) (lf 827459) (lf 827459))) (node (node (lf 80999653353768227677749252) (lf 3244331) (lf 8560262128882793775160) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 9297843639466133225488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 9298167925027583557696) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 8707529810309797806088) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12147957909) (lf 3440987) (lf 1153052362060709992) (lf 12147957909)) (node (lf 31339772796967) (lf 963853888912588824) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 17114734831) (lf 8560027917512914272268) (lf 17114734831) (lf 17114734831))) (node (node (lf 237593) (lf 900827137522073616) (lf 237593) (lf 237593)) (node (lf 417835) (lf 864786790262095900) (lf 417835) (lf 417835)) (node (lf 15101272217) (lf 1071946881670430756) (lf 15101272217) (lf 15101272217)) (node (lf 140204310323415) (lf 7969822183543728963604) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 8781695104366632828964) (lf 11208302727)) (node (lf 11611234443) (lf 1008911880586788928) (lf 11611234443) (lf 11611234443)) (node (lf 15369576645) (lf 9371810776238875213870) (lf 15369576645) (lf 15369576645)) (node (lf 8929278100447367282850) (lf 17181139024) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401540) (lf 3359031) (lf 891820483728162884) (lf 918828891648401540)) (node (lf 1466419) (lf 7895981161854204739600) (lf 1466419) (lf 1466419)) (node (lf 1663115) (lf 9298240000213807661152) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 8707610875103090622472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145159) (lf 3309933) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 9297942723055982067736) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679371776148) (lf 1130531059349127182) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1657386792662138960) (lf 8781478918390379118604) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6510092313) (lf 1008895936929988632) (lf 6510092313) (lf 6510092313)) (node (lf 2056347) (lf 864791188308672540) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1044926383417786406) (lf 2056415) (lf 2056415)) (node (lf 7852466233) (lf 8781388851895389683734) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 8707610890496253411364) (lf 1138823)) (node (lf 99517413499013) (lf 112155286855708) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 963882476215304220) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187370119) (lf 3162383) (lf 1153029267886997542) (lf 110511187370119)) (node (lf 12684992653) (lf 1008918479804039244) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453701) (lf 9371765743541136310324) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 1130538761970434152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957263) (lf 3227973) (lf 1107994367903793222) (lf 5435957263)) (node (lf 64325255864357) (lf 8265006115321614434320) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966907023) (lf 1130522262853320712) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823949) (lf 9076689871766028861448) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825410057) (lf 3506553) (lf 3825410057) (lf 3825410057)) (node (lf 3825655861) (lf 9371846792941266337816) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 882790749182656534) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 738668409583337486) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483134469) (lf 141304358953199) (lf 7969876235535350530084) (lf 2483134469)) (node (lf 819750800901554310) (lf 900827139401121836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325167) (lf 7895990184446622285868) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 1130531062973005892) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3277089) (lf 882806687403638840) (lf 13624254603)) (node (lf 11745452199) (lf 1144037463741677664) (lf 11745452199) (lf 11745452199)) (node (lf 57730333810761) (lf 8265105215404137693238) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 5239505895649074839560) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3211601) (lf 1108015258624950352) (lf 1220629)) (node (lf 101716973625493) (lf 8855446040869469945872) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 738675560435449868) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574827) (lf 6051171644292049518604) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 972878684850667668) (lf 3506559) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 810742494416699420) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401625) (lf 882795697320525860) (lf 5973401625) (lf 5973401625)) (node (lf 16443547829) (lf 1153052356020912142) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 141304224686305) (lf 1044925280483409956) (lf 1006706695)) (node (lf 1333122668064718884) (lf 1008905283517022260) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1614019) (lf 8855401020266358947884) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1130537660177088582) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3457325) (lf 8781695115361749106744) (lf 95117487743115)) (node (lf 12953444497) (lf 810727101253779472) (lf 12953444497) (lf 12953444497)) (node (lf 1044953874296258756) (lf 9298077857433082495048) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108541542600) (lf 6789140484234552836104) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3691192343) (lf 3375457) (lf 1153055660864077932) (lf 3691192343)) (node (lf 30239992635415) (lf 1143997876691763224) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443400389) (lf 1130534357749841932) (lf 16443400389) (lf 16443400389)) (node (lf 17114718439) (lf 1153011673955860492) (lf 17114718439) (lf 17114718439))) (node (node (lf 204817) (lf 1008885487811190800) (lf 204817) (lf 204817)) (node (lf 1548459) (lf 1008901980485435420) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 140748495478820) (lf 778333) (lf 778333)) (node (lf 1144050111280365750) (lf 1044916484390387732) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13355835527) (lf 3326211) (lf 8781713118765142343716) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1135012670153392192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 8265060175009817395246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1062968269717995608) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239495) (lf 3506487) (lf 9076689904751377694788) (lf 3154239495)) (node (lf 3691405331) (lf 7379481334988652527632) (lf 3691405331) (lf 3691405331)) (node (lf 51132727140421) (lf 1130480481410842632) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792478765) (lf 828737103596027912) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7896026202252887867526) (lf 3342703) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 8264952076524132401176) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854576788) (lf 1130534357884059662) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175194349) (lf 8560172032700990390284) (lf 16175194349) (lf 16175194349))) (node (node (lf 303139) (lf 1143997876692082712) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 1008906378532012060) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 1693418338862694456) (lf 6789149499130388987926) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1204363) (lf 139104664527037) (lf 7231952429390097743908) (lf 1204363)) (node (lf 1026915284114751620) (lf 123151745310748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523358271) (lf 1144026463994478620) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1130534360702631992) (lf 8523604055) (lf 8523604055))) (node (node (lf 110511187435657) (lf 3277077) (lf 1071947978161913894) (lf 110511187435657)) (node (lf 130304812884133) (lf 1135019269370642508) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852103) (lf 8855337974269622157364) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957257) (lf 3162439) (lf 8707908146763358076998) (lf 5435957257)) (node (lf 93091568025198314593337380) (lf 8855337954478412857360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855441318030) (lf 1130533257969762312) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057627309) (lf 1107960283043332104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84122774184073) (lf 3375485) (lf 84122774184073) (lf 84122774184073)) (node (lf 466999) (lf 9298077831044803428376) (lf 466999) (lf 466999)) (node (lf 135804250415255) (lf 1062934734277804054) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 9002749776382260445198) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 141304358887615) (lf 9002893903664964468772) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008913530458210348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 7084360466799689891884) (lf 12953575609) (lf 12953575609)) (node (lf 123709958095064) (lf 1130537660042870852) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3162407) (lf 8560181064089500958776) (lf 1155085)) (node (lf 11745419407) (lf 6346364587667236257808) (lf 11745419407) (lf 11745419407)) (node (lf 99135754527527676485877828) (lf 9298167919530025418806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8707493781512778776584) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182728842672787832836) (lf 3408215) (lf 9003074076237361938520) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 9372026932528314974224) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716465226405969936) (lf 828747552983023628) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826438324271) (lf 6051207673089068548108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269899) (lf 89619861569552) (lf 1269899) (lf 1269899)) (node (lf 101717040857240) (lf 918828887084204060) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792317210438467608) (lf 90168208523300) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 6789140490831622602772) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1543626759) (lf 1157564759124345056) (lf 1107975676206120996) (lf 1543626759)) (node (lf 1400875) (lf 963870386754863158) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 138003205521488) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3457327) (lf 8781713129760258621496) (lf 112709673787525)) (node (lf 16174817453) (lf 918813493921284112) (lf 16174817453) (lf 16174817453)) (node (lf 1044953874296258696) (lf 9371954905720602493000) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 8707601867903835865096) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838921751) (lf 3514795) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 7527046284777389129752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443449541) (lf 698140415144149006) (lf 16443449541) (lf 16443449541)) (node (lf 1974385) (lf 8707610877302113878028) (lf 1974385) (lf 1974385))) (node (node (lf 794641) (lf 1144003925214478352) (lf 794641) (lf 794641)) (node (lf 1564843) (lf 819754091852234780) (lf 1564843) (lf 1564843)) (node (lf 12765696389844770111562) (lf 828753599156125734) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7986913385) (lf 6125057705276382412822) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 1153052357497307172) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 918844280247222339) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12027736542807803314182) (lf 8855401021365870575662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 1130537661385048152) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3440955) (lf 1062957271447371844) (lf 96216999387271)) (node (lf 12148170899) (lf 6715425569931664982032) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 698140414741495816) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9076626821371245559816) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1677910037) (lf 3457393) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418967) (lf 8855256894083166552088) (lf 135801968418967) (lf 135801968418967)) (node (lf 65427317923927) (lf 747682760227078164) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303419347177) (lf 8707908114877520871436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351843) (lf 95662008287260) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 918839882200645660) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 140748629696550) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 8707691947592964833302) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p37894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101461f4c4387f60fd41fb8c4282f300fc050801701d105d60bc801902e94a2e0ff804904354a261d883ad16e54a1e273851ca50b04c40a952838c1a1cce2e6863e8e5f1ccc32a872ea5031ff430380cb241e1c0c141927f934e235e4c088d6a4fb148c28d80bb021149ee13082b284471a5411145598ab217f293cc0b301c949de3c887b8a4eb0dcc1b683f0a4e7183431f4f7d81963df2938c433070d49be0988172a32f465c1f8526d8ca649ae32a875ca4d343148648761218d499e2f7851ca2ef0acc3ff9176a4cb1a348d0526381660422930c62b0bf9497e05980e8a4bb201c40288628fbb46641f8879906111f663ec865f0fb908fe0eb81df175107ae35e823e83c707ac0f181d116a5496e2f085e50a35191e306921683e3077c0f846458c8e1784322490393720f444888902a4b30d8c92bc9b311e7265447952558d6a20dc3eb41f183ae07445a841ed885e1d720f3c1e703e207b40f48b48a4a707740eb81d1169149460df80e6a49f080c1378028a49b2af40ea8acaa49720dc3ae4d259a4a1f8468a486d90da247c41f51458a961e72874c01b0cdd434e355883f88a211fa162c2c5107e1d724c4c9890fda1fac8694989a1d21fc48a248bb88a201a424047a98cfe08543d488bb12e62622924c2fd07e1491e1a483c2a48b045c76350cf8fc61f8486748b9917248864ce8886a43748cc49a5219923e266c44250c3897612846874e818eb6042428e4e1196321e5e0e98ae48eeb19bc40487970bf91b6e708868b0eea2064394872b2442141c740883d106e201c90d86c70a0e20643ba90c308d6157c36d863f1ce63a5443487e908963852861c8190eea430c3458775052a49046e350c3881e0f9c103921910d2112c2b583409c231a2c3ba88190e524884283872b1c22430c430883d2433157c31f50c390aa3a062af92189c232064345877510d2217c40388372436157c22582dd2482430c92186371d0238443f38e72a48730a40e88b36a4831ab4369523f933621aa45ec1f7117a085291ec5cd10d148ee20d843c932726943fb887d90fa264a91cc3fb102148de301880ea46b113c232447b88a211ea919c99b123d24762f485fb0a1921e643c891ca4632ff40ec8b4a90231ff44084fbb831e06140cb8fbaa45f074c561522d85361caa2aac5550bf948ae035922980e21472407c7fd101d489e3fe8401102145f68be8b80a44b01f428e5223853647523c9c8090f2548863ba868b10321cac14d868b0eea2064394861323a5487e2278677095a119290ec28d07e1486e40c87750a06141c2af9219107a155c2fe521990be485e313863e8f271e4c2fe426d84da02e408440ef8f6a2092075c0eb001e03ba90ac61308d61432909c8070c5a1f4c42252118f621eac337520f880a1c0c40a4827900e10c43148855108a1ad42068611104e1b8c903520d8c5248328b3c6070df6459a906c80710aa482e218884683d7075c5a941e783d62d440f38b8683d7078c0f58c02a413185c4135207900a209441387910d1619ba902c1ff00861a4c19c8220815702ac00680a8a40701b40544871801621c44375201a2c2255a8ffc437109147f61008375047947ee21a8842a3f315242d351f78b36124a8fac2010d6608ea8f9c38523ad47c63c291ef8d0a1b4a8f6c6bb0f220de43ed51eb8c26143a8f4c2fd0711430e8f490c3218a1f9486551e9a3d2449c3f49132a3d31fc43f3912aa3cf245423351e5826205da424c8071091478e22b81ff00a200a28f0c5490bf9477e30985fca3bb267444e4971933625c28edc69500a211da8ecc9551235475e3c887da817b06fc05e42bd857a0adc1f851bba376119a4a4c9731291475630791d389ce14328e8c60b0c0a316a8e7c6bd047947360988170a397051c0a68028a39319943dc51c78c2615ba8e2c75b0a41470e403862f0eb6211a8e0c2010d7e08fa8dfc9171123262c44851bd913e05028ddc141237324648dbc973113d25b64c5896ca36b183c28651b3900a209a8d8c99d122946be35f823ca35b25b44c58916927b26bc49e48d39346234a4a1c95f128546ae43e8940a353250c4af88f6917b246c4aa88bca34f185c28851a58ca2457e8af89129087201c42151a38f4a100440951a18dc61caa8cfc9ad0ed92686475899513491b6e34287b90cbe1b4236cc6d90ca61b6a43dc9a10dfa21ec4bd8770935b26b44d7897892ff054423a857690ff21fc4bf51878806461a8ced161133d466e4d89163231d2c8e0e88b22a31f0ffc8c75199840608141f85197826600a28cac80508261c9c41451938d8e1dba8bcc7fd22f146460da83290371463e3fe860b0f4a204a453c9a3114d46368bf843c91d3268c474518b88b611742fe40e381c6085c1515165a2ca1dc28c4c6fd0505461e30586fd1029461617e918384da103c1f851818ffa0e8c3d2843d102245fe8b18908a2fb45f40f281eb15b945f656281e7169545ee1788362a2f3182c409490f829e06ea45fc99b117d220e441890e92c321b44b08650a2ef45c4419517582ce06e28b9c2b322e326d446fc98111bd45be0a781b6a2db0acc4bc88db935e236a8b5c131005145a62a48570a2cf1db440a916592f6458e4d189a0915b26bc45648b192be22c28b0c9af1359457e4cd8960915726b44d7890691032204455515d89d2142a8adc4ed0a35) (ReplayFast.packedGroup 6 0x36f4357932506e6416496a897785ca0bb4152822f1182231c4ce890512c624a44bb878909021d0497e533986160ccc7e2812d02814cce08c8f4aa5371ac422c84c925354cc615f91f4a62f19843318028a62347d415f930f82263e5a284c01f00220392282c5090a0a17f2958c687261d47de22c86af099247da91ed05b243b1a8c41f464d8c5a211a043d057010e19c432686b1266e4c5c369464da622417c90e9011048e408c02d8649208a19343c092b1048e408c32687810db2133c81a867d20ba1f24830498d85720a3405c82768f93112c91e464da0be016c326864920b219e433d905d206a157c82a92e30b02249c48f895513362634442933126561f22998d05f00b60d341ae93331fce02440178fc5067606841df47c98f9220ac830844b10ce21843089216a623487480882472046016c338864f0c92370435793250da61b5c82c87850ef619e433d905d206a1e4426784c520aa411499891d70fae15e4316920b09020ef41e0891f067605f44cd8fc5110a00bc048521d8ce20804359823d0da61b5c1a6933920be4c4481191fd1fce487498bd0350cf64c1e9839058a43b133c2629055243a4112988d31120aa132498b53398d66080411e932506ee4164811867b262e4cdc81a53218cfa4172985c05d25c54c26317884887070df41c183f0810f021c82b5221831a0164910521d831a1a9c98d4087810e1a0c90e86b126114876043932520be411402e86a7262619743599011048e408c3c0921d256341549718927123e25544cd88c5110a4ac496483bd078205f4048802f029e3f12958d05503f20d3411782a525920b9c14d92b1267148761239023243a4ccc985521d8f021b64267903525da07e482f86a700ba11443418dc11b7a0d349859321054a10cc11788c1118e267448289151252119495684f31fce1cb41b5829924394c869909060a67f26744b18650903f1ca4396881f24394cf63538451255a161c49387c912aa2632990c17d1b8236f422582e707860a6414682fd07e20dc4990523d903248f2992c6830d5e4c663c086d2810f021c358931920aa4c9482f932b0da61a1499dc7e120b94c9699b903500664154992901100b64bfc48a899d110e4ce60cc8090a64b1ac4100932504794cde35884c526094c9682a8377070a408c7f3819d00b24c943438685206a4174910c033257e48840485325a5f2418298cc08725e31324974d32b0db1021e822805d20b24c5c811931920224ba435686af20b61b7c992808725e24cd60cc9054a66705f499352f1a0b21ab482d86df0d5e417c35581f908a2434c490899d12c6245432892f10f164cbe2af905ca64b417c35581f900ba1144985905525c6248448f899d1336258c442865101221e2c019802f20ba40d42b58fc4a6170174976931ea5d34164992905503320174997931920221aac99881f900ba11449748091005e3f1498584811242249c4ce895512c625d43c487d70e8200cc369868720691d06415875f0ef6416c36f8740a5d31144443888b133a24144b189290f124ba4240533183320d3402e931b1fce0de4997d05f25c6247c4cd8885012200cc81a8687265b1b4c995c78520c14c6e02e84510b06120448f8925133625cc44288a326354c9e96483c0a64b4bb498c901100ba4c9c343903526524c92993d319202201749939329922a267499153278dae133c81a92ed264b114423353239242434a990c1851fcd4c7e97280908f13195c3c486d325cf19443bd92e6a63b417c3bd905b0dbe1ef4328531980ba114410086b323fa08f47f3834d06ee417c9568587123e24944cd8973110a228c98c9055031a4c6e048800502c14c6602e92ed030a024298bd04500ba1144123901104021acc11d92e1057e0a9482d8f970d4611fc48f89231336262c442889901f2000c0cb8090a62b1a0c36953138d064c22988c7e920bd4c3e26286d0a61b0ddc11e530b8af2160c7f391e583424792984c6d3260f1dfc83053058d0e1b5a97fc44f25fd4c0e3bd86d8a60309d41f85221a442245297fc03308cd4bf62bc87d4a5f7157c97852f98d661e1436952f78d6647f297ac83720c14bce2b092f188ce40d2977c20104794bb6019802f1f8a4bae2b09034a5d315e43ed52e78dbe416a972c88b120a24a486952e388a21a9c2c08480a5c30b048fa52df9fce4b760e48f96a5b706c405552d9869a0f0296bd2cb1db2044c7cb80750496404296ac29705160fc2969d1d720b94b468d88920a59f0aac82d45ab845e16ac46352cd920a24a2965c06b1f2e01b40e48fe6a593112c83052c78bda142a436c86d12251666332875c8b2b16642ca85fca58b0de482f52c38586498a960c1f90d3e194295fc44f0cfa119a2d5c905125220fa2d4c5a90bd616aa95ec5c523f14aee3c886910cdd4ae622780670936161c95bd2ad256b4abc0b052b38fe21fac811833b20b94ac6018802d1e954abe94a8924a55b1a9c2c38480a557069c954c06d014d0e3e35d807109250e361c683dd071d4a9e01f812124bd4a962a48572a5471a1436b52a180be02bc005529f91864a764c58898a53716742495299802200340b85297801a05ca94ac97311450d2e26a80aa868f0d2c1ea8346a52718ac24285a2a5231834947c6250c7d46be03e91aea51b189c32151c38c5e1d3c4204c9b886e470a61fcc431936)) (q (ReplayFast.packedGroup 6 0x306811904525fa408c0608fe7034e4b22060c10b014a01047e2812d007e3d2c02290350056019c22886d90ebe043c7cb87810ef64cc482c905b202213fc33d86df03f2119448d891312aa266c4b7886b0e0e0304005400981063b6482b897700114a7e10091aea50b4a7c07c49778d621164266849312ee4a6c2d0905520be4a8c99d4b75833e029a4bbc6b1099a3f9c3f192a3266e25dc0538041007e3f14978905503064c8a4bbc1b1035615ca3f1d0230d62133436b868520ba1f8c3f790548fc7417481191f70fc5251e0158045257e40d22bbc041014115ce2b985e30aed002682280831db2415c97f800902fa251c7f392f7202225dc26a84d320aa40d45ba80a10082064c7e24b758d5601a40be84510136064c7e2813104b21204490899d122a049c7a58039257e417419d928492ef251c7f3817d25ee404436c80ab0d564c4c4bb4947928e13540c49054928f05f4053804110df05fc7e24009a0ae020c76c92ff208a002426a84d320aa40d45ba80c3034a02840088041007e3d2c12c8ac9254a1524342856f0bc2184c2d18ac70d5e13fc98386d284b315e42c092c502ed030e82a80831db241142288fe700ce160c12c81f90d561204490899d122a21bc44e8947014200ac020803f1f8a3d2c096800b027e030c23149478b0611440338481123e266c4a38921133a22740d58fc5025a00ec98e813e84b3411482a8fe70b06019c82b80831db21144808825904021acc11e81ab069a0ddc7e2905f025a4ada5bad05701063b6482292ff0012134c81a81271e9600e45ba92f720221aac092931320b61ab43bd86d30d0a417497392bea6531a143bc924096eb415c0418ed9208a4bfc00484d3206a049c7a580390136027c26a905508a23f9c033858304b21aac2408921124a26744b98915113a228c95f905d06463f1419d83bf069a05840958152864700e409681c1027d096682290551fce160c033905701060e4c228901104021acc11e834d06ee417c2d492ad124a09643f08973119a4174451898102c223b4097812d06463f1419d8b74a63b07542df52cd8d5607e41a68379045e417c46392cd25c54b9e7cb80632651002600480a5008200fc7e28f4b03822b72004c0091fce06940538041007e4c8a004c00920221aac03492e71e964c74053804126473f147a5932183822d2a98ec451036206ac82a8fc50b0604b401a81c1090224844ce889d027d4b9e09092dc80131b6422882010d6647f411e86d725463f9c1a683770ce21a0c82e806720be41643c586a70b0e4ab44908925133a25cc4b188a302c20024973531380d2049c0928f4b1f2e02bc1559311907e4c1607c929d12454bfe81192e925fb1354964d0550fde1fa4830905d20be4b0e3c291978d0a45f635786d292eb17cc2f685a2914324544ce806926451f8e3f1905e8e871acc33cc4d326090a2e01d812d08ce0584489808793362282041d057010e0a2c04186b1266e40d433d931320b10a2e14593350106063c7e2864f8ac2158c990903486670ccc1e1464b8b3e0de40ba428ba08a0174041810b010237046de93112022091c811811302323e5c7a580b312ea192c82f92fd232e3f9c330866320c21e1422586d905d60bb414584d88c974154822805d0ce2193c324864b1b821abc99286d320b21d7c3c2877b0cf2416c82e87910e863f9c1bc87d70fb618b4961884692eb091c811904500ba37046de897520be4bf47f381a9232e45f499351a585720fc28bed26308660dac15c92d507e2111417686cd22f9465e338932c92eb19c48cb47438b061204493895524c625d41528742a32f1abc99286d720b2133c33d9034a323139c290408381064cca14bc6df0e0d020e042810b262240440fc824720460a5c3589337206a020c82f86a902263e5c8c892c92639464682f82c720b64cb422786850d06417482c878b257e1b7c8d249778ef6416a326d1b908cd020e14b9337206a4c4480882472046020c040932520b24bfc48d895512ce2314326930e91830db41b992d48c9b4b248fb9337206a113c35881f90216193415282c3058e416c3528789045e0d341de83c10fb625dc2d091908c9b042c98e4297a622404412390230106042c0408dc11b7a41140898f970166193482f92fd1fce2304830878508961b649a082ed05d61364330866305170a5c14582c30096465a98ed32b05d52306822905f25fa3f9c0d49327208a417c97e8fe70d5611440fc8dc11b7a0d341b5837125aa498c15282b9045e0fc446088c7088a267448282ed12c624a43c08481263a416297ec6ab08a207e41ae92ad124e25544628741845e0a94931464da08a091c81180810d5e4c9482c92fd20aa1d049a087850ef6193416c92628c9b091c81183790d5e370493182c30c9a25da9a0c6d30db21a1c26c49779b8236f496a93448e831abc355845103f23f9c4bb858309022484493899d12aa258c48a89750f124bfc3eb90350e821a1c36952fda64a41643578247204637046de897725fa1114225843f24c60b1c15c9342a5fb091c8118dc11b7a4bf41de926305864d049a2d32b05d94d0e1f8864d8f321f5c32687daa6831abc16a91830db21e642e587da92ef37046de834d06da0dcc96a8977088a0fc415c926292ef1abc355845103f225da97ec24720460f041a683c305fa1aac22881f91b82) (q (ReplayFast.packedGroup 6 0x1204491898b1132247c4cd8885049640441299023010a01e403a92d70b523e5c048932f000602a615280f8810b002476c824b20220804129902325be16a41ba91fc800b1f8c7e280091db2092c8088253204606bc0028fe706ea01e48e640059db206140048ed9049640440548009208a1a742288ed90952193c2bc8481124a25cc451892313162264125901104021e240018005010a05841a68237054a0afc07c8f968f133b6400490450d3a1144254864f0af2120448f899b110a092c808809102164c3c10082bf04761ae43c447e39db200bc004824b2022080412990230fc63f9c1ba8079046e0afc7cb818f208a002434e84511db212a43278579264e1202327c0091db24114254824b20220804129902325ca0dd403c91e5046e3f1415f923d005e3e5c48f899b110a4ccc0be864ea667002476c824b2022094c811837502e94b960048ed9049640447f380a925c94cbe10083770d7a08e2972cfe700123b64125901104a6408c96f905f25ca4cb63f29054a5cb3b640c292e4a657139c28d531b840208f411d836905794b9676c800904a6408c3f18fc5035e4114254824b20224b7c82f85870d864b945c747e380123b64822824b202200bc0c0931b00ea3e5c3f1932b20bd1f8e0048ed9030212a42c392d70fc54cae0048ed90952092c808820104a6408c1bb86bd047248f4993c91f13362214327531b9db206040968009208a12a4228824b20220804129902325be417c9568587124a25cc4518161069a4c6c11e52df84024b7a97ac45125e94c7e97990548acf16643ea45598ace156298ec55f2069263622784668dcf1b9c4c651fda3fa4c6e11b86b9057e147a986c8370fa907ae03c8201070a07aa91ec2c124794b5e96b8008a5a700243f692d2a60f0024982c69d107d4bfe97f8008a5e74bcc00452e984024ba297fc7e520bd4bf60828028a5eb160c24052f38fe2408a976c05b25da080480852f1889e19dc233494f8b1225062ef8941132a253a967d2cf20bd4bb602d805920223f9c974c375235d4b9e3f3905ea5cb158426d52e38c96417a970c7ed265d4b7e35e930ca3ff1d6c8ff52cf8fbe4b362b1905ca0af04b40c181608013415c004849525d125de0d58976a53701ec94d52cb88b201ec2d08492a593184c2b84007800e03e2962c77b0da94ade3bd851ea54b139c2fe4523a5c2147e28f85ed0a45488607c88979336225a325c1a90c95457e0d689778082029a3c4c62b24f919f642885ab8c52190a289c23b0283040c0554083935e23ec1e840558c26144a004d0570012015403b8f9700e23b6403d8fe70d624bc482a932d0226020a09ec6b12561015600492cb00a9030e09681830076050202ad0570012030c76c8977202241143c4813d0cfa01cc02a800d0032063c7e285ab264d227632e86d28b570d341b8836b0b560ecc0a945ab8d5607e42d58f971b8236f415282ab20b61dec17582e725aa04a233ec13d00e63e5c3c4897720223b6406180550cfa044c44e891f1336221482a8ed9208a024401990350d0e418422587850782490496792cc913b415482292e3243a417c82d86af0ef64d0233ed04525da4b94327c113012104f676c8fe7030a25dc7f3904520221aac0fc80c308a2015409e90550b0612044938955118a457c82286ab20aa4a9476c413d92ee3f9c82290110d5607e4061845100aa4b14085813d20be4ab41ae892712aa231495b413d9db24b1408c8f4b02164bb44bb807f1fce1e2482290110d56030c22880550cfa15e42408921133a245409e864f1f8904f62288481124a25cc4518921133a2274096816103a20d3409e830b077d19f676c92ed208a25dc80886ab03f2030c228800d1b8236f4910867ca58b3b649768977208a404402a931ea56b1e443ea478982fa411476c80c300aa1e2403981a902d2059c0d08f9720aa3f14089802f0122222c482892925c6487482f905b25ea1f623c4d04512ee404435581f91db2030c2288055001a3f9c03f878920aa160c240892712aa231495a915f8216457c82f835d256f08bc83082a508961e1417552b59db24114355905502fa4a9698d835d20be457e357932b26811e267f3817d08a24bb40d78fc5025a4b9404881191e961e2482f8587255a0d7495a478982161aac0fc8451254a171433ec6af23ae1f6c82e86570dae1b4c2678781206a416433e878922be119a952cdc11b7a4886460927892ef01e403a92de928f4c1490e47e3805e11f623e809081874bfc061464f8c9e4bca324c649107d11f644589051252114423e40c3818601e48089023048e3b6212cc58706aa4ada061d0231db23f9c1239011015301d496e40838d0e1a1481a922120b9002682b80831db2002408580a90d6213343f192a30156029482e817d034a06ac022803f1fce3f1481a8f4b128e03068dc83228153002408580831db2415c8228451018225dc1a580a9014241542698011005600fc81a8f4b01864bdc12c901100d21aac2408921133a24544a3846308ce417427984ff0ce241643c086d30cba1ca440c90608187020c76c9057001203040858977014201047e280a909a640d41a590551fce060c0614977a0ae020c76c80090182042c0be81a503624a9405284d312ed4a960418ed920ae002406081a5036205f4085804512ef030c81a40c18216408c06092fd0151) (ReplayFast.packedGroup 6 0xd344bb80a70156124c15281411f8a00fc08585791f2e04b47a58161015e228c09f80f886670014060892725fd04fe4b9889a81833f9c80884470c9641540c48fe72022111c0608fc508ce192c19990548187049405040c180ca02140028373098e40d422784950c9641541c980090d3e07e46df812d06d600ec48d8913123225544cd8973118a21ac44f800b018604fc0608f9701620d5c07a822e86af0ffc1ab835b07a223ec4d788e70fd60c7a36dc125021103060328085000a192c82a846700e2001409280c10141119e0048065010a00141b984c7206a1254038869f0356027c7e2836b123624644aa8973118a227c1918f4b03923e5c242846700ca07e43a044678c9641540328085069a0d7482f86bb0012475c3f5905c86e7192c82a800506e606ac7e280c100ca021403881c908ce0292060c005008a00fc36d903501823d2a36dc005001200ac022903509624bc21b9c64b20aa0014032808500e207e40028009014e02ac0228125206a3e5c25883728c9b00144bb886e8c9700140328085099607247cb8465824a4b6a223c00920461f8c7f39011204600240328085000a110611e92e686e7113c00280090056010401f8fc51e9604b497892a1247e244a1b5c03b25e10b0e00f80e4847b132c22c859b071d0216004904505860214252849b20aa40d42af905d0fda1f7c9719022810b0b0c042817d00120dcc811823d20aa1f9482f906105cb0de4326423d86e6408c161808502fa0024822869d08a200146e08dbd05ca1e247e2891f206a00ec325905f0fbe08f4830905d2022112c1e083c306e20dac19a83f10882042c093812526263d2c7cb905b038202bc3be82bb0dd60b9c36d827920b2033c36e889510f21192220c373204602140be82c3000a418422583c307820dac1b887891f8a247c81a82e5208a11446e08dbd1db21df482d921d103e248211ec2c306e6408c00280090fbe4174830806d010a05f46e08dbd04020dd41e083bf046e08f4220844706561ae444c4373876202120bbc0090fe205dc82a42c3810a3f9c437808502fa4114004833320aa4694161433380121fc49599023122a4182161c005008202140be8009208a1a746e08dbd16fe4044161902312c6417c830844b06660f041e182fd06e60fc48dd810b2626416c35a877d106e1bac15d875ca37700146e08dbd01423b64035877d0a3d2dfe00280411fce02140be806f16fe02828c2c5e12307179428e4ed985d6460c176467588664612199c44706650b9600486750cee4c7482e4085800a0024361808505ca41543f887e50fd6408c82f905d20c206ac2b584d70c9a0de476c80aa85cb0214822800905ca469624d92ea924f01bc96f42e5810a00140d680410012411434e82e5202207e416190230f12418422583c1069a3b64050806b1f2e4c1c4938955118a08bc15282ab05d61df482d4ed99fce00145bfc12525b9231e48288c692c700243ef906120ba0cec48ac44b07851e26002800900da158c82e87df20be0de42cf91e485cb0014042800900de0b9481192df259d0b9604282c380121fb496641778fce417c35e859f070a4b4a042c009208a00146e08dbd1f8a02140bb87e50fd6417c82e90610f1219340d28fe70392112c7cb83bd00d6049419a832b05ca0b0c8d242e582120b9493182eb01721e0c15147898012129434e8451069a0de47f3858320ae4abc240464d88960f021b6c1c101a105de00486cb02ed0b26273850e82ef021482a82c920223f14004904508a205dc7f3878920ba1f7c82f906120ba00140d88fc508960f041e1836d0692193481a84d10156049c991464d801219d401d864d2671207e4ce803b23cd1e26004855f206a00ec33b869d08a220fc490899d122a4bea36ec0051b8236f427984ff0f123d2a23fc6b52619119e0928f9682ef001482a81b11f8a1144004806d123e40d433b803b08fe41743ef905f08ce0de42cf8919077e05dc4b9830b025646f223fcfc5000a415448f90350076002434e845108fe1204490899d000a247c81a80090cee11448f3447f800a415448f90350076002433b806d036211442bc847f069a0efc0bb830b025646ea23fc579000a415448f9035007606c4004869d08a22dfc1bc837106d6417c3de90610dba2674490847e8dbb002433b80051b8236f44b189152582119436e84f30f123d2c27f90590d161e0c40f4b7f800a01b400483c102ee1b1c0088b7f05c6028248fc04509a24aaa164c0850012001403792df20be4cb40028085036201bc96f905f04023f1400490451b8236f43ef905d0abe40d448f8fe7025a4ae41a68237077e0f04204832b085e0fc416492dc923f0024002806f25be417c3ef905d036208046e08dbd06ea08dc11e83bf07821ae4204832b085e22661f882c90a3d0216042931e8fc71fc482a4085a0460024822808509364b8481a4085a046002404282492021021600280851fce0024036902304b24b9a3c4c12725aa05e212cc201070a473a042d0231f8a4114002812d04b2417c3c4901100de02123c4c2490011021635e808484b3114412c408584020212327c5f30b5900160048ed904a6408c002805d25da4112002ced90012094c811824b202200149748fe7040201f435f808584760afc96e40059db2001482a8199000a0024822869d08a23b64254864f0af2)))) (q (q (ReplayFast.packedGroup 6 0x484e7cd90690362157c7c887ed1f3d482e4b980052416262a907c4eb017936ee6dc8dbb0bf946267f584a11fc9262e4c581b123121284901520b92e600144c39209036247f60e491fca41347948f38249240707247f551ff9f423e6c3f38f90a313262c82491890abe1fb482751fd9fd212dc7f551e783923f7a8f2c1c91fc10d461a883531fe5451627d92348c93192491a4973a28a25ca8e7c06d02e5451603691451302473a8edcf95092e3e4a8a2d14512e701b42338972a28b45148e7c973008a01040d391c3a30a41142b7514592e60044036817300da46544c3800512e60044022803f2386069c04c91c11fce408c8a251c380da434c82d8987238205ca461c8c3045d47060d281a71b7f36fc81251bd9e8613ec80651bba03e13ec7a2505ba0b641242569032a35f3d3c2568f46a1a712dc2559038a02346c44c6497392e601b400290d31302029405392ab021606944b59025204218dc24f8cd90b0240bc12c90112015434e95590d2a34b459c42351a39202150a8cac6b70925462681384a12041461e7cd84a11f29460e7cd84ad1f2545e680a84ad2019459e90d8542a28b18dc58e50d3a1a625ac002898b12e601b405280a7024e06940cf8f45204a3efc0e08637181d434e4b9806d0dba4184867c1a5014d41a67cc84b71f354186812905fa05e1f94813505d89f6487a82dc4a1092e40e282cc68d08ed41563f487f120e541162f585f30a3940d616d86d4a047045c08e8f369317262c82384a120c5404642389231202150c3af86d89fcf485c313835692e701b44b98fc5930e3e5e28f8f4b858236f635c823a92e701b40528127014e067c955800512e6147c4b58dbd12ba1a1c34285729db30c645f14dc19b82411c24b90369b8312ac24f90329b7b36f46dfd0130492418a6dec6371316303c5bf82491f9207047a74b7f9f7a07047a14973821611e424989810d321adc4b987f10492404a4b9cf9b202a3d3c4b9906f00c202bc1559285045d26be31885d493471834946499d8c4e4a1a4cdcb8703a62d424cac6830da1262e25b849f2091261e35f849293031ac4249497f822e2c224b9d01520920d4c36e907292d7485c313918292d31f9c834428b83060a2a096c4c702591ea60fb87a892cf1ff48b345678d6a159a191c19306452596033933c92c71014940495f880a4622220c03f0881030e03580c292bb1ab496249558d064c624a9c4572575254622892ac929b1f7c86742c58efa0b124a5c7fd241d03be40280ee904f209c90649398c2625fa40bc7fd102d08560fb821488c3113c2304463889e118a234c44f08d108be0fc822e89031144240482f8ffe20ba41ac7ff106920c63ff8830905b1ffc41649338ffa461a488c7fd2345204e3fe88128907114424148158ffa2052419c7ff10650dae258836a91f3244447c48b3922222ca472c95f11c924c64af895c920b257c49942fb920a0bea43bc90510ed2256482889491172414445487592aa21d2466c981119924be4ca892e91d7265447548cb932a232a471c9a311c523164d188c49237268c498478f935e1e3a370c9af0dc123ee4d788fa91df26bc477487392e621ca45bc973116d09ae4c5826a9203262c49c48b5931622d2447c99d111d21ae4cd886a8f1f261c3c746e192d61b82328c9690ca123fe4b3865091fb259432845df92a6177a47dc94b0bbd23964a885de91c725342ef43d191fe0f42467c90107a1231647e83d085f7239417d487391c60bea135c8cf04d5002e439800a90d721ac005487590ea002a43bc8770015228e332872a913f018c90e489b8b824a421a5c1b106950e3e22c838e9133129c985422383fe088a43cc809228921be40391c2908f01a48694845900a4822420c807241504d60de81348f3b20243ce4277840609da414c8071081209640388449047201c423423b840208ea11cc201047108860ff8220843b07fc10e421f83fe087a11bc201046d1bbe40586ee90432014412481f900a208a3f1c8051041124e22c849286130814184421b83fe086a3c4c80510511d06203917888ef115c23b425980f20962373c62f23fd1b7635d92ca8c9b01e497b464b84061b9a2b2c0752661155e21a92128a2701f48e0433388ae476a0bbc6172329030603180691f1d02161f283df071100260148661047500162ab8333208a021403490110402018c7cb8005018201b42898009014203f4081823b046e19840b68028801300240bb83330a26001436180450b86135a289c557066641140428069202203040ba83750a2505de2ab8333208a02140349011000a0304036817720460dd494c80a68aaf0ccc822808500d240440608005034a144e0bb90228883049c0504333800a030400484410666415411e859d20be1f9c811806d034a029c233c01102e5111e0d292028883001426590550667030400487f10fca1fac811905f20ba04fe2d091ec8183030481180051fce00241998067027e41121b9c06f04020afc11d435b89de17f21abc5e50a410cce04280050182408c004813f827e110482a413f81824bca096c04508b21a4423b85650aae4a92060c005018201bc7f3833320aa04fc042812d0996193209fc005066641540d880c100de08047f3806700be41147cb86bf0996144a096c005066641540d880c100de08047f3808508b21afc8d784cb0476) (q (ReplayFast.packedGroup 6 0x15b27e2cfc51e9d21ae22780af090600e4435891288cf119c05048958a7a034444a893a9f8b00e422780af09f621ac7e24feb8216049c31b8fe59e8a46ec9404fc59226118a435c86b025605ca7c5c62725053b66306856e9b8313448194b1da09e414c1c7851e935f3f8c82091ed207d25ce450848292e3183c285488d89e613e4074829b20c919e6968848280bf017c0378fc48b0f052409a4483807241721c7c79108fd0d463af854280bf017c90e8b1c80bf120c7c78f9b12e63e3402f8351000a0e3c7ca80ab0216049c79b8847124624042c3817f03123e2c7cc89af0a7a13ec2b08f928b0f2e3c2c18f99135e148e3638542871f01c41c78fa10fce3e4422089771e6e3e2c0bf9320890707241a880ab024e042c241805f12e600147f28feb1fbe4a8479f8063108e01140578923253a240407c82ab1fde148c0ed85430a7a1d9c27990591fd9148e363853f172613f43bb8fec89070d444b9800500e202ac053810b0056011401f804103923fac7f18f3f258a02bc27d8dc080bf0d44002805f09063e3c03789870cf2476a241c97300be3e344468351000a0194291921d1f2a476c35586870e8a13cc055810b12fe175436c8fa10c621d7c2c3848324361502291d1871f36460c1c7855f1f421f7c7cf405f80be01bc4c3897100de148a4b8c05f00de261c1a8800520b619e602280a680bf0d44055810b1db2017c4468973000a17543189069039219e23a2c0450d0e11da33cc0630db21d7c96e8fdf008a1a1c33c86ab08ee25fc35684f31fe63fbc2a082ab126a22fc9198971045e120c3e38744a0d325cc02f8fe89db3017c76c48c38d3e1aac824405f911a0d444b9800500e20e3c4c0919509261a64834805f014e02ac022803f021645e48d780af23fe0aac90480f906ba4a744615209a0e612b482051ffa0de12b481e5069a59a3fac7f9855f0fbe3fc2446c005111a41a47cc921d093e3e524c5c06f014d25fe35786d6911b0d440028973111a0724905488d9316011403880a686a322340938350916732740ea8be286a322cc4bf8351111a00fc8c48f8f03623e441248b1d1f3525fe4598351111a25cc58e897e9fd307247f24b1da606147a4bfc03f20be049c8c448b386a225fc7ca89731f1a3e642c188b32595252601d92be8b7f120449289490b7d25fe1a888b3111a25cc093800512d6045c58e4351916622344b9800500e20e3c4c089871fd206c48ff8127071a47948f3835112fd3fa64b9920900e226041c781c91fd23fac3f28ff2a42700fc0525209a5663e628fec7bf205d22ce00288b312e6262c0d681b123fa4b8c82d51fd80e226044c392d7230522ce00288b323fa48f48c351fd80e22604909518980de0292830c6af256922ce83088b3247941864598ed992e600140e49188916725cc0028071071e26048fe81b103924182446c973000a22cc76c81ad03624b6c904888d1e6e3e4c7c584fb038246148e98c0aa5c7147c8c2904525c31ab49518574911b00144598ed9204625cc0d681b125b648240e4888c9b83370482e488d9e7e3f947f192c5015e00e427d806301a222344489233122e1922904c0711302261c9048f911f3609247c752dba5b6460c90e91daa5b74b6c0e492dd9fca125c7f152db80e226044c392d7a2f24b5c2569202a5af40e4124901ea59b3fac2568fe29db322cc4b9800513163b6479b8f931f1a3e649598f9500ce160c95c8f9b000a262c96652b980721a7482e92d109014ace038898125723e6a957c5ed0c7d3b6676c921d1166461482292b30d0a15b2436c03920ba1a7443652ad80de3d2a950cf3f1fd63f947f1869d00c600e4436905c9db34b5c0d5800520463b64459898b12e6147c4b58b1d2542024c7a592ad255d4b5e4598ed923854b4e2c1858520a14b3e27d92818072417429e90d39202245a76cc0051166262c4b98071071e261c8ca8ed8a0c33fac7f087e71fe53b6600290231fce3b640d5838d20c207247f48ff31fbe18dc1a98cae9db3072479f8fe91fd63ee49628fe3015e0dac01a84fb1b8346fc068498b9b8201c44c090d3206e12b483148b393164a0479b88b3035a06c42af8f8b1f223e7c1a381c11db122ce4b99281131600147cc88b31f364b367cc89731f1a48747ca85832597001431b896b19b122ce7c6817d25723e5403385830d3a120449289490c6e16fa2efc8b30bbd4ae61c787e51f414a069408687256748744ae851ea503262c4b99281035a06c42af81c9068e3ee47f08ff1258a3b62348c4770d2215c2940d281256606ac4b592b89f873d240e08fc2a573262c4b9800525724b0431b8cd9181e160c962cf3f03823ee2960c1c91fd14ae67a492911f8607046074b1da5722c72959d28125664aee0378f96a573072431b8fe8a5674a044b59281131625cc00292af255a4a867f0902125424092957cfdf201e4a8480952ad9b7e09247f59049254318dc2c18cd8a5331a3416452918c6e411a82fc1b12411415682a905ea50325cc0388987232a124c329804508ee139c309850f0a4218bc3139280a50b2c740ea8adca503482494081c91fe94a06225878310cd48fe3c286d8a43b01c44c0498ba43a01c44c5923d8a3e1ab433c521d93162604022868708ee184c28f86ad0da21dcc164520b9fd2127c7f2498b92e6001490580711316461a905c0052416) (ReplayFast.packedGroup 6 0x1f547f383790c5e3e3429081890be617944cd85af035615ba001c00500be000c05684d3201a13548098495022e18dc0958351012a049c8de8f43015e00e444a8b7f24de479a1a8c12b000a017c00184d5015a404c31b8117099a403c2338b1d0b063f7a095c00500be000c26a80ad202618dc08b84cd201e027c58e85830b023f7c80d81a50d5e402c3f7901923e24072056c05f0006134c26a8495000a148c4238921111e02b40959037022e22340938f4d015e00e427d80d103aa4192095c0ad00be125400285230006134c09581270c6e042c4238929118e248c480929d0d560184832854309e61d7c1a884f509f613e47a8868324821b4c7a9865d05561cb411782dd25b113d60308f47015e13f407c903b05561a0c920903c86a321c48dd84fb09f221b2095c0ad00be125400285230006134c26684d508ce04ac08b846700be134c26684d50d86125404084f5256504ae00288471246240443892b7025502b602f8495000a148c4238923253a248444791b100c2000c26984d5013e02741a89037015a4b021a8c05f013e125400285230006134c26684d50d8602041a881a51fc6045c27ac393000a18dc002906509ee13d412e88c9163a160c2be857b1b2223ea58ec96b165d0d4602f809f092a001429188471246240400184d3099a135443892b706a204ae79f8117256e36fc8f28005108e24a446386ab00c21fbc58e906509f20e7c11782a505560ba4095829b250241f483c838f20ed3cfe0029023256a160c598918512d6474c8c38b2e86a3017c24a84cd000a211c4918901013e4adc269887102fa13540cf8351000a045c4238921236236fc79f8fbf205e00ec357898d0ce21b4a79fc0051b7e1fbc79f8637073e25ac5874f3f908e24a446386ab00c20d3411782a505560bac174842d08160a6c226863720ca13e483b907b071e41e26dfc7e90fc240b428f8685248121c680f81170c6e1fbc3f48543207e41043af919686a3211c4918901116a2484447902306a218dc832854309f613e48dd875f10db3d443f4868322fa3d521a8cfc11e8e18dc1a891828a47017c00184d3099a135424a80052066045c291886d012a049c7a480af09f63f0c9378fe890db4a4491e452380be133426a90470a4640840d28fe88a471fbc3f4904f20a24b0c8294461924246c4230412b9fe23fca001c523025621b46df91e72582480c002811700be134424a8005108e24848d88fe30906000c0938f3e8007017c24a8005108e24848d8847900c6248c94e84d11fc609248f281c9254221c400180f9054a0aac7f792091fe921c64388dc189f2487a6dfd05f258121b6095852300be4b042658fe890d7434c29f412b8a46017c24a800500da4704220886b00c636fc095901510da3d0a095c05f08be018c002845100da110424a81f90d56211c4908929118e04ac8ed4dbf9b7e404c268900c9b7f018c228806d088212540fc86ab108e248449488c723b636fc268812a9b7f46bc6df486b90d6403c265901290d7230c8e0806d03f2018443584cb23da4122435c06103f2418c4358f4c9187230c2658dc09187411c26390368a47148c4d788c31f72480c002805f0b5e117c26b80710882408c24a90691e7f072479f4fb980be12549018005022e1fc400286370d8e150c49b91b106d63ee40d591e49f7307247dc48c380be16bc29189af08be135c0388495000a230c7e2917920293f1603081f90882117c2338fc50fe21f944358feb1eaa0b947ab48c380be148c4d7845f092a001404f81a5033e045c31b88c320ab001431b85af09ae415435d90270fde0e9c1d6907120ea1e441c787db1fce0dfc58b8b0708920d02461c7f11f7e0dac36391a3122d148e46191e700be12540028847124624049018117000a148c58ec6370009230e4618b1d202a1fc43f2900b20360b9480e4b1d800a01b4220902300c6114402f849503f2211c49189291202476c31b85229187001402f8495034a045c31b88c3202a1fc480548c3a0aa018c23c88c3108e248c4948901118e150c36390270fde0e7c8389075045e0e3c155906e935f017c4d78b1d1fc707247f14b1d80be131c82487e50fd62c7482849af82aa4b3426390390fe21f943f589af203d4b3682487f10fca40848289053034a0b92832c847243614f27e3c77b24812236446806d2581223622080a11e9a01041b68fc6815b045c0cf8fc700760db47a6906b0f0a118c27c888d20ca02b414d80f925970a94174436d8076045c05784fb06d94b163579314a56b3cfc31b84fb0a794ace2338fe30312160c564446780da119a948d2b3088148f67a484fb015e04449488fc3247a010405092b380da3fa291ecf4909f600e491e5281871a4b4c5864fc39e9200e47e180d1237e118a91ecf49015e044444a8fc3033e3fa24b9c9731e6d482e21a83f090e3049c7f18fed243e0a6c2798178825746c403081f902e605d4937812b069a08bc07a887124163d1c01d8f3ca417120c01a8fc0a413112c3be82eaa3ff112c17651ed90d63d228d7c06d034a11047a680af02e649bc09591af1f8d476e03684411e9e02bc0b9926f02563f248d7c03510ed3fc67f78ff5071e3fc28c3c52d1649460e05780350382033c0f9827908760bb28bcc4411e86044431b900d1e8646f49405069890613ec82ec917120218dc29e505b8676))) (q (ReplayFast.packedGroup 6 0xdac7ec879122920a2c03688c7221e00ec22384cd226e449442389212362263423186710d0213ec83d8f83008625a6149821e888f0a2c03680a5088e010c871824120f50a2e14590048f231e44461c86b06d63f6446184d1099613548879125229200ec33b8972918721ac1b58fd912d2049c4c090e30362230c8a48b1d02fe40149558043048a41ea58ecfd926423e0a4d7c043043526064618249229125a60568fb30156069c493c1c9200921ae89b8495015a21ac8a084b7093e12ac8a49125221e01c44c086870e8a257448cc62b232121ae24a886b2292230e91f915890d7125425084ad224a443c03880450abe029c8aa81b10fda438a1b5c04106d645040d6886b224a01c426580a690d70dac8a08041015a3ecc4358127226e3e0c461892721564ab448c889f22a5249e1b5914110d644dc46180ad1f66049c7c180411232211a461c4971185246649091b103924014955891f09aa443c241914890d70dac8a081ad008221b4855886b0155230e2b0910e90db01bc050486b86d64504268910f09aa452489b80ad1f66018c34e8495107e24848d884831f06010412490e3048a41ec149833704350dae020828b200a01b40cf80a1015a3ecc020828b200a067c1b5912500c601b40858127226e3e0c31b849f015e4aa443590ab255a454c44f8923253a240407c8543054a1d948fa914890d7127c83291a509f6443c26986c722910dae03680a10216049c89b8f830c6e029c191d137092a131c266910f259e4522145c0ad03923eca0a1c4cd014902b60358125015a443c02288c7014a02848a484d12282050c4358fd8828701ac09280ad221e231c8a4886d1f060114052913709a2450408e86370382191c57140ad824a01ac4b484950286438c14590ab124e02840d581b1034a3f648a09005118624840568919236e0c8c7c1886d2292133489286ab0af902b60a190e300d6049449380a103563f640d89141007625a424a836b131a452434080ad20f5230e0a190e300d6049449380a1034a40140d8914103563f644b484952362477446183231f05249e14590ab12d21254015804320f61a041228927229125ce450898c8517050c8718969092a0494035856506e60afc8a486bf046e19dc892834d06ea4014145869f814219e600781088517019c22781ab03623f648a085830515050e4b4849500d63a9c75289af20f6010c056914910da1a7c1248f8321560dcc15f86530d7e08dc10f8221224a0bf4148828907e20e048028067107e19e489b40ad80d6049402180a112d2125422f84d5099a1a248a09125226e087c110829306163e0c02a84fb015a3f640cf90050b5204742c18b24815b00e40be80ad028624624b4c12500d602ac052802b0086010401f907b1fb23e0c340896912e6438c4d7c24f048245242b290aa92e706c42239141200a0c8c8dc898c92d301ac09280a5008641ec055896922921594855824121c606c48a084ab226d25a612784b121c606c48a04143a36e07040a14927899a26344509124918f011426980a4918700ec231898d09e61a04953829320f51a7e34c869f06e642aa446c06b014121c615f810890db02cc01f812510da41ec14980e490db01ac092824521560afc931486b8fe206ac8714791a2820914124907b21c648143f591548c9346fc06945bf91e20d8a056c03b08c5017e8e984e70bc2146a001c2cd1b79000602f800100063e5426580ad1f3115f603392f48af71af48f944f7807213ec27b452391ae233a27bc53f126e24d48d892330c9113d617e834088cf1af411d44618ad60d0a1c7c30510f10d4613a866e85cb17ac2f9852084ab17c42fd851c80030004001c4792576000a0bcc65d0e5104ae37580b1816a09da000c05f000a00040958117016104ae095904909aa411a095c4cb099a418a058c05f0002230c001806f092a001409581791e96110482680b11e9105e6037849509963d2c220906701623d32095c001000601bc7cb805f0006132c96081a504b225a48124001800a045c002805f000616bc0378001088205e431b82552092134c0958fe884ab01bc24a84cd098e3d3c81c80af007213ec44a81c11f9249bc9014179800601bc2208f4b0a3e001402f800300de3d2c31b86c3092a131c0bc87650a8624dc8d887f10fca26bc7f28483124e3d520bcd03d259e3d4a058c765090613ec4354001800601bc7a580010a3e017c04f84cd098e480c0cf81a520a90006002805f0d8e02c431b80010d8612542a1893723624bc44d740b1800a000c0378f4b0d8e18dc28f805f013e000c0378f4b0b5e089424a8081000a1afc11d82a51fce150c59b893505b20b5444b8b1715e203e41fb80b1015e09f446a88cb0fe20952095d26f2385030635686830ee61b4a001c0031f1e017c24a800501823e6426a84cb09a23e6c7ca8f93025625cc0bc867708c2211a0bcc12709e613e40bc829b1f3904ae0d882491f2103060018f8f00be00142d78637015a3e54060812b1f220d441728f8d0b0606245d1864508962e140e98b4e85cb18dc24a806d08823cdc81182e51f36134c7c984fb20c90b960958f910fca3e841728fa286a31aac24a817d034a3e342c185be82571fc43f787e91f363e7c7d092c31f4502b600286370b5e017c26684c71f361fc43f287eb1f223e847cf8fa308961aec3c8838f23ae) (q (ReplayFast.packedGroup 6 0x23944db4f938f8e20c27c6c4251f071f044184f5585e2020a7a6c6251e993d4e836928b1efd3d362e086409e93422c7a3c6b304713cfe4a189b69e6f1a4c10e4f31934a21f43fd4ea78ada013c82c4ea5809a086a6dfc42b039a20c40aa8dbd8f760e2a6c8c7031f092dfe344821c963b1c0c7bf498d843a086c329800d047526060e78c1092e710b41db844c928f1a24461c043043d015e266921c806b01cc8b5402b80ae00ac01a8f31000642ac12188c320f5000e03a8002918700ac01a8f3104961bac8a448b78d2a014410f48b58092087a3cac44307e1015e01a8f3100ae42ac3ca824b229122568d4858c8f2b00d4798805721561e54121907a907f132436c479580561bae3448fc6898b013426246d5801a0882324c79506110cfe0268693067e08821b7c93f0b110da613b83f080af00ac35c8fb3006a3cc47538ea5058208ec11c8017001a015c3bd914904a60944871907b06de0da44c683f105120a2e375827680af00ac16086b9047601f48928239006a3cc47538ea50daa19543ae862f086a209441f914900ae1a24343907b221e093401890e306d2112c90482e7021609e496a91371f0613ec0578649051520fe01582c10d7208ec0068239006a3cc47538ea504a60944871907b06d2112c4c6883f05cd1b5601582c10d7208ec0068239006a3cc47538ea50daa4524129825121c641ec1b7836911691b56920802a80af00d47988495093a015c36a4597867208822c9c5970b2617f2262c68906e30cdc110428b8d0245120cec4e90ddd062e35886d4830b0bf41c540f98d0e133c36b40a98d62131495140578d0e443a015d153006a3cc4054802b0516452407c81851f06012c024910f20f6090c12686812156438c2b2864d1f66401402b8895226e04540c5418585164524015800d006a3cc40c290ab048641ec028804d0d12443c7ec819d224a44dc0c786a2833b00d4798819d023644da0cec371006a3cc402d819d0121222635884c90dad0dc601a8f3103020654802929b228106763588889120244dc27d853f0ebe1b4a0c2c0351e6215948fa8fb3054a015c057810d128e44940c28091244222120c2c0351e62061401a8f310c9a4a6c871819d22810a2e015800d006a3cc4125825304a242ac871907b00a20134024910f1fb23e0c25a828b224a01741b8900506ea08dc15282bf1f6602bc086894686e300d47988181116d0a2e33b80351e6212d412990e3049642ac4b992e91f66401402b810d0302062e0489011110d02a68a980351e623a9c752828b1f0602a40c5907b01f245241258253095242ac8718b1d2249062e01a8f3104a2452407cc0f9224a00d47989337221e12bc89b40f9806a3cc42519136815300d479880a91186452407c907b0486093485590e30c9a06160c2900481f300d47988ea71d4a1a24110821f081e062c80280f92156091c871828906e103e603c80f886e3062c802817d1d4e3a9419383f1087e0dc41e0418b806a3cc40c5818121c60cdc7ec48c3806a3cc4054817d1d4e3a94125825304a242ac871907b1186006403c900503023f6419b81529187263498d86530442087c1938289057a0fc41b78236815300d4798802d1d4e3a94461912513023ecc02b810d0122221c442888f112e02a48a4824b04a6094485590e320f62c7603e86bf263626361488331043502a601a8f31021a02bc02b898d20f6090c855807d015247d24c6c0351e6200b4344821f04f2034c279898d221e13ec89b498d898a11da4c0c0351e6200b44b99149226e159408d90ab0486016c123907b0122438c3448887044246c419c9155266e4afc887497380ee00d4798824b21560afc493c6bf0475230e01a8f31116f1a8c89b48b58442087c198883f85120fc2351c6a300ba00b408d8893107d0a2e01a8f31051641ec12190ab04a2452412690e30aca3ecc3268926912b00d40c28f30851700d479888b521c60a2c855824b112922d601a8f3104a622568a4829308c50a2e7538ea505160a4c10f928b0ca61954193931b057a005c11c827706de0fc2449d21901210a2e198828a90d70bf4219838a908f17842d347918ca6087a3a1c14f22d119d60b281348ce301b486744638d12087a1b6c54924c10dae30982c8864701b4463429d80da0292145c29d043507ce2a6813481f31acc34492ef0476088433a821e815b1a541104061920620ba01ad13701f245040568fb3006a018488784ad092e4524892929b124d018607c9141006a125403090ab00de01143a180a72292128489285c5130d03e601a849500c242ac03784b70956452488791f50d661a1c81a88c681a31a5410f4035806a02b403092bb215500d603090ab00de02b47d9929f006a3e0c01f8127014a132c266914122921fc48718375124d00d60568fb3226e0184855806f006a18dc8a084cb130e1674493403586d63f640e080ad1f6644dc0888061215600d4057806f112a13ec88784c7130e226c6074061815a3ecc49380ad1f6621ac145810b226e049c7c188c322820dac7ec8193038218dc01a8061224a0c8c0688893116e07cc5a581a5075a438a068c36b1fb20a2c0938f83006a02b47d980af038244dc085836d01a2443c27983330e8a41ec122914880c302bc03088471242248c8d2888f253a22d43af80cf01f207cc13c82a5088f10ec173428b90d6) (ReplayFast.packedGroup 6 0x1bfc638c0cd05053056363914e9817089c157447f88fe47025c7c6dd130e0e22543c73d11652a160b5838a916710ac31188328e6f1cdc9668409116610341f98a87150a3372543c1d518262a1637e92dd141f1e944d0c9a5134e23ac46b83a725391cde96687370de21bf437f89a107260edc8338423141e18740ea8c0b18261b1c30b88450f12213c3cf91371829283e2118cd319ba185c42286c70f12213c3cf914119bd268639b86ff0dfa1bc416b89a119a631c46078cdd084e0984201861725ce1e2466f86230e7a20cc4d888d309ce143c05f827d0f6a082445949a18e6e1bfc37e86f103aa302c60986170f12139c287850b0ad6157c09381ba8e6f1cdc4d082d7150a303c30e90791816284c507842704c22e3c60a92e725b2304c3fe92dd25ae267c4d392610106235c39a82ef04fe081c273862f23e12a1616b81d5080641e45438a8b19a6109c1308a8519be4b9c66e87fd25ba267c4d392610106235c39a82ef04fe081c10484e70c5e22cc8f8c5210682040407e8145029600a2542c261084e188c39e8833136226d446988df2479268639b83b9076e22cc83391f105e20754669820907fa1d7c36c8393150a268466e51f18ebe1b641c98c0b1166419c1fe82f104122a1460989a1a5ba1e944d04f5391d60c7a542c2090d8e112c8a590750e42087239bc10b02fa4b941c983b9076e22cc83383fd0e6e303c29686c704121dc44bd88d304fe098416b90788e6f0bc41fe875f0db213cc0ea80cd150a2a24363820923e20a1c7a9813b11aa234c39788cb11d625ec30a825d04ae0c7c115822d0f3e1e9c3d180911042221c427933f0ed61cdc66f52e585ae41e497681d508060334304921911a2235c8b089a7084e252c97252ed85ae41e42138c0f0c3a14b48028c1525ce4b6460992dd25d746f44d352e599ba4b9c9728cdea5cf10c4427844ca5cb188c8d452e387fa08241d38324a5bb1bf440a89330c06303a96dc4ef01794b66202840318254b5e0ea8c1317c6180c37e82091f8a2052969c6fb25a314b47f152cf8d1e087a948c60b0dfa4a42966cc4b03aa2ef260acc1503aa337a7f4c627020646425cbc85b23652e5636c912e8b33197c2cc4b918c0e20525c7c73d106626d443f8b5d8d8e1daa5a5c7ff0f820bc44818830930326045628b91172e10ac3118fe916ba2d2c9618b951266267c8b088310f7e226c5c74fe99722073c5de8fe918264b0e308885b25193fa60e786231722101437e8fe9136226cc8b191ab102a176444d8c0d02b216dc3df858c9fd3188c2158b9110621efc7f44b9797222e5c0e78b9318293f7e204844c972f2e5c5c9c855134526067ef898117253f7e5c8860d1fbe2e42960c9930e8116ae42a85aaa577020c468827ea56f18bc42052b580f208da8f8c3fd05e20e5c104831d23e20a1a959c68f04392e465c881cf03b6303a957c227221f108c1e888cf11e6237c88752a9844e0ab24d0c9a1063d4a9e307867c9e9b18347a652a18dfa10143d28811134a269c47588d72539176e28085db0c714a76104827f079e0c7a94dc7bb0ff14a469308814a5031cf4417526f85e20e6418f526184c2267c4d388db11ae48f643f82af04fe09143b551ed8dfa101449980c723d948c646c92219102071a90fc21d0d261a3c3c4521d841241aa90cc261050548263818607102d480e303894aa3e7139c28551f191d623528f6d27f050d215e42b928ca24b10f448391612249468e27791a2a3cf053c0d94231846249c28f2c87511fd1c6638c870d0cdd477620f91db8c3e44928e1c85d209147061c3838902d6159a23fc6b91e964ab43ae81670cca06e41c585c908fd46fe1a68227073e421c8a290d6a37b21fc85551bb8c363e328dcc125017946de307863ea34b03748d251af874210f28d4c73d1065469606b8028a34703f405e519f8bda143a8c6d18d1025461e3088c12a307188c7c65179887a45fc40a516b86c6495c41851598d8e1fe28aac8510c89454e314884d0c81433e20090ce915f23cc45751498472144c3ab851ea28b1ae411c4f838c463e0a8a0c623226f1f044188f990fe92b165628fd90c1a2b147ec9011170144963df88309fb33f645fe81e1181d443e1af81c90559438e90684310c52209435a91d6a1b31b1c11390a8a19f0c8447589a510252c8e5918c14a1571b1c3b8480fa2ca203a845c4070c161bc440a4ac5958a0b74827d04f250941ee2a485a4a0f331c40ea8bd0a0d3336c0ea8c10a0cf32bc0ea8bf0a0bf1d0482ac14f0f3e0d12828c22706c1413e0e881df181d413617887c1044e0d8447989b31f1941262e78644a08f18449464ac5a0362b12820c5e3242d40fe957850ea07b189c30790398b9e18fa81bc5c9242d40ce0a78344a0371834808c5cf242d403e1af81c90569403636387f4a00b1cf47f14ff58b92123c0b485a89fcb1b1c3d283a721b12b167f282dd15893fce30680e105913fc646f88f4958b2b140e88b4a97232e440ea8b4a9fdf26a47f5c9310c713f960be8fe505ba2e027f4c89b18193f960e781d715b93f8e8cf88329fbf21749464b81a462074c0e78b809fb307540e98cc49f931bf44998fc5a4fe09fa7e1c2f1044e233c46f82ae9f831ad43ea4fb99362458c4884fb3817e071a7d1c703185d3e868ce88129f3b1fdc7ccc87d13653e5e8ce8f8c9f2b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a22262c5fb0bd206fc07580e50096142a0a1c0f10a39034606a8d53052601242fd85e9037e03b4068850a81ab29f46b8814301aa352c6f94143a0ba050c68e85fb0bd202fc2878495095e0ccc71c40d58286347402d822520ba29f46b882471f06386434484c51b12035403b80731ca2367c0c086a31d39035682e84c51b121a240a18d1d005a046c0de81bf23c638e427d81c1031e024444391b1111e4afc06a8ea104f236fa869c6b10da541760a18d1d1b9641741288e889a970afc03a8f4b1a95417653e8d7120ba15946f9505d9b96050c36dc2431a390d2e1218df2828729f46b885fb0bd202fc28785f100d61b6c16382bf024a37cc28d845920ba372c1228e89048238641a58143265a453a82ec1bd037e4c0a53eca7d0bf617a405f850f21a634742f880f10a3a4cb471c84fb0222125426684cb1d1239dc82e848294fb17ec2f480bf0a1e434c68e85f101e214749968e3909f601c422c8521264e37cc0de85f7037e29f401480410086372c12292e11d1129f632d8a7d12ba12b4744532d80e2011498584c70cb611da993d0d31a3a03c42fd85f1255a1482869d0d301e217ec2f8852101e217ec2f882c126374c8428e45978b2e088419b8570a1a737cc07885fb0be23e0c1218dcb0d123f1c2904e9d9f8e3a727c1cdf304963a226ffc11d18991b6e0df806b0db5342e68c8d0b08fd356e86992349a9717ec2f88d4a9a5b17ec2f88777263634b415f8d4ba642146a696c78326361e046a581251bfe34b26a5c7830f024c6c6a585e90be2190c6268f83023a356a7c1c1bf1cc2379c688806b02120b547c19319848a00126a5c5e90be2190c626811f0232352a626d31918993a66265851a9bff3a641258dfe93df182c203881483df27bc50489e103de28724f7c9ef2647073c4f349ef83ca27ba990c07d124d4c7e46b890ca63b373c1288e8ca6371ddc98b531983a6078457153178bf617c42905313839233fa988c1cf137931366268b16a61f196432d80289c5312842568e28a61b116428d4f8380863e0a985c1bd037e115c0228028a60f125c71a49f393e6073c510530383fe010c01452ff893611fa97dc5fb0be24bde060851aa5eb070456f52f392fe169a978cc4703aa2eea8e4d1c90e554bb6341889d913a1cb2972c6b30da5137626e847e9a17342c25a84bb1c59342e68884ad1a154b762fd85f10a354b660319310a0b7121423f4951837a17a42fb905b02a5224e4498950a5af06f42ce8172a59b074c5375255837a06fc98b523d892e11fa913c65d0e61453e2f485f7229d454e3498dbea29f01042b751258bd217dc2b7505f8d460012827c59b0715002610080089fb317ec2f884590a393e0e0de81bf043e07fc32c80289a8b3e0c27e84f91a893e0e6a584ff1c5903be30a841101dd36fe19c821c99c71c2c38b866e99c31a34345856c921723cc48546e990161ba42fe4cb18a92170c2b74c9f88ae116c28547b38e2a1c2433747ad8f5a1ecc33742878ad60152140c28707920a02327c62b0c9e1492626c1df17e3075456d4b81a1fa3c6c24e911293df07844f74b23895e12b47964b09a2063c3425d910c88ff11fc5c0847f20363f6257bc90908792bae76f906d0496405a4a5c6011fde252a562c71b0a152a163e98a84934305a40dc49818c2218a4426864290af184442b47378c46449223fc9810e6e11fc8278449209111fe39b8b2303a22bdc4c0873708fe173c827447f854a260439b904f134231cc59181d107722b14575842d230e25cc17e885d08fe338c670862320be267c45691611b7e03c47f34aeb99620b8c5844ac5869a26045628737209e26846398b2303a22fc41308c4d05c62baa639c43110aa419a5f8c22718e6089c152898113420ee439b904f01e22fc48278ce3073e1f043228fe7228a166492a908e98e7109c39b82ad11be26d46398f8319c531ce39b904f17e321743224b23930226845628737209e2ef4608885d05b225cc8338bd105c62fc420b843104c22b741138b2301e60ab431188e1116207340af8c0d0b9219124d0cac513021cdc82789a12386042c8278c4d1822327c20182092092216c67087a5231e26944d388eb11ae2bdc9718261038209f25cbc8ef11cd268639b8b97134230425cbc9810e6e470c8274b1f8c222e5a57bcaf7163e0b5c6394af785c60b6457b50699b66443a827d04f05c641a2871c6bd047141e6301891092c709844b149a183a22c7a39bc7371342413a81cc42f05d12c8610483a70d8e112c8134a0f891e4a1a4d0c73713022b1483c8b21086221548338ff5229e4b6437e89a103a224cc5078b0093431bf45f187a51342489a7fac855081a18444109153230e17248714b218e6e2c8c4c08737158a41e4590923d080a1bf41db862308564b340e886272072267c8b08ff5106140e640a85ff20713fd63dd87bf1fea3032966c62308562b74499899f22c220c43dd87bf16363fd62e4816b1fea06e40db929d8082029291ed14f230f103442d897296431cdc5908b0903a22fc27cbc8db11a12c865908ac50e6e41e437e8f97202226027cbc4050c4617fc7cb881496431cdc91e8611230e0744590523d8e6e453c42d89810c4e47c62e78640a29f2c840e88c12a28310348d9507995d607445de473793022b1480d8736a0cf10241dc844c99bb01d411b4cd384c2) (ReplayFast.packedGroup 6 0x358244fc5e90be218fc6f58de70c6e066c6f381bd037e249c7328097013a221c0148d63111f045c4ec4141819e17c42f4814108b2132c53e863f0082026c04e8e65033606446c14871837e21c20a0d2ad25b9033e02b85fb0be2050495688c7111e11fc067851b0be217a422c84cb14fa18fc706803f013637fc69f488f80de08049858dcb1ae1033e0378dcb12ba12541f083d9089a1e0c95685fb0be2382406782bf0a49033e2458db100de08049858e05007a4ab470e81bf0476042417492551ace09e414d8041113e34fc6c08921015e043c0e0888f019d257603782d70136495411d48c7a55a17ec2f882ed8aca14820a0c48b00ae17ec1ec85f107c206fc1bc8e150f0225746b3806b024a0424163814105da113491f84cd0a3505060358125037e04243c0829b05a205044638d9f24a5231e69f806b024a05040208d810382231c62691d51b2e36540bf8abd1b3f027436c4141814a05040504d9780d604944638e051b2e07046c080411b33067c0504d97824a2b7c27d8e0c92bb015c245837912ba38526c4c0c1059d257607885fb0be2148434185fb0be236244ae4d93853603926c4c4cd0a3935c670a8e0909363812150c68f0542087a0a0c4d5028106260c48d5f83a607845104189941a07545394141837a17c42f481bf013e18fc6268141124e06240144d538d66255269ac1bd037e297c53080289a3b371c1208dee86f30de412782491b550de66d882451bb906260e881dd141905060ef8c4c80af05040d281b10be217dc0c483790d061334979805686f306240a081b1035617a42fb83790add249e4ea844183a228721bccd710282069402284c7014a11fc09286cb1b3607be0e48d6c831335c412a8125110d05060c481bd091605046c7806d02e605c41bc8375088236ac69b892703de371c0028d1d25ae370c25b905a9a3b15e42fd85f10bd217dc6dd85a3094201a448f92b91b6d249e3c18dd6828317ec2f881bf124e110473b8140924f06242fd85f100d601bc038806d1b2609146cd80c10a4905062fd85f102823474386c5fb0be2049428e4233a60e39320a0c18903de08cc386814106ea0de4220848b25ae367c4938d35014e11fc0228d890956354a69ac2451a9e367c2fd85f10bd2131c286863f1b12354c27d86371832073c5cd49278bee37bc949847f096e379a0a0c5fb0be217dc6cd82451b264ab496f85ad0b4e249c26581410a411c360de85f10bee05c46cd82451b264b7c94f85ac846711040de81731b3634d41228d9304024ab496f930b1b42368c6cb86a11b963664119849b046e0a9415f870d1abd372e95685fb0be2249c6d2c2bf0a4108ce100930b1b2e4ab46cc849b08fe08cc1b9823b1abe0a94386c0af021e4b62119c5fb0be206fc92a82330136042429241ef837a0f841f3868322fa07bc0b986d30e1a1acc1c8470d8782112c6d2448b80861b6a0f7c6d90be217dc26684d50b4506260f7848b0dc637cc38681888f93494c71c41898bf617c46e5804100860f642f885e907ce0624321863f08961f249234df383de122c371803f0082010c02285fb0be237cc0c48dcb81560494290448b83de003401f85fb0be206fc2458dcb1cef1ddc69682e305b204242904dcb8bf601142f4803f0082143402183d907ce372c70c4df38bf60f642f885e907ce143432187831b97112c39783c310320d226bfc7810db1062600680410bf617c404d8e650312132c68ec8870a39122e0f7800d0082010c2f885e91be602ac2458dcb08960b44321823b1cca05fc0c48d7f09aa34726e5c03f0082010c0228d2d0bf60f641f39253189a46d46e54e39a45e2af20c4c18902fe360a245cdf303de00fc021800d091634b471c448b815617c42f481bf08960b4432181091cee13342658927091600046cf81891cc939de0df810904a939960f8924c9c73194c0f7803f008a38e448e87289c7307bc020804307b20f9c1e187b5069137ce0f7803f0082010c02285fb0bd20b74170850d1be6194c3948e39103203bc1e14e3987b20f9c9234df383de010402183d907ce372e6e5868b248d372e1ec83e70e52491c00980150f5a0f0a0f7c0c31b96029c22080a11be638e40df81bd014e17a47ec80290be2095426581ee9ca306f40df930e83df18fc0f74e398bf617c417182dd0896386448e84c70a3938661ec85e90e5e1cb434588209be706f40df86670cd200a26e5c071018609526cfce73048a37aa6c4cde7048a39826b8c5fb0be248aa6a9cdb7048a38d268ecd85048a35f236dc295259d028e0518e6485ab12d423f40d5893a11fa051c5fb0be20b54051851c81a3073c0ea8b6a8147347436d80d51aa6012c06884c7037e06f422b80710052196c16a85f10bf649542908493024e25740518e890b8a12dc73b4d1d8db60344263847e81a3034416a825494fb06f40df820100fa00a236dc2d504aa03546a986db024e034668e82d501a2372c2fd85f1048637cc03e834a8db717a42fd850b05aa03446e580d51aa617c4928800d007e34741218df306973d2c29042d581a2372c06a8d530bf617a40df8123069601dc16a81090a160afc9288df3007e1b6a1a5c0d51aa6048c0688dcb110e01ac68e80750695221e2fd85f1037e0424163851a85ab03546a9804b024613140688dcb037e01dc0849255057e0b546f992b1048a)) (q (ReplayFast.packedGroup 6 0x2e413b4d0188d617442b94327864e0fc267fc7cd0cdd33f6337846b0a9615b20cec271033925a6024896899f31bec2989165172132ee2f9850a97231bec5c84cb987ca0a8a3a4c7490e9a19ba633c62b0a412dee2149004963f101c7e44a85884a44da27bc49709ed226621491a88b5b139c44c434b83ae16b2119c34b0465200e21a8a8490030e9c95046a389461a8a3c7c8010f1d1b8640186e085f707f417d487383fa21ca135c1fb04d524a63118928913b109444e4a7d8c4e4642530c60f0591297e03d92d6931310349734987880a48224b2c3fb230125764c487df0fce1f948684955881a2c7a3a2c4d30e89254603e8986844701441114929885620c2463c411029e1ed41a2489d8c3e3e4a44cd2990a19225e4348c9a86b3458441783590105221620f90048a07140c29048718e4e2112281d26300ee146a1b3c5030a0e17f21b2c36707960d92346c61309ce0db22eacd9b0ec236822d6c1cf03b62b8a2c1c07302f515f60e98cc689bb29340ea89fc88fb12b423f434b9c52391424d8e2c859b16b432185d4854306fc16680750211065600e90e8831b1b8c1ec85e902c220dc903418383aa2d220b0c5f107c20f9c2fb879d10322092043c0490541001e0518007264a17c44aa86b1010e1cd42fd851a810f03046a980870d0607bc6fb8d671cf63ab412382951c3a36fc3f08eaa81531e2c4b240878f021a0c972805703de1e043418087015233fc67e8d150306340c2f883e107ce17dc8be85a7072234a41ae8585036a2dea054c057010e33fc68181ef1a2a1e0434183eb0be20f841f385f7021a26548be85a7072234a41ae8585197202a469a80c11a42212465d873d18ce041c16740a994be298402b87810d0645f469481ef037e0034692833b23960efa043c057010e02a44ca810d809a1b6a054c1ef0f021a0c0de85f10bee45f40d080a912a200340b990d30b4502a602b86830151021e02b81ef0f021a0c04380a9a2fa34a469285fb0be202a497b40cf80a21b6a043c1ef2249001e05180070d1e0a540678dbf03de1b6c028802f809a15ca003c0cf00ae223c00380571a9633e40f781952625001e0f780cf00ae223c0ca8d63005e001c00680751ac2021c085810d118e353a043c1ef019e015c44781951ac600bc739800700fa39342c184a71b8e00c40c6805908f9001e0f780cf00ae223c0ca8d63005e371c0188e73031a01642f885f725be3a542d3834b000e22140488495094e261c72640078b0a063402c9233112e021c44c8e4d26424a7c15282bf069a35840038160869707bc0678057111e06546b1802f021621c46b081151cc106560de85f10bee01e412c837525d205062d1817a805f07bc1288dc300ae223c0678141069635f40ca84bd0bf617c4017800d00963d2c69b931d20be36e46d29320805f01640f782511b86015c44780cf02820d2c6be8195005e115c25e82010bf606f42f885e90bee06fc53e80291b7601d434e8d610afa24a44458091021604344638d368697370c2b587eb1ba505061288dc3097a223c26e807d25be1f946ea40cf80ae0d2c0a080cf12b9050668381411a310d2e02b86db0a4a003434641ef80ae17ec2f481ef1a021a3c36d829500920144286889d0a4a352c1a545258a4a346468182491a0d0d2e2fd8d010db600342f8834a9a0307bc02b85fb0be226546a58d0b1a0e05046808d189a17015c0f789951a9617ec2f88d0b1a022572685c05703de26546a585fb0be2033c680c4cd099214724cac9951a02340c1208d0683df015c2fd85f103de34b468586831a3934b62fd83d90bd206fc34786db052a01246df800d00a214346b888210e5e1ddc69682d902124c5a6b8c78323fd342e2fd85f1111e352c1a585f10bf6489444748c7837e364a0f7cd711a160a6c0f7800d0db6015c463888e9a1707bc00686db00ae17c46858d71111e01f403a92869ae31a0c44492fa9acf37dc1218dce9a1707bc00686db00ae06fc07688c7111e1a0c44e48c780ea04a20f7c057037a0f642f481bf03de231c36d82950092478c6df8d0b1ace1cbc410844b05ce040c0944d6785c634b244ec7811139231e0f785fb0be2231c68ec88925ed231e02b888f0d1b3d2c2f885fb1a9614820f7c0570ca6195434686830d1e1a2c7288d0b111e08ec16d81ef05a63862447c8c7111e3462685c5fb0bd2037c28641ef85b60b5c2fd85f103de342c4338d1d035e014c09191c49a3b0f641f383c302a20d22685c3d907ce174c1e183490206011c09441ef9a1611fc0f78251096a36da0f7c47f118e38d40f7849d1a3935866b682511ac1358e6cd82511b1d347672682511b71227e365847e8a4b149444f4995932a09341238daa932b37741218db092bb38541288db0819f094c06748c7918e37bc1218dc6918f092c1288daa913f38541258ddc911f340c1228d0083df4ba49908d9b057e07ba292c253048e37ba0a0c24f04a63402067cd19049a371a02bc48b019e050423f8057040201bc98584cd0a4a1afc44f452580ae4ab42fd85f106e6223c292489f8466093c7148004846708cc730488f80de372a386c16b036d13363c086b31329015e0a080cf0916015c1bc8d7f1a390506067848b00ae06f42f885e9037e05041bc8d1d099a135431f870d113e09046e180050c6e066c4938e65012e02744438029111e) (q (ReplayFast.packedGroup 6 0x46748c153c3a7ae4f0c64c53d787460e646554305860a0e221abc5e106ad0c1e404830707e14f5600f801101cd4f4e1f38878a7a318548d948358c3e20d29e7c40117214ef61e782ef27794f36329875ca7970c0c1c54f538fa61b9a1e8cf5307a14f261d183a9170d4f063cf93c0a78f1bc48a0519f886a467a3d1c7a30f4e19429e2c6b10cdd0ebe64c83af16ed4f0e1cd8c90a7831bc43f14523a2c22262187c315061e148c13e48a587fa22929dfc6f10dfe211460c53b99dda31a42128c8691531bc437f884519410b2e1788caa85170b2c14548a5914a22a404188d727714ef61c493bb844a0aba9dcc3cf061a09f292cc4250f8e496444e4877827204ec43b51c98d1647229dbc62f02d61f4c95e53b58d120882873c2b701090f3639e90e6856b43ac9cf90dc85630ad41e682b0a7671a14369865f0f714ec6111895320594ebe8758f3720613e6e1268f9aa69f08249a753ad82d618ac95e45a78a921eec2d353aba1c6451442453a997ae321c9d3c60b274b3ee48c153a39eea4a2c81853a184a24372056c05101594e7e34287b8a19f182c867539d8042004c07353938f6a4e4a676c049008e0d0265bcced196e3302676c7c10f8a33b29cdc84f19354e6626c84e1090e1b4a9cbc3f704fd4e561fb8282a72710446cd8788a7230d140268342a1db1f64876538f80460054072538d98b231143638a84a71700fc8c453898c461b1c1cf8a84a70f184c28885f30ae94e169b9804306813bc61248ef0a7071c0c67253818d121a141a346658cca19743ed537f8b8615248e3c46b238d4df647c8998a6f709cc96d537990fe1daa9bbd27f10214dd63168848a6e70d049ad821e906b1f1c41a530190164c029b8c7550eb219ba9b7c5490b864db6309846b0ad94dae32e872a9a6b202469a51e18c2647829b4c4e724294d9e30b871b05910a2e05c828aa6cb39ec66253638f4225829b0cf3f0b114d7e2a885fca6bb08941c348b5a6b622d41a05357a40649fc9ab535b86821a4c1a242fb85f6194240bc405050649fc40b535986860fc4103825f04fd366e1a1868f1b354d5e0658703050135c66b883f0a6ab185438d8788a6a71a3c8d043598852236c1ac5351817e1bc41b5533988624ce29a7c0c7269b098413e534b8862214c83353498ffe1ff46795347a4c6003493c534590b211328b9c73d085245cc44c534388521cf415953418d8a1dc299ed3210a3d3bb6210842919810da62fc80bb09da0da2773c68b0d0a1e1a76acee71daa093c776533b8bea179c2b7533990a63e4a1a7c6ad069d4cd63118a848463059c1185137884244da999c44b01dd4cc61cf83b116f94c9e35c875ca64b18bc41188250ea633fa98ec6b91c8a1d7298cc29506854c5e42c80eea62730a439e8bd6a61f1eec95e530d890e147a983c71904d7364c337400b84d6002a981c75b059d32de3df8cb69e1f126c78752fd85fa0e1a970c40f25c105c60368170a5f74904369834f8d5e2122030c34f00c14bde24292f38c56146a8d4d1a91de135f63158d7ca5cf1a0c3428cb89d8f089c65e4ec59d863b141278ec6a5c308643428342a5bf389c74d824f1bb54b7635e807504751a7e035869ea5b31b4c92086af10854b5e35787d68cf301ac33c80a4a1a31cd486852bf8a6e4ae6362876ea56f1cd495b52b1936e24a2950c42923b54a6635787db0cae1b4a280c32d07e1138e271850080c310841a982a700c14a061388d92a4ab4244778824d2039491e113839d1dcd48be218844ca44b45148718842a41301bc23351ff8c3e22628f1c62b086a1f4c8c051ada28a46b2327c0790c9d471684890e321d946b62898cdd0a3d46a677282451e593a5674a8cbea33f1f4c42451818e9e21228a7c3f907ee2f0a8a4c6150f1144de3e09280a24b18ac4a850e9876a1c326becd7d0b49434e36287faa1a31eec424505f89da1d4c377505d890a1362463c3b505fa231a82dd18b240d3a7630a84111d3940163fa87bb0dcd34063da8d009bff02046ff4fd990320d1a7e4c4351f271d3c70c4f838c5e4642756c71b10893aae42580ee9d43104438d86171d3b1ed43c44e95844e3212025c04b0add3a2636587f89cf7121428f4987934e261a73bc5e30be61442739c2051b1d39462f0919e9c8b202c13883f086b30d641574e3980d60292716c6fd1c53098413f4e198c5e208a14ec29d036d04b6096856e9c1b139c05f91ea9c130bbc0414e05820e4bf26ffc5cb037137ce43488289bd716bc0dc4de7840e0d026e9ccdd2291372e0a783409b8f0f3c1564dbf8f3e36026ddc39b17ed36e603c823a9b6f46b43834d078c26341a6d8c46b00a936ae0a783469b4b0f941eb83eb06a12e8e0af8ba29b470f941eb83429b4305140144d9f96fa056465b4d9b86860d14026821e955b2aa4556866e9b2f1bf46284d958c0e182c60c4d9389da1bba6c7c2ff0051360e309846b197615b26c0c14f1a0133fe3e88cfe9aff184c2854d7d8be6146a6b8c4e909d609da6b3c5e90bf613142874d63886e201c3e887cd06a346641a883f09ac301242314d4b809249e220cc41b083134de0a783c0883310646344d3586020fc234bc46f0f6e1a5a696c6570ca61f6a65cccb9069134a61f8919904e219ba692c45b2619348698c909c9a3b18bc4144d1580de08da685c3cf055d341e235850a9a07) (ReplayFast.packedGroup 6 0x414447a88df209a0b7462c48178612326c641862f10821d4c3ab8431104a50141db89731312102c67787a50c160e9c55493f518b209849d891c919ca365c0668816a393139c9f9902d239235fa7cdc2b115f62c1c21888250f76210439a8ae31f362c3c1cb82f10842089c82888f111ea458c46f82af04c22bc420589d913aa0fcc8c78b389f370ac459b89d913aa2c1c21888250f76155c3e686c7074e0ba42058f9b076e0fcc5838b39056b1e9415a4f9b85622c1c1d38b2f15c627644ea8acb0b6e3e6c1f98b38a69322cc37f9313a6f226d2679c42507fa1ffc9f6431b8c464fc2184d41706360c246528ca919224f9c679504d84c20aba679c2dd05ae3104631873d044e0984a0143098636505c16e82d727724f1c1848c2d18ba321c66083ff041209841cb82f1044e33cc20693ef0d8e095c4648dd9010533ce9a48cf30dfa4aea184d41706360b7416b93b90ffe0c245fb8bc317ae4c4c1fe93ea8613505c18d82dd05ae4f1c8268c691872188c1cb820927520c24642504da82e0c6c16e82d727724f1c31193f7081a4fbca0e904ca01f236c477900ea7ef4ee49fb904d988a0e5c82653f78e7a0ffc3ff93bf04c23f0c65f53c799e230a41d78c59190632f43ff83ff04c20e5c178910e8637505c18d8ca519522f9c21582dd05ae310463193bf194e10344b99410a77f1cf4201929086370e9c18d53afa51601529d1c001025147462f493c7000d3f560e78b6087e7185490888208637505c16e93bf076e25cc20693af06364fec62e431ba82e0b7416b93bf076e25cc1f9840d275e0c6c706d41b18550c6e311831b20624e8c75281c11fa90c6e1048c3918b64744a0088990de2365c4d888a722c6204c18d8e0d038d4ebe9fa8cef0f4a4eba875cf3721d54efe95b941705ae0b74a0793f717ae2f0c311826104120ff4a0d8c2b081a4efc13f85238a462342a0dc80117854fdea07941705ae0b74a0d840d27de073c5b08b6b04121cf4363907f27ee41d2a0ec2090e7a1b1c83f926b20e9506ea07941705ae0b740e78b6116d62eac1048b1f84c22c7aa0bc2b1160e0e9ca0b54198dfe0334140541785622cec3118b37160e505c587941b05a22bc4104941916720c2620693ef0f821b1c8408a8520ea1e7c184917ca8370ac45838b0f1676188c215904d15f5505e1588b37282e0b44a0c8b39081a25cca0a5419960e2004578541785d2102c4b982b1282b2b8c0e78acaa4d74904356926aa8272f9ca08c1cf16ed503e6149405839e2ea29f8c401279322648ce8b90a56f2eb40e78c2ca19f1e948674ec7a33a20526cfc2f127c90df61be82bc8f331e646cf4ba38d8a11fa3eec6930f7106569ef81950cdd160e00c85828f33055c5d1428b8862201c00c862f1082209414587dc875f3b1c641413386fe04ca159d3c9075d0ac68bf87990566042c218840b089a0b441c9938d03e2490c363897320ce4fc4a0282f10842089c95b82b111ea0d843dd87c5104a18b4a06c1d118410ac646688df04b6044c15852b7a56e0aca960d1990c2a416a00cc01f003204227cdc7a5258106560ca802302113b1676282531f353f2e7c88fa904a23b127dfcfcb1fa209147df540b9f4a3e441228fa8a813015c151522f881648ba452c82507a620823ccc2b302162292184c683103d04ce09987990611495e469827c914b326c17442b3856620d60e88c2c8f8f10943e3883524ae41421acc6f127a10ace8bf8359081a22940f8897305660b449dc82d1081a25cc9c693f10e7a1f0489b89b3136a23cc46f8d0b844e0e7c6859050a3db08dc68a807903650ace1ac840d03e225cc45293f123da5024159842f20ce4fbca0282090f821b1c83a9081258a41f2159c40d23da50244b993f1271a098439e8425056550260e893be856744dc4da88df10fe0acc08b876c86b30d648bf5259a7ae480a8bfc1dd03a2300a1e6d17f24750d661e6835905a22294a04938d27e21cf492c5409876e07c2a03cf990ff1500e15788df136a44da1e6c359114a102c226842d05a20f3292cc22724b10f369c693f1073e0f3292cc0f3116645c415843cd844e0f348a2909086b322940f8835907260edc1dc9403280e31043119258a80f2004a02435986b2500e0e88c2a86b30d648f6c1d117850d660f888a5280647b41ac842f20ce50121acc405271a0d649f8c1d117ed47b6a0188a50dfa0c2c10493f123da0e5c5fb540383e210b48339403280b07445f35403900222929c6c1d117ad49663d2938c92f3057c92c43598e7a1ffc37e826106b223444bc9219023a1db2a00c3cd234243929ffc16900d606e2457c2f1072e188c21487c702be414445781cca7fb0e5c214904c914b042c921430f914a0c3c0e353fb900233ca9fcc6c719f14fde06092410d0a207a9fac20918b14fce79b92b32516088c7529386a07340e422653f1a1ca4acc81853ef9e6e4acc40f53ed8e7a4fae1308fc2a7d30fec40a47758d761dd29f3c423085633029f2c26107fa23129e6c4ed0e594e0e46988c5062609fa8d0d1a10dc64f326cbcd9719ce316c37f8cee9b2f4e0c37d8d96a7074e0c62c4871882621c29f1c41307e14f863478728a7bf008400d8108a7bb10d4317879b0ea621229edc7110e4633fa9ecc3cf05de4d741564f5588423d523cdc62f0cde33fc3ab88488aa31e6c2a88308a7af)))) (q (q (ReplayFast.packedGroup 6 0x4fcc1048004a8471d5c317851aa8431c843d88788a83f10ac8ed49038ffe098448188989f9710ac0e6458f8f7e163a77acef50a3d3b167628fca8dab08e411b86530da94e2e10d821d001a194c9774d01829e340240bc423102d4dee093938a9b2b180c6ca4105820a4dea7e1c4211f8546fe15291be969710945a54b8f80f62e3aa0ec6590dad0c1e0de8306a83707540ed89e4a82f101440954118c620622a02d2031775482e0f0920aa807085c809539f802e00340764583804a18c42c188630f063a72096c1450259160e1718bf10b061df428f939f08120b7c22582d908863834990814f0b8a17440a481b30dba01ec8f4817aa80311841a053fb8abe0d129fbc5ef0bf214829dcc62b0b494e7e9cf93b8a7e301ec24953ed802e003407253078d7e19ba77acc6709253bce779849b1de93c8e85c849d217d3c463378271260d2bde40a9163083e2bda783d3791e0e3c4479153eb8be61794025c04b0ae94f9e2f985e50ae14f1e20887888e3b174426f45838b0618c438e802505be218a9d4c5ef0bf2146a2c1c0250c62160c3c182d92751160e3c1939f004a18c474e886308124a449dc8e0d029e17140d9937305fa160a9dcc90f1c194ec6301860515cd0bfe30186051825052600882ff02924dca9d4ce9d10c54e7e5f883b91c1b18c470643698a9a0da243cc6050c022b7a180c30110f11c7638e8e9c93a3274429389cea6f34de4882849d22353c4624d8f10a6f312a425a90f0a6e31a3c3984bd18b722f4296cc6850d120d0a706c1f10696075455e4cc390fa1fe234bc4110f5a1e2233ac6170a15161e2b785710f6e11da096c54d0ce9012e1998346804b212c429874f0c5e4b6401291910f061e14170804b0b5e04b42c3414199da03b2096c74f0c5e148427784ed0bca17cc28f91911a4a4c3426584c3025203b40098151009215d434b87af0cdd012e170874f0c5e148427785fb0bca17cc28f9191100e0504025812900e204b40a78151014d1b3e2dc8cc2828318bc29084ef0d9e1384094847101d9009696c884b10a600943c182e1024605041b58e0ca683037c014522585fa10d41c350d989ce35fc99b851a9c1b16bc2c3c47f202a149c86c436985fe161a0a0c5d1030500963a792d902060404429862f004a383428d85f30bca17ec27382e1024a48940c1814f036a243c2b785710f6e0cd4195847706d2004441d8140a44b060c1da890e9c1b1e14012874f25b2040c6e988530a2a1e0c091812523d6060c4878e0d244a11fa913c68f118519d617f86749db7194c913404b81da05440254025a5b200943c2812509bd009696c8853004a1b3e04f8182804b121496c8853004a138423784710e9e040c6e982e1043e3b6c135c1d503c216cc6004025890e121496c81010c5e1d3c69288530efe4cdc3678183029e06d44878573076a1ebc31787db02f6212401283df04d54b664298bf09c1b0cdc706412d825a15c2960c6030c0a180460e48798f5e21e26e9c0751ba533866708730a523003c00681088aab15742aa52258b723b6a694c40f1a51482e0ea8a08a393058c0d950d98c3a07840ea8c0712962eea6e9c62f1ba6119c21a8848a1473514051501583c207545ff418383c2076c0c14da1808236840534305886a1f3418250138296014a775c3f907ee0fec5e3433180e2010c052432786620c9a76ec80705fa482a76acedd20263bac12282511da9404e76e825304923b52775ced70496402a76ecedd1dd609041268ed49dd7421c1218efa9dbb409c80a82471db93b6e8518edb048a09447754edb9db6092c80950a3a0c63c8c12190a2a0a31d3c31791e3086a124c3e888489fe305140a58e049fa30bfc0a281349f3701cc03a92fc97e3077c0f08bf09c1b0ccc19c85729993180c3008cc89b1f46646c783f0997f1b2c3fd4a578c3a252a526c42120a122a631881e703b6078456148a58c32162240bc62102be07323c9c4e701c247aa39bc5292681148e29085fd0a964dc21d7c41f0e6d0c362919218831b1c3c390861709ce18bc94385210d6e19bc0c687930eea2292184c41b0c461ffc1fa8261113226c44dc88d327ca220c9cb830d08790ad61848c9b0c5e21043a987571f360ad465282dd18822f9c64d8c63084e295c52d862f10821d5c3a987350862209420183af1922089c82688dd11a6458c4998ca7081a22a490392190c2e033465043af8806109c420873528220edc4c49291194d0ad61848c9b0c5e21043a987571f360b741d783091936205c2068aa9102e103415a48178612326c31788410ea61d5c1d7881714a2293461c880107e6321240bc309086218bc42087530eae20944038e0d056b0ad41848c9b0c5e10c441288410e6a0e9c3dd8427102e32fc62d8e9505e209841578ff106c1205e1848c9b08620ebc15a8fd10cae48944008817188a4e7c858c7a5044e42c27e8d22525b2087440b8c5b1d2a08243639014902f200486c8c44856b0c243178c9b10821d4c3ab8f9b05ba0e9c1d783090c5e10c441287cd2392103440b86c7076e0ad46158c5b041240c45bf928b1d4a3dac0e08fd0a3930c2431788410ea61d5c1d78431104a201c4b988171c1b47449604aa99872200464248179c1a3f540e7880117550ebe61483091936320c31788410ea61d5c7cd8427086220943dd8735102e32f41d7839705e2) (q (ReplayFast.packedGroup 6 0x4ea23f6c5431c6e1a2471791b9101620240ff86ad0cde1fb46a384fd0ef62a6a3f6c5431ac238da35ec4790bf2499a2a1ce2f2372007ca2a8d692882248c480925d1c761d9ca288e4128ae351c4b486931c7e1fb470385430d7a34341258de2a8af13f4088853ea4bb202c402868f052a1cc22a1c01f0916481471d87672896390c0d8844b24ba18c49298542a8ab11e4a2b8e0704925152a2bc6c308f2030c686824b28ab378c00193a88187010c0358125018602940d884d6a883018c982543f80061472a0ac6ad27514c9e01c94408ee71ca43b993a8a363179c2fa856c9243077c56746bd9012201c35e83770fad0dc649091b106e143662f385f50ae9388e7118df08583202c40382c1264d3ac669789498496380a1b8ceb11c8625246c6404d809a0dc2861c7df067e39fa248ce1b04a6347a19fc33f2675007e24a801f21860ccc24890d90946127471750d99a26125c6864491803e125486183330922343c71584af1c8d430e86184950bde46e445b942f0d5a1b6438f90d8a37317e42f3850d010e142a861d0c3003e124468d8e4f0946398a861c491003e392a58bc805100e217a454c1f11c1a50520f2c1e711522b2c58b81e515c5392e8618d130952391a3f3c2dd1335007e00f806b0bde12442fc851c803f010c2488495014e007c22b86590cc2088424a83db07d21f9c8ef94552546323e7278e37092e398a00fc4950086029c1ed83e9003e323ca2c80ac803f125402180a51c96007c053849107b60fa40ff87e722be06c48dc91a5116a086a8dcc043092a17e41f680a52372392e021849507d217d40ff802928b6323e24a8043014a12443f388b705c21b646478e331c8e12947314e33896e127c7274c8f9c9639d42508e5e8fcf1f9c6478e4b092e397a647c4ab0932391a3f3ce2b1c5e127c7194491892a0fb42fc85e707d217d40ff845909221f9c6478043066201c4a2b848b024e049428780bd066600a4a1f945ba556457c09a54598abe5152a2bd3c528ad1f9e24893c5092a1f9ca2bce37289b0ccc2fc85e7019e50ac2874e23848e385a3f3c491097612f4a2694570fce1f7c71187dd1cd5515e2f7845903fe179c40585f907de1a543ba8e6ca89b20244038e3328a2513472054518fce1f7c70387dd1c7d1c1e36f87610e0d323e9e286cb1a35124622c880b101207fca28866f0922514464784ad096212d424a8d1303fe11641f683e90bea010c198821f1cbe4aac8af8135005246948d15455a2be06c41a25451991e12b425a845f092a1a4c689943f1cd6010c03880a703624fee3f68e0e991f4f149fd8d1b0086514434786931d263a2c24a8071014e117c2fc83db07c6179c1f48e630a1612ac27c8e752556457c0d8823d1b3a0e2c6c3935b1c2e3a5c1aa8319191d51469e293fb1a3612540388043066211641f685f907d217d40ff821f1cc612ac73a92ab22be04d401491a523714f160ff868927894fee2578e62a09f4a7c8278950a60f00cc6e04dfd9016202422c93069bf715849fd4deda8a237b43ee8dfb28a61f7c6fe54539012201ca26545188b2202c2fc83ef0bde179c0ff87e51bfa1dd434987eb1bf5252624d8948a89f1f74693544d8d76166c3ea544b9c7e1fac7195449896a38ba3eec809100a0ce43ee53c59016202422c93c4a88f0124149925f8246497aa22c80b0bf20fbc2f785e71c8238aca21c4590ee950c63f3802a9c471f7ca18855f1c45510627f9234a5af202440392d6a87f50fc71984ad1cbd50fe25884b71c5d50f673687e71c1d50ee5f8917f162e074c571499b8306266ca1cc1d9039e300aa1bce270fce3ad28efd1df094212b471551df9c8e126c7174e13a3be384aa16c5e70bea50b2a1ac4cb08fd50ce31f925ca8631f9c3f28e12a85f202c40481ff08ae1a54337542d8d2615b2712c7f10fca38928efc7e71d05356e27c867b1ab6151272ec40d1cb92ca68ef8b3d0e062ca28efc6ff0dfa2caa896c60f2519447627391de88d31a042344b7580da01045ba4f259e4a50b488e84a3225950b625384b922313c967928f21093e3c6292ad255048e0904772542b852622da6b0c2931ac150a64a08590917710bc7ef46ab8d5622eaa13c9b122c627ba9fad3f519493ba61208ee8a76317cc2f2856ca4274fb49095169a2d23b7c77e82411ddd45a68b4824d048e405a8b4d0290486422245ec6130ad911a645e8468a257439483e824121594186206881e9cbb216c4104cfd8c1a17048b44c9b85fa0ed48194879881a2164756428ba2c224a20c6c6350c0a4ec440288790bfe50a456d818d15a621c40bb8727109e21648f98ae915ca11ac2af8add0b721b1472e91270d1a418457087bf2255063630285ff10f24ec4a148adb081a508431a89bf138609e4a1586f1000e33f4a138ae9109e10c499280ef031a326c1455427900a1bc438d8ae5000e1a345708279081a20ac3df94270d8e03bc3da91330fb2112c17e8d9a99fb21e49d888050d1a21e49d8827928561c6c36c85ff0c0a21e49d8863528522b6c13c942b15c216cc67e85d11c1933f6387871b081a50844df89c3225a213c40c8ae90f7e44ac3578cfd0da150ae9d8860528522b6c2068635100a21e42ff91f3108a1e246b3846b0abe213c42c868d15ba2ba45728ae10b721efc362912b20c2449aa14c43b17e1509e56b8ad3284b) (ReplayFast.packedGroup 6 0x17e41f785ef0bce07fc3ba84c3098e345c0698e251a350456a198786807700ec00f80d3289a0454a17869503fe046c0a1d3c52829046e04084df1bfa388a08ac0390d8600ec040801f285e044624384de81a7007c34a80510bce17d42cb407d809a15c201dc01f285e20144038039099e00ec35c807d0b9a217c4a48e9a80fb007c01d869508ae20240ff874880c70b8416f81e48077007c01c84c3275100e6a26801f80c6007c990807d0d31007e01d8063278a00e4069801f022238dc6f880330cf613e491a8917120204541238e17100a201c29e853f0c621d7c74d844b10c9045603193c50072034c8dc8115023635bca238d508223018c01c824b04a637b46f040af849637d201dc063278a46e401d80390102018c9e280af09c2018c01c91b904a6497470d87dd066d02be03193c5007246e42fc925d1d16092c6fa93210d7e01f47a582bf1de9018e8dc8063015e497472940af80c638ac0578e4f0cee034c01c808109b6113c8dc801f0bf217bc40284f9260e335c53d891304a6092c7058de50fba50fc72b8e550dbe1a6c9b140af8072018c715803301a646e400f81ff0d1202bc729867b09f248d448b896d028609e40fc8e5502221d7c92041f98ec60a5a0a1c0631c56034c0578e5309f200e4019801f0cf648d44898689089e202c40481ff16fe118c00a866f0d6613dc6f28e57048e0ce4705411190162024356866f15361de472d40af80c64f148dc87730efe396a01cc03900c64f14687894704f238ac34480d32372007c40585f90bde201c0ff925d12d2394c6a4867b09f24c9c48b896d015e1d7c3b18d691ca902be4058809052e3954356877b153619ba01cc0d300c6007c01c8e2b1a1e393c0888e5309f21d9c0578d490906245c480811d0a7d02be8dc8de2807346e401c8143015e497468f40af83f211648dc880903fe0cfc2a187eb0fca3a8c7578773015e1aec38c454388b2202c2fc83ef0bde179c0ff8e791cfe1a3c3ef87751d0507e600f9434828700e48dc803ba4ba3a2a01cc459003e202c40485e70bea07fc01d814300723a3c35b866f0d2650d42b64039803e00e471e943503fe202440584590d6e19bc349944a8073010c1f183e900724a7c2a181f88d333d2c339c2bf27ed150e03884cb047a029c95581b1071507e60ff8039285a37f201cc0d309f21d9c021801f03f237e42a18e7d007239f406991b90bde179c31f8637164e045c08e8d77288e355a01cc10b024e355c01c86371ab5150e03884cb014e09240d88e1e83f307fc404880b08b21adc2a1866e828700ec22c880b101207fc68d8d230d6e19bc34980c39a4e1f7c3f58d2b28a6345a01dc0d3003e1b7c3b1803b1a363434339869b09f2030c67b84831226245c4b689010e0a050c67d81f91a0a0afc99041f99a1a113c0fc824912c234243d0944e82871d8ca2b40c38e6a46e4a2393f680771cd401d8653018601c42fc83310926049463340c380761a4c2fa85e7099615b201dc0c30086087c149806303fe050c021821f04f217bc22c81ff0bce202c2fc83ef0eea19cc03880d309f21c1c4b791d9090637046ac803b0fca430c69984cb22bd030e02180d30ec61b7c00f8e370cf613e42a1821f12d209e40618d508a8701c4021845907da0fa42fa81ff0d2646c4265945b066200a409391a289ef1a6435686af0d66395472c8de50dbe1e2c0fc896086e301b46cc43379d461f7ca29802a82875144a2240d380c6391c9e28e6300d6018c72393c51cc6116440585f907de17bc2f381ff0d261dd43ee943c815f202c402937080d739ac3ef87eb1cda514c72f4063a372150c031806b1cc611e40a18e6b24ba02bc86c8ea5066e4fea057c2790a86018c0358e630cee007c73380af1cd21b7c3b082931a9a13fc061cdb7264d02be03180af05263532057c0631cce09e42a1806b1cc619dc23c801f0bf217bc01c84ff264e245ca1f88911bd2092c1248d131c1e030c6b580af021e034a0a1c677003e17e42f7869324ba25a47338d4d09fe4c9c48b896d06e209e43838e69287e37a4125824902850dc6349821f22a6010c70782531a25050e68992051c1d01ae23c93a900c61a2492087791ce1018e49186eb1246150c03184f909f601ac8dc8479003e17e42f7925d0efa50fc7458d551bea0a4c4b4944704924a2c3498d731c360cdc1b8944080d746e423c85f90bde1dcc4508d5480c7248c2a191b900c601ac3b98e8b0cf6007c1608df10d7a511c27b8d5080d7018c8dc8479003e050c66a84d709b6010c35e806b024a174405041439246018c16091b90ee611e42fc85ef0ece37d412582491a3e386c061851c80c7018c49191b908f217e42f7943f1af6050c3f694471a7a092c1248cf70186350a3f6cd651a62092c14987ed19f5050e23c85f90bde050a6bdc4790bf217bc6a888a180920a4c92f851c80c71d7c491854308f2007c2fc85ef02221df4a1f80631d1637c433d84f791424c9a031c5ef0bf211e4491943f0a86018c24189132466007c40488071c061aac2bc84f71f8250da27bc4791af6030c7584111a3724972031c063022213da6f1c2930fdb049c0754773901620149f04543a37211e440588050a8638dc34487ed0ee638ea3f6c5431c6e38bc23c880b0bf217bc40387ed0ebe1d8c71e8d698d5a1d746a3c2c70a391fb63f6892388f2))) (q (ReplayFast.packedGroup 6 0x7540a9453f8a7e2aec52386ff153d251e32c81f90cc22584306856d0ba21b444a3847e92c3224448988071cde462a448c62f122507960f2889105ba06220f2c891122607e416e88070cc2196422c84570cf6174c368847f04660792448c8911225254e308811a929303848ea41e583ca251e22c84572206446424d9134924714cc2938a9a922f2c8c58449138cce198448986270eba245c16b8188922f244c313890092271984333875d08b2116c6a349019142054a258c6670cb2116c22b938f0a1a015430b872a83f307e425848a183aa077c4e1489383aa289a448c62f08b2007422d80231d02146a3f6c45908ae1fb45c0849b0fe312a478247ed88b2115c877833922251f960128f928fbf212c7e447dd876611320a1c45908b618bc0a147738c0a180450c41539abe29cc0a98a208e331b1c8a546958c26053c2ba466b8c2e1a52252c7191e463bea22ec84f0569054e335877314a2117452d84a50cc21964013801d002a111422587dd05c60b7c110823b13b24e3c51f8209018e3cf47a18153044e1f923eec66b08961fb2335c77314a2117452d86670cc2196433587dd15621f7c55687f1109e2adc3ae873d0da60e9c36390d68fe31f7c3f6c45d05691f964b98a648fbf1f74558877314a2117452d83ff094a0b8c16f887913b228fc54b934f018e182491847dd88ba296c33386610cb219ac0e889d905ba0b8c51f880115591dce0e882d713b1150e16c885e88bb1dcc22e856d0772198432c801d002a0b5c11d82e305ba1b4c10f8ed488bb12943308659003a00543ee87df15161b5c05380a50a860ee416b814f034e294411d845d1f9a1dd4171885f044e489453247df8ee6027c2b647dd8ee619ac32c86610cce1b1c1718aac894b12942b6470788121c1a252c4a503111de604f84da8e333bcc25484b52169117622b845d0f6a18542ba46ad873e089c84744d78f7e466c49444a589ae0b8c25244d7894a196433386ad09ae0b7439644d789ae2ac420693d10d5a2a5c26b8ab1109e2adc33586590cc2199c55687190ba2171454586d1154a1f5429486c50f7e44ca356c4d71562288409b845b08ae117430b86ad147e100c3bc8575056a206433a47798d5a28fc206801507720b5c3ba898914a22adc3ff842904c21de43788819068e0d1410382ef25751de622d84570ce91ab622d84570e4e03848d344d7901a135c30986ac89af203433586590cc2199c5568719152e1ca426b85d10da22a2c3628529225d1dd620483b920ce0f7416e93728e33062438c8a21026e196433584570eea0c2c3bc47758a862a2c52d83b90ee91e861fd918c8ef31ee42b94719826e1c623bac7610ee707444ec4761813e06ea38cc45708ba18542b7470785fa0ecc1a2470585fa0ecc375c42d070d1b7e5098a81019a28da360ca810a5a2a3235ec5d308fd1ab6333865908b6115c285922d0a191a669008638852f116422b82968d2b116c22b8ac48cf719ec4f581cf141919ee0ec81d313c919de30792168c77043c0898ebe8b2f3b2408c8f3a8a7f14fc54d8703148514fe37d86fd147512c62a1847e894b27640e88a208933116429f84a5093212c425591128a87150c2cb853f0949165e2a184ab0962126424a86610cb2116436b9112894b116422b84a521e612dc87744a5894a127c87e456da83627ca2a1c4950cc2196422c85430ada1b5c88d456d88b2150c22b90f1095a44422a1c4950cc2196436b85428243048477a454388ae150c87d849b224d150e2508497220914fe24a84bd8cc25072259d379094e12f425990f28a7b18b42fe44f7893212947844469807a11a226bc6670cc219643358aad152e1bec558449189623c4a0fcc6590cc2116422b81f88907189c692433f8cc219643684339896a3c3a14bc09f09b107e636984d683cb18f431d918a82871d3c28d411b900e18a48c5411583b607545a940d38d661a1c81a91f480b3016444940af880a1bf4301881480fb1a442b740638a4e4052026c6c70d96336a01dc6111cb900e635d8952803f00ec01c8e5f003e50bc05680631c1e0ce473587eb0fc20132031c7e90fe2013673686af1cc500ee01d801f015a0f6c1f48dfa807700e400f942f0076050c731403b807600e400f8e6d015a0ce43ef8e6a8077007ca1786af0d76007c01c88b7100a201ca2684d10e3a1734031885f1ce100e600f804d00721344a264039803e50bc01c86bb067d00e601c803b1c4a00e4709803b809a007c34a85e70bea481403e4039809a007c01c84d30076033c745404d803e013401d80af019e394a057c0af003e513426180d2815f013401d801f0d2a115c40585f907de17bc2f381ff019e394c70d93c50eea02ba026c03b003e50bc0678d1f009a386c24882471d161acc6fa40afa8623a2a026c03b003e033ca26942f01a6133c745804d1d3e1ae4057404d803e033c01d8695009a362ca158d55031e1a8a01dc01f285e050c00f944d0bde179c399801f0076513408a81e501a6046ca178805100e217c9d486b503f10796402880709a2217c6974115803e513445b82e105be04542e685d103c9045600f88b705be046c37885f90bde179c14b943f02290a5e00f811b285e0a5c19fc6b527510cde2f785e728650a5e00f811b285e1a5422b880903fe1d2436041f9a86e3a6a08dc01f289a00ec34a84571016) (q (ReplayFast.packedGroup 6 0xfa406187830efa3a2c9fb83370082011401f83411b0e38dc2858d51062a070427c8be4818717bc23f8d9d00d6398c00f8dc91c2e0f6c2f383e9018638dc1768e750c7e06dc31b856b06863a4c18b8ca5039214dc6b78125160d0bb603585ef08fe030c71b80451cc6007c6e48e170bf20f6c1f481ad0682361c18a82ed0a3a0cde0928e3885db16bc6ce80811c2e0f8c402880707d211e411e84c11d2e0e2c495892d06aa45848b18c97192632545ef88b30ec627ba061cd9d1cc6007c6e48e1707b60f8c1f4845f0956120473a823d035a3a5c1c583411b0e0d5418a8c93039214dc6b7812515fd02962418fd5178501ae23f80d301f20b041b9801f00d637246f880a505da090c68d40a58896398c2fc85ef0bce20144038e75095612e47198e371a3601c4022863f014901ae069806b08960cda035c37305da01ac2af80c3097612b468640c3a892344a035ce4b018612ec03542ed8bf217bc2328520814b219405289770f06049c176437388961df42b642c181a60dcc3be82c08903477c6474373a7520d76339932085db143c2f385f50d210b3625d847e81f348fc069c2cd01a603e499d42cd81f21afc36d8d2e81f31a0474d837305da007c6ed85ef0bce17d4343897f06ba03e43598e03048634bc48f81b105990d7600483731cb61a0474d82ed0d0e25fc75a86a701a6363400f8ddb101620242f785f51d0e168c2c0849f09022a0c492866f252a1acc701824300d234bc02286711b520d7482b449f9d0e0dcc72d849f1ce1120635584811c06019c3268da88d7f0bb41b985f90bde119428e468186e6396c7388667894211fa1b9c01f1bb617e43338e9b048a09447018d2f255a254435f837318cd199e06985e70bea1ac495185750bce17d407c857085db389c00f8ddb05da093469744cd8ca61f52176c01f25be0bb4713801f1bb61a049bd84cd0ccd0bb6713801f1bb60bb4340c2411c050bb673883e307d24ab41768e9b094212dc2568e5b1d0e390c48f904e85db17e42f782ec81a7007c6ed86811c4e4b7c12682411a5e380c0378041231213349bd915f01a6199c7438e43095639c2340c009003e376c40588090d0234bc12882431d36380c10086b30cde1a1c36dce431ce21b06257847e8d0317e42f7922b12ed199e7548e71003e376c1f685f907b6179c2878d5d054613f413d8c488cc347441f8465988624dd22bec3e507ae0d0224dc49b25e2074c5e1456d900a201c430453f84120a0229ac00901b24d020bfcfbb1d9605fc768452f80224a5a25ed0150afa3062258cbc30dfe30a224dc1d503c22eea241c1d503b62d0222dc3b510d5054e0fb8681007a479208dc3f5235d002608d80090906054a004c0092821116629986991131002600482dd0ee50486216812088af0ecc8f4433f8c36226214bc699237507e6427884082430ecc0c240e9a352090c12890a8804f094c1278ee4804710a4481401d922216cc7f740158c063fbc057400988b2115c004801d002a027c2e884d8803b14d42b6400988fe008c004833f004e1fb2004c009004612c4004811b0cc2116400e845b08ae048402f40278a6a054c299889280470b8c00ac0090236116400a84570046039402f40098a6a054c3bc8009004e248c36040278a6a054c3bc800905c614ba004c7790cc2196436b87790cce1964013801d002a008c14b872d05c60b6436d80e9014a002400287ed0dbe07e214bc2970ef2116422b911521fe44bc24d84bd0cb2009c00e801500460b5c004821f1a4112f65408a37002a008c0748f7d139d0a5e25e877902361bc429f871f12020a5c29a81530d92224a38fc8590f0d14fe25e8779003a005429f871f05c602943f644bd8ef212f214bc779004e007400a802311420b8c16c80e900120a5a450c8a10fda240651b8a810dfe2a32450c45721fa00540118913000a240451d84ff1141244e32c8015043d240600a802304f622867bd812701d1224637f8b7a907b3c8412190a08ef31dcc22c853502a6198432c84570ef2506c04f86d309b51de617187738a6a240238fca81146e1c0c54846d1894212ec78145358236120a0a1d19d2405046e08d814302a614d433dc85d134514d60a181530c8e173c33d4499824a000214bc0150cb2087c002845703f209ec51d84ff2126091487e41f99eb609147bd41439142506c0fc87730a6a050c30d8735116626dc4988639093216bc14b44998c72126423f45358a6a149c23f88a12836174414b453583f2075450c452f93a214bc29a8a808287046c0a181d5146519ae86290b7093642f2119cf0d128e3c620fcc45b08ae35fc0ea811b0e3e1bc433581430e6a28cc51689fb0c06079620281899d8e22ca08dc91303f206240f2860d02350796330865908b2115c2f485ab0cf6174c368823308fd06260a981890cc2196422c8457120215b444985330da61de423f4189922607e40f2889112c220f40c486610cb2116422b862912a619ec2e986d108fe190c307853f222a43fc24d912e92a718444a983d9236520f64b0889103ca244c0fc883d12da18f430a886892db201c8c580a3193e14fc426818892c3079433386590e5622440c489811225251e24d8f2c9123244c0f2880703f2199c32c845b08ae22444a38855109e1cac4b0918b0146142c29f496182a616bc309896113f6286452b8a2c92c3) (ReplayFast.packedGroup 6 0x7fc5398dd723310f8e1d187a08347068c1f189bf03aa215c4ea402f916e00ba558c37323992ab630b8788954b45148718828953f171c9474a9d8f7e476c2db94068703085c348437b87020dec1f8479183fe00a413983170f2208ea54dc6851f8d2a5e313911c8a97152c88e4a918c061e944c989108e870edc3ec458f8c3e163a27bc429277d0a3e00f828e895b17143a144a7894e13da19cc4ad06710f5e42583d686e301041b84457885a115a546c61728412a2e3118fca87db0f7c1f6419d8e260672541c01f1b992a0600f8dd094f7007c6e24a73803e376a532c427201d29761fe9382861f100c18740618556018252dc80520b5295e2108d0a87970f2c9ec4a5187964ef2353c49f0d4d12ee21a84ba949310147164327803e0c9a240c1df22fd119621a848087db0fb42324a4788d6027c522c5d109c1290e3468255037e06f42478535005211d448e4a418c5a21ae206843110d528fe2a485c3104d21ae427886b03f128be4258eac94470c0c0b1927093f7173c4b749f384060814403843107e1279e40293e283db19a4331843103d926f6249851e92df25bc0e989fa92df4c8c5044661909a066a26ec6610886198c330865b0da6213c42d840d034620143348201040608140ff83f1111e0b5c22581250eba0de47468d6d1bde0aac26e4661881a201410182050cc225bc0d182d7086226f451781d5208e2aca4dec431085a1f5e33486630eba196c100866d03fe1f5c36989bd0f824204859824522a126f6524873d182925be51186690cc6196c33681d5208e2ab20d1c3e3034621c64e6877983a626fa0d1c3e3137e068c0ea89d48347216c43883e3081a26fc4028663040619b4102877913be073c4de918713961f5c3e08eb307e210bc9ef81a3138d1de61f18ff52621068e15289db0cd2198c415873d0eba3e1c7db81c1039e07247ee8645137a068c80443e387c611060ef84408d7b12143bc43e3a08e216c4b741998cd2198c162844307a6080c0ff82d307c60664151812701c2066c50986bc911327f4511873d145d1af6331865b0402292c53a8a0914d6147c7f386bd0e7a29e421a898114ba29dc36982270df61b1c85246bd94ea0804444909f039e14a435e89e69113198c32d81ff1112001483b87670da641ba444c243048a2224794419985360f8c3348663058a110c00d851f06ae04a490589f3013e124c81b819893e7147c009801b1336029c2658fe68e53027c24943e385a6110c1f183e107a6048c10181ff05461ca44f98a088e531ca490586f1142629bc53b8a4b14ea213453c8a3b8e7a28de3638a33a62622ca516c3ad075d1ca6334865b101a1ca490592cd23aa189c33b855306cd28665098a5484570ee450c400b844e08ac0054a29840208143e9816b0721289e0668d909443173c9394a1d8a5211fa50cc20503fe372a509c1d313e528362e9849293e727cc4fdc1d913c127ce80d81e1143927ae2cd851e8a0b154c28249e587fa09845a5473380d617bc2f3873293a327445228a410df628e24ecc6630cb61b4a4e8c9d115721bfc54e49d18e061bf454c49cf8b9a19124e1c85d2259262e3d28a2892ef27743d289c88337482c0ccd2cd1439064e4bb81930332066c765497792ee3be40c88ecc92ef065c0c78fce92df042c4a3496d841241f24b0c60f207d254e0e88a290dfa27e231dc1d11445165e31d85968dd7080410286ea90e3004c01080e510e24e724a3c94703a607744df4947941207444e645a58b4616943dd815522d524b643391b28ddf1e048f945ed8f063e4a1ebc709125a208c2f085ed23660f5c377492d87a60f7c8d985e50ddd24ae22f91fa924b1f3c3ea47438f6a1d0a491cb3b0f822c3a489cb2915da2bcc37d8af4920713dc78140e7802e003407349018c56121494348a182be0e643e2842322f5224e0a78cfc90d70b0441248418f9e1f2c02c4827890a4ee23f6c62910aa10c441247db8de23a723eac62d10511ece0938ed4853f1d5c3a98058851f0a3c14f83f08f5b221c12a479b813a025c0144779a08a4a4a250c4a10a76486c98247738166011c00446e3916e489c02a42c18d6a46cc37182c08e931b8c35b80588e3f015411180048dbf183c32146db82c6059c29a46bf8c5e13b43a98520806b1f6c76e87d48013002401a46ab801234a2353c0091e211a5e00486968d230024739468180123fc2337c0091b1d0fce00483f28c7f00246d045238012148a260c00927b512ee004879a895700249ee449f80121d22240c0092649119e0048e0486a300241a844658012369222fc00919fd0e2e0048d6286e700248e5435d80121eca1aac00919c50d4e00487ac866f00248d243178012493a18ac00924210bb60048826858300249034059801219ba014c009005100ce019849d00b1069e25091672881034e42f82b08187011403884c709261a3423b406b80d6030c16080d281f3119c1c5823681a7007c07c80d31b6903e600f824f049236ba069c24f048a3782061c0f9003e37240358e170186093468d40c380d6030c06992ad13160d74022848108fd034e00f8dc91c2e09046f840c380d6398c00f8dc91c2e0f6c2f783e30bce0fa4061819f034e0d046c38e750c7e0c5431b8c9d17ce38cc0e086dd1aa23a5c9bd8df107120d4c64840c381a601ac731801f1b92385c2fc83db0bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a48bb40ed887219ba061c2612685028641086170e59015e1f085f1104500867ba90cd09fa439200dcb09122e44d425a8f20802707d405086690cb608041bc8021024e03b400984dd05ba1124221872b03460b244e880a30dd64662009c0a10042049c09281f5002617c41f7825500ae07fc061932d214628540e98a6a802707d41bc802101da198c32d866d040a06641738203100a004c1a8881d033627ec90b4013814204940cc82e7045619a433182c510ce147c1ab86630026006c7f384cb014e40dc24942038142008409281f505ce08ac43083788333028410182050332279c43080a10332080c10289e70cc6196c33688070d56286450986d30f7229d47f28a7681db02840108127024a0de40fa86630cb619b4102844b01da201c11587d705ce19840ff86ab0142049411587d70896198c00d8869122a0ef404f81b11452124c4b541ff840607fc1ec940881db0de422580a1004204940fa86690cc6004c00d886710c2201430892170362029c1e184cb0822095428f82c5233100860fa8379004203b405086630cb6080c33682050ef2040c3eb8927100e466422482e713ce1aac14c8a190cb619b44ec87b90336284c5308a7514ee29ac37d86c70f4a451a493c7d701da198c32d8201040608140ff86d31daa112c17389e710c11f5e05084430fad1de60fa837900421de2444c3c31da903b610081ff13b2223a010c0a10402004c10281ff0042048c4ec888f1daa112c0cd896f0c4e222449380ed0ada4b52493c6270cc6006c33b92870b922832444c0a1024619a4331801300420664162919101d91f5e0cc82e68ef304a40504583a4aa424481882431e010de60ff81f50cc6196c100858301420de416e81250cc6006c0cd896f251a191404f91850b92124a1bcc1f50142198c32d8779024a049c36987d70cd2196c1bc912d1112030c40285e70e560b22444c6690cb61784164872b09ba066a1bcc6690cb61cb41bc40c38cc6196c9438889059201542f480c2911319a4331865b0e56015c30b80c323a51f5e0ff8dd7000229cc4ec90750d1a07fc00286690cb61cb483e87d70ece2a623bcc1f50cc6196c10081ff0b071b4c07443798b06091489a8f8106f2452a2c1c2010b051ca612090a88d5343748488245206107d60fa8613111107d605082e305c2004c01080ed03ea284c3bc41f58d5207d410081ff1ec23d5c12282431f023b043bd83570e51222635480a105c64a340cd4779946a28240668a6a8d5307d43be83570d521ca628f80a105c6198c00d896f033640dc39446a9814207d43be82e302521aa453e819a8d5302841708013004203b22c1d0ad21423d841bcc27b09fa28e20faca130142048c09280f105c60b8416d8a4b146a09843bc837914d622240fa82fb14ee215c0cd42fb880a480c3818fc483eb109c13089bb03ea08241068a550b0629bc42b885114ee29e43fe84052406188c4cf88ad22c2236c04181cd125220cc7c682ad0f1a04bc354873f05f5222610081ff0fae21c412190ad04f63d82438cec104f63cca3ebc0051eae13f483e4779840207fc3c1878101d303a48d4901d049641d21bcca61033508ae1008203086e4c0a0f6c1370ae1068e2f385e9233106563a78f82814302840f6894705b20de40d1866d0cb619a4331819505be075c0e880f313c227e4115865b0cda07fc500820913161ee47cf463b881e3b72220cfa1283d07b60f6863b014108ae204822a83db251c0d1865b0cd207b4205872b08921114050820103fe254c89541ed814211043bc81ed0346196c33482d10e5602843eb873323311f5e4a980a28ef307b405086690cc6196c336819506f203cc0ef89270ef221546bc89f28ef319a4331875d01e607440eb8779233222246ba47798bce01ac6bb873d13ea10fe2e9921686f307444fe41ed8cda196c3348663085e0654218842d088602843eb820114ce294c07982271f4d028655980a10ef2273421f8445089607b48cc85e90be226fc0ea864313a907b6331865b0402380c53982450da63a6a050c8711566276c0d186630cb6080433681ff03da112422180a11392271416889c71396277c4f986d30f7225dc1bc8e90939719a4331820103fe20ac3ae873d1396466470e8df70482373a4e5ca811c3e09046fc49c593b62774334865b0e56271437e820901462a0c8cc40a1888611244ed81a313ba19a432d82010026080c00d802101421cac4e286fd014619bc375ca831c3609046fa40a1888611244ed86690cc6004c101801b00420b444e380a113be1d7439e86eb1c3a387c33740a18402004c00d81ff13e608ac05089948dd7271c10281ff0682276c334866310561cf43ae8ab7044e090412389cb1dc20dc43754ab78402004c101801b004237dc6fc866e83db2acc4ed8201156e102422681ed085a10c421789cb13be271c39e8227215d2ade4e48ab313b6198c32d86d30d8e0e9c86e4ab3834621c416f89c515662adc4e482091392196c33681ff0f7225dc1d3902c956f2acc43882010026006c0ff8409156e1e1411580a11da92ade4388409156608140ff834105b2271c33486630cb60804336844d085a272c0ca82271f4e42440e4925506e23fea559c87105be004c01080e5138a0b644e38201087e11142258ab3041227241d989cb044e2adc7019198956f001c13d8d3a9567) (ReplayFast.packedGroup 6 0x72c55a819f0c162abc0e281c30e8e1b6c53147478f3616ec37289f103962ad44638a5905ae0b745278a3d25420984104925713611b960e7819e8b771e6c2dd89d68db710940af89ac889f1e6c0e5844f1569177e3e088e52561072e3cd81cb155e18bc4df836e86e710d43e6884880af201c411805707a60dcc2fe86e52365114620987cf0cc20c54391821919710f5e3a383d686db17141b641cb8f36072c1b7ca7103a6067a0e5c79b0ffa067c30581cb15460dbc40e89f086df1e6c0e58aa30b76275c2ef8a630c420edc0cf860b0ffa1e6c22a845311f6267c22881550db61eec1b785af0b6a06e404f8a888db7067c305879b0242244452c4451833e182c22984550ffa23ec4cf840708a224fc3f088128bbf1f14310815f08a116ee0e8819e88a3067c30587fd08aa114422994288397067c3cd81cb03a2275a0e5c79b26722aac316819f080e182c3fe845508a60b5c16e8a4f147a109c49986fd04c2267c93088db11f61cd40e5919f055a089c531436d8c260db22acc48509ce4bca0cfc19f129d11be31786da889f115422987ff1389067e0cf8633089d067e0ef89c1033e16ec22785af0b7216cc5088a1b013e12142a4905d09be4a4c237917c833f16ec22785af0b7216cc5088a1b124e15249dc815502ca05ac0b48a050c3a108c0cf85590bca13bc658847100511566315845508a64bdc28e874f01e228c40e687ff0bbd067e2a493b902d205ac31585a3033e004c82e871d037e13bc96b85588d2f152448084e7238e1a5c90a45bb889e16ec4f142c1906e0b02412c5cb08fd1d860b581848db72094424874f10d10f361e69202889f229450d879b143e1d843008603142e28ac402844f021625dc2e28e0c889f27043cd8a1f11f21e6c50f87610c0628ac4028601142e1b6c4528a1b10f228944ab89ff067e26cc49789770b862844299844e92af040c35349458e6a040c48c47618f36287c36d861b0ffe1154229842b11ca26dc0ed883113c61eec4528a1b23064eb450246db914a286c518862d128a282c36d89bf14551b6e51888a5143618b44a28a0b0db610c43cd8a1f0c3a115422987fd11ca23ec4d481db03be255c48889e3138218e450185c5029e0ee4833876110a628442998a248db71e6c50f85ff0c061b6c51548a5914a272c25f8a30939725145058431114a1e6c50f86191396115422989d902aa057c50283b7131228ac3fe836f11f61eec4cf81851222280a4ecc945141622943cd8a1f0c32272c49f87fd1456213c4c48e850352369a4a2c79b03c2287a452c79b143e229447cc1e1141522963cd8a1f08aa114447c89d9114923e63cd8a1f0c0628ac20689cb128a23e44ed8a310862213c83389731406228450249db88a216224ecc79b143e180c51585ff0f7e28c44eac62f0db5272e4e589e282ef1e7c0bb49cd87ca02f24e5c1db129d26fe30a86da929f1e6c50f48e3844e0d923cdc9bf0f36282c4df879b0c1a073c80889e88f371e6c5c98a310c1a485c2e781cf13ed0dbe22a845106dd1e6e471889b1f16284450d842b0f35250631389c891c7253c471894108a226fc7c58a690b6a1622471c94f08a227347c5894f11c6272c53f89d5151d238e30f87ff08aa114c30588e293ab216c89649d18d8a1fca4e6c5b50b1212fa4a7c89b13962a4c33b889b129d272e44d8609139618344a7921693971ffc22a84530c3e238e47189b1283d250644d89bf1f1629a453685b5097d16463ff845508a6187c4a08590929f173c0e789ec897f1ffc22a845108a6187c3df894e889f113c22884be89d313a402c49c98c22216c320493f88aa114449f497792ee1a321b6c4e706da15240df81bd138e05a4247907a938f0d5401484750add25de0de81bf089e11447248e31091e11d4014479b8b6a25da1b7c79b06dd1e863d283a30c0e1e824e2c62311f526fe0e9864703b2173c4f149bb8ffe1154229861f1f2a227225fc6c5097d26b630f91db1e7e16424c5c471196125de22a84510f7e476c30f936092df0bf41da8802927f1e6c49f858a92a71e7c40a86f11b05164622a84510f7e164240ec45508a618842db88e3127e20724a3c629250524ae04f8128924f121450d491789d60d5248ac6fb13dd21ae42a86409083173490b45898b1246ac4d9941e903b115422881590b151f5e2049248896b18bc8c044a9a1ba3cb412390a8893b12a4886849d224512a625a84a921f11ea621092a88f37114c22a88e28b1317642eb87bf0b111dbe3b789ad11651e2e308878880c7018c23f477987ee10f23b9c6031f7246ea3a4c243049a423a375c6272655004e0098ab08db7004c43546ab80262902353c01314851a5e00987728d03004c495466d80261e6a334c0130db5198e0098748853f004c14f466180262102160c013058114d600985348073004c01c40098026002232dc0130d4d18fe00986968a47004c34043f380260fca26ec0130c7d130600985228977004ca2144ab8026130224fc0130975119e00984aa88cb004c24f445f802611921f0c01308cd0de6009845e86e7004c52d435d80264c2a1aac01306e50d4e009835c866f004c1aa431580260d4a176c013066d08ae0098314840b004c176405980260162014c0130051080e21b84350471080658981ff83a62b7a0fac14f0ba2068e68385f3238d066e3c587a88333)) (q (ReplayFast.packedGroup 6 0xc6e949e9a55a4cf2036c06d00e241ea1b6c62b06d9278e242918493c318ac28f851d12ea13b435a924a8c930044324475d800a1d7477b824321091d761268ee88d531c9468345f78d5217dc124824f203912a625487f11e02092c8484729800a1ba6374824f0482426a374d0c5048a42122fbc72920e905e632981788aa317dc2a8464f8c0618045cf45138a2633748a2823721c6193a2fac6e90eb915462fa855107e1277e2fc92f700d51e5600f840b05121e524eec3d70cc201643a587d4904f172c41344ad8c2a12b2071c40f01c5276e2f18cba93b334d402c4925890a35f232dc7b71179168e2a485a300f647e2012c62b081e1d3c01287e5124a467c3ea83dd0f96196c10c87b7069234dc1a149d78c2e18fa4e5c5b9182526ee3018605180d245e2e58916871f1e241c788a2935b06f49af49a189ce146c2d6829e922f121448b416d82de05b401448478bc6211a47cc54927711c96392871300b11fc647c84a88a03007c280449d97020ce43f890ee8467127411948bd88e622f23cec5e50179116e2a7879c82d305ac22d416582d205924bbc1df0c6222a4a1d827903aa26b421882df0c5a2b94363897715ae0b441dc89a115aa262456c89bb15cd25de0ea81df0c6250ec4d6862d12ee26fc573497783aa077c318943b135a0b7c572818d122226944d3887d10fe1e941d386c712ed26b6318943b05a207540ef8ae90c6222a4a1d89cb15ce275c56b83b905be2b9456a8a87136a21fc39e86c70ede14b4299876b15be2b7437886170b9624044d682c893af07540ef89cb15ce2b545748631287622a430e81d508164ff41d38ad912e621645728a870e7a1b1c4d9876f10fa18dc29687fb02ef05dc56f49cb83aa077c56a8ae90c6250ec20588a9101a0b7c572885f150e1cf44b989b3136a2b6447988df138b1f0452b49c1873e29323b9c77315b126ee1cf822706de4514871865892ef25dc31b87fa935b4ffc93149a18fa605ac09049778f4a0e9c36391930fea1cd43dd865882cb0594014495f83b62b32497c5cb125d254e1d386c71e6124be014866d1341245e93e81691af90ac61e281dd10b624ba109c1df0561068e6d88d0703464fb448b42118422084c47f493f90fa4012451c7230e2201621e2c3c50386074461245df8d8a1dba1e4c65711450f161e281d103850f1649785df207a070c0ee83c5182e0f2416c8c2287930b445e0840527f10f1649785df03ba070c1e286db17aa309c307912d087e2174606895318450f1649781dd03860f145ea8c27182e03cc1e4893e92a71cf436285370edd0f16906873517aa305c07983c5127f258c61182df178107760ee893f0385253e20e87a0927f074460041dd83ba070a49cc39b247524be0e1844f2819249e93f895e91ff1e6c40e48fd886e1f9247dc6c7074e1fea47cc2531de123965ea822717e92296144829107e121de37d86fd189d04d609a8028833f2184946400b833e002a0a9c19f02a51e8e0cf87a290eb067c43b481d833e23fa3f1c19f267d19460cf86508fc3067c47e479b833e21d22efc5df038607445a742c3858605ca3a3c55322391b9636287f88db7215489643c98e7a0f1637d853112ce1db41e483c522d919ce4288f928bbf075c0e145bba2c61ff452e92388b2304dc97144bf9a6a00d222ac6051849114e4a98812889f077c0e143e3811e3bea1b7d087069e1b4c34186850d0e1a24844908d2106402c37d87a508d10a1e3d283e28387114c1b7828705be2cc40e1844f1fea461c01d8b35161a1e7c9c442878386113c1438b2f1fea461c42d8b35161a1f643e0912d15c22bbc59280eb019a3e220e1c45308aa2ccc0e18b35089e102c168836f15f231cc90687ed10aa2c1435a8973161a08e48eb90b088ab114c5998aef03862cd42278ae103aa182c5978c73241a215458287351222269c43f84bf16624a9c3bb8454897f1bf43b586c50c8a174c58d429d8e7a4b4a0e1c44f15c2074c0ea8407162a2cbc25f8b3103862c349d39183160a26c41dc91630e822e443cf8b25029e173c4878d8112720a720e1c4bf1662113c57081d3162a164422485bb15de0b4457c8a871362458c8c7874103862c122ddcae103a62c5422783b7085a12fc59889330dfa267c8b08a87125222cc57c87bb0e6a439c4008007160a1f5c33984568b232b840e98b15085a12fc598844f12e6419c2058b0510022bba25fc44f15c2074c58a81d523862cba22acb2501d6289a229cb1503a62b82227cae1039e2b221b7cb2f050f075457041cb84363cdc01741c38f3e326a0cfc19f03aa070a0e2c61504561f8a0e1c79b06de114c3cd819f038a182c55781cb156a182454a887915561b944f881c30c46113c5278899136a21fc39e85ff095a296420685c50b761b1c9fe876b14c61bc40b5870d155a06e4093828688a71e6c2278a4f033e07143058aaf03962ad42ff81c30dca27c42568a590c460edc9fe8a62889f1e6c0cf81c50c162abc3048a95100a070c4ab85ba838b1e6c0e28a6308a611540e58ab50c461ffc2ef41c5833e114c22a879b03962ad437289f10386188c3ff88e5136e16ec227899f0b8a0edc386814f14b2463c557840d05ae25cc527885911322aaa0e1c5bb03861e6c55186e513e2072c55a84bf0b2216bc2da81551512027c0dc83b71376298a0e1c79b1546) (q (ReplayFast.packedGroup 6 0x27ae39780eb14b23e1248acacf03a22d5243bcac703a22d320f1c1e31599215e56881d116ad19ce2cd86730cf629c2428c61110b6190a3fbc1371f651fc6242925b153d19ce339889b14e119ce2cd82dd0ce6166c53892c30fe22e745cc8b5f173e507c4d8916312662d323f8ca710b364b0c31386730fe24a0c23f872f0fee2e9443b85290d8a2e523fbc42b283e050c4d88b631682458c48a47f1975e2d545d38b650fe2100c30f80cd061a0b5c5b746738b360b74538859b0ce62e4c5d04673a58619cc5c98bb116ae2d9c3f880cd080e24cc4d388d724320b5c5b84673a5862e4c5d9459b8f920796538889b0ce629c42cd81e48287050c8ed459b970a215c5c58b830b362e3421591db1362458c90182e116b5166e170859a8ce71f2454c81e505c207943398a708e630eb421e46738ce60b6c4ff467390ae2a040e98b41075a0f322cdc85710a219f48aa86730e9e21bc1ab843524b604042cd91f70cca34b4398878683cb29c43fb81e493a321f41d387f8910b507c3df85b5136621f44e847f78f922a8c3fb888517062d2420389eb171a188c9e48a6c93d722145a487f717061bec4f789a710fe251c50a48858fee2a644f5862907f62e444d3887f0df629e23fbc7f717062e2c4428a6d85a62da2442c611242e16bc4c08b8d08262a1c4d9887d110a1bc43c5879f0b9a11fc4e887bf11362e12442cb8d150e26d443f873d242e2ac43b4c5290d8a1da23fbca81153226043fb82d313fd1fde44286f103a6184490b85af08261e2c3cf8b57150e26cc43e87f707463a745a247f78fee1fec53786c51555221631381d316ae188c53b888493ff074c5a149eb901a246e43089a283cb1f240f28aae86131cf40c441e5954629c418481e512362da45ad8405101a1fc4303810313d60d5c39a875b03122e324f5c1030c4e485c946886113d61b9c3ad851f0d7608f4094939f2506124a48dc3090c0e27fc4d5888303a610745a084e3875a1de20f2c4e31546181c40687f10e7a246c0f28b5a92371cf440687f10c0e0fec0c444e3954620343f8891b16b62e3431484e32405246e40687f10c4e181c4ff84e394fe269a184ca7106122e7c4c08ba117062d7c1fb84e3075e29b2271c3ad17050c263e48a83154629c45498309152a2da4311842b16b61bfc53886110c4e485c0818b490c1203342e6847f0a521cdc7f1897b0e6a246c2718520952b2a545498611242e0eb437f83f7083e10f4486887f0e6e2ac62e6847e86130c24557cb831533074c5a6430995262a0c18487db15322a8a555ca9f08fd2a66313862316f629de2948a7686132a8c18486ff15312a8e5c481d316a50c261848a9996b62a560e98b408613188c1848b8916e62d241fe80cd06190c260e98b5306122d12549ca8f13022a0a547cb8d03a62d5a544c7371f1611fa541cb8b1503074c5aa4a7f90fe29e639b8a77a50611fa538ca71115129d61cf822711c627040e48dc694e3266c1718a7514e127164da88df136623cc4e24a7593360b740fcc1f914e307c456541f983f20b5c4cd41f996c22ea45b58b9b0dfe266c5a88403019a486446888d722c2236c4d381f9150e2eb20fcc4271752098431789331756213c4c481f9056a0ecc39a8c0b16f929be3df8b4e94db226c5cc4a6b86f22122534c9f125ed299e3b584fd2325298e20987230d0a1e22481cf070966240a52dc4e10d621362521c4291485296652c80cb01922d0252ccabd019a2afa4f5c75b0dce485c08189ea8717467448a437f86fe0e2a52ac7bb14a1294e3d587b1093d293e30a9392949746740574a438e7a4982520c2091c5128f61d984f4937f18bc4df4a39851215f251ac84f01dd1f9621a87e4946310d425a487384e610ca3f0c8730fc101e6090845700f205ca515d1bd12b528a69508bce944f04dc9104a2585ae22a22fac1830bea383250fd1bd136917d616b85f4886710cc92440ff81f603fc0144a1b874a4a22509c1031cf52416296894a8beb17d40ed89048beb38342fa862d030626fc50945db8dfe176a509c1830bea076c5094a158e6e11fa509d3390c62075408a8b550a5a1bec16e80a525d602ba2edc52d0bb6236490c495f8842089c82645f583b617d4482c1d5169917d62fa8a18847f18c411f895e8bb7180449889050bb517d650981db142a186c30081d516a614b454389b7116224c431c85af142a16e423f8a3f0bea05540788a8a912314b44484a1983b607545a14a1783aa2d1250ac1d516ad284e0c18a118c62283617188a8941716e431c482d8c361a644164a098dfe3e8a502c1df15d115be45b8ea50add280e21487ff1b3d2776104827c93170ccc11946b98d7236e23f8c6fb0dfe2d923ebc61513151af61fb83fb18a51aa627386a88d2f0e4c3f846638b861a5a2ccc84b13b914062cc8662867b0cf428045a5885a1f5a2a5c8090a9507ee21285a4801707ec00540618ffe01822face7b0bea1ad435e4a0188220c5441049ff8df64fa24fed405180d27ee1fb923a879b0fec1e64967880a259a4f0c48513c1277643787cb13b9278e2388052852f186c14b4663a4da198a3eec42d0fb9155e3168557154917d62428255090a18ac73d89e3208a17d24fbc48513ed209e0b2882693f3009c79649f78b9627c229ec8070a7927d62f092c693e718b48cf49f189be1364343924093db) (ReplayFast.packedGroup 6 0x234c3ed82828747126c35c8009072a074c1d146e19a824a2c6d943a3985a0e8c4fd890914062fda35cc1d3071600241ca83af0d720e2a1d7cbc3075e30b233fc00509fa40a21d7c3f5074627ec1d78907184245840b5862b261e24a202bc84b0c5e21bc17283570a3e1aec02b459990961d3c2cc8ee70e2a207a1cac48d072a3aac328c1d317cd0e563ef8419229e212c18581d309362fdc130839505e248ec4838083044e082470086d51bb10e3e2ff82868013002425e42158412409a01ac8750ca21e8c17a831e8013002410a8035199e33341c78623279231ac1698035001233343118215199e0e3c9e48c6b10561bec303818902062e4439a89a711ae2194623872f1f6a0724803859b1f0a0a040938f330a3e093412190e525d242b21c7c407180500d6004838f12fa0b4c01a438f801208544be862303a60e3a2d4c10100510e3e6158bd707f64f221acc2fd1b9508560048215071e0b4c635838f0826333439e882b10ce1b1c1ac8a32871f0b9c6668c470dfe20ac433859b02060e3c29f86e0871f1bfc3638a330e6a2344469916112f6507c39b936519950856004838b12fa0854169838e89632f5c5fb84378e7a0fce4e29136871f074c5eb873d150e27144dc8bf711060d3e46385a8842b25f401a82e6809f20646cd4035875a453c20f843d120e24348b0887f11661cd40e984b1075a0ebc39b8c211426303a004c215199a002466786fb071600d413c8cd105a60d3c027435f8a3204a2027cccd18d632ac113862f10d2013c3638aa5077a42b4854830b0d0645f41af434f886a333466786fb10d21b1c70c87350ed625ec8b189ef1805002610a838b006a3344169838f0012013c74e83bc809f32ac1cf8ccd0d8e31ac113834f0ca608e421b90871a5a1b64343887680632e5c4504009842a0e2c01a8cd105a631ac1c78cab180609e4666810b0e221c8c363839f001232641a7867f06be013c289803086bf0e7c66686c702161b641af80318062332a027cc0305a61c443918ccd0d8e19fc6358227214e0a6c3e28f5d19960fcc0d0804e8cff31ac113932f0cc245f4665815f05363fe47ae81a103823f321a7ccab073e33343638c6b044e0d3c21b851325ca332c3e290da886f0e7c66686c7211e421c3e2867f0db10d3e871917d210d002665582d318d61bc421b829b19560e7c1698c6b044e0c2c1de8c03001204dc0e091ed1eb100263e58c0319560e7c178861506160ef41ff8ccd0d8e0b4c63582270c5e104c190831d0f3e081c410834f0012024c04f8d1506aa1b647df400999560e7c66686c718d6089c3a98d5300121cb4847475399560e7c76a90db0a261cb63e28cca869f20ec871834f210d10de47388ed11b623bc43f875286a31bc430a878914a609c6138905e806b334401a889705cd05065288082806b33441738ccd188e00d42cd8c030c5e1d6c37387bb028232641a884ad19950d462bc86651a5a1cb474e41418206182437f87ce806b10dc6668c470dfe201c31781030eb61b9c7a983730f761f4400386c71806166c30487cf193210441da82fd006a4c041a88273062a4b640a08d9b1efd1f3e20186c70a7e0e9c46a88d910fa22043fc87f5038e16bc3cf813727ce14822a3c5470b5e16323a9c421199a29d439b87bb0f8a331433fc35f199512fe2e881ba842b085425f897d0df61142042c25f277602122d4c41d03a6046c5f344bf883a0eb422883fb0c0e45e2246c1d317ad116e049802888a3074c615421592fa12fc10a81d318590856169821487e702fc0e083f30db23f3210ac1d304290fce04f85cb090a0d7c4f887cf08a10d7e04f85cb090a25d453443298b96249210ac38b071e2fdc1cd8bd704f2042c1af8be70d8e00c42568c20809f0cec19481af08b6211c2d493c7091a228a004d0870db2172c4f0905d037606e407e804f001100c6113815f0f8a238c47a88f711de2334458898f04ae096c40b87f90fea00c407b85b50cfe085445c809086bf2fdc1cd8bd708360c2c1fa82f1143e241c48688ef119a22846108bf717ae0ef428986c7044e0d7c843825b02aa37fc36c438f886a104c1c78e190eae1d4c1f946b9918e2f9a0c2c43523d2061435c8848871f29643ab8753106e104c30a8a53071d296631784350826212425586150f124a0452944bf897e25f60e98c288ef30e8c3bc44bf92fa0e2c0e98c2d17861b9c3ad862f086e12fc20e84e2897f1bfc0818909121a234c43f8737181e24ac73d930d0a4202fc2fd8281272a082412f8be7082212fa4bec1d312fa30b250fc3a3247525f61c5897d17ee2f5c24d84b10c5e0fdc20e839b2476241c484890d115a236c469887f24321cdc05f8c0f013e24ac078927b102e1cd461084850b964bdc8ad84d909be25d4343866092fb126c2588bd7118e25f45f349eb828a052c014497d84c210741d187791212234c10493968f9709bc8d144518f961144451928090ef172c04f905c8de71b1c53346e181de3262272c4e50e721bcc13486e08b37311c0668c02869f0d3c53186d2871729c42cd867311360e2a3b4c73d0edd0e2e33d887703c64b0c3b48915078a0e2c29886fb143e507a1c5cabd0716507a3f6c7a5080211023b4c60d10ae245490684310c521fb442a86fb0e6a19043dd85af0b9a27ac23f840b0d8a1da4226897d0726330a4ffc15f168d)))) (q (q (ReplayFast.packedGroup 6 0x7e40f6840d18b20edc16b8c8304c207f46788623190605f40f58f91033204940918ed7000a3d14351902126423b5409e86b1203e1b4c27d85150d06469c67241eb990633c40e48fe102d633ac3df902f0ace07ac81582ab201507f630a921e83f3013ca0741ed809e0184666884f01de013c030845d1999013e14f82d7053e07b40fc83b91312103418681fd009e31a4643839f0f82109419287351d3a1b1c63487c1073e24a44d9887d0ff216bc4798623150a1e7c2128d9b05de0d8c4bc91ad02aa072463e81b703720ca419681250db2502a192c6c7105e26cc4da887d10fe40343b5879f0de22ab41f941fd83fa3172027c30d053e07b40fc83b91312103413083250e7a33043bc8c2d073e100c8d690851bbe1d8c887908905de013c8484325861a0a7c0fc81ed0772262436383250962182430b850f24d61c4416082c9027a1986091851e8c131b1c42383f30f461f3a287c6c714661bc41f991ad0c2e0b0416488b70f650c966608779073e46fc9358f48861b21d40f642c189ce19d20f6c29f0876143c16081ed03fb30e421b8c4483db0a7c15a84430582143c0fc840d03fa318c634887707fa082436387c105e2188c542892912f22d2c3cf89b118fa097c47485510b8a18540f6831c83fb0a7c160850f13121034214873d04c20c3433084030c462a1c0cc8023136226d407b80f503fa23a446f82af0d8e27141148a3319221bc437c86f504122ab43cf83a7006a0c92186c2610cc2100c30486ff019a188c1864609903e3282160c29f03f2103428782c1188230e45e1873d150e1b1c1d389b1136626d4519876f114e21f443f86f10c12314430b8aad05921e7c33481271bd61fea304c3ff0c121bcc29481c7189604dc25fc09f097d1b5630b82c885830a7c20681f91312143c1608c6317ae082436383a70daa31dc30b921f000a409c36c926b0ab240ac63e87630f7e40a4962902e8dab50644689161283e24a42cf8c7c85830a7c20681f9131210b4287873d0582185c90f86d50dca0e9c5f346d585821cf436a86e588061b9404f8127009a0b24388c6f114651b96130873d0852188c5438023033226d417780f111be04a4157866926b91b565f382090d8e20ca160c2610e7a10a437284030e22232446887cf1942188c10486c7033209f407880bf02520e9c160450f853e262462e8ca90412321c13083fd074e143c660877905e2443c83486d51bbd143e14f81f9081a262465483a70d8e31741048c87185a1cdc6748617243e409c36c809f26d219a42874737874e1b1c10483fd0dfe182406687cf11aa236446988cb110225ec12e81c70e6e020409b84bf19bd21de631839918d10fce42386ff18720fcc622484798ee0fcc65941f9853e0b5c0fc829f10ee4ccc4c492b7108e2dac21b8b7c908f228c21b88469147073c5fb487783f221d641d829e90df0ecc17e92d90da64b94357845690770ecc1d4c2fd149d07e614f82d7014a0a7c0fc8617081a487ca098617056a275422592b710760ea410486c7204e49ac815873d108f073c5eb483b96d6082436383a70e7a20ce813926b2055207e6748cb30fb7188c5a541f9853e0b5c0fc80a48cc32f5c5f38c2d19e62fda0fcc1f9039e1984372c6e518591e8e469897b0ed5198622e829f85ce0a7c3d1817d0012018438a86c70cc11d5e4a189828e5b153c9d1429f80c21d5c66882e719321e8c0be8009053e10ac39a810312320b9466587bf23b60e9c36389b310fa111c80687f9198a1e7c2d7936c853f1e8c03087db19961d5c4338c9902fa002430b8c470a92171414f872d0ade082483f8fc720e91f6e030875719a232643d187bf10ce22cc4d9887d02fa002430b872d074e28cc9e087f48eaf0b9c3ab87a28f9f100c66947a380c250e45c34779990e089c660475b87621c3e3638a9c8cc3185c2088cd110ce198441086f10e1e1e7c5198a010e6a040c2738c67261a332c4428cc48eaf05f438a80088ea70db466547118ffe458446d808314aa20ba372cbd718321cf436393488877112c15a406192fa018421d849a80c31c440304661882224b22a7c2232566144220fc43d2476107c643434f89ce0d3a287c1b90366174475286d9204d111e2da86e482d31eec0b4439580aa143c23a84eb0051018621d8009229e1074223806103a6266c61686230a9e19844dc8883087a1d4c20e83951b751d4e0e9841d0ef22f9a330c9451065153e0e9914f184228b4616434f935a0d3a29ec0fd020200a429a84750a190d3e3158919250e1404247872280c3111c20e843b229e074c4cd8c2d17ae188c39e8261113206644da89b911be220c157843d00c20d3c5fb429f8f6222f20b0c62d0c2e20142739191250e26b435f848f0a6a143c2d6829f0cc2153c0b0853c888f10ec22380088e6324e448588a0888f1c5422342c181020972115ca8d0c5e185c8c886bf0eae0b0414f822b27a6152a396c6c3148e013238ac62f02061c52391c53505911c8639089d68e2b1d6c8c84711887650e235cc7bf1f3a4a822cfc7bb275912360d9859f03750e8e657815f19b10e6e3e0841f07ea24a44dc888308790a2e00482db05150e560b487bb072a24a2145c28b09190e5645587308517002435c83a303a62f0c5fb8395073636ec3e089fb0516241a1cdcca918ba30b40668cc1073609841fb89fb1212) (q (ReplayFast.packedGroup 6 0x92420e8c43087a242448688d3119a0ef41a683c302fa00cc10480051dca095c112802d094612bc8299337208500ce62d87a118a100b6085820920fa3b9483f901d0472016c3528935127622fc445822f012200b49a6401b85b60b8c1708017015200cc00d42778412126a019c03507260cb4124841d188610f448488d3120e4584990886307861e1c001871d08fe3c942e28129017e11740198c5d23b63152019c30d0065092662382090359006e05482e305c2005c12482232516006a0d6cc47074a331a00dc03510c6006c3c381ad08fd092601a82e3002e218c0744239806a042c10480050a8a13f418641ad86be136a054c2db05c200d43bb8edb01524c8411d80750a3d02a617092b30f0603a2008c011001a05ea019d2190a7e318a010cefd031e3f4a00bc03500420b7416b82e30e5e365c0d68017135e049c019802b0e8a08e412493f504823d7c84a80a9213909266cb872f1ea2001481d84fb18a2339c650880119c908e66cb872f20523db486390bb27ea02a627d8c5119ce20046504033a55a0f32015c02b0066093c12090a4806741b412490168057435481482452111005e01082dd06c22dfc0d6803505c61cbc6cb80a305ae201c415810b22d247d43599321047236e400b834d056a112436c92f9092a1954342868704ee0e0c015803307ae09347978f1501523b4a1ebd0e1218202a47ff4033a0523b7c8258fed2076065c0194361835a00d401082e305ba365c39782d704a2087410d8653001a08ec129c3d706c209241298eee86c342941238f2684a30d84128824d049e3c9a128cefd04a243521b0d02920da094c76f41ad80420b8c21d4021804250e400440218042049c17082db251606b418e87850ef60f342c1431d9daa1d3c1e641ad877a10d41b081ac861b0ff41f941ad80420b8416d8127061a1d3c01a80bf07260ebc22e928b079a0c740d643f384121c0c66783f319090c7624d831d0e06333a22ecc51198e1af463b820907e727ec98f934c835b2bac1048c5b18a2311c3038401083a45e2010c021001205f40d68035056621a41e190e506530fcc19486fb03b2331a1f9c1d919990f5e86a8efd049642221d5cca70df63292194c1d9199d0c9603d8172804306b401a82e105b60c94194878516fe0ebc1d39031004208246284329864a0b6c17081ad006a0ebc1d383290446087479b821b1d4a26bc329802f133606cc2e285d108fe4fc42524329806a12f41d58328879b4c844f6851e875f32641d6832c834f069c00243ab874e082433f8f44864b0ef421a832506c31e147c94325877a10d41c982db05c206b44038035096a0ddc1e1832d06c204a41928223043a195468184bd2146105493a43a598d6333c1cdc26105f50d863a7809f01260494828851e865b329c6208ca118c60f3464c4325897a0c94104832998b6253c6234325800a2bac27e8f431e9e092c75c431d893612f41048aeb0e0611420d6c1ad063a0b8404dc3250011025604d809500510c960be83c2863b00d40d6872f061b0ef421a85ec835b00d40d682d305c20a54004817902fa0792159c3a5075632620f2c86905664c5481890dd0bee094411d806f1e0106b60d6943903c9069e81381a72041080e03a806f025106b60d680350e5e4acc3c1878105b61ddc76d830d04063b5404f80990126416419287d50b8a0c742b94325824a26f2186c823108617ac2f0830d013e026482c831d0ae90c369598302835b00d439792b30f023b6c18683df04063b540498125035a0d5405e84f10be61794670430d8e5e4acc3c1878105b61ddc41188430bd61784186831d8d1649da186c303013e06b4753430382524b7476a428fa6423b5201bc0370335018620987b51d3a0d0c3788007051d00d601a82dd2872018214fc9b511be26cc4798a56845b4484885923d22650186030803505c200d416e800883fb038439386d480c3185c01a80e10e4e0b2201ac03500c23a8403081fd262e00d20fec22d03fa31ac16d803483fb08b40fe8cab053e33443e08929055726d446f89b311e6108c53a429f80c23aac01a40578e9e015a0fed43903fa19ca145d385036508b6116899a83fb231c03041f3a2e2257a030c03505c6126c01a82e300c207b63288c9880c300d417181f3006a018465581ed038a334431189e5051507b601a82db00c2300c66380cd03e632ac17893c307fa31ac13083bd0412089c370910e80c300d4030822d03da071638d884b07ae28bc0e283d30e96210c357878683db07cc0e981ec83f307f461641f383e600d40fc828b85b631aa132c223275d07e60e981f8845b05f414584bc83e700d43ef81f903fa074c01a806104ca09841fe820926ce02fc13e822d11a1051e181814703e5099666380cd04c20ff411688d113b908b68b0822c84c726bc24c40f581ee03d447f422da83e24a42cf8cca83fb074c66841f980c200d40fc82db17ad07e660180350fbe0eba0f6d3c317ee0e6c61641eb8c5626b429a4061806a013e171899a806b013c01a8cbd03da33c40308ccd0f820b5c4948cbd19e21f046418429136626d447988df14e900d6030804f199a20ec0278ca503da33c462c93f503d632f417884250f820e9c1fe8aa70c4624a45a589b11366099413188e911e60c7c18e836306c21e9c032822d006a30a20f5c04f194a0e9c9fa8061199a) (ReplayFast.packedGroup 6 0x24171803510be0ad2004c035005a329c00b82e3194a0b5c63182dd188200245f38933134e235c5248207133e1bf40038261080a1ff42188807084e4984041873505de0ad4273862f079a1124225852107e204943259168805b005c17182d700120b74016812502460ad44f6844b023504ae31081cc8237139c30993690a9e1b6476a402d802e0b8c15a862f0012139c29088370e6a0b5c28e9321089611240c0802d0862201c16e80350282316c1fe82610412109c1d3811b017e049c945812b269a26546d983f11c12234208dc01705c60b7408d80088283112c21887fd080220045e181ad084e463c36383a7133e0dbc46d8227054e050462241ad88961e9436383a71f5a3ea49948faa830300b400b82d705ba00d4554402d806a005c1718cef001230a430587fd05ae320c16e8c5904c20ff49fa8aa709e6042c21381810246006c2a089370f4a0e9c488809107a2267c4d286f70e020bd446d88cb005a1f8a0c0c01705ae0b8c6418427006a33bc0048c290c161ff416e8c5904c20ff49fa8431056a139c317844b0a421cd441b87a5074e24447e183d1133e32f446d8a5080370014959871e802f00240c0805b0036002400b8ccd03020b4c63581ad024a300c01a8ccf000e27bc4cf9161150e3344403862f01c2184c3c9911d23a60a342a68475013506b60c0800900b6006c0c0800918060b4c6358035199e005c666800713de267c8b08a8719a218bc94391910d6e069e3c9854b0e49060600d8c99188e005c01a8ccd1002333a08dc03500bb139c30991eb24ca474a019c1632795006e1d68033083a00d465383fb087a006c620890922c6002402e8be6803700cc20e8035194e0fec00b8ca50dfa006a054c6f10e45026e8d185a9025100ce019803508a1016e378879280670fd400b803300b60b4c1d0841f120e45844be81f903a62a1c5eb405b8012005c019841d12fa0b9c01a886507ea126c1d0811b0dfa0824484917914e6234c2ff84e70206255c29f80bf0e5900ce20e80090066016c00b803510d2038422f838f0b590176845879280b70fd400b8035278600cc16981d317ae2fdc43483bd044e1cc48488557184100ce00b80090e2a0b9a00bc01703d9006e01a8ca722f2182c5f34017802e002417080350036311c66782091806182c4cd8ccf19a2218c53987ed0ea5006e01a845105c2126c1d08017083a0b6c01a82e11886107c48488d30012082400d8261269a4d442dd402d84520abc34d825680370e8400b82db006a0b84621805d083d005e0f682db00120b8401a801b188e31ac667820904c21ff4213803304ca00b43c2877d074e026c3d289f304c6016c3178435100e0dcc42487d106ee223c00b87b90152195420a80b124e902469bb827e805b3f249e1802c80670ff437887770f061c5c38592bb0d020b2a00dc3a1006a0b8462182db0012006c132809118b6321410489fb1212234c9a680bf1ca200cc3be809b06e610d40c0884881230024170801b04ca0b6c019877d0136024461c841b050e182c5e14091886a002417083a1006a310c104809113f62424469934d017e3944424837303031f44054c05523d611cc274409b8f0a0b6c00483bd063a04940ca40339f9200ca048c3a105b6107421e805d9212458c8c78bd68067006c1d082e104ee00b600482e104ca0ef4818401b874200d41708c4305b6002437887770f061c5c3858681083210f448488d30036316c5208c8480370b6c00487170f061ddc385868108321bc44b240179dc641c412590188013006c00b8035005a002416e82d718b631046288c3918b20c6c62e40098036005c01a8009056600cc6538ca1193232a41fd860707562bda019c01b00120acc0168017006a01741698d9718b6314462e8c47080200ca02ec01b0012005c01a82e700ba0a541948009056600d4432809b21c9017600d8009002e00d41948009056600d4432809b21ca026c004817d006a05e40f2402d8036005c01a82790e5e365c01682d700ba02446538ca118c6329465484051486480a048c03504f2365c397820910be41f202ec9af131a0ad45bf844b04a500b601a82791b2e1cbc004886502fa0acc87283bb005a41f41048ca7194232646548c3f0067181c57b402d9d4a2dfc4d78fdb22963ccc0c0824b200e0dd4856401b85c200b45bf877b0f021e1400d82db05c600d401982b3015219cc120805d024e1d1404991f52256428484b8f6109f209ec628405d8b06159499e4033865a40c41248209083a00ca016c2e305c201740168c410742311a016c2e300ba00d417082db002e00b41d7405d8122049c17089af00360b6c1718035065a092402e90311e8a1e0c33f84bc81230b6c17182e1002e00d404880a9049e09344318f2c815306b41d08ca7188232841cd8c628123006c00b82e105b600d4171832d0492017402d898d10c612a202ec41d006a0824019405b85b63b54990875f021640c48138ed7000a069c81087831d8a01740918f450cfe1282016c20907fa0e846638c6b19a2333c21382610ffe1c0c95d827f0622235c4c3401b87260b6c17182e1006a0cb4124841d0066005c17082e305b6006c01a8393065a092420e8c43087a243446689af01020824002825d10c60f0c04f81b108fe12dc835401b87260b6c17182e10ebe00d400d86c30f0a1e043bd8b7f065a))) (q (ReplayFast.packedGroup 6 0x18547558c050602405411583ab055706f42a682aa860318741d242a7852e07540f08631054e266a14bc30b13120ee42584111896a07840ea863113362fc460480ef1d3a231c0f284ad10ce1dfc5f787d904d60a5c180806306a6027c2e88110896b117c259c30b09630184253c2d71c19117e1dc87b51d3a231c22f8daa874b1bfc29683a4894b301c0578c0488bf122c22f42658bf6099224cd29b0dcd09362a18862804f009c4fc8f00804f009c9d09030804f0934013907489230bf4118845513d511c631888fd112d117e256814f1d3a1ed40d9834700224b3a22ac1bf10e50f362af83cc81f7296c27086d30d0a1a0c6c140d984e603ec27580d90179114632986550e410cee9b7833b26fd107e48082c70ab1106e00f834287e718143008b4c879b22dc2b08346878f3c1c48184b3094e124215ec4a908c6160a14fc2fd08120af43824061804a0d7c31881db078e060c03088a905c607540c184090c622d4c42f87dd053d01860ed83c703064c5c0ea818316a60a7c17e83b300c2293a14fc1d516ae1cf4a0f87bf053e2d1a1e3c1831422060c0ea81db0c3228d470682dd16a62d5424185b3120a0dd41d08b4d07e611fa1ddc6030d8e16cc30c87c5073e1fe44c78991132e236c47791631262295c52686390ec60f1c40a406187660bf421680608757184c273853c871f10243ee42ab900e18bc9524025804a02a415582e3089d0c0e0ed81d5169d0aae054802506be077c0e182dd03aa308c0ed81d503be070c5a7838f0772109c2048bc10776309415582610ffa1bf420283a1015e201c21880bf133e269c317808311ae21fc1778a492156498400382070a661cd49ac847f1092027c8cb8302871f076c0ea81df03862d3c1dc84270c3a26245e08c23184e0984114873d067e305c0cc89b501e2237c157838f083e11fa1c7c225077224ac472842d05fa19a41c342ab984a0eac61340a9804a0d7c054838f05c613cc2fa83b9269607540ef8977055628140a7802d15ce2b4c92c8ad88557077c0ea84f30bea4d2c204885915d225cc1558ad8871f0f3422f81d508a20e3c20d42aba3761f04155445189e617d41dc84310c5a25bc4c493ab05ba1cbc2388451178a11545fc44518c5a4eac22886fb0a5a098420c82fb0d86081c015447189e61cbc5fd8bc708ab282422a445f83be0754213897708be2b94569822915d1117e4bb842709e617d41dc8409131209dc5698ae7133e09843fe840501060bec177845d840e372a20dc4f30bea0ee4204863110be106a1e6c2dd12ed0e3e27984ad0be902a6012835f015207540ef838f03f20b8c56f438f83be07541c783cd1836307c56f8a871362458c2568c1d015e0b745df43cd881211741dc8631079a217c16e841ba0ce0f7420d43cd879a11760ef81d512ee12b4143438f83be07541dc84310c5a25bc4c4838f15be0b7460d8c1d177e2fcc9d5872f0dfa1156113839f211111465dc8227073e10ee363836e850f0a1c57440a9804a0d7c70682e303b617d40ea80a916ae045439e8a87136a21fc11c847f0a664ae2054c62d100e17d430984e704ba1a9c4d68007020202a220fc5330bbd106e2e2814f06c10f3620483b9100a0f3220cc87b015d105604c845a879b139c096861702c2040407e8535005227ac286809900a206cc0dd834107ce16521d0c261124e02ba142c99f134e020c46b82ef1bce0a12012c1e1074207841e685f5073618c425685c5029e33240ea81df21d22b6c6038bef082a126c1a7802500c60fd414b8c08882b077c0ea8adb17fe17d42e2861d069e018c4a583f58b722ff21e6c1e107990fce05f9368879b0f341d043d784c24aa21e6c39b0c62266c0fcc62b03f20fbc1b643bb8c0611521d7c73d14650eae37e840506110e6e5f881e107360754602439b87360e860ea8c0087370e841cd85af030616e41a7847e873718c4434861d03aa301c301839b097a14b437d83a5945618e21cdc183073611fc29986c50db244d21d0c4ad03050d3e2a4862b090a027c26c8471104e13bc07e851c82c318ac402861702c20d3a1cdc09f13ee15621c7c80706d90dde3158a0e86bf00bc0ea8bca805f2864017835f065a0b741bb43838a4e0a5a1bbc32d03aa18741dc814f176a12fc23f8bd106ea0b8c5ec43758c0602bc2998fee86c34e14487402f94320d7c01781d517b50cb60ea81df15a900be0ea81df15aa0b740ea832d03aa0ee44c48bdd0c3a46ec3e089b3235612b45ea815f005d09c617e862f030a1eec3f9879f068609c410c837886bf07840ea8bce866f3aac0f2432d918e2f32194c699283d03e607c8704802b18645db8be917d616cc29c8014863b139c683431b868e157c80943118f8a0e7c471937d0ff10c361cf9158819f054427a402f829e1ed430a8e9d068e4b3c067802f0a8e15d2165c5b30d9d0ace2148c05177608a45ff42a7895a3002143cae515ce2b4c525833e84ef2b9457380af15a509962fc8d7084c7341c14d921484bb1a34124c06b0473198c51f41f98d1a07e44ef422f8b661efc41642298c361cf437f92d083cb10440f241f98e9a139c2a58465066e11cc6bf41eda50e14d48c8892b232907963da80ef26aa219a0d6c03f24f1060643190ec82830bc421093e50b7d04d630989c6823719a40a38534805b17143864017813206ac09a4009802e) (q (ReplayFast.packedGroup 6 0x7a65f181e916010bce0ef81d515cd0ace0ef81d515c90a1e0ef81d515ad09de3d2840504120e9c40080c5063e2fe417783b7100509ae5fd8cf317b5084630d845908fd071631b913882bf09840fc40c587fa08249374065a41e116c09440638856109c637405783aa2fc4031806503c2057c5ff86010c3a00945f08bbb07fa015c0788631018a301c4fe87fd0f4a267c4568103179e109c1308083039a0bc40aa8bef086a478c237826b0f7609dc143809f072606662e881b8818b07840318065177600945f080571096040c7c98bcf07a610d42cc8bef02820d4a031c1e1181207845dd805702062f3c130861d004a2f841fe8b4b17de10ac3ff815f17fe03c410483a703321cd4062863700c607141a991db0d7226c452e88d309fa4d320e2c5cb02d62492062c02503c22f845dd820902be2ffc002822325164acc5bf89af018a1b2c522847e818b44bc87e84ff1ef501960f0815f17fe18740128be117760ff4503805701e230142968103179e109c13081c5094a301c4cf87fd0742259c17d88ad11b6139404180c50e76073415682f305ea019410841c580ae07840af81c517fe30145dd86010c3a00945f08395074a0e9c13586150a924edc24c41c582060aca0afc1e100ae057c1b28bbb02062f3c130802517c20ff41ba83a70c6e071460387fd152207e43dd8a3117dd0d960f08c09177600945f0863106ea4fcc10486350c6e0e9c1b28c0710c624443d2906b22c60dfa1b2c1e1004a2f845dd83fd00ae040c5e7826118121ffc0fc8bef02be040408d936683f30bc41cb92ae82bf015c08182e68283057c0a041478d92106206cc163028d015e5f881f903c20364012863109360d941fe81d508be2f3c0ca901500ae27f44d3820911ae106a0fcc1f903c20094318849b06ca40541fe845f03aa2f3c604842704c21ffc104841b11a24584041892905e21eec5f793ad088d117e16d80d883f303640f080250c62126c1b283fd27e6082416d81d5179e30240fc8353000204a405f934d11a2458451442b3979e0acc60440d983c2075406c85af08be11fc1a7826a893318c424d90150dfe0d942b783bd04121b1c81492ed204d117e24a83f481b30784318849b01b240540ea8c050c3a18041d240d985ce07840ea8c05004a036217fc8a126fa0bfa06cc0d90c260d94318849b09ce0dd49f982090a6611fc04f846b0ba20c7426c84e11b8629ec341845f0bd6130219bc1bf066d11c62e2834e88bf471c2448354888f28a41a9441b84c24d3413f80bf09fa04a44d78004872b16bc1d24391886a0e421bfc5af13622644a0f87fb06a61b2c412437586ca18c4a12849a86cb07840ea8be086a707540f08c00866f184c2fe84eb0269068e2e881a286032ba45728ad315be224456a42ff87321f142234015804a005456b414188420bc430c83990b661f140a083630bba2252126cfeb11ed07961cb87c6805f1dcc5734025804a18c4259899a804b044401281df031900960888601004a4b0422f9014804b044431986350c0a180c1858301005e00942bc81e503c2053c1268409077228d425f843126960bfc61786d90d8a0c445fd82fd09ea0a2c9c288b7171e1272188c15f0621093608886330c6a18142ec85d70c6226ec19b8e9d118e340460286f117de11fc362815f0f8a1dc43ab858c83cb04440f081e508be0b8c12641e58c620792180c11105ae1c5431881e103cb07944dd42a79106138a14fc14f097d0a5e0a5809d037508ae20d9358843f1cbc8b44169829e47b2088c1d503b6078410f8b49043e07840ea81110c62126c0b4822b053e07840ea821f0222301c318849b06160a5c01780250b66089c1cf815f0f8a0d94188828711e21b2c3cf916308fe27f46c09014853f1f945f74297843e04442388168850f264ca0b4277a02a018c4a5422b83aa0784603830b0c6221a460286fd015e269c43f86c70ed61cd42388e19005e009421a83bb17dd087e18584b10616087c16b8025005e05a49a583b90812075430e827704560bf40a784bf0292326c27a828b116a4e1423f879f040e059c48785b10aba0a1c202826106ea024417d86f1072a306a143cbc50d8e14cc40786f10df60b245df422b86160b5c012802f0772075430e822b029e12fc23f85b106ea2fe40af86cb062109de185821f05ae00940b4934b0772102408881d50c3a2f1c61785b3074a053c25f8149183a11fc299863912b621fc8c987350c5e0eac8c8422b97720eec5e2421f82d204449a583b90812201c0ea81df15ca2b9c56982770dfa053c4d289a710fa21fc174821f15b2001c17e8edd053e4d6c1bf90e6843f1b1c1cf90ab0c6e12620b4c22b03c20754604842b0c62126c0888c07080a2fc44cd830b02d200bc01292a10b66050c3df8441136226cc80a879f22c621f440a8d810de211fc10f83931d11087e30991f308e60dac06f821f1b5505a6318849b03c207540888c0717e2266c0b489b122c602bc16d8c0482d3460ca0f892917de05a4600422b861612c4204811103aa077c1858631077208ac0178025049a0b8c2138ae915ce2b4c3ff91db080a09844d888c508820bbc82a424d861618c411580250af200bc1dc840903aa077c42f828712e6419c1ee814f0eea0044145422b8772102416c82d7049a40e2088c63102220a5c24d8bf1082207840ea82a70b66) (ReplayFast.packedGroup 6 0x8440ea81db01fa187408a8b4d0a5a0072108c0fb267202ba0a0c0af137e03ee07d80130bea0c0a07dc01303ca07540ed811502822d5c07d8b4c83cb0b8c057401d803a2d52057c1830027075400a82e10025016e3cf8daa805f035c2d44013802a0b7401790150c020784602852d0c3a016c0098c07279e00744d4821d1801004e0f0805b0c3a00bc80a8c050a5a079430080af1802084431c801312b627cc43f87352325004e02d81e117de0e6400a802f202a079460280af1802035c316861d0a5a180431c895910fa15242e2861508e211fc36287f90ff61eec3cf92bd0b46004c2b840af802a187429686010b6602bc31c8bef12b621fc2098351215502be30e85b3049a228202dc1e10c3a00bc80a8c050a5a0794300801517c2016c1cd85b30c72256c4ac887f10fa02bc1da8229180e1bec85542298c5e103c0c286c7095609c2057cbcf180a02bc5f741e5805e405430081e1180a1874604852d03ca300402d8bcf067e26dc10ec9310c72084623883f483cb30242968601065104d617881e4805f005401780e10c261e4c0a391d3075611d4146806481530cdc09a405b85a60052017c4f3002a00bc30182d303c22f3c6028c090e7a02a4200805b031102a600a8c09180a03841698bcf17c202a49b482cb0421086e1da849083db184c39141e9881221ba0e5c2b32485071621083d68373007c45241478c260aaa031c41d00c505060ed83f2815315e4054410982020dda07ec64f07150186185806081af035c3e540bb8c56245a02bc62f134100be0ea8015202a07f40f08c06802b00541b2805705c604242e880fd002a00bc05d8025069e075430e8bb7177e2f145e38bc10a5a0072084c05705c611fc07e8015005e02ec01281d50c3a2edc5df8bc5178e149c9e789a91262282a07ec01506ca005407e810908fe17441a781d51781042602b82e300ae18544ea8015005e02ec0ea861d17922f142dc845905ae2ed207ec0570c2a275400a802f01760b8c0ea8bbf17922f1407dc52d065102ee3028601177d02be3638310812f09241b6402f83aa015c00a8097178e00945db8365005e41e43d28bbd134a16e41a94097802a015c43c8bc5081a20140128bb70c260d940178bbd0a661b1404b8bc906da2f04442941f0f3e116c4da4097881a1aac4278bc112e60bfc5dc401583aa0052017c2e301f5005602b8025002a02bc04b93390c0620340ef828715d208cc01787a50fda26941db83c511d616440164097815e0bcc0a3801500ae185442c91410e12103441087b10f56016436680af0ba2119424384df05b24c3404b810901764bdc00a805710b2103405781470ba20094143844f0b660bea057c21d002b0054159801501fa00940ef880115ad005600a880701fa20340a385d100ae009404f80fb0e5e02bc5f48c1b0f4a41e4504899f134a028c47788eb04ee308c2d988a1227e2fe41db80d90c5e12fc0dc814d0ad2156c0b3835b005102be07e814701f6009437e80af134e21fc855852d10022f9207dc09f0ba203ea00ac0fd101a051c2e88057004a18c442f8141002a1cbc50282b3101a1bf405781df2286267c56b802f22c20edc49487e921c9005607e81410c0620340a38239078a00543f68a04828303f4406863110be051c2e88025013e072c07d872f02821bf40e2914282832fa460d8a0912d903ee23580fa81fb07a420c82f300ae00940f4841917d60ff461781470ba2027c1a7862f05ae30945ed85b302822fec1db80d9097e06e40a68167083603f449581ed017e176c60e41e9828e174402b80250c6207a46178c3310be0bcc5f581cb05ea0edc16b826a83d307a415981df028e07a410d8a0501d618740c68adf060214b4082832915c21524413814d0fad086e0f48147004a08e49b4831d017e1bc450281df15ae070ca0f89b111a614fa0f4c057028e174401281e9069e086c1ba82d704522fa46118bd90b6605041af8bf884531804215852d04520ca45ea43758856015c0a385d1004a2f9460b91db0b6626cc47988a117e60d7e1db835e843718746188c1f184e18042d983a483d310341ba414783aa11fc0a3821b004a07a2119c91115ad07a61198286828f086c0a381df15b9051e0a3821b00ae077c179818d081a216443c933912e62b7c57485b907062b620a3c47f03d2086c0a382b283d3086c02b802506fe07a46088c13081a185436c921f07a50dfe10d8057004a0acc17982870d92103430a86d9243e0dfa1afc1cb0741087617180568437015c17181d50436009422f86d9043a30bc60882338c060e9c36587a5122216e4798421d9002187402b802513960f4c11192b325163a9479b938725820e9460e421b80ae26fc0ea847f06be009431884470446086c5bf821d135e072c00686530b8a124c42f8232888f009402b835f08be1b64223445f97d22fac5f181478a66051a1afc057004a103430a921f03aa1b64223835e88b721fc3c486f10ee1111e10483a707a630443659027088e16e42e29062888f30c461187bf0e8641ca1afcbe917da2f8c36285330ede1cf416b835e86a721f41a9441b8cda45d40144419937e015a1e9c6c706fd0e8610483a720490e5623f86d90d8a0dfe1048b2120e90dd604f85d1151a11ac9cc436583be07545694353874e32fa194c61d0b660ca217dd3ef24390bd610483a72061))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c076803901ae004c0d281a1256a00440b28101024600bc34881bd034e03a414a83090636092c85090ad04323d8218dcec11e4208647994309a26a452c7c0821989fa12f20d3c869253205e40dc82190872490468e4179a532103c1a4831b15361b4c0bc82a307be386400e90812166090c79a4165806a0b744348009081e035c0948293028a03a41aa86870d0a13641a4807b0d21004e00480d70026040409281648027002406b801306d21052009c009076a00d416e886901da035c009830906aa1a1c0d384d886ab1b4c920930c8637103c97343098026137c0d3c48902cb27ac0da40138db2013489a913d20063cb425c801281db035c0768165034a05ac01a800905c20b4c16e82170a2621a423881458db203a2076c0ed01ae17140da8145091e0d520a2c5c511f104fe1e3847e81db035c20a812d0011005e0d280168073038406b80090072052c0a28415005e04a201cc03905ba0b4c17084e708be03b412e879305e61bc43058407000e0c243179423034d03b61698009007211948d6845f05ba0b84273803501da0e4c3c988690de204fc20840ed801200e4232840f05ba0b4c07080d714720c6c0948255250e024c04c85ef0c5e03b218dc009081e038406b8101024a06ec3c9829506820c6c3484465881e038417e83b506820a5410b82c9230a04948e4802e88bf0b7401a836586ca074c1cd4411883a098e1fd9178827f182c124827106fe1b1c11382630db242a201cc039052a1e4a01cc4110012103c16e82d305c2038427380d7006a117c09480390202145c02a850d123a404c4f5828d0bc6179c04d86910cde3f441a0834902c604fc6f9843888bf027c0498099024a105426e869105ca3f44338834080730b8409e80e105a60b74208819d2642002420780d7006a04a4080851713d6117c4348e1910520f7401c834888bf00d443280e88823002407080d70a3204a404f8093082a04b48ca430986b60c2411943a388220bf440c886707664e420f2cbe9039e0792009c013074500d600980348717004c1c5445b8026166a069c01301a5116600984a088a7004c491404d80260132227c0130f31111e0098d968837004c998441980263bb21fac0131d290fce009906487df004c4e943d780262c3a1e9c01315f50f460098c388777004c5b543a5802632121d0c013166d0e760098cee8737004c615439780262c9a1c1c01318d10dfe0098bf686ef004c6554375802630821b6c01319d50d960098cce86bf004c663435b802633321a9c01319410d460098b06869f004c5bb433f80262df219bc01317590cb60098ba88653004c5a8431180262eaa181c01315e10c060098c5085ff004c62c42fb80262f0a179c01318050b2e0098c2c856b004c60c42b380262f9a155c01315c50a76009853a850f004c59c4277802631da138c01317ad09ae0098c8284bb004c635424d80263392124c013185108fe0098cbc8467004c668422f802633c210ec013167507ae0098c8683cb2de4009901b194907860098a1b0715077e27d8f7883b7076460241d583b202f600980bd199e173c5c581cf180d02f60098647199d025605e8094831b004c1c5817503190166404880b00b10636113839d02ae3fda0c1c013106905de009938c828314542c94115a5921fdc4b04111a1a21daa004c013001103f6415891a81f71e7c4a6895d22761fbc86d40af80260eb41d38c9880c3174c32240258b6a434a00ec013196d005615a801383c2075400e801300c2129c0ed8b430222383400a81e5022900560128b570c36180c00a40618026060a00acfb91131004e00e8061002a0b440ef8013065a02bc00a8adf01f603f416f8ae481fb004c0128ae9101a00544bb83c50c32180c44c853313622b7418e91630ba2114c3788401246e36fc14340fb80260094574880d002a25dc1e28603065102be0ef8015002600945748429101a25dc1e2861905be0a74159406180262fc200ec1df00c2007401280af10f2076c07d8abd05be005200ec01d00c32b9c00980fc803b07ac057817705ae07ac009811500c2076c009801d1685018603082330b66076c2bc8b4314de050495041779c1a00541688ad515ca0cfc4d9887d0e7a00544bb81c3031a16cc3df822f0d8e14b40bb87f2815f18c40578ada83d7077c0f5802515d107ae009802503b62d5a0b0c1eb02c1030e12e81bd07de0eac353401d803a004c5a98b55169e0cfc0fe8161136a2d0407888df018502be009899a804b00940578bf1004b08740128715003908ce0ed8a16804b0094168821c804b08cc0ed8015004a077c5604233843a4e6c0ed821d26720b4400a823f1242077c00a8801157d08764df821c8453162c23c9286843b076c114821d05ba3832114c013065a08cc009821d12ee0f140ef840b002618c499c81cb03aa16cc1dd8ad9076e25cc3178229050e06143e68837029e08e617e935b09ea28e424f82951b2508ce00982f2843b00540129339142e120c07e88010229019604c812500c907ae30b880526ce139c08481ea84230bc41308209044e0e5c6d683d082bf0ff40af40fd83b603f20a0c9b30d8e2742088c061142d03f60ea8b54803b004c2fa8303042208740ea801303b6050407e861d022a2d34296801d168a0b4c088421d83aa004c0ed8061043a2d12114c7a512a641e210ec0130282) (q (ReplayFast.packedGroup 6 0xbc43ed825f0c5612142a881fa83d7074417d8209056506be0e882fb16420aca0cac39f01a307441bf40a383ae004604882d70022034405183b12499028e00882d7001e0034051840d100a02841d3835081a3024400882d705a20c0c16c83a1001e003414380210892028c58b880107620d44050924c81470e7c1eb402185b2003c2178fdf0029004616c80210022112400a401185ae0b44181802106a20b641d080a30022003c00682d705a20c0c0108351041240a416c842f089a0c0c10483a1109e206410e8b2125da1a0c36c86d326de1abc8fe82b080430b5c16c83a1001e003420480d109ea0d1c3cf81950d8e22ec4278020832b003c204842f089a0b5c1688303050e1014006800f01a20d1c3cf8011081213d41eb82d9074220444d289a710fa21fc42f86c70fea1dac0abc7bb0f8a041e39a810681a30b5c068814f2499041e32c81c281a30b5c1a5401185ae0b4418182d90742003437881070dfa004414340a1843613d2010c21d266a0f5a008c40d108a0e8474e835116420c7436c400f85b2112c00a82d7077222a2006c2d905ae0b44217801f001e112c222915304260e84008800700424acc34792cf064e003415c82bb04ea02840684021860622dc1039061050e065415540118de20082007c2d905a2003c9598f370022084c224815722924fcc223415780220b4400789af16fe4a2c9598253057e165a008c2d1001e3cdc95982d905ae008400840a390020a1a010c3030742041c37e8287081a2ab2008c00f05ae0d441688f37135e3a945bf92b3003e094c9c582b7002243947ed831922ad0046051844900420dec0d9924c801f0b5c0ab82ab00220b5c0ab828705b20e841688303001e22dc10381958dfa27bc4d388d70502506405f8055072d055e008800f0812007c16c82d705a2055c6b0804912d2194c34981f1039603ac9f680e503a2115417d839b25de1bf41298d812425055e16c8011001e0b5c1688157116e081c0f881cb03a20bec1cd86fd26ae165c15a88c31cee1a4c34a415788120b4445b801f040e10bc15c8041067a0fc419781d105f60e6c9ab9387056904360e882fa80bf074415a40119d3a003e20482d1116e081c16c82d7085e1bc404392cf021a1134007884f10360e8c003801107420c0c1558453043a24a44d888d32832474c1cb4011a44e4b3c347801f03e206cc0dd80110b2a139c9e6400f885e1024226810d05a24b3c006800f244e1a3c378801f05b20f240c5935307da017c0f881b3000e0654315848d1092217a02fc2d905a2062c34783c907da0b5c378810d010e4d4c39792cf001a489c45b801f05560a1c00389ef01a216944cf80f107ae22b440b81c3115206cc0dd859d00bd034621783c903160fb416785a525dd024613881af05c609ac16e83d1006a0e9437e8933134e21fc048873516b902460d78035074a0b8c135827105ba0f440f58933134e235c4d2887d133e23bc22180d10dfa001c20280090812091c0ab838305fa3b74115825f0f3e0244103857d039e053c1dd41578d8e1bf400384050812108c1cf93090f761fd4186879f0b5e08ac177836302aa055c8b783ba848f00d442f41eb81a206bc01a83a504e20b8c13582dd07a20024204838f089a0e0c21881eb27ae24ca068c271035e00241dc80d0843345944f741af82ee0f4a0d4c4e70c4e26742808520834f189c941867709ce47ac6bf806b0a09062e329936a82e705cc61d870318f105ce37e86fb1869041e4898955072e0c0c37f83a08083010416b82d105b2041c22591d1000e062c489912d1151041e02082d7057e0b4416c810707b20f9c0d3800d02e60f9c1ec81a7001a149496c86d30db2121c44341a7911a06a20b9c5772709041e16c82d1058e0afc16b80410bf606f41f3842f020e069c1c3838900e605cc2d092f2834f112c00391d10316244c8968014831717c42f486430425041e02082d7057e0b1c1688107015617ec2f885e911523a6490b4107877e0862020c0410772041c16c844b0029041e02085f10bd2112c8f8404185ae06fc0de81070052069c1ec83e7057e0b4416c87ad03160d749098331008224741a081af000e35141268301072a0d4a0d7c5f11441062e08381a705a20b643d682190a4a148c9c0818a834f06f416b82bf05a20b640d383e0835326542318524834f06f40df866d0bd210fc12382130896069c0d481af02323442123c5e906060e8400386ff0de20e5c23691f2843326545bf8524835f344469d82471a7d06a66a58994834f047408f8cf5000e1bc426241a187d2007c1a04195886600443374191934a23ac0624021889600820bccebf023a3c72010c021032e064476740af87420a1c37d83968073051c1d581948027004c004829f05c20b7401a886905a60b84057801300721b6402690dd08fe1a5c0139321131502be16e80130072035c01a809f0126026417088690db2013486e80af081e13743488341024e0a541844165873e0dda0a2c24901db074c1ad401385c2004a03fc25d044e0dda009c00905a60ed48d682dd001200d400981a9036221a40b2814501d213240768129208a01fc7e882ec81db00d416e800910d2004c0d88165028a03b41da80e9099e06bc01c80d70202048c0bc94030d2105960048013035206c4149821702520da40174013806a0b740048869076a) (ReplayFast.packedGroup 6 0xb840fc82dd019e06dc4d1856d06d2015c17e862701ae00bc0148197000221841c888370a3e148411e85fb118204a2000c2e103f20b740db89a30ada173423f86d90b82103c185805704f220340fe8e9d0f6a0a6c146829503de4164094927500e20004365822d006e00f40cc819b226100de88480371eed066624b81df08d1033e02b82fd036e07e406b82e105ba17344d1836900d6033c0178029032e489443087b50331065e0db862700ae0b4c99082550a3a147c11a820309da0b1496a40cf881e085c067418da5c245f2080c4fb07e5015e0db80571345026e0e78c0480af04d402b838b076207e404d8101024e0b7409a83c105a646b402b820505c217341c5818d0916010c05380710666091c23f866b09fa13e47b1418d8e5211fc2948187839e076a080c4d5247d026e16e813503f20f0416991ad01363b542e6923e813707e402b82d3235a0b7409a83c1013618f4102838b01ae0b8414982950252428c08081af01a60754110923f0b8e05d40c68247030e065c7694247a176431c27d8f6c84430f048d6838b04a6173423f808f0df631b49238cac835f0a441448295109a1e2421c869313ce06bc3248220831b0e2c06981d50df631b40c68cac8137091c76a85cd0665015e0db813505ba139c0fe80e103f20b84313912d23aa2984307828d05321c4c125824d08da067c261809b2846015c28d82c5060d09368ea847500d64754313809b037a1d1a125c4e7024a13440229229014d091e267923e845707640fd4205826a034c09a838b05ba07ee0e78bfe83f3191c0dbc1350fcd06be1c081b88333104c98c878a832b12740ca84af092e3c4a0cacf09094643ca0b7c41d084e097209ac1350b9e004a0b6c57314b647bc2704135826a18340094135a42e004a098c407018a181c3fe844705fe27bc13080cd1352289c14240a181423012090c89b1845031660d80c501f7073c1c540d383b20e2a062d01b04990286050901b049102860ec8b52807700d41ce403195ca0e840188b3d0c1a0482018c0fb0386028456683a11c22034c8c3803b16221e7c0988af300620312098ce110742081459f87ff01422b348c38b1101f6070c06983ff05a22bf445781f9055204d2090c60b024203ec0e180a1159a0e8406987ed167e18a48f8412181f6070c70880d30742215442d8b3f09ae2cf207dc0a1159a0e8470880d30c4a03ec2e48b3d0242190442a8b3f274e463c588899f02d645842d38928824318341d041198c5221aa07dc6250b922722077c85b01dd034e3cb8ae501a606541d081e5039e224c56640d381a62c640ca81211362458c08c83a100762cf40f287d915ca073c3a08acd0772053c2e780fb037606dc191857281a72c640ca81e50812326c069412182322cfc0f284090856476c8c1892903862c443dd82fd07661c1c090845727220d0c098816f02da007c0df87910b49065658c8119167e07940ca819912521eec3e08b11024205ac0694199874206547a689b122c61e7c1d0885b03322cf20cac79f02322cfc1d081c3032a216ca0f81af167906563cf81e5071e065408c8b11167e460c0d7c9b122c606663a08ae4832b1ed459e411983ca1e5c58c83a118e6034e56680a1839e2b92048c0911682406c17d409183b22eec04880a11792034c5e28bbd0d8a0bec1028bc710aa18a436f8bbf0e5e1bec36c914a81a707645dd82fb01422f2442a89ce81430bec05085cd05f6188c21580d3178205642db941f136626dc8d588b10b1e073423c80f112d5034e44d82fa814307645dd8091178a10ac5de86c501422f04051c3b11539028605085c105f502860ec8bbb01222ef405185bd0141028e31382fa81432f145de82fb139246dc5e3872f177e1bec2949128812319ec17d40478c1a10fa008c0910022011c168810d001b003416c81d101460e6a006c00d05b20b5c0e5400d85b2084c224800f001a0b5c58b8105080a1bf445480a101a2034c1cf805b0d8e204449f89a4820b07441cd40a384922004159409d822e0012023c0910022028c019c1950066011c00782d904261124402800d074e028410d40478066065400782d1074e0ea41a74033832a0b6416b81cb144a0b6410988050892003c00682d10142011c0d7800d001e201416c82130892028416886d9006602740f58ed702323d12019c2d904261b64217800f089220140198105026700a43368167033100ce0de8a2306fa00ca023c2d90426003400788050892028416b82d1035e142416c82130db20b5c16880eb0c2e2014224800f001a10bc099804701ca06fc13984eb03f6134c2858d531b1107ee36c80a103320dec0fd404781d60284023803f036607ec6a982b71ace0dea0fdc75d03d6045c7c84133801a003c40282d904261124050884f05ae0b4421782b9008202cc93c83f10cda011c0dd81b30b9604cc15881eb23fa060a0d7c6c703d6409a0cac2d905ae072c0f886c7001a0b4416c800f0426065442782d7035e1f6400e902f21b607ac36c81fb1ee603ac22892f906aa1d2493c809d1dfd07ee08e90ca835f0b4416c800d001e084c16b81950d8e043422481af03f611fc36c808d204e3bec9098f6b021e09ec7d490d50a463f620fdc12d0b96107c14b80eb020a24ba0d7c10d042606bc36c85cb03f6086e0e882b283f7084c4278183085e0ff40e8862306fe))) (q (ReplayFast.packedGroup 6 0xb4143803d07aa10241a887a501da10b41db8853231e08744cf84d722c2070c494816b1b7900f6a1d88a9076e10b40038025006200b4143844d10a61e143c1877d043a0aac02b928500d6014436583e705fa00f4346835109ae070a02bc30307a6109c05d81a30386050c1cb4051a50a1b2c01e836b04ca01449a3928b2426140c28f91251da900f6181839701d6015c58e402d881a4d12012c75f05d1001e1e98427287622a41db82ab07de0b7c01d803d13120a1c3fe8407000e009417782fd06a2463c1d387a5219e267c4d28137027604e4456808311d621f4016826704d20c7c47d80ad0386083c2bf87c30f7a161440e81cd01ee1e6a012c8a928760edc4c48287085a102c22682df162e00ec40181c303724b541f8826f004a0d440a780e0804b22a4a1d83b70556463c1d387a5134a21f4012928501b204cc336814d13c5001e1db8989050e0b7c01d86c7000e02bc0428351074e1e9470a93b31c41021637883eb037a17c40df840b05be0edc216844d030a07a4071883700523e6c0b38d6d0392175201ec40b05be00ec36383b7085a113458b83d3084e087442f862311321cf41d789b1136626d4378887d11be00f41d3835105fa07a404285f10bf63a348e082a12635021617e8623076e10b42058899136a237c39e84270b4a06e4722825f04de28e46d18085268627ac18a81c902ce1ad4800403d91d2102c16f803b07a6087439e87ff076e10b4226885f0d8e00f41a883ff0252040417786150f121e7c80683210f7e04dc01681c2825338749358e14820306e44f3825f010a231415787bb044a02b48e08313205500f6205842d076e0bf40f4803d1c2a4c748e040ed84f20d441d390eb05e903862048a3c81bb116c1af40d786fe089c13840cf87f61014978408f8076023c06980d7019e0e2c43c81e6819f035c069803b01ba033c16f848101a5033e070810b01d6033c2408859081a00449f7810d03d634e40e8837f02be0aca070c10b09020b7c16c83b901d6033c00881d106fe03cc113839f1e7233747ac40dd8076034c06b88790901033e08580ce81af0414069c0d306ca034c14382e30075034e047803b01a60b7c01a8879249a0c0c06b82d9077203ac02b803507ae0f4c113898908a60e7c7ac90e31ee5035e01a830310f2103442c83d706a20ff402b82090c2a450441086f10f3e49bc47688d724320b641e940d3806a3132067c05300ae0c02047c17d115200d4047403b819e072c004803b0772051201dc24901da0374018800901a60b5c0b480d3047e004406e8031044e002406b839f0862000417f82610842102416b803b080a1ff401a88071bba443c177824902620994070862d23c1038606b843101ba00c4004840905ae0004069823f0022089c01d87fd05fe1014130839f221e0bbc2108035049204c4132836d0f8a1ab469686650e56014202dc20700b5037608581ca81af072c0a280d705ae09aa06bc0dd01a608fc11780d706da22744d89163028a00ec21287ff04c210141248741118a280c3cf82ef03ca102481940d7828a004406b80e101e600c2070c0d701e208bc01d801305fe1014130803501c21cd448c80c5088e480c4d388d70506033412440e180260bfc069823f03e622ca06ec01305fd035e069823f045e035c109803100260bfc0e288df136a460a06bc85f006a072a069c1cb001209240e7832d028a0b5c13584270076034c2168001006a0bf4204813104ca035c3788051829e184c1a09373116a014428840d7828a102401d824905ae09ac069800105fe098420289ef134e235c13f820706b1034e0a283b7019f0cb40e78248802f024c00b40cb8cae1332064c1cf185d02b636383a70fe9029e0e782ca81370c44047c1cf073501c6308803480af015c1cb80cd0555015e06580c70569014e06480cb012100f6934803d21be1d9c86b403da4d200f43b290d4807b1d8c934402f86f20e22001c43514d5000609a81b7000600041c580e10c1e16b2000c00300020b7409a83c3036e015c0fc82e105a6286c2e686d9007a014c4a486d914360f0c01740538ca602b42b0817f1b723b5201ec5cd0db2268c1e18127024a27a4029851f007a49b441b891f0719000e0db81f905c2000c2e686d880070b7409a8001036e000c4a4838b14360b4c17081f900ae01c41e185cd005f0e2c01783e308fd000e16e82d305c204d40fc8057036e000403883c3011e07f48968ff3000621843899321060a127a047c5cd0135000e375899d0006023a04dc3c30716158423b8a1b02fe1704297408f815a2222038c3c3024e04944f48053133a00f402284d108ed014e265823d00e20e34053859d0a5d00f68ea838b14360f0c085802f007a431484390bf21723dac24a8100805f0e2c069802e807b0e2c50d83c321720f0c23f81e10cd6125c85f4037832a127419c86d0800304d400081fd07160ec409a800103fa0e2c16e82e1036e26040fc82d303b2026c01781cf00c62f3c5ff8c090e1e1cf4600876f0b8e2872000c001026a0b740db81f905c200dc1c580d3013600bc2e685c10db211fc297808f25563c6c29481fa806f0b740db840f00ae07e417080e1225a2984430828d03de3b72017c6c70135000602b82fd081e06dc0fc82e105ba268c00080dd042e05441a4855f0f6a1edc3d7805310c2127c09286be8003) (q (ReplayFast.packedGroup 6 0xda407f4017806a0b6c36c88691f6207248014015801e001c01a809f0726020400a80bd06ee4bc412e807f019e098444f825b1192236c0e2895f0e6a03c48b084210ffa460c041823305de18bc172852109de005a00ac1a5001e001c04f8093077a00d41c98081083a0054775803f03a60dfa01fc227007d005601a83d1074a005413183690de21c0c0f68276807f10f448688cd113e096a007c48102160ee400189af015e015c0d5800f002234541138fbd007e3d0c08781c1009100fe085803f24f202747c740af877202ba046c08d08fd0406295847e81f316f423f40f78a6e11fa076c4a308fd01461d98050805f10d4017400b80161202033c0670c7d03961ed81a081c706a416040db85ce000417540d381a63ebc0898f1a81a7047c92240c1a0820452045c08b08fd02ee33d8020817310141a283410f3e081c409927f04f902d64b181048043043408580210902041402f89630021023e0a0849280e3494c0ec81cf15b501a60dd81930715019e03886110041016e7b3849509e6134c26884c71ed63da47b2805b0d3a0b24047829d08b224d4033806924663d047ac847b0fd615e42c08f710af63dca047c7651ede122c9568f45048a3d6202dcf651ece13cc307850724b63db43b3803b08b21d343a8806700d23d046dc8f58803b00740c0403789b600dc23f402191520084003880d28760ee400889890306231c068808f0ebe1cf410982b1138a2272010c007016a02e40bb943b131200840c1842700b610b401682e880b7002c40680d1011e1cf489b89b511be21fc93d92bf00b603c423f890100bd02e61dc8480816b0a94008943a8167000c12081d101220044130842701e60ab446f89b50166213c42c8183150e00ea059c24100220744001809104c2109c07982ad11be26d447088b111ba08341d381f701660e6c42987fd080a060c4628a8b125222cc1cf812f0f1a1a8439f87e08167000c08592cb002102be00181ea806700cc1744049800626bc003809105660824024844b000a0e9c08e8f91035a3d12024c00301220acc10483fd0022098415282e90ebe26bc00380af07361ff4024842d076e109c002811d269a234445688db01060f2c0aa816b039a18841e24049856608244d782a51a2a035c80e401f803e012414980e5037e02d42d240af901a10344b9808e815b28841c54085a58600d202dc6ff0a621db201ec1cf1801009644f910c802b182c138400b8216043445480038026001c00a86c70022000c0c18769075e14dc29886f108fe0c7402f40038026001c010821b074e00543638025076e0b44205801100b603cc216875f0016213c1cd87a5080233e402f8085007a1cd439c819d000502167d693b31f51000e31784010f4a1ff4213800701e61b1c3af83a70e6a1cec1b9884913e6000c3dd87d1056202b4310898f132222b446d88e922c60734488815502b605742ec83cb0d5211cc3c78083063e1b6485c826702a500960098007002a0344012801080b7004c0e88006807b001c363875f04360e9c00c9291007a431429b8531023a11fc02f8f6b01b604ca01ec6d9276a04cc05c80b3054603047b7811d219100961528013000e1b1c113839f086e060c0058431069a004c00382790c5e4eac225862f109e10c43af805a8043004c003800b04f20ee4168802102ee034411382df007600f40c18431109e18bc9d5802480b70dbc082403d85a2004c0038177004210dc06840218042059c1dc870500de479a010c013000e0b441dc800b0816008401e805100220b7c0b5816300760ac48ff818303d2016c22b8305106e08e40a589eb062e06fc31d403d8026001c16882370772002c205817701a2089c04280af030610c4429803d00760ac4363839f0f8a421c8478fa51bba19943578d2d04da2762057c013000e0b440bb80d1004244dc00a40858026001c16880f302ed00864db88b10026001c16883b900160084008805102aa05ac15880f3084e04aa02dc0070d8e08ec1c28f4b0cbe194c32e849f03061efc39e914c80a30bf421680f88043004c16883b9001608dc0108853002200f4158803b046e26cc47980570d8e014202bc0d1000d0146113839f0f8a421c35689c105de063201ec013000e10c4008800b10a600ec42783b904f218b40688227004b0e7c21d81048043004c00382d10042004c0c18006804305dc0688437002b0b7c01d400b8016004c003400b85be084a003d43b002250ec00582871152001c0698015109e087421b83d6802b00443af83d7086e087421890670029002e00383d7115250ec155800b00420ee41a88011274e0874178918f004a267a010c3d7073e00440108227007a0d44833843108a6471201ec0110ffa4e9c0af821d245e0c0a005c2ab080e182c00383d7115250ec0058853043a114c9d2918306a226c44d9840907720b648b188f307a6204c3cf814f068a0bbc4e0400ba876112ca1d880d10be00ec155800707ae22a4008800b06a2108c1cf82270d8e00f446d88ef004a29d41e787bb0f8a041c157403d880e182c464899f04ae016c4094025844e0e7c4778a6502ae2932005c43100220a9401d84070ffa0f5c17883990f4a463c867899f032204dc09d813911de3d54450826704d2070c8f6862d001610ea003d43b000e0a940084007a87610b445483b70556001c18180250062) (ReplayFast.packedGroup 6 0x433b81cf0b9e2d62023c6fd005a112c22482d700020024023860b0d8e20045198bcb0e6a0524024c3ab14f9011e016800100fa1bf40c487350012112c01dc2e30cee1bac41f803980120b5c0008a7d024a1bac2739321001e3b52017cc7f19162f64a13941e805b268c00440219726002200dd1a10591001600282e30cf6001a008c52f27da0b0a007c8b712e2021c8da4005800a270c010400580220014130802e800b0b8c16c82df004200b4007830b141a006c9f983b70072004401d80f30092001408e811f1d864d1c75c403b884e04343fe860b018e0c3c7a29347013a3e4200dc00f0616008416f93f305be0084008802d001e00e416c82e3061600ec11b807527da408c00d403b821a1e9420080d10842084201cc00f041200be16f810c801f07c410d8011005e10b4068822705be0434221802d00fa0b6401c803b000a22dc00790a08077098408e811704fa3e5c3d44039805e0f741dc840908b900be9a583b9081200b416f801100420b6417190670efa1e143c1810d005e081c01c8047022e02cc01d93211daa502c33c934700b60152023c2df00420044016840907724d2c8338783021a00bc83387830f0a1df41dc802105be0b6417186e9264200ee995851f268e394201cc11d04f644bc12790c6805f00bc05f811d00aa22dc002402f80fa098413e88d111ae45840a7802f0c160b2c950809706e900be130807d0ffa02e417782fd0832233a016c02110f20412010c02105be00bc02982e301d60b6401d802d116e00e475d8ebd022e13e475b817925224b3a01cc2df005a26bc16f80ba805b008401d803905be00bc02982e301d63ae4016885d05b20b8c34f80610cf100b601c82df05c603ac81180048043004499c82df005e00e402982e3115204340c1802104c21ffc10d83fd269a23447aa80d1085a0edc01680b4807300e442e9049007200ec42e82df005e014c17180eb139e02ac0808ebc80772174044808d00c20e2a01cc2df004207aa017c67b00bd009e37f8a14804b227c3fc401d880631c200bc1c505ee0be407a400fa6423d1c68a80368013000401782e300120b6c25e816f093600d41b280cf24061c0c4d389ab11ae220c271825d01ba4862004c02f05c6002401a8001002e049c3718025029e003c2be8065025a0364023803900390096027802e802f00bc1718035002e00e44314017805e0b8c004899b002e291c3c081f4802f00bc171899b113e009c01d8017004a1b047964017805e0b8c03580090c260b6c000877b0f0201544fa915d13b6142c06f80b10d2a17ec34292a312fe1acc41482bd076a005a01dc6130dde44d2013c89f000222dc2398027226a001436b86b31079009e00088b7005e0b8c004889f1336126c013877b0f024cdc01d8ee50cc221c201dc0ed0075009e03c83b5004d00ee99b86d720a61acc1219098805f0024000802f0022015c4cd83b5029e003c01a803b10d20d9424d86fd009a174403681b50e5e3ccc363914b0c9a42b40b68243116e41f2026c03b0dfa1b64026807904321dc41798985083a0a9a03ccf2d0d8203b48869123116e4a7c074406d8ba211ac0b64057805e00444cd8001001200bc00880db053e00d401d88690db2013486e804705fa08c41d680bd25e21bf48a5872f0316046c08184e700ba3bd2017c009006a000415280db0812015c1dc814f097e039436c806d05fa25cc64d938526b60d84145885f0f5e00bc12c8466805f0bf420484570a4a00bc41c8edd0dda1552036c2a501b6002402b83b9029e12fc36c80e5000210240a4803523da01e403d885f0a921714316890f00da0d8409281270132105405483e50f3a161a03dc001001205240a7807b1daa15f4092812725b6105203dc001001205240a788b700fe06cc0bd807b006d01fe0008149029e049409388c3082a1b8c9c287b727d6273203cc3b90eea17dc02184a880af0a9406d803b0012000403c8057089601fc22781750d8e400c7a380811ff501fe01a807f018600ec223872f0e3101fe1528f470db20cec1c584470e5e42b40e780d680af0a9403c803b006a000403f80931e8e1b6402b846b116e1d14223821e81270004004803b054a036c03c807f08120524289841b054a00ec01a80010126081c05286c7210e0fd458f80d68127106c76a812502e2502c36381c91ff9015e2a480010012036c204814900f200d47a386d90b86015c218862d25f61edc96c86890cb61a0c9d883e5088e45a40928127012901fe152844f02ea106c03f8f471fee020606b8227039e0cfa03fc175089e106c3638ffc80f3002406d8409000207a41d9842d029201fc040807925fa0c948e7803680f3002406d800108120ecc0a4807f010201e40f49321241200da040c0db00120ecc01a838f10be18b43e9818480ff0bf445b846109e9015e00882e3006a000403f809b00fa015a03fc0a7066d01f620384050121015e01d873d006a030c2238d950311011e1d68164808b1ddc932403f974600c2009c1bf037a19b2007c013008e003a009c013001e06c40d5904100ae011401f40578362003c82081ab1db100fe306807c802f0ef421c832b066a0fc2009c00f036219da007c00f076e004ca1d4015819625fa009c00f076a0022007c00f000e004c1dc80088027003c0038013077a003c00380150132027c0d2889f002e)))) (q (q (ReplayFast.packedGroup 6 0x199c87f400981ee04040624001800200d400b800f03b200f2000c02500120004306867d001e073c00b8c0900020b6c00b80090c1a19f40318055008d000600b8009004e03f400781d9001e073c0008027002e02f403e800f0b6e00246048091014218a437e8023082e109c5e7871517fe1b1c1d88b91134a269c43e887f02221fe2011c027002e02f4000809101421bf403e800f02b218840118bcf0e2a2ffc3038b91133e269c456887f039a285407880328047009c00b80bd0002024405086fd001218a403e802311a2267c90c8b91017e2ffc02e81470091008e00486fd000201f400781590c42009c2db8017115a24f40e680f12506008c4d3881517221764114822a8047235c43f9219142a02fc115802323a9009e0078159004e073c0074027802e003c012803b030e16dc000800918120244a0f89b3136a26dc8d5887f1162163c545847901e2189c4ce9283004e2ffa012c1d9001d008e530804514f9003e004804f0b9e005c012800116b6002401c860f00460b6c01786c70c4e139c38a912d0206003c01588610a424a1c02987590eaa1bc403391f316e60f0c09e804c8047005c011802b001200e495380da8047005c000802516b62da41308427009e16bc00480391056188c31384e700aa44b4017886122e603c45a480e3005a05840d4852108062e8c5c28e9d0ace008c0d387bf00822dcc11183131ba9009602c82db005e015c20e804f0b5e00041d686c70ff2266444180250879016600b803900aa036a02bc03900ae015401740578ebe005c02b81d30f76013c0048b430b8229bc373802a80af0a9406d405589ce0024313912d0f061df453081230a41014e00480390d8e28cc39a8fe8809f002433b8038809b0e9c10a40418f7e476c7cc87f2807300241c585cf007100ee4c080088073191c004403591360022019c001002e075403e8009128e30240c4873506ae067a012c3f907ee024200dc0050db1003638286dd08ad000e00180092875002e07c80248007000c01a8007000a002c1a582790065000e00181d70031000e1948005000602440048007001a0ba200cc009000d004600b88a9071644b442a802b002e0e2c33b85af10b6217448a82b1005e189c307801103a2182c3f687bf283e2b044d889b3250610248b1887d174627bc3fc86f10726069c8f983e71bf500461c586770b5e216c42e8915056200bc3138abd00221bac941873501ee2e8c3b74011a83e26cc8d5885d002211e42c7858913fe1fb45a2928312a21c12008c0171cca0e2c3078627242e214401c801905ae004453091d50b5a062c932855300b246440208366803300e41c5860f0b56189c42880170c1e0044530801b03521bac00c83248073189c1c5860f242e005c399803914be1eb403992868073183c90b86270e8e488c0d3402f83c6005c551402d8c4e183c94381a9098647ca015ca8f002e215a010cf0b247a3c5a00ed101222e035478f40178042013401c801d00761bf4202802f04c20b8c0428001005a1cbc3fe82d700122004027844b00a613dc4998b1f1542328c4cf82070416083421388db24c2020c39c873b002e32d40f4802b04a204944f44053807200743638021009a00ec37e802d005e0ebc60f404f8d8e452c4e786d8809b00e400e803b0dfa10140048b91134e21fc544403b80020244016803a807300b401c803b8012189c0e780ac8073021400e8001007600e404886ff183900ee004803b134500e60178a3b003900b6004860f005a2154225808505c60b5c000804d003600e2026c009005a215422582e305ae0004091812709ce29f44ce800f24d60a3a01dc0850012215461940398076002200ec01d05c600e4042804d01920e2a026d01b001100761718039018a00bc004804d04c21c0c90189a711ae00740278b931861013e171804d0072031401782610e06480c4d388d7003a0024214814302410136017800105c60024016885518be10a401c860d1136315c023d2170b9a173c44f80a3071500e6004901b009a011c225800910b61b6c30782e305ae000431384e7009e2e9454f81090db201ac01c89ad0a6a006a027c04d039e00241718120809b011c225800910b6112436d860f005e0b8c000921709ce013c5b182610099013e00486db05c6013c0e78c30809f0024313802f084e00241d88a9d2506227a026cbb116c62d4c5d784270ffe1efc26b89290806182c0f289b1088223143cf83cd1afe0bbc6cd4047a25a0022017c2d7001200b442d82e3008e32240008c3b080a2154645889b18fe10ac0a180c517b2182c645889b18fe1efc017892908821bc44d8879f114e03040e785cf16d9011e16b8009005a216c023860d009a40445b7404d801200b442d885505ae011c646842b0eb6226c6404047801200b442a82d7008e2f7402681cf16e10136004802d008e40f4004885505ae000461e840517ba1bf4225804d18f5011e01682e300120b5c000807d008e05cc2158a370e6a013c5e980912406050c4d38bd510fe014a027c2d705c600040b9800913de267c4d3916110fe507c0278c35186e014e3f88a14809f0b5c171800102e627bc4cf916112521eec8c1941f0896110c0268c6518ea20040e78c610ec20e2a026c9ef135222044d3887f0c1600240668a15039e071c1c581370ba6027c03440478002011c048800905ae) (q (ReplayFast.packedGroup 4 0xe00c81d10005002e1d8800b1061001e50e8009006100160078b0303fe2c4c56f8007000a2cb463980fa800b188c56f8013165600145858f8d1362458c3a0879f001e2c0c0ff8b1315be001c0e7838b0772053c2e7800d0ae500160078b0303fe00145894013801e2c0c0ff8b1301de001a007c201001e0e2c0e78ade801f001c30685cf02322b7c596800f0386135c4a08b2a801f226c003400b936621f4005400d800e003430685cd0ac2154c2af804a801b191c0034005800e226c17e83b3081200340128004801b006c1d98007071e00342e68068801b0ecc20484f505fa010c9c28795037a004c8e7886d0e090016003838f0036007c1d9840909ea005c002803110b60bf40068029052a1e545d1800f1b0a38d46a784ff25e9006e003838f10b6001417e83b30812008c00d800d004a009c014c72f1226003a013c00d003601ac002803105fa10b41d984091746009c1f881b91b46158c09f929d16ea01bc38240279c9a38d491e8e60804b0ccca00400d92a20032011c0070c1a2104003401f800a07a200bc855000a0bf421683b30812039c07593d519da007c014831705a249440708343016e16940f480511c8a15ac2f385ef00d60dc426d932108ae168406584ba801f003c00b911f247a44ba00bc47d25fe4452007d10721ea) (ReplayFast.packedGroup 3 0x6400080ab0db2000c1c580050042227c78d40218db2022c01f80208007000400680310006023401f40038062154c2b08001001a01ac36c8019000e000c6c28025031e0042018c5530002003403586d9003202ac0188d19000500c6006889e805f006400080248043063c7eb401d803a008436080ed21ed00b60098024805301dc047401b802e006a013c7bf0055009603887c880072a5c00140239346000a00fc5ab0005006e90b80028033173c00140178c1a000a009c85d0005003e00780131e3e11f4795401385aa1b04899400fa2163c2c1669100801b17340014009a51a000a003c5c10005001600480070009))) (q (ReplayFast.packedGroup 2 0x2e00280010032001c00685af0386002c008802b15860eb48ee889f280d002e0028021000e00040e1861f001a10ac005402180020082002c0190002001c00281c3004e0004002800703861efc010c1cf15d100160008019000e00140ee81d7002100163df801903ae00aa001c00100460064016800d0ac2) (q (ReplayFast.packedGroup 1 0xbc008800d0116001400180010156005c44f806b002a002468c800f01a61aec01440098db2004c00440158006006400680010156001c01b80150039) (ReplayFast.packedGroup 0 0x36000400b801f005d00060058019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37894 : (runProg 6 (evenMask 217) (s37894,get4 s37894 0) p37894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3124 29) 45),Z7384,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4138 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5142 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R Z6447 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z141,Z3337,(R Z7566 u64 64),Z141⟩,⟨(R Z1118 u24 24),Z4556,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6646,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3594,(R Z7746 u104 104),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z4828,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨Z2752,(R Z6838 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,⟨Z1403,Z5002,Z1403,Z1403⟩,⟨Z2197,Z6190,Z2197,Z2197⟩,⟨(R u88 Z2879 88),(R Z7026 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3205,Z7513,(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R Z4172 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5178 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6522,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3422,(R (R Z7611 u64 64) u104 104),(R Z188 u84 84)⟩,⟨Z1140,Z4617,Z1140,Z1140⟩,⟨Z1824,Z5620,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z6678,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3644,Z7785,Z380⟩,⟨Z1330,Z4866,Z1330,Z1330⟩,⟨(R (R u103 Z2027 103) u104 104),Z6014,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2777,(R (R Z6862 u64 64) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z594,Z3874,Z594,Z594⟩,⟨(R u20 Z1424 20),Z5028,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨(R u60 Z2947 60),Z7093,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3258,Z7529,(R u65 Z63 65)⟩,⟨(R u20 Z991 20),Z4354,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1639,Z5438,Z1639,Z1639⟩,⟨(R Z2484 u80 80),Z6564,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z250,Z3500,Z7700,Z250⟩,⟨(R u88 Z1181 88),Z4738,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1842,Z5701,Z1842,Z1842⟩,⟨Z2626,(R Z6730 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z483 u42 42),Z3719,Z7825,(R Z483 u42 42)⟩,⟨Z1354,(R Z4906 u78 78),Z1354,Z1354⟩,⟨(R Z2054 u39 39),Z6059,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2808 u39 39),Z6921,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z682 16),(R Z3979 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5096 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u106 Z2269 106),(R Z6372 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3006 60),Z7205,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3312 u124 124),(R (R Z7545 u64 64) u104 104),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4492,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1733 u42 42),Z5512,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2513 113),(R Z6606 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3542,Z7724,Z289⟩,⟨(R u88 Z1243 88),(R Z4762 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z1870 u104 104),Z5784,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2705,Z6802,Z2705,Z2705⟩⟩,⟨⟨Z536,Z3765,Z536,Z536⟩,⟨Z1382,Z4961,Z1382,Z1382⟩,⟨(R u106 Z2177 106),Z6114,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2841,(R Z6970 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4050 u78 78),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1491 93),(R Z5116 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6408,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3055 60),Z7309,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u109 (R u93 Z3150 93) 109),(R Z7394 u64 64),(R u1 Z15 1)⟩,⟨(R u20 Z894 20),(R Z4146 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1527 93),(R Z5147 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6498,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u20 Z158 20),Z3353,Z7583,(R u20 Z158 20)⟩,⟨(R u88 Z1122 88),Z4571,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z1798 103),Z5582,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3615,Z7756,(R Z347 u79 79)⟩,⟨Z1304,Z4839,Z1304,Z1304⟩,⟨Z1968,Z5988,Z1968,Z1968⟩,⟨Z2762,Z6842,Z2762,Z2762⟩⟩,⟨⟨(R u16 Z572 16),Z3847,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1408,Z5008,Z1408,Z1408⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨Z2893,(R Z7036 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z7517,(R u65 Z34 65)⟩,⟨(R u20 Z943 20),(R Z4182 u78 78),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 Z1568 29),(R Z5183 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6534,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3455,(R Z7622 u64 64),(R Z192 u84 84)⟩,⟨Z1164,Z4694,Z1164,Z1164⟩,⟨Z1828,Z5646,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R Z6688 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3651,(R Z7798 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1336,Z4872,Z1336,Z1336⟩,⟨Z2042,Z6022,Z2042,Z2042⟩,⟨Z2781,Z6870,Z2781,Z2781⟩⟩,⟨⟨Z601,Z3878,Z601,Z601⟩,⟨(R u60 Z1429 60),Z5047,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2239,(R Z6292 u64 64),Z2239,Z2239⟩,⟨(R Z2971 u42 42),Z7122,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,Z7533,(R u65 Z67 65)⟩,⟨(R u20 Z998 20),Z4374,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u88 Z1647 88),Z5464,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2490 49),Z6574,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3508,(R Z7708 u104 104),Z262⟩,⟨Z1186,Z4745,Z1186,Z1186⟩,⟨Z1852,Z5723,Z1852,Z1852⟩,⟨(R u20 Z2647 20),Z6743,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u106 Z495 106),Z3729,Z7835,(R u106 Z495 106)⟩,⟨Z1358,(R Z4910 u78 78),Z1358,Z1358⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6068,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2816 103),Z6950,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z3998,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1470 29),(R Z5101 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2275,Z6380,Z2275,Z2275⟩,⟨Z3025,Z7209,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3316 u124 124),Z7550,(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),Z4515,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1737 u42 42),Z5527,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2517 113),(R Z6616 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z296,Z3564,Z7730,Z296⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z4767 u78 78),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R u109 Z1905 109),Z5810,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z6810 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z547,Z3774,Z547,Z547⟩,⟨Z1388,Z4968,Z1388,Z1388⟩,⟨(R u106 Z2181 106),Z6132,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2861 u64 64),Z6985,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z792 16),Z4079,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1495 93),(R Z5123 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R Z6420 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3062 60),Z7313,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3180 u64 64),(R Z7493 u104 104),(R u65 Z21 65)⟩,⟨Z900,(R Z4151 u78 78),Z900,Z900⟩,⟨(R u93 Z1533 93),(R Z5153 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6506,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z163,Z3375,(R Z7587 u64 64),Z163⟩,⟨(R u88 Z1132 88),Z4584,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z1810 103),Z5593,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),Z6662,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3620,(R Z7769 u104 104),Z357⟩,⟨Z1311,Z4845,Z1311,Z1311⟩,⟨Z1975,(R Z5998 u104 104),Z1975,Z1975⟩,⟨Z2769,Z6849,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z577 16),Z3859,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,Z5016,Z1412,Z1412⟩,⟨Z2215,Z6239,Z2215,Z2215⟩,⟨(R u113 Z2921 113),Z7084,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3234 u64 64),(R Z7521 u64 64),(R u1 Z38 1)⟩,⟨Z979,(R Z4187 u78 78),Z979,Z979⟩,⟨(R u93 Z1583 93),(R Z5189 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6542,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3465,(R Z7631 u64 64),(R u1 Z206 1)⟩,⟨(R Z1171 u24 24),Z4704,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1832,Z5668,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z6708 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R Z7805 u104 104),(R u65 Z434 65)⟩,⟨Z1344,Z4890,Z1344,Z1344⟩,⟨Z2046,Z6032,Z2046,Z2046⟩,⟨Z2785,Z6876,Z2785,Z2785⟩⟩,⟨⟨Z611,Z3882,Z611,Z611⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5053,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨(R u106 Z2989 106),(R Z7162 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,Z7537,(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z4404,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6582,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z269,Z3527,Z7715,Z269⟩,⟨(R u88 Z1229 88),Z4750,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1859,Z5746,Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z6768,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z3739,(R Z7842 u64 64),(R u106 Z505 106)⟩,⟨Z1368,(R Z4916 u78 78),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6080,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2823 103),Z6954,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4016,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5105 u78 78),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u106 Z2283 106),Z6388,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3043,Z7242,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7554,(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4535,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z1753 106),Z5546,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2522,(R (R Z6628 u64 64) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3574,Z7734,Z300⟩,⟨(R u29 Z1255 29),Z4808,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1917 109),Z5865,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z559 u79 79),Z3818,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1392,Z4978,Z1392,Z1392⟩,⟨(R u106 Z2185 106),Z6150,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6989,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4103,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1499 93),(R Z5128 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6428,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3072 60),Z7317,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,Z7498,(R u65 Z25 65)⟩,⟨Z927,(R Z4156 u78 78),Z927,Z927⟩,⟨(R u29 Z1554 29),(R Z5160 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6514,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z178,Z3385,(R Z7604 u64 64),Z178⟩,⟨(R u88 Z1136 88),Z4606,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨Z2575,(R Z6670 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z364 16),Z3637,(R (R Z7775 u64 64) u104 104),(R u16 Z364 16)⟩,⟨Z1323,Z4855,Z1323,Z1323⟩,⟨(R u103 Z2022 103),Z6006,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2773,(R Z6855 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z583 16),Z3864,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1417 60),Z5023,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2222,Z6258,Z2222,Z2222⟩,⟨(R u113 Z2934 113),Z7088,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3243,Z7525,(R u1 Z42 1)⟩,⟨(R Z984 u84 84),Z4334,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1604 u79 79),Z5426,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2456 u64 64),Z6550,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,Z7691,(R u65 Z232 65)⟩,⟨(R u88 Z1177 88),Z4714,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1836,Z5694,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6717,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z3691,(R (R Z7811 u64 64) u104 104),Z465⟩,⟨Z1348,Z4896,Z1348,Z1348⟩,⟨Z2050,Z6047,Z2050,Z2050⟩,⟨Z2791,Z6890,Z2791,Z2791⟩⟩,⟨⟨(R Z616 u80 80),Z3886,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1451,(R Z5090 u78 78),Z1451,Z1451⟩,⟨(R u60 Z2259 60),Z6366,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2994 u124 124),Z7174,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3305,(R Z7541 u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z1013 20),Z4451,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3533,Z7720,Z277⟩,⟨(R u88 Z1236 88),(R Z4756 u78 78),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z1866 u104 104),Z5774,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6798 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z519 15),Z3760,(R Z7848 u64 64),(R u15 Z519 15)⟩,⟨Z1375,Z4952,Z1375,Z1375⟩,⟨(R u106 Z2171 106),Z6096,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2832 103),Z6960,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4032,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1487 93),(R Z5111 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R Z6399 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u124 124),Z7285,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,Z7558,(R u65 Z128 65)⟩,⟨Z1095,Z4550,Z1095,Z1095⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6636,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3579,(R Z7740 u64 64),(R Z323 u39 39)⟩,⟨(R u29 Z1267 29),Z4820,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨Z2747,Z6832,Z2747,Z2747⟩⟩,⟨⟨(R Z563 u79 79),Z3826,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1396,Z4987,Z1396,Z1396⟩,⟨Z2189,(R Z6166 u64 64),Z2189,Z2189⟩,⟨Z2871,Z7003,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4130 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5134 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z6436,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7326,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3125 29) 45),(R Z7387 u64 64),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4139 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5143 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R Z6448 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u20 Z147 20),Z3339,Z7578,(R u20 Z147 20)⟩,⟨(R Z1119 u24 24),Z4566,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1791 u39 39),Z5577,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),Z6648,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3596,(R (R Z7747 u64 64) u104 104),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),Z4829,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5978,Z1956,Z1956⟩,⟨Z2754,Z6839,Z2754,Z2754⟩⟩,⟨⟨Z569,Z3831,Z569,Z569⟩,⟨Z1404,Z5003,Z1404,Z1404⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u88 Z2881 88),Z7029,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3206,(R Z7514 u104 104),(R u65 Z30 65)⟩,⟨Z934,(R Z4174 u78 78),Z934,Z934⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5179 u78 78),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6524,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨Z189,Z3427,Z7612,Z189⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨Z1825,Z5624,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6680,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3645,(R Z7786 u64 64),(R u88 Z382 88)⟩,⟨Z1331,Z4867,Z1331,Z1331⟩,⟨(R (R u103 Z2028 103) u104 104),Z6016,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2778,Z6863,Z2778,Z2778⟩⟩,⟨⟨Z595,Z3875,Z595,Z595⟩,⟨(R u60 Z1426 60),Z5042,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨(R u60 Z2950 60),(R Z7094 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3259,(R Z7530 u64 64),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z4356,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u88 Z1641 88),Z5441,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6568 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z256,Z3501,(R Z7705 u104 104),Z256⟩,⟨(R u88 Z1182 88),Z4740,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1846,Z5711,Z1846,Z1846⟩,⟨Z2628,Z6734,Z2628,Z2628⟩⟩,⟨⟨(R Z485 u42 42),Z3722,(R Z7826 u64 64),(R Z485 u42 42)⟩,⟨Z1355,(R Z4907 u78 78),Z1355,Z1355⟩,⟨(R Z2055 u39 39),Z6060,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2810 u39 39),Z6946,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z686 16),(R Z3980 u78 78),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5097 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u106 Z2270 106),Z6374,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3007 60),Z7206,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3313 u124 124),Z7546,(R u1 Z101 1)⟩,⟨(R u29 Z1050 29),Z4495,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1734 u42 42),Z5516,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2514 113),(R Z6608 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3559,Z7725,Z292⟩,⟨(R u88 Z1247 88),(R Z4763 u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6803,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z3767,Z541,Z541⟩,⟨Z1383,Z4962,Z1383,Z1383⟩,⟨(R u106 Z2178 106),Z6118,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2843,Z6982,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z788 16),(R Z4051 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1492 93),(R Z5117 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6412,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3056 60),Z7310,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3151 93) 109),Z7490,(R u1 Z18 1)⟩,⟨(R u20 Z895 20),(R Z4147 u78 78),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1528 93),(R Z5148 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6500,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z159,Z3359,Z7584,Z159⟩,⟨(R u88 Z1124 88),Z4572,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1799,Z5583,Z1799,Z1799⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z3616,Z7757,Z353⟩,⟨Z1307,Z4840,Z1307,Z1307⟩,⟨(R Z1971 u104 104),Z5990,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2763,Z6846,Z2763,Z2763⟩⟩,⟨⟨Z573,Z3854,Z573,Z573⟩,⟨Z1409,Z5010,Z1409,Z1409⟩,⟨Z2211,Z6216,Z2211,Z2211⟩,⟨(R u49 Z2895 49),Z7039,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7518,Z35⟩,⟨(R u20 Z944 20),(R Z4183 u78 78),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5185 u78 78),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3456,Z7625,(R Z193 u84 84)⟩,⟨Z1167,Z4695,Z1167,Z1167⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z6690,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3652,(R Z7801 u104 104),Z406⟩,⟨Z1337,Z4874,Z1337,Z1337⟩,⟨Z2043,Z6024,Z2043,Z2043⟩,⟨Z2782,Z6872,Z2782,Z2782⟩⟩,⟨⟨Z605,Z3879,Z605,Z605⟩,⟨(R u20 Z1430 20),Z5049,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2240,Z6350,Z2240,Z2240⟩,⟨(R u106 Z2978 106),Z7124,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3292,Z7534,(R u65 Z68 65)⟩,⟨(R u20 Z999 20),Z4378,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u88 Z1650 88),Z5468,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2491 49),Z6576,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3510,(R Z7710 u104 104),Z263⟩,⟨Z1190,Z4746,Z1190,Z1190⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6753,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z499,Z3733,(R Z7836 u64 64),Z499⟩,⟨Z1359,(R Z4911 u78 78),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6070 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2818,(R Z6951 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4002,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u29 Z1473 29),(R Z5102 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2277,Z6382,Z2277,Z2277⟩,⟨Z3037,Z7216,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R Z7551 u64 64),(R u65 Z115 65)⟩,⟨Z1065,Z4518,Z1065,Z1065⟩,⟨(R u106 Z1749 106),Z5537,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2518 113),(R Z6620 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3566,(R Z7731 u64 64),(R Z297 u78 78)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z4803,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨(R u109 Z1906 109),Z5853,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6811,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z3801,Z548,Z548⟩,⟨Z1389,Z4974,Z1389,Z1389⟩,⟨(R u106 Z2182 106),(R Z6140 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6986,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4080,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1496 93),(R Z5125 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6422,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3066 60),Z7314,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3181 u64 64),Z7494,(R u65 Z22 65)⟩,⟨Z901,(R Z4152 u78 78),Z901,Z901⟩,⟨(R u93 Z1535 93),(R Z5155 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6508,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z172,Z3376,(R Z7589 u104 104),Z172⟩,⟨(R u88 Z1133 88),Z4599,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1815,Z5594,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3632,(R Z7770 u104 104),(R u16 Z358 16)⟩,⟨Z1316,Z4850,Z1316,Z1316⟩,⟨(R Z1976 u104 104),(R Z6000 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2770,Z6850,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z578 16),Z3860,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1413,Z5017,Z1413,Z1413⟩,⟨Z2217,Z6242,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3235 u64 64),Z7522,(R u1 Z39 1)⟩,⟨Z980,(R Z4188 u78 78),Z980,Z980⟩,⟨(R u93 Z1590 93),(R Z5192 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2448 16),Z6544,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3467,(R Z7632 u64 64),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z4706,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1833,Z5675,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6710 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3677,(R Z7806 u104 104),(R u65 Z446 65)⟩,⟨Z1345,Z4892,Z1345,Z1345⟩,⟨Z2047,Z6036,Z2047,Z2047⟩,⟨Z2786,(R Z6877 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z612 u80 80),Z3883,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1440,Z5056,Z1440,Z1440⟩,⟨(R u60 Z2248 60),Z6359,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2990,Z7165,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z87,Z3299,(R Z7538 u64 64),Z87⟩,⟨(R u20 Z1009 20),Z4418,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5479,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6584,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z3528,Z7716,Z270⟩,⟨(R u88 Z1230 88),(R Z4753 u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1860,Z5756,Z1860,Z1860⟩,⟨(R (R Z2676 u84 84) u124 124),Z6774,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z3741,Z7844,(R Z506 u78 78)⟩,⟨Z1369,(R Z4917 u78 78),Z1369,Z1369⟩,⟨(R u106 Z2164 106),Z6082,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2827 103),Z6955,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4029,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1484 93),(R Z5106 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2286,Z6390,Z2286,Z2286⟩,⟨Z3044,Z7243,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,Z7555,(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z4536,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1755 106),Z5547,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2523 49),Z6630,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3575,Z7735,(R u15 Z308 15)⟩,⟨(R u29 Z1260 29),Z4809,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨Z2737,Z6829,Z2737,Z2737⟩⟩,⟨⟨(R Z560 u79 79),Z3823,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1393,Z4980,Z1393,Z1393⟩,⟨(R u106 Z2186 106),Z6152,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2867,Z6990,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z803 16),Z4104,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1500,(R Z5129 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7318,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,Z7499,(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R Z4167 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),(R Z5161 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z6516,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z180,Z3386,(R Z7606 u104 104),Z180⟩,⟨(R u88 Z1137 88),Z4608,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6672 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3639,Z7776,Z366⟩,⟨Z1327,Z4862,Z1327,Z1327⟩,⟨(R (R u103 Z2024 103) u104 104),Z6008,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2774,(R Z6857 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z584 16),Z3866,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1420 60),Z5024,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3244,Z7526,(R u1 Z44 1)⟩,⟨(R Z985 u84 84),Z4336,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨Z2467,Z6552,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z233 65),Z3493,Z7692,(R u65 Z233 65)⟩,⟨(R u88 Z1178 88),Z4716,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1837,Z5697,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6721,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,Z3696,Z7821,Z476⟩,⟨Z1349,Z4897,Z1349,Z1349⟩,⟨(R Z2051 u39 39),Z6050,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2794,Z6896,Z2794,Z2794⟩⟩,⟨⟨(R Z617 u80 80),Z3931,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1460 u84 84),(R Z5091 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2261 60),Z6368,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z2999,Z7177,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3306,(R Z7542 u104 104),(R u1 Z91 1)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4452,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6600 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3536,Z7721,Z283⟩,⟨(R u88 Z1237 88),(R Z4757 u78 78),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z1867 u104 104),Z5779,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6799,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z525 15),Z3761,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1377,Z4955,Z1377,Z1377⟩,⟨(R u106 Z2172 106),(R Z6098 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2833 103),(R Z6963 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4034,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1488 93),(R Z5113 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R Z6400 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),(R Z7286 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3331,Z7559,(R u65 Z129 65)⟩,⟨Z1114,Z4553,Z1114,Z1114⟩,⟨(R Z1786 u39 39),Z5558,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z6638,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z3589,(R Z7741 u104 104),Z329⟩,⟨Z1278,Z4821,Z1278,Z1278⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨Z2748,Z6833,Z2748,Z2748⟩⟩,⟨⟨(R Z564 u79 79),Z3827,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1400,Z4996,Z1400,Z1400⟩,⟨Z2191,(R Z6168 u64 64),Z2191,Z2191⟩,⟨(R u88 Z2873 88),(R Z7010 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4132 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5136 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6440,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7331 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3141 93) 109),Z7390,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4143 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5144 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u20 Z153 20),Z3351,(R Z7580 u104 104),(R u20 Z153 20)⟩,⟨Z1120,Z4569,Z1120,Z1120⟩,⟨(R u103 Z1796 103),Z5579,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),(R Z6651 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3613,Z7748,(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z4832,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨Z2755,(R Z6840 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u16 Z570 16),Z3832,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1406,Z5006,Z1406,Z1406⟩,⟨Z2199,Z6210,Z2199,Z2199⟩,⟨(R u88 Z2884 88),(R Z7030 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3207,Z7515,(R u65 Z31 65)⟩,⟨Z936,(R Z4175 u78 78),Z936,Z936⟩,⟨(R u29 Z1566 29),(R Z5181 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6528,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3451,Z7618,(R Z190 u84 84)⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨Z1826,Z5643,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6682,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3647,Z7789,(R u88 Z385 88)⟩,⟨Z1333,Z4870,Z1333,Z1333⟩,⟨(R u103 Z2029 103),Z6018,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2779,(R Z6868 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,⟨(R u20 Z1427 20),Z5043,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2237,(R Z6290 u64 64),Z2237,Z2237⟩,⟨(R u60 Z2959 60),Z7096,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,(R Z7531 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z4362,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u88 Z1643 88),Z5449,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z257,Z3505,(R Z7706 u104 104),Z257⟩,⟨(R u88 Z1183 88),Z4741,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R u60 Z2645 60),Z6737,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z488,Z3724,Z7830,Z488⟩,⟨Z1356,(R Z4908 u78 78),Z1356,Z1356⟩,⟨Z2056,Z6062,Z2056,Z2056⟩,⟨(R Z2812 u39 39),Z6948,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u16 Z687 16),Z3990,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u29 Z1468 29),(R Z5098 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2272 106),Z6376,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3009 60),(R Z7207 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3314,Z7547,(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),Z4496,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1735,Z5523,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z6610 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3561,(R Z7726 u64 64),(R Z294 u78 78)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z4764 u78 78),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u45 Z1879 45),Z5807,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),(R Z6805 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z3771,Z542,Z542⟩,⟨Z1384,Z4964,Z1384,Z1384⟩,⟨(R u106 Z2179 106),Z6120,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2846,Z6983,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z789 16),(R Z4052 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1493 93),(R Z5118 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6416,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3060 60),Z7311,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z7491,(R u65 Z19 65)⟩,⟨(R u20 Z896 20),(R Z4148 u78 78),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1530 93),(R Z5151 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6502 u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3372,Z7585,(R u20 Z160 20)⟩,⟨(R u88 Z1125 88),Z4576,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z1808 103),Z5586,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z6658,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3617,(R Z7758 u64 64),Z354⟩,⟨Z1309,Z4843,Z1309,Z1309⟩,⟨(R Z1972 u104 104),Z5992,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2764,(R Z6847 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z574,Z3856,Z574,Z574⟩,⟨Z1410,Z5011,Z1410,Z1410⟩,⟨Z2212,(R Z6232 u64 64),Z2212,Z2212⟩,⟨(R u49 Z2908 49),Z7054,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3232 u64 64),Z7519,(R u1 Z36 1)⟩,⟨(R u20 Z945 20),(R Z4184 u78 78),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u93 Z1580 93),(R Z5186 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),(R Z6538 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z194,Z3460,(R Z7626 u64 64),Z194⟩,⟨(R Z1169 u24 24),Z4696,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1830,Z5659,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6694,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3653,(R (R Z7802 u64 64) u104 104),(R u1 Z408 1)⟩,⟨Z1341,Z4875,Z1341,Z1341⟩,⟨Z2044,(R Z6026 u64 64),Z2044,Z2044⟩,⟨Z2783,(R Z6873 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z606,Z3880,Z606,Z606⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5050,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2241,Z6351,Z2241,Z2241⟩,⟨Z2979,Z7125,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3293,Z7535,(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z4402,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1655 u80 80),Z5469,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6578,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3512,(R (R Z7711 u64 64) u104 104),Z267⟩,⟨Z1193,Z4747,Z1193,Z1193⟩,⟨Z1854,Z5743,Z1854,Z1854⟩,⟨Z2660,Z6757,Z2660,Z2660⟩⟩,⟨⟨(R u106 Z500 106),Z3735,Z7838,(R u106 Z500 106)⟩,⟨Z1360,(R Z4912 u78 78),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6072 u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2819 103),Z6952,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4006,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1474 29),(R Z5103 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2279 106),Z6384,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3038,Z7221,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7552,(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4531,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z5538,Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z6624 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3568,(R Z7732 u64 64),(R Z298 u78 78)⟩,⟨(R u88 (R Z1253 u84 84) 88),Z4804,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5856,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2726 113),Z6812,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z554,Z3813,Z554,Z554⟩,⟨Z1390,Z4975,Z1390,Z1390⟩,⟨(R u106 Z2183 106),Z6146,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6987,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z795 16),Z4099,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1497 93),(R Z5126 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6424,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3067 60),Z7315,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3182 u64 64),Z7495,(R u65 Z23 65)⟩,⟨Z908,(R Z4154 u78 78),Z908,Z908⟩,⟨(R Z1552 u78 78),(R Z5156 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6510,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z174,Z3380,Z7592,Z174⟩,⟨(R u88 Z1134 88),Z4603,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6666,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3633,(R Z7771 u104 104),Z360⟩,⟨Z1321,Z4853,Z1321,Z1321⟩,⟨(R u103 Z2016 103),Z6002,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2771,Z6851,Z2771,Z2771⟩⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,⟨Z1414,Z5019,Z1414,Z1414⟩,⟨Z2219,Z6250,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z7086,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3237,(R Z7523 u104 104),(R u1 Z40 1)⟩,⟨Z982,Z4326,Z982,Z982⟩,⟨(R u93 Z1592 93),Z5422,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2450 16),Z6546,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3471,Z7688,(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z4707,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1834,Z5679,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R Z6712 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3689,(R (R Z7807 u64 64) u104 104),Z455⟩,⟨Z1346,Z4893,Z1346,Z1346⟩,⟨Z2048,Z6038,Z2048,Z2048⟩,⟨Z2787,(R Z6883 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),Z3884,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1442,(R Z5088 u78 78),Z1442,Z1442⟩,⟨(R u60 Z2250 60),Z6360,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u106 Z2991 106),(R Z7166 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨Z88,Z3300,(R Z7539 u104 104),Z88⟩,⟨(R (R u20 Z1010 20) u24 24),Z4426,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6588,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z273,Z3530,Z7718,Z273⟩,⟨(R u88 Z1231 88),(R Z4754 u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1864,Z5757,Z1864,Z1864⟩,⟨(R Z2677 u84 84),Z6793,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z512,Z3756,Z7846,Z512⟩,⟨Z1370,(R Z4919 u78 78),Z1370,Z1370⟩,⟨(R u106 Z2165 106),Z6084,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2829 103),Z6957,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4030,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1485 93),(R Z5109 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u124 124),Z6394,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3046 u124 124),(R Z7247 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R Z7556 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z4538,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z1756 106),Z5553,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2524 49),Z6632,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3577,Z7736,(R u15 Z314 15)⟩,⟨(R u29 Z1261 29),Z4811,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨Z2738,Z6830,Z2738,Z2738⟩⟩,⟨⟨(R Z561 u79 79),Z3824,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1394,Z4985,Z1394,Z1394⟩,⟨(R u106 Z2187 106),Z6154,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2868,(R Z6991 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z830,Z4118,Z830,Z830⟩,⟨(R u29 Z1501 29),(R Z5132 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6432,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7319 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3200,(R Z7500 u64 64),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),(R Z4170 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5163 u78 78),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6518,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z182,Z3413,(R Z7607 u104 104),Z182⟩,⟨Z1138,Z4614,Z1138,Z1138⟩,⟨Z1822,Z5612,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6674,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3641,(R Z7781 u64 64),(R u16 Z368 16)⟩,⟨Z1328,Z4863,Z1328,Z1328⟩,⟨(R (R u103 Z2025 103) u104 104),Z6010,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2775,(R Z6858 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z585,Z3868,Z585,Z585⟩,⟨(R u20 Z1421 20),Z5025,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨Z2942,Z7090,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3245,Z7527,(R u1 Z45 1)⟩,⟨(R Z986 u84 84),Z4351,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5430,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2473,Z6556,Z2473,Z2473⟩⟩,⟨⟨Z244,Z3495,(R Z7697 u104 104),Z244⟩,⟨(R u88 Z1179 88),(R Z4733 u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1838,Z5698,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z6723 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z480,Z3716,(R Z7822 u64 64),Z480⟩,⟨Z1350,Z4899,Z1350,Z1350⟩,⟨(R Z2052 u39 39),Z6052,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2796,Z6903,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3974,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5092 u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2262 60),(R Z6370 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3002 60),Z7202,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,(R Z7543 u104 104),(R u1 Z92 1)⟩,⟨(R (R u20 Z1015 20) u24 24),Z4470,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6602 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3538,(R Z7722 u64 64),Z285⟩,⟨(R u88 Z1241 88),(R Z4758 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1868,Z5781,Z1868,Z1868⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z530 15),Z3762,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1380,Z4956,Z1380,Z1380⟩,⟨(R u106 Z2174 106),(R Z6100 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2835,Z6965,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4042,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1489 93),(R Z5114 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2307 45),Z6406,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3050 u124 124),(R Z7289 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,(R Z7560 u64 64),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z4554,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1787 u39 39),Z5572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),Z6640,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3591,(R Z7742 u104 104),(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z4822,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨Z2749,Z6834,Z2749,Z2749⟩⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,⟨Z1401,Z4997,Z1401,Z1401⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨(R u88 Z2875 88),(R Z7011 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4134 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5138 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7347,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3147 93) 109),(R Z7391 u64 64),(R u1 Z12 1)⟩,⟨Z883,(R Z4145 u78 78),Z883,Z883⟩,⟨(R u29 Z1510 29),(R Z5146 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6496,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u20 Z155 20),Z3352,Z7582,(R u20 Z155 20)⟩,⟨(R Z1121 u24 24),Z4570,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1797 103),Z5580,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),(R Z6652 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3614,Z7754,(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z4833,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1967,Z5986,Z1967,Z1967⟩,⟨Z2757,Z6841,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z571 16),Z3833,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1407,Z5007,Z1407,Z1407⟩,⟨Z2209,Z6212,Z2209,Z2209⟩,⟨(R Z2887 u104 104),(R Z7033 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3208,Z7516,(R u65 Z32 65)⟩,⟨(R u20 Z941 20),(R Z4176 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5182 u78 78),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6532 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3452,Z7621,(R Z191 u84 84)⟩,⟨Z1160,Z4693,Z1160,Z1160⟩,⟨Z1827,Z5645,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3649,(R Z7797 u104 104),(R u88 Z391 88)⟩,⟨Z1335,Z4871,Z1335,Z1335⟩,⟨Z2041,Z6020,Z2041,Z2041⟩,⟨Z2780,Z6869,Z2780,Z2780⟩⟩,⟨⟨Z600,Z3877,Z600,Z600⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5045,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2238,(R Z6291 u64 64),Z2238,Z2238⟩,⟨(R u60 Z2961 60),(R Z7106 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,Z7532,(R u65 Z66 65)⟩,⟨(R u20 Z997 20),Z4364,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z261,Z3506,(R Z7707 u104 104),Z261⟩,⟨(R u88 Z1184 88),Z4742,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6742,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u106 Z489 106),Z3725,Z7834,(R u106 Z489 106)⟩,⟨Z1357,(R Z4909 u78 78),Z1357,Z1357⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨Z2815,Z6949,Z2815,Z2815⟩⟩,⟨⟨(R Z696 u13 13),Z3994,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1469 29),(R Z5100 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,Z6378,Z2273,Z2273⟩,⟨Z3018,Z7208,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3315 u124 124),Z7548,(R u1 Z103 1)⟩,⟨(R u29 Z1056 29),Z4510,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1736 u42 42),Z5526,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2516 113),(R Z6612 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3563,(R Z7729 u64 64),(R Z295 u78 78)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z4766 u78 78),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5809,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z6807,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,Z3773,Z546,Z546⟩,⟨Z1385,Z4965,Z1385,Z1385⟩,⟨(R u106 Z2180 106),Z6126,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2852,(R Z6984 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z791 16),Z4078,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1494 93),(R Z5122 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R Z6418 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3061 60),(R Z7312 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3179 u64 64),Z7492,(R u65 Z20 65)⟩,⟨(R u20 Z898 20),(R Z4150 u78 78),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1531 93),(R Z5152 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z6504 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3373,Z7586,(R u20 Z161 20)⟩,⟨Z1128,Z4583,Z1128,Z1128⟩,⟨(R u103 Z1809 103),Z5589,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6660,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3619,Z7761,(R u16 Z355 16)⟩,⟨Z1310,Z4844,Z1310,Z1310⟩,⟨(R Z1974 u104 104),Z5996,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2768,(R Z6848 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z576 16),Z3858,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,Z5015,Z1411,Z1411⟩,⟨Z2214,Z6238,Z2214,Z2214⟩,⟨Z2916,Z7082,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3233 u64 64),Z7520,(R u1 Z37 1)⟩,⟨Z962,(R Z4186 u78 78),Z962,Z962⟩,⟨(R u93 Z1581 93),(R Z5188 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6540 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3463,(R Z7629 u64 64),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),Z4703,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3654,(R Z7803 u104 104),(R u1 Z420 1)⟩,⟨Z1342,Z4889,Z1342,Z1342⟩,⟨Z2045,(R Z6028 u64 64),Z2045,Z2045⟩,⟨Z2784,Z6875,Z2784,Z2784⟩⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,⟨(R u60 Z1432 60),Z5052,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨(R u106 Z2982 106),(R Z7146 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3294,Z7536,(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),Z4403,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z6580,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z268,Z3521,Z7712,Z268⟩,⟨Z1200,Z4749,Z1200,Z1200⟩,⟨Z1858,Z5745,Z1858,Z1858⟩,⟨Z2666,Z6759,Z2666,Z2666⟩⟩,⟨⟨(R u106 Z501 106),Z3737,(R Z7839 u64 64),(R u106 Z501 106)⟩,⟨Z1362,(R Z4915 u78 78),Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2821 103),Z6953,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4012,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1477 29),(R Z5104 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2281 106),Z6386,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3042,Z7241,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,Z7553,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4534,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z1752 106),Z5541,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2521 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3572,(R Z7733 u104 104),(R Z299 u78 78)⟩,⟨Z1254,Z4807,Z1254,Z1254⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5864,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z6813,Z2731,Z2731⟩⟩,⟨⟨Z558,Z3816,Z558,Z558⟩,⟨Z1391,Z4977,Z1391,Z1391⟩,⟨(R u106 Z2184 106),Z6148,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6988,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4102,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1498 93),(R Z5127 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6426,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3068 60),Z7316,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,Z7496,(R u65 Z24 65)⟩,⟨Z926,(R Z4155 u78 78),Z926,Z926⟩,⟨Z1553,(R Z5159 u78 78),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z176,Z3382,(R Z7596 u64 64),Z176⟩,⟨(R u88 Z1135 88),Z4604,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1819,Z5597,Z1819,Z1819⟩,⟨Z2574,Z6668,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z362 16),Z3635,(R Z7774 u104 104),(R u16 Z362 16)⟩,⟨Z1322,Z4854,Z1322,Z1322⟩,⟨(R u103 Z2021 103),Z6004,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2772,Z6854,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z582 16),Z3863,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1415 20),Z5020,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2220,Z6254,Z2220,Z2220⟩,⟨(R u113 Z2933 113),(R Z7087 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3242,Z7524,(R u1 Z41 1)⟩,⟨(R Z983 u84 84),Z4332,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1594 93),Z5425,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2453 16),Z6548,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3472,(R Z7689 u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1175 88),Z4708,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6713,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3690,(R Z7810 u104 104),Z459⟩,⟨Z1347,Z4894,Z1347,Z1347⟩,⟨Z2049,Z6046,Z2049,Z2049⟩,⟨Z2789,Z6887,Z2789,Z2789⟩⟩,⟨⟨(R Z614 u80 80),Z3885,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,(R Z5089 u78 78),Z1445,Z1445⟩,⟨(R u60 Z2252 60),Z6362,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u106 Z2992 106),(R Z7169 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3304,(R Z7540 u104 104),(R u1 Z89 1)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4450,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6592,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3531,Z7719,Z276⟩,⟨(R u88 Z1235 88),(R Z4755 u78 78),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z1865 u104 104),Z5759,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6795,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z3758,(R Z7847 u64 64),(R u15 Z518 15)⟩,⟨Z1374,(R Z4920 u78 78),Z1374,Z1374⟩,⟨(R u106 Z2170 106),Z6088,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u103 Z2830 103),(R Z6958 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4031,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1486 93),(R Z5110 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z6398 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u124 124),(R Z7266 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3327,Z7557,(R u65 Z127 65)⟩,⟨Z1091,Z4546,Z1091,Z1091⟩,⟨Z1761,Z5554,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6634,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3578,Z7739,(R u15 Z317 15)⟩,⟨(R u29 Z1266 29),Z4816,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1935,Z5956,Z1935,Z1935⟩,⟨Z2743,(R Z6831 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z562,Z3825,Z562,Z562⟩,⟨Z1395,Z4986,Z1395,Z1395⟩,⟨(R u106 Z2188 106),Z6156,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u88 Z2870 88),Z6995,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4119,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5133 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7321,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3202,Z7512,(R u65 Z28 65)⟩,⟨(R Z932 u84 84),(R Z4171 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1557 29),(R Z5164 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6520,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z185,Z3417,(R Z7608 u104 104),Z185⟩,⟨Z1139,Z4616,Z1139,Z1139⟩,⟨Z1823,Z5613,Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3642,Z7782,(R u16 Z371 16)⟩,⟨Z1329,Z4864,Z1329,Z1329⟩,⟨(R (R u103 Z2026 103) u104 104),Z6012,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2776,(R Z6861 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z593,Z3873,Z593,Z593⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5027,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨Z2946,Z7092,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3246,Z7528,(R u65 Z62 65)⟩,⟨Z988,Z4352,Z988,Z988⟩,⟨(R u88 Z1637 88),Z5432,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6560,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z247,Z3498,Z7699,Z247⟩,⟨(R u88 Z1180 88),Z4736,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1839,Z5700,Z1839,Z1839⟩,⟨(R u113 Z2617 113),Z6726,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3718,Z7824,(R Z481 u42 42)⟩,⟨Z1353,Z4900,Z1353,Z1353⟩,⟨(R Z2053 u39 39),Z6058,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2802,Z6918,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3978 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5093 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2264 u42 42),(R Z6371 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u60 Z3005 60),Z7204,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3311 u124 124),(R Z7544 u104 104),(R u1 Z99 1)⟩,⟨Z1042,Z4490,Z1042,Z1042⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z6604 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3540,Z7723,Z286⟩,⟨(R u88 Z1242 88),(R Z4759 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z1869 u104 104),Z5782,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3763,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,Z4957,Z1381,Z1381⟩,⟨(R u106 Z2176 106),Z6106,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2840,Z6966,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4046,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1490 93),(R Z5115 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6407,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3054 60),Z7307,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z139,Z3335,(R Z7563 u64 64),Z139⟩,⟨(R Z1117 u24 24),Z4555,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1788 u39 39),Z5573,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),Z6644,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3593,(R Z7743 u104 104),Z332⟩,⟨(R u93 Z1286 93),Z4826,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,Z5966,Z1943,Z1943⟩,⟨Z2750,Z6837,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z566 16),Z3829,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1402,Z4998,Z1402,Z1402⟩,⟨Z2195,Z6182,Z2195,Z2195⟩,⟨Z2877,Z7022,Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4135 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5139 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,(R Z6446 u64 64),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7348,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37894 ok37894)
