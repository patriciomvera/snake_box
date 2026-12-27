import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 98965710602256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 8560027917512914272268) (lf 876645) (lf 876645))) (node (node (lf 1140924423) (lf 3359031) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594852390) (lf 8855446045267516456984) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333745161) (lf 972867689868099620) (lf 57730333745161) (lf 57730333745161)) (node (lf 860233) (lf 1153051256911921172) (lf 860233) (lf 860233))) (node (node (lf 96216999387271) (lf 3441009) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447589) (lf 105565330604086) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 972886381565771846) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 8781623046772594769956) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 13422362691) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 8264961099116549947444) (lf 4362543129) (lf 4362543129)) (node (lf 15101272265) (lf 9076464691784659927048) (lf 15101272265) (lf 15101272265)) (node (lf 7986815033) (lf 8560181070686570725444) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 2617548809) (lf 7379517363785671557136) (lf 2617548809) (lf 2617548809)) (node (lf 1663171) (lf 140754333827084) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 8781478918390379118604) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 3506497) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8781505959233624260750) (lf 1008901980485435420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296258696) (lf 91269867634726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15772246187) (lf 1153049058022850582) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 117661166649416) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564237461) (lf 138005084799056) (lf 14564237461) (lf 14564237461)) (node (lf 141303419363561) (lf 8781478932684030279718) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462613) (lf 17046986878) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 8265060184905422045248) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 8560036922513145774088) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 1062958370958999622) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 774702701744455704) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 828747553519894548) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 6789140487533087719438) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740152582155) (lf 3391821) (lf 24740152582155) (lf 24740152582155)) (node (lf 1466419) (lf 1144037459110920220) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 1130511270958104632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 7969822192339821985828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182836931263069331460) (lf 13087408144) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1071984265065775208) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 1153049059096592422) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 1135012670153392192) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 698139315229851656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 7969885227341442498568) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 140753058463824) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3375401) (lf 4764852231) (lf 4764852231)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (node (lf 57729259987013) (lf 1107970730551590934) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 8781695092272004923406) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 3408225) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 109962840309806) (lf 29140480991253) (lf 29140480991253)) (node (lf 122059348295822) (lf 891820488761327684) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856897071) (lf 7969885242734605287460) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777044238889312262) (lf 123156241842204) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653868811560468630) (lf 8855401020266358947884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1130538762775740532) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 140749837041720) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10625756967207180632080) (lf 7526956208386795044880) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 16980091053) (lf 1062934733338279944) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1153049057083326472) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002353) (lf 1153056760107286632) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 112159850332176) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 1130511268005314572) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 9076536751577721241612) (lf 1892581) (lf 1892581))) (node (node (lf 1677860873) (lf 3522871) (lf 1677860873) (lf 1677860873)) (node (lf 11745452199) (lf 12214255644) (lf 11745452199) (lf 11745452199)) (node (lf 110514274869385) (lf 1062939682415673380) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033582820) (lf 7305649325995941199894) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 123157516910646) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761491) (lf 1062958374113345606) (lf 1761491) (lf 1761491)) (node (lf 62129856946281) (lf 8781695104366632828964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972893719) (lf 14362632278) (lf 5972893719) (lf 5972893719)) (node (lf 106115288719513) (lf 8265060178308352278580) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905540248) (lf 8707538817509052563464) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852466233) (lf 1044942872669454404) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 7046750217) (lf 9298023783451228373008) (lf 7046750217) (lf 7046750217)) (node (lf 11953832472922519257092) (lf 1130494775464869902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852597349) (lf 8560172032700990390284) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609030) (lf 3195205) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953444497) (lf 1008911876090232860) (lf 12953444497) (lf 12953444497)) (node (lf 13758980235) (lf 1044926383417786406) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 7231871364596804927524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258023) (lf 139651399532616) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854691524) (lf 1044953871208480856) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175177961) (lf 882796791798988838) (lf 16175177961) (lf 16175177961))) (node (node (lf 119309428007063) (lf 918828892922937388) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 9298077857433082495048) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 7305739390291907379208) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 8781623065464292442182) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 963853888912588824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 1062934734143586324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 7969732108252646506510) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3244369) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 100067101294636) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 138001057972280) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 9076626836764408348708) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190661) (lf 10939990040) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 7527055302971760164908) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1130538761970434152) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 7305793459875714990136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 963880282359513160) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 1130494775062216712) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1153030365385375752) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 8781695132953935151192) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 9597689991) (lf 9597689991)) (node (lf 12684992653) (lf 9297933715856727310360) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453641) (lf 747687706351681572) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1153003977911222292) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 131953073193006) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 972885282054144068) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541573222) (lf 9002902910864219226148) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 100615582834823) (lf 13087637548) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 9372026947921477763116) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 6051162634893771505672) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 8707908139066776682552) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 9663905808) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1098963530357309448) (lf 4362592303) (lf 4362592303)) (node (lf 6510338129) (lf 1153056753664835592) (lf 6510338129) (lf 6510338129)) (node (lf 141304358904001) (lf 1153056760375722092) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 138548129792016) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559289) (lf 1044920335097200652) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 8707610877302113878028) (lf 1876131) (lf 1876131))) (node (node (lf 79791760533807327459983364) (lf 3473723) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745419407) (lf 14362001436) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906181) (lf 1098968479434702884) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033566408) (lf 8707601875600417259542) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1140973581) (lf 3408249) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 109964048269376) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1130538759688732742) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 9076861023945032040484) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 15033172035) (lf 3825410069) (lf 3825410069)) (node (lf 101717040857240) (lf 8265006136212335362102) (lf 101717040857240) (lf 101717040857240)) (node (lf 778315) (lf 738665111048454152) (lf 778315) (lf 778315)) (node (lf 1693418338862694456) (lf 8560262135479863541828) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 7046897673) (lf 8265060158517142978576) (lf 7046897673) (lf 7046897673)) (node (lf 13758963909) (lf 1044920335231418382) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 140746884251660) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3342661) (lf 2885804043) (lf 2885804043)) (node (lf 16174817453) (lf 918844280247222300) (lf 16174817453) (lf 16174817453)) (node (lf 1679437) (lf 1071947981182058534) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 8560036937906308562980) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 138552156323916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269451923604) (lf 1071975468972752984) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1990771) (lf 1153030367398641702) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 1135001675037114412) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564827) (lf 8855446073854818779212) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 9076626821371245559816) (lf 2056395) (lf 2056395)) (node (lf 141304224653533) (lf 9076861042636729712710) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7231862348606289805445) (lf 3277089) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068316684945203691532) (lf 94568200896536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127008023060679) (lf 747682760361295894) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 9076536752677232869390) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 117659287601196) (lf 16308936883) (lf 16308936883)) (node (lf 990904631520952460) (lf 1130531062167699512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127393965) (lf 7969876235535350530084) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 810731505810817156) (lf 1144003925751349272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 8264952087519248678956) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 1130534364192292972) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 891813886658396216) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362313745) (lf 1080976073842098252) (lf 4362313745) (lf 4362313745)) (node (lf 4094009373) (lf 1130511267736879112) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1107960283043332104) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 1153051261475323992) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 7896017195049270280216) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 1130504672546062372) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 7305649324896429572116) (lf 16577781927) (lf 16577781927))) (node (node (lf 25839664226311) (lf 3309923) (lf 25839664226311) (lf 25839664226311)) (node (lf 93091568025198314593337364) (lf 105565196386356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1062957274601717828) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 1044925280483409956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 819738705199775878) (lf 12080930868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 466999) (lf 8265006131814288850990) (lf 466999) (lf 466999)) (node (lf 5973286937) (lf 1152998479547695112) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280365750) (lf 1153049060304551992) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351717) (lf 900799095143366672) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 140747891343368) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490649) (lf 6051207673089068548108) (lf 141302345490649) (lf 141302345490649)) (lf 141304224555201)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 8855211853688846254096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 1130533258238197772) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 828739302619283468) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 3375425) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040452239) (lf 17046683676) (lf 16040452239) (lf 16040452239)) (node (lf 1044953874296258756) (lf 828753601303609382) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 1153012774138593302) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957263) (lf 3506553) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 131954281152576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400389) (lf 138004279394384) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792527921232) (lf 7231952430489609371686) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5972893705) (lf 16107724912) (lf 5972893705) (lf 5972893705)) (node (lf 499755) (lf 8855401025763917086774) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1153011673687425032) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1153049061109858372) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3326223) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064702472) (lf 8855446040869469945872) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 15369609413) (lf 1130534357884059662) (lf 15369609413) (lf 15369609413)) (node (lf 16443580645) (lf 9076861010750892507148) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3260743) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660588) (lf 1008923970718318620) (lf 131954281660588) (lf 131954281660588)) (node (lf 59928551661581) (lf 140748629696550) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1153012775078117412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 1130538760896692312) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577880275) (lf 8560262118987189125158) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850667656) (lf 963870386754863158) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056371) (lf 9298240000213807661152) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 8560172030501967134728) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 140751984590928) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 105563317338136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 1044920335768289302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 8781478919489890746382) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3490139) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 139649520484396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 1130534360702631992) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368015970476) (lf 9002893903664964468772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832446984211) (lf 98966985670684) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1130538762238869612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 1044936275599687736) (lf 7986896983) (lf 7986896983))) (node (node (lf 6509764625) (lf 83572547584016) (lf 6509764625) (lf 6509764625)) (node (lf 12953559213) (lf 972862740790706184) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1153040260990173192) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106302) (lf 9076861061328427384936) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 8855256894083166552088) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 90165322481691) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161895) (lf 8707691946493453205524) (lf 7584161895) (lf 7584161895))) (node (node (lf 1215997189231337482) (lf 3309935) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843385361) (lf 1130538759554515012) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 1107975676206120996) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386017198214) (lf 12886237248) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 466997) (lf 8855355985369596788782) (lf 466997) (lf 466997)) (node (lf 14564384921) (lf 8707502788712033533960) (lf 14564384921) (lf 14564384921)) (node (lf 7986913385) (lf 1153052358839484472) (lf 7986913385) (lf 7986913385))) (node (node (lf 88255274414894044026257412) (lf 1134986279256293392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 698140415009931276) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 7231862344203410636812) (lf 140752589668572) (lf 140752589668572)) (lf 1157564759124213952))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 100065222246416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 828747552983023628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 8707601870102859120652) (lf 942181) (lf 942181))) (node (node (lf 4899020807) (lf 3408183) (lf 4899020807) (lf 4899020807)) (node (lf 11142328842320922066958) (lf 11543085084) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 99135754527527676485877828) (lf 972867687720615972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 6125057705276382412822) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755344) (lf 1130522267014070342) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114718383) (lf 9076770951952484466724) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945346069) (lf 13691543628) (lf 48929945346069) (lf 48929945346069)) (node (lf 466969) (lf 8265006135112823734324) (lf 466969) (lf 466969)) (node (lf 15101272217) (lf 1153002877594271752) (lf 15101272217) (lf 15101272217)) (node (lf 7986683961) (lf 9076689904751377694788) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1335443) (lf 3260681) (lf 1335443) (lf 1335443)) (node (lf 7046750245) (lf 7527136352371890192400) (lf 7046750245) (lf 7046750245)) (node (lf 1728707) (lf 698140415144149006) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 9002839847275296391180) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953444525) (lf 900818886352863260) (lf 12953444525) (lf 12953444525)) (node (lf 1044953874296242312) (lf 137999850012710) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 9076861016248450646038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 123158724870216) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449493) (lf 138005219033168) (lf 16443449493) (lf 16443449493)) (node (lf 16175194345) (lf 9002839861568947552294) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307280507029) (lf 17046683715) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564861) (lf 9298167925027583557696) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 8707610875103090622472) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 1107994367903793222) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 783709901133414424) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 972862741596012564) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 7231862345302922264590) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3490125) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 1144046255204073500) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 891813891691561016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 8560118002699601379364) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190675) (lf 900827137522073616) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 138554572243056) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1130534363923857512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 9076861025044543668262) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946329101) (lf 918844280247222307) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 698140414741495816) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 8560181037701221892104) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 1108015258624950352) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3408169) (lf 2617434119) (lf 2617434119)) (node (lf 12684992677) (lf 131951596797976) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 140747891458070) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 9076861011850404134926) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 3440993) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412517) (lf 112161863598126) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 1130512371275055172) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826572574767) (lf 8560181053094384680996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044238822162438) (lf 131948912074780) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 8855446056262632734764) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 140754334679156) (lf 53332287348809) (lf 53332287348809)) (node (lf 113039213249465437307715638) (lf 8560262128882793775160) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 303139) (lf 7895891089861657165840) (lf 303139) (lf 303139)) (node (lf 1135012671898681516) (lf 1130533257969762312) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2089183) (lf 9003074032256896827400) (lf 2089183) (lf 2089183)) (node (lf 141304359002337) (lf 9076870070726705397868) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 1106053) (lf 1106053)) (node (lf 3691372583) (lf 117657408552976) (lf 3691372583) (lf 3691372583)) (node (lf 12953559225) (lf 1130512367516958732) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 1153011673955860492) (lf 1925349) (lf 1925349))) (node (node (lf 40133852274697) (lf 3359035) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 12885426204) (lf 11745452175) (lf 11745452175)) (node (lf 128107668906183) (lf 1130533259848810532) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 738672807629848598) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783705509597364358) (lf 3252619) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 131953610063926) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990867) (lf 1130533262130511942) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 9003056033251550101540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 14362001475) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 8855446060660679245876) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1153003977105915912) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 1062957271447371844) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 3825508361) (lf 9371810759746200797200) (lf 3825508361) (lf 3825508361)) (node (lf 97926681079912863791333380) (lf 828747553117241358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 8560181039900245147660) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609028) (lf 3227973) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174817455) (lf 1080969471201902620) (lf 16174817455) (lf 16174817455)) (node (lf 1925323) (lf 1130531060959739942) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 7305658340891777351716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724123619464) (lf 3506557) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638307581975) (lf 117661435084876) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679371776148) (lf 1130531064315183192) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17248952557) (lf 8707745999584586399782) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094446217) (lf 918841537910636588) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 8265105225299742343240) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 828737103596027912) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1153040265150922822) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1008889885857382424) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 1130533258775068692) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041038983332) (lf 8560027918612425900046) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 3342673) (lf 42334217805837) (lf 42334217805837)) (node (lf 7717969971) (lf 105564659515436) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 972878684984377400) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1153022670682914852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268876933) (lf 10201096216) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 8264925065921484406828) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 140753058881640) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662517) (lf 882806687403638840) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946361873) (lf 1080973874818842696) (lf 1946361873) (lf 1946361873)) (node (lf 4094074925) (lf 828747552714588168) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 972852292208951304) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 1153049062452035672) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 8264925054926368129048) (lf 15906349229) (lf 15906349229)) (node (lf 57730333745223) (lf 1130494776941264932) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 6125057704176870785044) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864341) (lf 138550143057966) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1130522266879852612) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 9076689887159191650340) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 11678277678) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 8264952088618760306734) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 7231754255613330292744) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323383) (lf 8781695115361749106744) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 783705503086903312) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 1130537656016338952) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 6051171644292049518604) (lf 6510321745) (lf 6510321745)) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 139647641436176) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231151800) (lf 1130531059214909452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1153012773467504652) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3506491) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040452263) (lf 15033171996) (lf 16040452263) (lf 16040452263)) (node (lf 119310502109321) (lf 1107975678689460260) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 9002749780780306956310) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 3424633) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 112163071557696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352197) (lf 140754334302278) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171752) (lf 1153051257985663012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5972893717) (lf 15033983072) (lf 5972893717) (lf 5972893717)) (node (lf 105565532897432) (lf 8855301946572114755638) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007711) (lf 7969732104954111623176) (lf 1007711) (lf 1007711)) (node (lf 1693418338057388088) (lf 8781623064364780814404) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 1409392645) (lf 1409392645)) (node (lf 1333122668064718884) (lf 8855355968876922372112) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 112713432342661) (lf 1130531059349127182) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 8781623033578455236620) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3162439) (lf 5033287691) (lf 5033287691)) (node (lf 16174653585) (lf 1008916274136809500) (lf 16174653585) (lf 16174653585)) (node (lf 59928820162629) (lf 1130534359494672422) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 8707610890496253411364) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 139651667968076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854576788) (lf 1130534362850115672) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986913395) (lf 1044926379995037734) (lf 7986913395) (lf 7986913395))) (node (node (lf 828746454143238280) (lf 819750800632234030) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 9298167931624653324364) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1153022668803866632) (lf 1663131) (lf 1663131)) (node (lf 141304224653501) (lf 1044953867785797712) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059428) (lf 95667712540696) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 828747553654112278) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1153011674090078222) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3391835) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464460) (lf 1062950677531951160) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 8560172045895129923620) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 1335324) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 9297969755648862617644) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 1099008061853302892) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 8560181064089500958776) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509797393) (lf 1135019267223158860) (lf 6509797393) (lf 6509797393)) (node (lf 8389107757) (lf 1130512367248523272) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 140746615816200) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 1153052360986968152) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 8264952076524132401176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 882795697320525860) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 738671708118220820) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568007182266614972436) (lf 109963242962996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750395921) (lf 1130533261996294212) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 1062939679261327396) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 12080144436) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543157) (lf 8855301942174068244526) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210438467608) (lf 6051171642093026263048) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1144050111280234678) (lf 9003074058645175894072) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3557138469) (lf 918813493921284112) (lf 3557138469) (lf 3557138469)) (node (lf 12953575607) (lf 140754333794312) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 6789077436038792790028) (lf 141302345474265) (lf 141302345474265)) (lf 141303419248833)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 9297933711458680799248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 1130534357749841932) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 7969822179145682452492) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3408193) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218744414351) (lf 918828887084204060) (lf 96218744414351) (lf 96218744414351)) (node (lf 972888033719779464) (lf 1130504672680280102) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 8560117995003019984918) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482329) (lf 129752774836304) (lf 16443482329) (lf 16443482329)) (node (lf 132507192107241) (lf 828753596270444582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155865) (lf 16912769148) (lf 5973155865) (lf 5973155865)) (node (lf 516147) (lf 9371909859828724056118) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 6789149491433807593480) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 9076861041537218084932) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 9298167898639304491024) (lf 1400875) (lf 1400875)) (node (lf 13758931077) (lf 140754333843470) (lf 13758931077) (lf 13758931077)) (node (lf 15638241477) (lf 6051198666989325418510) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 131953073684624) (lf 1080981565829988380) (lf 131953073684624) (lf 131953073684624)) (node (lf 100344827939109294114947140) (lf 140748629434406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 7231952429390097743908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 139652339056726) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 140754334449752) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 8781623047872106397734) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850651272) (lf 963877534855512118) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 698134917183275016) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 9076680864566774104072) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 1062977062656868432) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 109961363914776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 1130531059885998102) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 9002839848374808018958) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 3539291) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 1130537659237564472) (lf 14966907023) (lf 14966907023)) (node (lf 9298226494919463764140) (lf 9076680879959936892964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256632912558071889926) (lf 105564055535644) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 140754334613612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1062950674377605176) (lf 8523800663) (lf 8523800663))) (node (node (lf 6510092313) (lf 6346364587667236257808) (lf 6510092313) (lf 6510092313)) (node (lf 16980123837) (lf 1130522262853320712) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 8707908112678497615880) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 1153051262549065832) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 7379562404179991855128) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333810761) (lf 90170356006948) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 1044916484390387732) (lf 7584161865) (lf 7584161865))) (node (node (lf 1215997189231337478) (lf 3342703) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192721) (lf 140754334285892) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 140748494864420) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 12885450816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639449) (lf 9298167915131978907694) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509769) (lf 6789068426640514777096) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 1153056756886061112) (lf 7986913369) (lf 7986913369))) (node (node (lf 99517413499013) (lf 1143993478645252112) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 738675560435449868) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668568) (lf 7305649320498383061004) (lf 140752589668568) (lf 140752589668568)) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 155659) (lf 3195139) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 105562780467216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 1130504670935449612) (lf 12953575609) (lf 12953575609)) (node (lf 827459) (lf 8781388846397831544844) (lf 827459) (lf 827459))) (node (node (lf 1140924421) (lf 3424567) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594852366) (lf 11677319196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125765) (lf 1044925283906158628) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388489) (lf 6789140491931134230550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 134702859493557) (lf 112162400469046) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078722576) (lf 1044943975603830854) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9372026984762366017710) (lf 1153040262869221412) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910025) (lf 13690830915) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719541) (lf 9298023803242437673012) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564270233) (lf 6789077433839769534472) (lf 14564270233) (lf 14564270233)) (node (lf 7852597337) (lf 1153030369411907652) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 3825524745) (lf 8265006115321614434320) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 738675560569667598) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 9076626823570268815372) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3547567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468561) (lf 1008905279020367900) (lf 11745468561) (lf 11745468561)) (node (lf 1679563) (lf 972868789379727398) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1153051257046138902) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508503) (lf 131954818023496) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443482309) (lf 17181139024) (lf 16443482309) (lf 16443482309)) (node (lf 17248952559) (lf 9076626837863919976486) (lf 17248952559) (lf 17248952559))) (node (node (lf 101715094462601) (lf 17047249022) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 9371954901322555981888) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1153012773199069192) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 140750776565830) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 864774695634042904) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 1044920335634071572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187603) (lf 95669054717996) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 1130512370469748792) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 8707691955289546227748) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268876947) (lf 1008913528579162128) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1130537662458789992) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 1153051258119880742) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 4093878293) (lf 918844286085726280) (lf 4093878293) (lf 4093878293)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 8707754990291166740488) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529118) (lf 140753326932048) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764917767) (lf 3424553) (lf 4764917767) (lf 4764917767)) (node (lf 11611185293) (lf 138548666662936) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852103) (lf 140754333909014) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 6051207677487115059220) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412501) (lf 117659421818926) (lf 64324987412501) (lf 64324987412501)) (node (lf 130856783528078) (lf 107762542051396) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438324271) (lf 8707755005684329529380) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834835) (lf 11544059948) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 9298167914032467279916) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 140754334695542) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 8781623057767711047736) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 8264825971336519286800) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 9076861008551869251592) (lf 1843297) (lf 1843297)) (node (lf 141304359002305) (lf 9076897092324469669996) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 123154966773776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 85221547048972) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 6789149493632830849036) (lf 1990885) (lf 1990885))) (node (node (lf 4899086345) (lf 3391803) (lf 4899086345) (lf 4899086345)) (node (lf 16040452267) (lf 13422362652) (lf 16040452267) (lf 16040452267)) (node (lf 119310502125705) (lf 1071946881670430756) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541542600) (lf 7969732112650693017622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 3309943) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 138550679928886) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728659) (lf 1130534361642156102) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 9076843009546522525732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346057) (lf 14362894422) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 9298167918430513791028) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (node (lf 1693418338862825560) (lf 1107993268392165444) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 1409359877) (lf 1409359877)) (node (lf 7046897701) (lf 8265042144118633463824) (lf 7046897701) (lf 7046897701)) (node (lf 11953940559313576148996) (lf 1130511268139532302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 1044912086343876620) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 16174669969) (lf 1135012667535654940) (lf 16174669969) (lf 16174669969)) (node (lf 1663115) (lf 1062940781927301158) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 747687703466000420) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 123158993305676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854691476) (lf 1062968269717995608) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17248952553) (lf 1153029267886997542) (lf 17248952553) (lf 17248952553))) (node (node (lf 119307280490633) (lf 1080958479508570156) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 8855446071655795523656) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 8560117987306438590472) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 9076843028238220197958) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 1080947480969052184) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 140754333892628) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 8707601871202370748430) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 109962706092076) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1130522266074546232) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 7305793448880598712356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957909) (lf 13087473688) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 8855220876281263800364) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 140754334580840) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 8560172056890246201400) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362313753) (lf 1135017070347386952) (lf 4362313753) (lf 4362313753)) (node (lf 4094074909) (lf 1130504670667014152) (lf 4094074909) (lf 4094074909)) (node (lf 2072797) (lf 1044909887320621064) (lf 2072797) (lf 2072797)) (node (lf 141304358953199) (lf 8781713147352444665944) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208302727) (lf 3440941) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 7084360455804573614104) (lf 15906218125) (lf 15906218125)) (node (lf 48933166964745) (lf 828752501791981604) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 139649654702126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 1044942876092203076) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 1153030367264423972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782161559) (lf 11677491246) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 7896026214343152943150) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 630578719991365640) (lf 6510288969) (lf 6510288969)) (node (lf 140204310192311) (lf 9003056044246666379320) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 819734300642738192) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1107970729612066824) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 8707502790911056789516) (lf 6510288977) (lf 6510288977)) (lf 141304224686305)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 7527046280379342618640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 1062926485121359884) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 7231952416195958210572) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3522875) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819226767) (lf 16107044892) (lf 12819226767) (lf 12819226767)) (node (lf 128106595131529) (lf 140748495478820) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 9076536757075279380502) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973577) (lf 3449251) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 117660629778496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449555) (lf 138003205521488) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662171728) (lf 1153052357497307172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 48929945329673) (lf 16107462768) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532881048) (lf 8265060179407863906358) (lf 105565532881048) (lf 105565532881048)) (node (lf 778267) (lf 8560027915313891016712) (lf 778267) (lf 778267)) (node (lf 1693417238545760312) (lf 9003056050843736145988) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786177097736) (lf 9298077826646756917264) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 15369576645) (lf 1062934733740933134) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 8781695091172493295628) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3211591) (lf 9597722763) (lf 9597722763)) (node (lf 16174817425) (lf 1008918473160097820) (lf 16174817425) (lf 16174817425)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 9002758795676143108132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 123159664394326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1130537661385048152) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1062940778772955174) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 864790095440904244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 9371954907919625748556) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 7305793433487435923464) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224522429) (lf 1071975465952673872) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1006706695) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 98966247473176) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430036103) (lf 882790749182656534) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 6789149494732342476814) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 3440987) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 131952938975276) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 1130533261190987832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 8707745998485074772004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47830433718291) (lf 548892) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 1130537662727225452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 8707755016679445807160) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6510092317) (lf 1135039058432458864) (lf 6510092317) (lf 6510092317)) (node (lf 8389107741) (lf 85221278613512) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 8560262102494514708488) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887615) (lf 1153056759033544792) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 7896026202248525037592) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 891802896575283236) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 7969732111551181389844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1215980696489771014) (lf 3309933) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 93091568025198314593222676) (lf 112162266251316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418129) (lf 1130534361507938372) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 1071946878650286116) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198226) (lf 12215148598) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543157) (lf 7527172397661583638574) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 6789041405042750504968) (lf 15101272279) (lf 15101272279)) (node (lf 1112522164304265398) (lf 9076861034940148318264) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078338053) (lf 1008885487810871312) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575599) (lf 1130481581190922252) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095064) (lf 6125057699778824273932) (lf 123709958095064) (lf 123709958095064)) (lf 1157564759124345056)))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7084333429808762830864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1130538755796418572) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8560117989505461846028) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971431) (lf 1008900880973791260) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 1130511269750145062) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 8707691947592964833302) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3187075) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 139650862661696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836757) (lf 138004547862608) (lf 14832836757) (lf 14832836757)) (node (lf 141303419363565) (lf 8560118003799113007142) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846089) (lf 16912449603) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 9371954895824997842998) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 747672310303211528) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 972886377069412422) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 9298239956233342550032) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 738675560972320788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 6051207674188580175886) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 1080987063388209180) (lf 131954281660560) (lf 131954281660560)) (node (lf 100344237589254090412032012) (lf 140754334040102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 7305739405685070168100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182728842672787832836) (lf 10939924496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 131956428636256) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 1062977065811017832) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 8707908129171172032550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 918839888039215168) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 1130480481410842632) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1153029265873731592) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 1099005860212703312) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1543626759) (lf 1543626759)) (node (lf 11611234469) (lf 112160387203096) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453701) (lf 1062934734277804054) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1044913185855504398) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 100067235512366) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 1130538758749208632) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007367613317292) (lf 1153029267752779812) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10256777027746147745798) (lf 109964249595932) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 9298077842039919706156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1099009161364930670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 1071957873766563896) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092305) (lf 7084234350616960499728) (lf 6510092305) (lf 6510092305)) (node (lf 12685058221) (lf 1044920334828765192) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 9003056017858387312648) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099197104318) (lf 9076870068527682142312) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852041) (lf 90168208523300) (lf 48933703852041) (lf 48933703852041)) (node (lf 925801) (lf 8781623037976501747732) (lf 925801) (lf 925801))) (node (node (lf 96216999387275) (lf 3375473) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 138550545711156) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078755400) (lf 108862053679174) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 8560262117887677497380) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 9371954891426951331886) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 8559955857719852957704) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986913337) (lf 891820483728162884) (lf 7986913337) (lf 7986913337))) (node (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 738667312957390860) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652184) (lf 738667310071709708) (lf 140752589652184) (lf 140752589652184)) (lf 1157564758318907584))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 109960827043856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 882790748511567884) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 9002749775282748817420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1677795333) (lf 3473719) (lf 1677795333) (lf 1677795333)) (node (lf 11142328850567594819598) (lf 12080021532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147973) (lf 1130531060825522212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 7231862349700968775702) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 3539313) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 117659958689846) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 1130531063107223622) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 8707908128071660404772) (lf 1974385) (lf 1974385))) (node (node (lf 3825410071) (lf 13691805772) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 8265042163909842763828) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622395033) (lf 8559964864919107715080) (lf 123709622395033) (lf 123709622395033)) (node (lf 7852597305) (lf 972885277557784644) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 8855301925681393827856) (lf 7046897703) (lf 7046897703)) (node (lf 11953940561512800755778) (lf 747682759824424974) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315726437) (lf 1153022669072302092) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803497552822404) (lf 3178821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16174669997) (lf 1008906378532012060) (lf 16174669997) (lf 16174669997)) (node (lf 15772262603) (lf 1130522264866586662) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712109) (lf 6789149506826970382372) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731956873) (lf 3441021) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 138551887888456) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443285653) (lf 17181925456) (lf 16443285653) (lf 16443285653)) (node (lf 141303419347177) (lf 1153022670817132582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280507017) (lf 900827139401121836) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548459) (lf 8855355999663247949896) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 8560262136579375169606) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 900803493189877784) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1130531059751780372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 738668409583337486) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3211601) (lf 42333143965709) (lf 42333143965709)) (node (lf 7717953587) (lf 98967589650476) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 101165472284728) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 8781478931584518651940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147925139) (lf 89620398440472) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 139654889193596) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1108013062084804712) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549875) (lf 1153056755678101542) (lf 16980549875) (lf 16980549875))) (node (node (lf 6241361941) (lf 918844288233209928) (lf 6241361941) (lf 6241361941)) (node (lf 4362575901) (lf 747682759421771784) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 9076689871766028861448) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 140753863868496) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4765048839) (lf 3457321) (lf 4765048839) (lf 4765048839)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874311) (lf 747687708499165220) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 6789077440436839301140) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 3490145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783495310) (lf 138001863278660) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826438291503) (lf 8781541981979301953572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879251) (lf 11543273516) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 9371954890327439704108) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 5239505895649074839560) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421687) (lf 1153040264211398712) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 8855121781696298680336) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 6510338137) (lf 1153051256106614792) (lf 6510338137) (lf 6510338137)) (node (lf 141304358904033) (lf 1153055660864077932) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 131951059927056) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559293) (lf 137998105182220) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 747674509326467084) (lf 1876163) (lf 1876163))) (node (node (lf 4899151881) (lf 3440955) (lf 4899151881) (lf 4899151881)) (node (lf 12819226791) (lf 13690830876) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147913) (lf 1130534359360454692) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 8560027923010472411158) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9346855575561) (lf 3375481) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460773) (lf 139650191573046) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 1130537660177088582) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 1153049058962374692) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 105565532897460) (lf 9371954894725486215220) (lf 105565532897460) (lf 105565532897460)) (node (lf 761883) (lf 6789140484234552836104) (lf 761883) (lf 761883)) (node (lf 1693418338862825528) (lf 140750642348100) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (node (lf 7046733833) (lf 7896125277042280857616) (lf 7046733833) (lf 7046733833)) (node (lf 11953940561512599404548) (lf 137998239399950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 1062926485121794060) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 12953428113) (lf 1144019866924613660) (lf 12953428113) (lf 12953428113)) (node (lf 15772246155) (lf 1130533259983028262) (lf 15772246155) (lf 15772246155)) (node (lf 59930162339885) (lf 7969741127546529169444) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 131955086458956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070428668052) (lf 1130533263338471512) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1153054011731837160) (lf 891803991053746214) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428007061) (lf 1080971124496269356) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564843) (lf 8265105227498765598796) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 8707691939896383438856) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 1153049061244076102) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3244321) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723149) (lf 1134990677302804504) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512007) (lf 738675561106538518) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 9002749776382260445198) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464516) (lf 1044936279022436408) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 882795692287361060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925125) (lf 1080947480969371672) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418967) (lf 7084360466799689891884) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 1071986464089030764) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 8707746009480191049784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509797401) (lf 1080976071694614604) (lf 6509797401) (lf 6509797401)) (node (lf 8389107765) (lf 882790748243132424) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1062924286098538504) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953183) (lf 9076861052532334362712) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 7379508360984463310872) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 828752499644497956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 7231862348601457147924) (lf 16577781959) (lf 16577781959))) (node (node (lf 25839664226315) (lf 3195235) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593337380) (lf 100067638165556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 1130531062973005892) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194347) (lf 972867685371740196) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 13087653934) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 8264961095818015064110) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 8707493781512778776584) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365782) (lf 9076843020541638803512) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1466531) (lf 864770297587531792) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 1130538755527983112) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 6051198665889813790732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652258) (lf 8264916043329066860560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 7305739392490930634764) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3350935) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 16912449564) (lf 16040583343) (lf 16040583343)) (node (lf 128107668906121) (lf 140754334023716) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 6789149499130388987926) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3473785) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 123158187999296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352149) (lf 127553751547984) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662138960) (lf 1153056755543883812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3825410057) (lf 16107044931) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 8265105215404137693238) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 8707601867903835865096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 9076843027138708570180) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3260687) (lf 4630618117) (lf 4630618117)) (node (lf 1333122668064718856) (lf 8265105194513416765456) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 13490495621) (lf 1130533258372415502) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 1153049057351761932) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3227975) (lf 11476770955) (lf 11476770955)) (node (lf 105564794618000) (lf 1135019264605519900) (lf 105564794618000) (lf 105564794618000)) (node (lf 59928820162573) (lf 1130538757541249062) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 9076545771971115532324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 131955757547606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 1108004265991782488) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662515) (lf 140748629082150) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667668) (lf 1008905283517022260) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 9371954913417183887446) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 882780299124572168) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 1108004263508508752) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 100065759117336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503777927) (lf 891797948437413910) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 8560117990604973473806) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 3473755) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308920467) (lf 138550008840236) (lf 16308920467) (lf 16308920467)) (node (lf 1062970472097415308) (lf 1071957876786708536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 8781532974780047196196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447000599) (lf 1597468) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1108015261108060268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 972878680488017976) (lf 2023543) (lf 2023543))) (node (node (lf 4362280977) (lf 684626310076760080) (lf 4362280977) (lf 4362280977)) (node (lf 12953559221) (lf 137997836746760) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 8781623031379431981064) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 9003074085033454960744) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 8264961083723387158552) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 1130512369127571492) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 8560027921910960783380) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 117659824472116) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 1130537660042870852) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 1098968476817162276) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026202252887867526) (lf 12214362166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 8265060175009817395246) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 8559928836122088685576) (lf 14564384969) (lf 14564384969)) (node (lf 1144050110474928310) (lf 1153051259327840312) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 55528894341157) (lf 1080943082922541072) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 1130484879725854732) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 6789140486433576091660) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157564759124345024)))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 3825524773) (lf 8264952072126085890064) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 140747891376140) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8707691942095406694412) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384938639) (lf 1135001672419213340) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 1130512369261789222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 1153022669743390742) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 16443449541) (lf 138004682096720) (lf 16443449541) (lf 16443449541)) (node (lf 16175194349) (lf 8707691956389057855526) (lf 16175194349) (lf 16175194349))) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 7527172407557188288576) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 7969741112153366380552) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1044943972181082182) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3162391) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 10200776728) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 747682760227078164) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 6125057700878335901710) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 131954281644176) (lf 1135030259721961500) (lf 131954281644176) (lf 131954281644176)) (node (lf 100344827885064449117683724) (lf 882806692436803640) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 828752496758816804) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182836929063844724740) (lf 9664225296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 1130533264412213352) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 8781695105466144456742) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 1130481580922486792) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 891787498379329544) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 1108013059601662032) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 2617368583) (lf 2617368583)) (node (lf 11611234445) (lf 117657945423896) (lf 11611234445) (lf 11611234445)) (node (lf 48933166964805) (lf 1071941933532561430) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 8781623034677966864398) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 130856783528134) (lf 140754334187576) (lf 130856783528134) (lf 130856783528134)) (node (lf 1957999) (lf 891802891542118436) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 112163272884252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 8265105209906579554348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1108016360619688046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1107986671322398776) (lf 7986667575) (lf 7986667575))) (node (node (lf 1297089471120080912) (lf 7379382255796850196496) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 16980091061) (lf 1130531058946473992) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 9076842994153359736840) (lf 1827031) (lf 1827031)) (node (lf 9408965512754617893054) (lf 1153052362060709992) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 7896107267041817853976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874249) (lf 137999715794980) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 9076861015148939018260) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956875) (lf 3408241) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573477) (lf 139650057355316) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632368042000) (lf 138001997496390) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 8707836070477622345764) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 13422362659) (lf 1677910037) (lf 1677910037)) (node (lf 532537) (lf 7527091336166825705524) (lf 532537) (lf 532537)) (node (lf 119311441666201) (lf 8707529810309797806088) (lf 119311441666201) (lf 119311441666201)) (node (lf 7986815065) (lf 7969885260326791331908) (lf 7986815065) (lf 7986815065))) (node (node (lf 810742502000967812) (lf 95667175669776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1144019871287656622) (lf 747682759690207244) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 843877) (lf 7969732107153134878732) (lf 843877) (lf 843877)) (lf 1157563658807279808))))))
set_option maxRecDepth 524288 in
private def p35137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bda888c02f005637f20aec417088e0574887d0f31171443632d8541088d442e0d3910980d6029a1afc66f00de11621aec35d075a0d7a883c03d0246430a882c05d02b9440e284852ea20318e434650ff80ba02bc00450fd90b643ee4858834a1f3153c22c50f7801e002c0b850f5801605ca879c8f710850c7624b80aa86330c741d28318a1e3177c2258554a1df17142ec85f4a05f01ec81750ed8bb617e2820c5e30dea1f5a5c2c3fd20812d3e5a98b8507a62d3a5a9c3c907860f145a94179807a028400a80e482eb05e400b8174a1d707a402381fe94db0e0c1bf8a6ca1d3129427050e782660542872c5c50dbb16042fa46d98dba182c36c50e38f2e16fc06487bf0d62095c870c92910df241443750df89ce137c05d810aa1bb08f414242078c92081a86dc0b501c1436639a8754a1af0d0c19e83c0a1ab17142fa4e2f819238ba869c3f906ad43460998172a03f407c1e050cf8c1243363058704a197169c2705001850a1e6480050c98c82248a797c6510ca63cba863c0b5021543162ef85b4a18702d407247778f3a1e6c3fc47738ee618543bb50c194c6076459e421d83d619c410e50bf952a072c53150bd8b32167426f50b98b8a424a2fed087217117ee2fe85990bf542ee49d88958742229444a4885922a221285cca611497072c5494a45949607740ec81d31489075e85c81d703a228fa85cca5903962a2a071c1c101c52fa60f68241004d24265f4877b17b1200e40188b30e89214e285873c8fab197c3a2c41708890a5e14b87d50e0918ce20b8067088d07e631981f90e8a214c47b8908a16f0b341e050b586360e52859c1191aed427648f881ea12f42944624fb7916634de48e881c999711fc2338bd28e731c0c08584e08e3b188c3cf87390b691a46665863f0e3a1ebc36986d5213a132469b87d30f9a1e7484b867d09921ebc38e8fb70862147c34885f51a52351c3ff87830822333a7dbc7af0e3a3edc31f871d04ce42c46424fb787ba0edc0f890b30ffe10442938312999718fc38e87af0da642742648ccb1f6e1fdc3e990b38a3e17d284ac4910d0d3ede3f58d378a3e4252665c7af0c7e1c743ff87f50f3a1f3484b851f082242c47db8b3d0bda34dc66587811a5142c63308688a15f2474400485583c621540fc50ad8b021ffa855c3e90805244e4938791102b205448950a987921e9a853c4150855110620b8440a14b247445948b18b4216cc2684811902222c23d3c7970f4d399e0c78185032e399a28ac5150b69428e0348a7b80de13823d2c7970f49277e4ef8a7aa14301ec270509f84da413a84ec71d0c7e1ebc36a826d0c7e1c743d786d30b96413284dc4150c5611cc215509984c20f0284bc7af0e3a1314264851f212a1f4c28c85b4a12b1fd4849c5db0be903ae3a887bc81cf039c00680eaa123172c21884d0a11f1e742f0876d0fb542363a687470c45422e3cc875b0f891efe1e986b10f5516363ce83f70bba1fac3ed866907b617243df86972101130e2ee908a897f12fc2c684c29feb16fc3548ff4a1171e743f5908987ee1f72843c1d903a628fa525d0871496074453e50878396075c55450858b9e1efa841c4ab0f42178c37d87dd075e1a8a840c79b0f7a1efc39a863f0c4541fe0f480410c8e0c2410240ab8156002c054507d80d602a2403c807100941ee7f788dea0f30ff43ef507783d60d1410d507587f61f62839c5090ab141c62a68458a0df07ac3338218a0db0d54828506b81720a6c08550698e5a419e31c8688a0cb19bc39a83490ee9418e2e584d2a0c30b341ac4fb79f6e3d5c7ac877f1ebd3ede7db8fb30f063efa7dbc78b0f023eda82fc8a90859417609981768fbf1e743ef505b883a07a40278026a0b3172c2da5057923e20ea82ac649009e10f2829c8dd115d414639a8774817b070405e428f851e0a241e05039a07210b2468c8f711a1413e2e3904d894a1342825c671043541260998170829705140a58026a08f186c3aa50458b9614aa821c70309c941063ce85e30e061f7281fc1eb0ce6087281ec8ab1057242c415503b907a04fa81cc13f206f22b481ac8f7107923ce48588f290ff171c268481b903621fa819c79b0f7d40c648f88a8a05f19cc10d502d91e6242c455502b84a62384435c92510d540a67f888e0919f23a44674855915e237442a50278c0e3fb67f688a68fb31e743ec492f8e860f3c3d449238d2e1b52481c9030e291a4631c87550c2a1a1a347c68f0c121a42409c9230d56204c47f8718920724bc49888fc902f205c481500d87a24032812cfef124140561e69014a0470d841da82a0a04307b40f783c0a03f04d4013501d82da06d280dc79b07c21b443e050198cfa1c5a803c797200d405e0da82f9037140563cb85c30e861ea2424c9251091404e4f8840290f3249443c44238842108c2da50119fe61c62807c6ab04ad40362e186ab0f55402e166823f847e0f741e050098f2e0dd43a184030f4e27c67f8889a93bf277c0e681d713e1277e4ef81d1148d401e2e187a8a00b05340dd4857923a215a801c93b0806228e40d88a291db200c4768606a0033ff43e54fff850a3ff649b8875920a21d27fdc8fd10e724c44394ff98266009a7fbc5090a593fd638a87ab1fe723fc7f8c92512453fbe498892e9fdb2474476484d925e24c444c4819903221327f5c4a7099d) (ReplayFast.packedGroup 6 0xade331865f082e079415b515b844a3afc1c9831f072a0b3432f841703ca31fc63d8663230a0d0c779913b056f0adc15f8275041a216442f891f112e23bc45e88fb0e62111c374915aa3330b6c1818e73025e04fa8c9c11b1bf943e6332841f091643e28c8c29120dd460630b8619004d45de837829122e30454723516d803a003c07044cd899a10f2265c4cb098e16d2888c63b22d941c620f8663091641c2856cef5121b195c3a246038bc21f72043cef1010e18943018665232e46643444603a2ee3be48b88ead044a3afc02c85ff1dbe180c3949111044a3afc30187290d1e124476786311dee3bec3b1c4112159180e77c80590c0617fc779862d0c5e3bdc767851f1dde44f429d88bb1166237448e890d103a46048c58762a3033be402c831f065a464c7458091005a39cc18581a107211d8e3b187c31df610443fe87f70b92424a8bbd1711d5a089475f80590c4a18142ff8c7f0cc64614344868d1de61cb4391862d0c5e3bdc76787350922121c7778edf232241443b885350bc24224223838f072622cc185817d123a39cc40e802d012145c631281eb0cce086c344868d063e460477c91711d7e41dc745917723333b3c3179163a2c63bca8bbc491090e3bbc84c8edea2e345c4777848b22ed460633381eb043646141a38ef31d7e18bc8bb91971d9d45a63188ef6a2cb016c89e4353869a0d4c1e04087810e3bc284ec18d00ae427284cc18d0cb645ea043c0870c6e42643329164a133021c8c28ef91dbe016c32d91730c26199c75682251d7e1ca484c91119dde44f445d88b311ba247442e881d222244bc1c7839302fa0244016814d1ce5444677781e5063e083413a912f057209b48889198a133089475f9099232645a284cc7290d1e1244767914b03ca3be432d805b082e18dc63f8c7b063e45a48c0827507f2083442c885f123e225c45488bd085644342588e8b0dae0cec1359098a303460477d519f923e23bc30347b78da61b5c3db9098a33b196c20b910d0a8222ec3b188dd121946060be8c7f18f6104415c839504d6098416683c106824602856c7af2159461631b866322f31ca43444087810e19948bc8eef230a3be48c586890c72466e3bd8ef6a30b465c76780311dde4614756805922ba22a448f881f2333066404851858cca07ac8c2821aa32f19942439160a30b3bbc1a383551d7e3a2c0ce8057230a18ec31c8ecf1dee42760189121213a02428c2d1571df545e6043914f8916451e8c5868e810f3b7c02d8ef322ee3afc8bc8ead228e19843318ef50d2a4614043914f232b0664777519382fa461a8a7cef30cc23bd434a86631df2197c0f284170faa22d448f88ef1152181c8a78733231f147c77b51859df2197c0f2805b082e45a4777913d116a22cc48f891d11de207430380910e6600c40168ef71d9e149c739516980b6452c8bf51479de64614777819900b6463c8bc8ead0cbe46440f2805b082e451c048802d1ce645a422388b51176247c46e88ef11f21cc43b886e900621a2431d8ece8dd31f0c38387231dea1a543745147882e207c412891f112e23bc45e8731228e111a8c8c199063e016c8bd8e8b0692463e77c913d1166247440e809100623b3c31d918d8d12462e3968efaa2f7016c20b853d088e22cc45c891d11ee2074421917aa30f44bc1c95185a29645e4756805b230e18ec76791892309461e8bc8ead00b6461c8c4c8a9123e460a8c3c68d09223b3c8a59185882e10b28c1c8b50fa946060c28e8aa2ff450c04847318c1a1cc434491458c0e1c8c8a2517d9df21c8c77a86950eb2181a8bcc05b082e07ac333907704363a2c18f83471df244342a088b31172247447b881d108645e4777818d22f70244001815ea2f3016c8a58185012145de76f805b082e089475681eb0cce0864898829104ea3bd47238657088a22cc45b891d1216207441a80f70002065c04851758c6e1a228b9c63722c945c63c18ef8a2df1a5c36b516d890e1a1a8b5c347043545a629a853d1d1641760d0905ca2cf1c9c34451658d12458e3938efaa2c318ec346515d882a45728afc7230d1d427684e88a8a2bb00c4216515b8a6a1dba8acc51f229d455e333872d0d1145563339076a2a71f3477d51518a42453e2168ecea29b07ac10d514b806200b473991498a423b3a8a3c5350ee9451634a8ef4a287209444b88bd0fa944f620b865b0a76111a898c29320dd3cbe08691311e5e116c89e8d9100de3b7c2358eef0a3e450a89ec11508de391c03a8ede9e5f44c40868053227a3644037806b00da3b7c7458ead1e5e105c1138ebf225a02ac2498eef031214f4223815d117204bc47b8e731086058418f91130721450e77b87871d7e45060d880aaa27f0c7c1c95131a262364489ec1151c8e01cc1148eaca27709a412f83c0a273414477b5137a06222d289ac27d1de91576106855d10bd44ce44b88bca2633b3c0368ead044e3afc029806f1dbe01b4797806b1d16118489681d7225f104477d512d82fa06c40d58eef1ce614f4895c12f02b944a62d284ce9007200c453454b8c361c122a3c54b0a8e16d2893c3491df1449614a90c6a24707943298606a2431054318842c8abb225c45e87448ab7156c2d1855ca23f15e4839511d8e6a1914311511b800a03d288cc41500ca11842a09117a21a4456887815ea2271e2c3c28ebf0616)) (q (ReplayFast.packedGroup 6 0x304086817d034a06c453880a5092a29ba538c0811b223bc400380c1034a06c40be810d008629be0618ece8183043475f80c122b602a241dd12f1d7d030675f8edf22b63afc0608e8b034e44ba060c10d014a00fc739812f007a37f40218ecf0052019420b868f0e0e044472387290e4646447798ef51d5a12e4317869503ca10ac45788a711ba247447a88010d6a0304004400781023644778883b000d278e0f5902e93c343f407b483b8cca107c2478459107643e42a98eef1df244048cd483b8cca123c745877d2202465c41d80a7007e00f4739914f1dde060c8be483b836206ac297477d9d7e1994247868d0c723bdc3be87891ddd1df677b8ebf20e21df2402c029008644847674533807e0282297c52f0b3614ca099ce731d7e3bdc18c82eb14dd001e76f80811b223bc48ae800702fa201474591551d5a20ec24b84951dde3b3c09980a1007e064c73941338cbe019c0be84170136064c73981330262111c45a891f115204a46fe803722423bdc18590e690772014745817d22aa3ab434780ab0dd3197c8b986e8900b201424b81891ddd20160be80a7007e0bce0bf8e72800f3bc40408d9122ba3b7c0038497092a3bbc76782f301860694050800f007e00f46fe813113c6440c28486390a5616642e5855513c2198c25c91630d1104c629a853b224e05da061ceef0102364476f84171d16019429e813103ca197c22388b5123e22a4402883b14e20284014803f007a39cc6fe812f001204f4061842894e3019489641319dbe3bbc745853d00ca3bc40408d91082e3ab409881eb0cce086c0d5831f068e39cc77c812f222d0bce77880811b223b7c8ae8007092a3b3c0948dfd006e0bcc8aa8ead0cbe049c8b98ef50cc21c8c34486391dee4514890487d8c721c8485842f39de202046c88edf22ba001c24a8ecf025237f401b809b013e125c77784171d16019429e81310cbe111c45a88b9123e23dc454883b1086448477b82351ce60c2c1c8831f02be04b40a84235806e04bc0e1813c82633b7c7778e8b0a7a0194778808106c6105c75681eb0cce086c18f83471df2156c88688b9046a1dec47b88671dee210c482815f10fa04c409782f31ce60c2c5385177800a03ca899c65f03ca0c7c1a4820d1df2217c899913ca28b391c0309188800f001c74581a5014e00fc01e917c800f001c756865f00ce45146fe9177014e00fc8bece731bfa291e0e18a46a2ef105c0d881ab1dde39cc29e812f0066070c22388b5123e20ec09e5145807a44b405340078d1e105c0f5866720ee086c34691011d160c7c1a386250c6e3bdc0328ef91de61ccc32d8541221a22d445c891f11ee23bc421815f000e45128b9c0670252049c6fe8e47015e09f48b4c74522c303dc87d88b6a2bb3afc8a3915b892e44be77787890f063bec77b8ef9224b1cb4813c639203f198c34450178b5616942aa49df9152247c033918290b300f409480a48efb1df477c4683892a458212fc039025e10b40af88a7010f247441f40819de2021c12f80810cca465c767862f22e63bca266c41d0092133212fc25f232a02040c78e730c5b148429191691d9d181618183948c0315441a4817484bf3b7c02d8081021a01fc63f8c7b22ee3ab41128ebf022a046c7238dfd016a1a0c3008ef922b6407c74586170c323bec39684110d1e0af415f825f093518067778edf00b6189430285ff0c0231fc33191850d123bcc383872d0e4618b477a8ef70e6a405c74583490ee21dd42f091250fb91a0e1128ebf1dbe016c63f8c7b10b23be48ad8e8b0352407c8c390c707f20cec145913b0782102c15f868313bd407e312918c90b3189442c50178a7a111c45d88dd218e23e647c82750dd5216633191850d1a3bcc248862f1d9d197625284e4810302048c942698d2a1ad2040c085021a45dc75681e5044a3afc1348665232e3b3c0408ef90cba04547238859225e45f242ccef905323bd48c684150c7218dc77b8ef30e66448434a90268dd31c8c77a4295a06e10b2040c269232e3b3c8bb8ead044a3afc040807f230a3bcc8ae88af11ba23c442e829522e10ade19e834322750a568979071232e3b3c20a866503ca043415b8275052a0a6477a86590e62083418f838f07261dd43748553202d0ade086917c84d345dc75682251d7e0204086807f18fe31ec76f81151c8e02d415b8ef922b63a2c42c8efb0e5a104434791a1057e0af424d86170c32097e134825f052a012480f517da3160af242ccedf1df2456c74581a9230e3b7c77c915b1d16197c20b81e518fe31ec18f833b068244ec8638275051608341e0885910be102c48f8897057e23bc45e8729088e45f4779515b8cbe105c0f2832d221a22ec46e885d0c07083413a90c6856f3b7c1128ebf00fe198c8c28ef322b63bbc15b91a10e5a1c8c30182ab218d180e1128ebf0692198c63f90c7052a180c37451a18d121a3c31d849a8dd331fc63d913b23490ade331865f082e079474582b70a7a111c45a88bb123e237447788a911f21cc48ae87711d9e1ba431d8688a2b746147798663044a3afc63f8c7b056e456c2058411080a431c14c828b2345456e1128ebf18fe31ec8ad838f218e0a548d091a5a3160afa8d1c3c10c071cec3b886030ee9468633182a7047e1a3c39d857f0ee90ade63f8c7b063e0cf41a1913b056e102c1e0828b218d) (q (ReplayFast.packedGroup 6 0x36440c29102a2c7129426f514783d6086c10c8339051d440e6c8800704623afc37b8e73035e3b7c23782291d5a34dc77c85410cee440c53f46f7800e364476f82291d5a00b40c0914700e6391c37b91611df11bde0038d91030211bc2a08f2f0ded45860038d9108de08a475681eb04623afc1a38671042e44f48aec8b3123a207431651479b22060409780071dbe11bc20b82291d5a07ac1188ebf1a6e3be48868541117223dc421815f063e451c10d4d3783d634da895c4172255456e8938eeea2a7152c3b751518a3e3b3a8a7c629229710542165077a0ee451e10a866d0522138a8a2c5231ce5450e3e6876ea27b0a4c8564f2f9e5e001a89cc0070f0e44e289ac007226719443a25131a262001a893d127000d445e0f59116a2631dfc77c512f820e009a895c53d088d449e3c58ebea237016488d81eb1d59235620a862b085923362a18597119a245446a50e7a1ce3be288dc05900ae3ab47459117868a40ba88ac7811df1440e290849ca1fb180477c50f98f0e463a69bc67122d520c669b8830a0f31c0c83c50e78ef2437e2918ef69de304bc0c1815e800f3bc4003845b228d208e0d58822a13b01e487c45178a2e16d284cc41f00f2154c22c50718e461a2a7f6c4a50b69139e89884e389c616942734a7181ee211648e88308c0306a4300483b835a208e01f80a6900b177c86f46e98fce18c62ee85f88abb00140ad44d784320be608280aa853b116c34641319262222c1d04081908623dc41140538b96135a003cef1000e014c03a8e4700de364403c8e8b0cca453c777918d022a0202054c6652221014e00380531de23b7c20b80a9026201ac0368e8b1d5a197c896829d1dde14f422388b911ee210c0c48161063e461a14ec497063a1a3c08686e8827f04bc0c18039027d04c67788007015236440988ead1dbe0be414e863100e2014c0058017031e39cc2ae91868e63184c344455d863e0d0419d855d070a05422aec65f03ca15747238c7f18f609d413e8ef50e460af415c913b025518c614e80711c8e0be40988ead1b2202a40298631022a1cc4459891d103a3bbc6c88edf012200c4767863b1df610443968393216244d489947319dde3b7c89e890d1df23bd43318723234118c676f914b228618b608a8090853b3644745818502623a2c76f8ead0cbe0794054841700a60a74777853d088e22ec46e885d0e623b7c32f8eef100a364214ec1311d163b7c756865f03ca02a420b80531076043414e8ef9221a0cb445d88dd10ba211214ecd911076046c6fe810d229604c403e8e8b1dbe3ab432f841700a60a7429a8447116a247c454912b0c5a39ca14ecd9122963b7c0988ead0cbe07940548417001631fc63d829d0c6120ee6c8914b02623b7c756805322fd0be60be8edf1b2202a402982f900e206a40b581690342391c7778e73022a00b40488825112e22f489e890d1df23bd48a9877285f33b7c0988ead0cbe07946c880a9082e014c0058e8b00fa0be4777853d088e22ec46e885d10761cc608687311df20cb4422c20d1df609d4208872d057920ee6c88edf0cbe3bbc0be8805a2f60cb477c87318cc6462c8d042f99d1605f420b914b035e39cc09791430122046c6fe82f91df21504886832d22290be6086865f03ca105c17c85790c63198c82887751dee1834346868909221ca47678ef30c621cc47f6842c85f331fc63d829d856e436a098cd910152014c00c807700e604c403b8e8b10763bbc0398e470152199c76f80530032045429e818d18fe31ec40286f7000239cc42283910726085c17c830307ea09d41e0829d1dea29be8b0890c908b0c7c1a390991df120ee03b8e8b030a02a48a580731c8e01dc74586671dbe014c00c8115100b105c63f8c7b0122209444b88bd221a243477c8ef5068e0e441c9821707ae0fd414e83c105f20b4473987750a6a1bda098ce471d16199c6c88edf0262468408a8e8b1b22391c0988eef02fa201237bc02d0887110c048413182fa199c8a581150122209422188970a6a150445e8ef9121a0d1c77a87750ee6085c30686f70d1102a68ae80a88187225c42240a99dbe3644054883b1d7e04c403b80c282633afc1128ead1d7e3a2c0c5914b082e014c0398e47022a024440f8131123e22a4316c62d22a104c620b8053103e209448f8897115222f409884911d9e10b42ffc5ff0e89110e4128897117a04ce20b84428263199c8808132815302a403b8ead1d7e08946c840a99b2202a409848f98a820c9488b4131826206e2402c707010214f4333841722f21c8c7798ef50cae1a548bd8447063e22ec10b88dd11f104c60298ebf1b223a2c1128ead00e6391c333817d0032452c048881d123a20c441f813100e6391c029831f0efb446c0ad4131842e09d407d40a99d7e02a4061c2251d5902a60399170810318ec31c8ecf213a3bda003cef101023644003810d01521994247877d220202ac0528ef702fa06940d58043007a3a2c7398ecf1bfa2014060d037046902a6003810d010236447788edf082e0304537831d015202847778495001e00a401e8ecf1bfa030c8aa81311d5a019c32f8447116a247c4548805085210b477b84b10972189477987290d12184c36987af1df5030e0408d911de2001c060810d14de028401f8e7301521254767831d1dde3a2c0c180c294df3bc40408d91000e) (ReplayFast.packedGroup 6 0xc01f817702fa001c76f865118fe31ec41a8ead20723afc82e8ef91df610443028393072a0b341a183c114f204348b98ef50cd21c943e6869f051a1c1253cc00318fe31ec050823f00d222ee39284e2906b000c01f817702fa01b445d88b70142242c0868129024e20d453c48bb9dbe3cbc45d8ebea1bf1664856c59d09c1133632084cca0bf0e5411fc2bd047e0afa805c3f92015224e47488928c0b103430248bb800640ec77c817702fa001c76f8651082e111c886853522c23a2a314c0070c5218ac8a88ef682ef3b7c00180070cee05dc45d8eef08d61e2c3bf87851d7e3be477b8efb035640ec2938ead093219f482f80aa917705dc76f8007117641de2309148a07701b469b48bb82ee000c0d6803f000e3b7c328903b1d5a079481c8ebf1df610441c9831f0cfa417c05080691c8e44d445d88dd10ba083413a827d057a1c9477a505f800e1944001810d22e63bd43928a6290bf225c42f505d800e1de477d8ef70616412e2088394a093000c003806b0a463bdc3bc8ef90692154482e503b800605dc003806d20763afc69b90e6a07705dc81cc0070f0e437a797c0070f023be43c38ef70e6a3bec3288417088e14d422290ac9b231e0477c86710aa20d5489c4a799c8e23be6fe88b3815e03d20ccc8b7121620d407a4177800e3b7c32880031ce606640bb846b0efe3be477d88b30f6e06948968e8a9167001c2358651082e0c7c1a48e8b0a7a3bc488784468f6f10441c946938386033a0bbc0070d0205da14ac4a509a505de0cc8eef11663ab473980071dbe105c0bb8e8b0d263bdc3bc8ef91df63bdc00181b11ce610441c98395067a0c6c14a8ecf092602ac094917c852b001c3148039052a46623acc91f0072417a349c0070a3e3b3c01c862b0ca2105c3a288b5123e22a48ac462d800631fc63d84b1097218b46fe44458cd2450a216c1271c8d05de0018eef036239cc20b800700d623e4767862b0072111477b87791df210b41a48551115a0e440bb88f705b604b481d44459ce6000c77788f91d9e00e40038651082e111422388b5123e000c47c8ecf000e18ac20b905e888b000c77788f91d9e00e4003862b00d606c420b8535088a0c7c1c8817705b604b481c44458a6a000c77788f91d9e00e40d880070ca2105c53c834906820cec77c87591df61a4c48f88b508891a4e003862b000631fc63d88ef1152448c2158693096218b46fe84b91de618fc39587b694f3000c0358007072605dc33e800f14f20ad405048f98086124c88548b38332001c001806d1a6e3be48b58003033201b476f8007036222cc22d8461014e010c76748b3800606640368d371df239cc0038edf0ca222cc745812f0a820572459c007000601b469b8ef90ef23bdc0d881eb18fe31ec1a2821504360e441c9866d07ae0bec1fa829b87820a6c27141998332456a402c78b1ddd066675f80071dbe066423090f91d9d066675f80070332089c756419980060664745800700d63afc18191148c5b04a489d8178860707ac1aa904a83333afc7398edf000604bc1818ef90c5a3ab403681988c5b089c00341999dbe19c40cc4303882e23e20ccc1eb0436086418f913d117223dc421815a810b0c9488c40818b56157a001c0071b2208c475f800300b6446c76f40039b22001c1188ebf04523ab4001807b1a6e3be48b58d91000e08c475f82291d5a000c88b8e8b030a001c6c882291d5a000c03d867304623afc63d8c7f228e102c0408303035e0e52040c0071b2208a475681eb000601ec33982190522391c149827504623afc8178339063e445c745841f18f639cc097808108b611e404684591d9e14d42a4854502be139409b8843095a23dc0138837009203dc0578dfc8103364400382311d7e08a47568003222e3a2c0f5807b0ce608641488e47205e0c7c097802d022a056c0408090800736440018eef0332000c0038edf0ca2105c6c8846f0c5a14d422388b7121620d4459891d103a08a475682311d7e021403b80731e5e156c723809122f6000437bc27501ed02160038d9104523ab40f582311d7e34dc2ad834520ed000e37b8e73000e36441148ead04623afc0d780031d160d1403b9048800736440c280071dbe194420b8d9108de18b429a8447117223dc42188b3123a20741148ead010a01cc7978e470122000c8824085800e3b7c32884171b2211bc3168535088e22e447b8843116e242c41a82291d5a07ac4028001000602140af831f042a09d414880f71c8d20166c880071dbe194420b846f0c5a14d422388b3123a20741148ead012204348b881eb0522086433688048def3644016800704523ab40f582311d7e1bdc745834500ee08541488e47031e3b7c0038651082e3644237862d0a6a4574223462d800e364476f846f04523ab40f582311d7e440c1a2807720ba08547398291227a00b472388b3123a20748bf817d0c5945fe0038d9104523ab41188ebf22c30d140ba5103800e364476f846f0ca2105c1148ead1d16440c0398e4722c23bbc0c6853d088e22cc48e8115103a05740018090a2c3364474581851d161bdc739852122c145ee0f583470ce2085a8b0cd91000e08c475f8e8b0dee39cc0d782291d5a440c0398e471dbe11bc33b8ecf093a00c453f91610a823be2881ce8b000e36441148ead04623afc69b8ef9220645ae3bf8eeea207)))) (q (q (ReplayFast.packedGroup 6 0x292a3dfc7970f7d03ae3cd80ea8b1b163426148938bae422a448c63b21291eb63cb87ac839306f40e44427882a109a214c415085110be20a842e841b07941064447882e111a3e3c7990f8d1f263cc87c88f8b1e643e2488f8f2e4032446c797125d1ea63cb87a88893105c22447ab8f2e1eaa3e5c7990f950cee23b833a91132294444483d91d220f2445c8e911cd220647488c2901f225c4074839912e20e2417c897105d209644b8824901b2374406487b920a22fa433c90510cd21de48a887a90cb24544324835924a20d2405c9251015217649288c090a724c4440485191ee2142427c90b1191210e485884e9053247c4144801923a2002303c8f10c0d165e46d8596907f235c2cb483d91b2165a41ac8d30b2d0e8644783a0902322441d0480b911a0e82004c80b00112026404800890032004004480d901a0022407c80f0011201e30d86d4900b018448647dd8aea43ba18ec1b106390d7e20f835e8fb711b48b2420783d2081a3ebc79f10a51f563ce90408f83019c3ea47bd8f3642123ddc79d21111ee6039906a826f06fc09b473d8f3e1cf2124c1ed04911ede3ce87d68eb31e743ed46a38f3a1f7210cc1eb0431085e0f58216840b07a4102420183d20802101c1e9040508560f582148d231e84351462d8f361ef2302c79b0f75180e3cd87b888b3107c22c42d983de0b620ffc1e903fd18063cd87c08a730f54803443d883a10f2181c077060514de2f190788a4b19bc84c451980ee455226bc073232110b61fd908e838f01ec81f4177883a41520b7c5cf203502c603080671c7d001e01386170431000e26b81c71dbe05dc0338ead03d601847238003016201ac2168007014203fc0828219042a185c0b78026800f001c28c81c7085a000c33b80430aee1262216c4d7038e3b7c0bb80671d5a02c40ba83450859146626b81c71dbe05dc0338ead000602c40358a791d7e0d1487b80a689af071c76f817700ce3ab40588003034a10b653c8ebe88572114453432b825202820e3c0030162001c19581c71dde086c2a78ef90f023afc03581a5014e10360078172880f069483e432b8006123477781c78162001c3c5877f0f0a3afc77c8ef7027f154c83240b181623afc0018e8b000e071c032813f1dbd0c9e03681eb05220862179c59d09c9071e0bb800301623afc003813f827e10ac777413f8162449a059c043083e191421e85250a323fb2058c003016201b4745813f1dde071c0bb80b3091a0bca0e3c003027e3bbc0d880b100da07ac745806500ba3b7c7238673091a135a059c003027e3bbc0d880b100da07ac7458177083e19cc817848d04320c7c41180a70156116413a82f91ce600f408685351c8e04bc6fe815f015e210c05980f6827f000c058903b226104f642180b391ee20da058ce8b1d5a18043028eef03123a2c7568601016239cc0598605106a3bba060c127014102c603181770006101c2448ecf082a116c3028eef06c6001c0f28c7d18f204bc19d8039114e22b448e88f7100220fc41e8009027e04f40608e470162056c1e6832706560e84445893110ee1e1417741c5824e042a060c06302ee000c3028eef016601bc001812701820282059c00700c605dc001840709123b3c20a845b0c0a3bbc037865303ca31f463c81ab013e39cc097833b007222bc45388ad11ba247447b885d100220fc41e8009046a04f46fe81c7038a02cc723844b081a018c0f28602881b1814777806302ee0c7c1968ef90cde001c82887851ded02ce0319105016602c40ad85390a6e0c9c19585970742224c46c44078c0a3bbc0018407035639cc060806302ee01bc206842d014903060018043007a1a4476780c11bf91036097806302ee1034001806f220a2104421891f11ee22a441b862d0d23000c003802900863b3c23b88d48c5b0294086812911dd101e3028eef0006018c0bb806f03ca000c00380a70156010c0938ecf1c8e11dc20346058006001c031817704363be430287791dee05fc8a242f38006208c17946058006018c0bb848d0c0a391c314c12722811816001806302ee086c77c832d03ca000c0d88177091a01bc8a08823014e04a47398029008637f40978ecf082a056c87f8807108118060038ebf0c022012206c41f081a000a300ce8b1d5a3afc003806302ee000c215c21b2229103629a853f06be3be2203c4150006001c014803f007a39cc6fe812f11aa43fc85788a6867700e446a429b803a038210dc48d083e15341af4177800e3b7c302817708d611847778ecf0a3e3bdc3c3877921fa3afa0bbc60502ee05f40038d911d7e086c777877f1df23bec11fc3490f6d086e6c88ebf0c0a05dc0be80071dbe194420b800318fe31ec31490491ce623e476780390c023be43bc821b1df63bdc756841107260e541a0833b060a0f0411f810d0252049c8b98dfd1c8e3bd40e180af0e4a0a3434f82b90d22092c77980cd0c5a20bc408842a847f364475f817702fa18140018efb08220e541c9833b0682412473988f91d9e18a476f841718fe31ec11f87251dea24343ac88b4843718146c88ebf0006001c3bc8ef71df601ac0bb817d18fe31ec0f5834507260e4410a821b080e103417d866d053536461c1817694f3001c3c58d911ddd18160bb8e8b05e605dc0be8edf000e20d477790770c0920d6003878b22263afc8258efa8c0b) (ReplayFast.packedGroup 6 0x19429e90e31c96000c3be8eaca1c700dc3288e8b226e111a492c06f11ba2494725490d8b56134246bc8d7212a002486f8c7f121a18e42944803806e3a2c3288802a15f01b449848d7a1de06ac0018c7911ae00243be88db09c6236450390af012624c487190e6a1df002446b903e9de712d475fc0371d1613fc732c84f1155235e00180090efa236c037835f1fea235a63ecdf70f023822497ce8f1d0a1e0474a48d7800631e453c892f03563afc63e88d71df924be497805d18fa3b4477e842b9bfe43f401b842b1d1531f62f68b22925f37c47468e8f1cca43fc74380af067600cc25a891fa07a033a3bec91f00de23747798ed108e63bf2004c0090efa37ac63e81ad0362147c71d8e411c9e0c644974c7d91b61df400480031c9231f47258ead9c92236c71e90951c8a14f45d5c0030bda23645d54c7d9c7a05f44928e4500ca14f43288447117223442f68572924b0d7c3bf8e508efb1df431d890da12a41aa3bec00911b63ab487781ad0362147c63e84e30b0624940018c7902fa281c049893100c22a3459181d5121a2c443e082a9116e22e457090fb21e6082c3be4925863239947428e9321fe249263ecc7d1d79191621e86450a5943e66f8853d1bfd43be75690ef0356236487c51039bf6070c73850f9800631e400488db140e024c27190f91262439a87cc05f000631e487c87c1116e43ec87e85ed17562acc29e90ff9be2070c73250fd916637fa87ccdfb210a39c40e18ab2a1df3ab487790f780da2782877cead11b23ab400488db0006439c87190af9d0a3af48578ec0a1cf3a0c75590af1d5d438e48e82271d1e3b8c857c5ed0a7a2eaa856c641052942162f68ee0a0470dc45814ead8012010c46d806f06be239c7fa84590c1210f425284e50bc6408c0d681b10a3e0c641ae8b0316522c8484287611d9136466c88eaca047236c004806f06be239c7fa84590c2a1824021843d094a172c26984e50b46178c2ed8043087a172c85688230a5a408c5918b0316522c843b085651e0542b60db835d1d7e053484250998e5a1a3a84ac06f11b9002684a806f00121a0e27186610d05425600488dd008618ec21e85cb09c61984343871b052941ae45f84e28013236c001906b00de01b40048efaa0d7000c8358edf9c963b7c0d8851f1c821e1c727506b91b6000c83589e10011423e25480bca11731d463b85b4a1133a3c2338e88801323a40d88f2f035a05f483e841708ce01847478e011d6239dc190812f015e00cc0f2815b21e60022835c04311b6000c22c835f11ce3fd430a8609087a172c25284e509a6168c2ed906b0362208c76790710a5a408c83c9089065a3c3423d8f02a1132c1c5448b090386158c6ff502387120e1c3aa86c50da20ae41fc9022a0d70d7483581ad0a3e0c648428e851bee39b47648ea703860cb4544508586e24212835c35d1d9e3afc0db906b029a42161bc8aeea0fb23a47718f2f0a3e1e1c77450799d1a11ec747507786ba282c5018a130ec23b248358eb6a0e339dc23d8e74a0d70c841918e94a0bb12d48534a2d80c237d4754902f015e03d441990fb206222dc2ffc5ff214d236e51688daa08301ac0b94a2d80d628b446e9040a0ab391422e8e42945b28b446dc06b081a236a824c42b01e928b6516904191b6010c01f81a7207f437c63f852a945b236c007806b02e601ac7fa88e70006236c0078043007a40fc0d38099207229e463c8a2ca07f01ac7798e7311ce40e40b9485b90b6083281cc1a5034e247648e8ec0a05f37d425a8ea8a0373aec25a8df69ce739cc77184731d99403e70084731bf13bce23d84711da52a8e818914a91b7236c03580031de6237405280a7221604340d288d91d823af42f68465175614ec764830315463a9a779d10b1de5403677a87c0a00f213c2824ff58cd61162797cec308ce3af277dce4b08ce391277cce4b08e6390a77bceb108e63aa277ad0970a0928b62f68a2c9de73bcc46c800311d2236c03580a5014e04a40d2819f1bee3b0473681c30bda2aca779c8db00d6149475f8eef834a029a76fce4908f6392a767ceaf08f63ac275fcec11d5b3b243bf8ec29d1712d484d4e7388ce11747694e47896212d425b8ecd1dca37f6320843c9b231e0c3c58f0c98ff168c2d584e098fb0d8c18c8e711bf624bc7744c7b855a1a2a63cc119023e37aa474c8e91dc2119c77e4aa38f8222dc42785050e0e1a3a53cd0930bb60bca46dc06b11b6292e47389e189c624c614989158cda086246dc06b014a04a4053819f2216000c46d84e311b2245445f863b0c7214ba497c1c3124b0bac551491f923e3b8422e8ed0923f11c42328ecc922b245448eceaf044e3bf248ac5ed11d22acc48682271cee070c700490d9cd6070c6fa48db821a10fc22c88dd0c9a19ac46d878b044e3aba46dce4b1d62380446d8f0900be02bc13e89e10419242e2f28588920b176c87448f79cee119c73848f185d63c2a477c6370d0d23a623d84651dc5239e339845891bb199422c48db9d623b8c19185251e19236684985db2159235e3c08f0284bf060c12f40b3891202ca0aec06502b907e60f181f891ab1e5c7fa48d38cd2454a11ac19304692326032919c91870f4c87148c187a6403a195c03d0655030603480c0917f198483848af8c6e45e2454c41d2239229620b910c852f1c9414b489783b2)) (q (ReplayFast.packedGroup 6 0x43f407a80011d593afe19580a11bfe00fc3498e749d5b3c1439684290966140c77f80ad04da03dc13a82ba8d2700e408c80af096a1a4a74ac66322e91036035840c9d273a4c19546eba10a1baa749c06b1d123a2e0c489d88dd737ec25a805f0dd539ce6fd80372206033c81e84288dd737ec05781130dd520de41b8dea9cdf0fec1e04e4788221c9415e4e3b88220afa6f7c0af20920212407c8011bf504b603581a5065637fc057817321a204b44078e74975701ac1958e01015e05cc868812d1cee203e019880e95631584744818911b2298253fc32b1bea044c2f68ea91bea40bc75f4a4b9c0202bc25a85ed0dd703d437584fe92ff021425a89259156213c2f684fe923f0c2c29448f791ee3802400c415015e021401b8801114d103620680a0905f13fc067882f119523de01b8415015e12d440088f69217043409485ed11f737dc80d8ebe91ef229c2144801900204b40b948f18bb64392474c5c50a55236e2498ecc91af3ba4776806309c521667438edb20ca3b6241bc9df010920ce214914b096212cc3128f0704da1c7c8b745418b8e133a281c4b1096603941368efe89cf44dc0424009801201b45254163828e04da042c0371d15018e39a84448013002484a88328013021471f8e4b11b638f403180090006058c72280ab021a04a46f587c1116e213c273817f031238ec724890b09fe12d42908e4289cf29fc29e8e4912160d7e33e850482c701bc1af8e510f02390419588231bd638ec0bf8a46810b00240558129021a0214031800309ce017428181631d6225fc6fa41638006236c0048063010a02ac08684e70252140c52d805d0f8222d445b88b9206243ec87980f501f6000400280af0416058c70090f902fe37bc29185211c0e453c63e450380ba37ec0578a5b01ea05fc0c488451ce23b84462803f1c8e242c27f44e7801202ac094810d010a018c46d8e891d0637c4224c0610f8205560578198810b018c00488db000601bc05580a7021a00a4021803d007e021402e8a5b164226040aa8809015e05fc6f740859d1e3a1c6f890ff015e12d448f40638012000c27380631c7e01b4473885920a9018e46d84e71c7a0214004800300c620dc84a8e4520aa197c31d8839096202ac08684cd0b121a3c72885e50e0e150422490970a0520de77d8e4b1df20d7c28f8e510ef2393a273c83700da239c46b806d09cd235e41b806d11ce00240018e7310b3010c0534839808618ec21e48378012021441b85890b8a426487648379072000c46d8009010a4224055810d106e04a442c483780ba39cc05780f5106e21442c485210bca23dc0bf81c303bd2346329865f1dc5216e0c389d890b338042338dfa9073021400488db000601bc1af88dd1fea1164326883900ba029c0558043007a043477b900f015e216413e88d101ee0cb487d885a91a33c342398eda90b33c242398ed6907324947478e950a3e1de4749477d80da029a266c6630d1902160048003010a23a43be863b09991bae41c88ca899b000c83588e8810b1df4021806f014d00260048129010a13343758009007a030c71f81b11c82089c7258833a2be138a042c6eb099a391446d8e3d1c9214f40428baa904f00e48904573888e22e44688572899b02140048129099a000a375c009025201bc341c03d0149133608c8a0682b31d6c76440858006021446d80090efa06b40d88159104e39ca263c7210d0d0566037835f11ba239c1ae8ef9124a3bdc73784731d860464190812914050216001808502b21a0c77d415980de237476f40c380da0292042c085018606b400188e90c7641aa061c0c3010a1a0a061c0c3010a000c08c800303623cbc28f831902b2024c500907d08ce23c473b415990b20022061c085001200f400188e90c7610f42e584e318fe1984880852c810b0024266803d11b6000c037835f11ba239c7fa84590c9a182421e84c709ca178c2ed80850356030a042c17d010a06c4061c119025241da042d07120f23b3c09780851dfa3c342f6853f1669021602e847b1dfe3c0c780870f0d2a0cb413e86eb02b6030c47d400982fa236c001800911ae06b40d88c79106605640428deb1c8638ec25a81c321be413455840858006236c00488d7035a05f40d8883318f2056404281ad104f138c86f8c7f043b19848808530810b000c46d800911ae06b463c817d036220cc0ac882700ba31f47568e011bf637bc6fb8651025e1d140428227116e22e47048df521f643cc03680fb02b609d418f821c9d5b000c00488d718f2236c0be81ad036220cc0ac882718fa12d4756491f923e3a2a756d0df209a2c7a63ec05d1bf23b4c766897f815e24be32881990e89209e6f88e891d0e43fc0578037096a018406788271056429445585fe82b301bc1af88dd11ce05647208e4b044e38fa0acc35d125e01747378b21160605644bf8c7d1c0125fe20a80af006e202607a897f101139be7568ea8906731e44198ef9212a4152419d0e721de0174886845d1bf239bc0578033038603d441988371052214406784eb03bd443602e8ecd1bf6440c01b84b5015e033c413884501e943be744845d1d0d439e03788dd11ce403c77b80af03ca017c4928ead082a11cc01b8e77025e03d4404d0fb10113ab676982271d75249674784731d0d235e00488db00061df446b8deb1c8638f472489251c8a) (q (ReplayFast.packedGroup 6 0x2c600185ed0012027c000806d1262158453f40ada1a240fa031c6610c6e1c6c3444001800238fc004845b0006018c7248497091a124c7258e451c8602b441b80b10c5604b43e040b1825212c4259817904da3932056c1b1044e3902031c0011c7e002400185ed000a391405880631c8202b407a8e8b1c7903d62f6845b00d60cac6f58c7901ea392c24a8e43096a3b7a07ac0631c821dfc728823f1ca502b632f845b02fa069471e853d0ae5018e3c587890f06392c7278e51224a394a002c0030bda1584004848f0912392c3c5877f0f0a39047288e4f1ca619bc39a806320a21dbc53c83490bc638f427281890b5616745308561035614aa000c0030012001424780011d561254754845b023202b40948df5006e28b2056c0ad00060024002849700023abc2f68119091e3aac206880f0a7a3a0a056c0030012001424b80011d5e17b408c848f1d56027c407853d0a763a0c75b81a50cc63a9c3c48eb520d23ae2000c05f0012001424a849708b6000c19e87c1116a22dc818882921f600040568ed102323ab409490fc815b0004004845b00060cf40028495015a04a42f6810d0f8222f442f88b7109e43ec32f805f1dbe1414258870701ea0d0c25a84b31c0618dc85886891c0a184c13e86d7041a0abc89f434380be37e405784b701ee3b5413e863721623b5a07ac35f203612d42598342815b109c00440018012116c001833d0f8222dc87d88b52062017c0028495092e027c04e86eb1da2046487e80fb01ea09f405680011e02140c39190b10c4a429a407c8d9146d1bae004809f084f000c002848f092e046400185ed02b50d7e75d81190bda1e243c185051db23b6c38390268687380c3c18637203e382219ec009000a1254247849708b6000c7708ecd210a046419e8343012a04a46fd80af096a39cc8688ab0868704647708e930dd50cf6004848f092e000c08c9085013e056e46c8a0c825b22d48188426800b002422d800306be04b419e8061000a056c7588eaf0ca2124c08c87451d5222d445b8def206243ec6fa80f50252000484d84b1096605e41368eb282b70184001800908b61f0445a88b7206243ec0ad849306863b4c08c80fb01ea235c13e800110663c221a1c0030232002422d87c1116a40c421f8061116e43ec24988b3068510ae259909a86873a1c63e8227025203ec75d827504fa3b5c7238edc82b7000c77e8227023243f4760812901f609d413e8f011c8e3c12002c06108b605f40028eb11d5e3a0c32881ad03621d147358ea7117204bc879837102b500160be806108b61f0445b88b921f643cc00281ad03620d0c7478e771d8604bc190815a8687046421582271cda03ec09783428857089c742400582fa3a3408c80f501f600141a1c20b02b50cf6096835f0012000c468880f00be236c215848d1dc63a24001811918ee31d46f78dfb0252216c4ec8ebd02fe39c42918ee90ef23bac776841107260d0c19e88bb20bd10ae77e8ee1023201bc195842a91b7002446d848d03623b8c1138ebc91b7002404f835f11a2116c0018efd023224740d58f05100739d401c867d141e1cac77f84b3213620067328500825b0d7c004845b000601ac81c832b18f22004030812d11b63ac44018df491b700240308003082e01ac1958c7908b607943e088b5116e22f481890fb175622ce31580f50002452a096c12d1d5e124c754412d80c2105c035832b08b607943e088b7117a43ec0968493116637e2096c12d12392006400880f9d561234757480191a240e403581e500be2004246880f1dc5200602f81e51dfa20046ff48d191a2123446d48d19dc21224768435f8012116c001856106be2164212849900de234447b890b000600242b08425093201bc1958c7908b6017c525800300121584212849900de0cac63c845b0efe1e144bf8e091be2381c70585ed0312018c53c8a6091ef002404f8003023223da53fca79141923de00185ed11e22832468c0090ac20d7c42c8425093201bc22d800311a223dc485ca7f1d6123de02f81e50656109420688f70f161dfc400890b1c1208fc70548d180120d7c42c842508b6000c04f81a5033e04642f688d1000617b42b084991b2219bc761878906f20dfc7858f0f0e6a018c3ba8a79069e289450f840f062523463c58e6d067619f480388aa86bf3bdc468835f1d063a2e29e818914bd0d7e004845b06be0434094800300c21f0445b90fb11ae213c77c48d7916638021afc0030f8222dc427811906be3a2c74748d18006002404f88d11d06046476748d1801205f4001845b11a206ac08c85ed11ad234600187c1116e213c21f88d11e1a04641afc0031df60d7a786ce8f1cee14f4097815c9df717b40014ef79dee3bec758878b0efe3a9c75b823f1d713bee001806b065631e403084170012116c0f287c1116e22f44278bab1df317b41af4ef78006002422d81a5023217b446b8eb10f163a9a46bcd9100c210fc46887c1116e22f4427885f0a0a19f4761878906e23c2c787820d00c609f478448598ac20024001885911ae3b4c743877f0f0a04642f681891db63b6476e806314f2298404f8a0c91af00242448ee30efe1e1446b8eea90b3054c77b84891da61e2c3bf878510b23aea77bcee30f161dfc75e8eeb1dda069411f4edf8f82425c27f4ecf8a7a282a75fc72321613ab608c8ebf0016) (ReplayFast.packedGroup 6 0x8d47e7815d021a04a47e18e390326070c2f6803300be3ec40ad80cf105a21440ef40cf826639fc0ae81291c7200cc0a08e63015e070c7e1810d0d26033c7cd84b102ee20e478882231fb1017e057805f0f8222d445b900d105243ec4218707019a03dc0f0824b04ea0a7e20082b882bb05540998e7f053e3f640ae806b0f123e6c01c8321091e3f0c7d887c1116a40c48a584290c4a18d425a8f111c720104203c26504050c860ae806b014a101c0208f75043e3c420aec29f1fb208d4751815d1f6201bc332848f08b2177c839415d826639fc11a8fcf030604bc0aa865f0a7a057214fc517046b05540998e7f046a124c24684971f363ec47ec80390c56203a11ac155026639fc14f812906423dd40d882351fb214740bf8ea3221601041118f108a3b39fc5238e38889301040ff4321846a089c7ec429f82aa08248a08f750156069c751835d06422c0a0aacfc308b605040aa8fcf08f611942388fd91f623e6c03788dd0c7620e445f825f8bbe19720aac45b02aa3f6411ad0991fd1055622d846708e63ec47cd806f0086147c0538fe503621e1c7ba4133807e04cc7e781ad02aa3ec4037848d014d05560998fcf0282398c0308235021a04a47e18e3904be0a7c7a190af02aa20147f1429f82663f3c11a8fc304be050473181291c720434224425f88ba0a7a11ac1331f9e06b401f825f1e8608d4055429f8a423e6a12fc06d014108d60998fcf09263e6c24b8fd91f86050473180610ca2116c3a288b52062021471c803f044e3dd41118f1104ca0c1c0ff4133807e04cc751806b033e02840a08e63007e04cc751819f046a3ec4030806b021a04a47e18e390bda1194057910904be3d0c8578fe3100a22dc87d884f01ee141413a870d20de3f6212fc4651dbe403425a8f9b092a19f47ec423580d6028408681291f8638e42f680a702b73f0c22d8489091e3e6c7798fd882673f0c01f81411cc608d47ec813302b63ec40378199891e0292099c5ed0282398c08c81530ac204a471c80af02663ec4037848f11ba177c2ac859b0b56424c2698b23107211c47cd413380ba119429e8199026508d62f681411cc604640c4805d0ac211ec11a81291c7202bc12f892f1f61097e0a0806f0a2e3d0c85786731fc6086438682ad04be112c592425f80de239c04f8a79150108d62f681411cc604642b081410a2e3d0c8578a7e82b717b408c8561087e056a0a0c069024e05047cd80430f1202940508fd909263f3c11a851d1cfd08d6034812702823e6c3c48fd90ae638e402180a51f86124c7e7811f0bda070c85c89f48283049c034880308b60a7c7ba825f1e86200405081ab0362069473f8fcf1d461cd445a8141115a40d411a8e390ae63f642478fb10cbe109a0a0c29f1eea01a40938801014206ac73f81b11f9e00e4401845b0676452c7ec863502823c4239ac29f1eea01a409388010142069475181b11f9e06ac73f880308b640c482b8735046a38e2400c25f1e86200c22d802900823c4431a822310023f62407c9df2295097e14f8f751006116c093806909ae0c9c1488fd90ce608543158fb1063e0d14751825f0ca70284273c00d0215097e0328415035606c473f8fcf0a7a097a14fc80308b601a46ac8d5710663c4402081411fb215cc32982271c723d0c19382910c1219cc10a8203040a3ec4166826304ba0f041a88ea300ca1d142738fc2828301a409380410142200c22d8425092e123c31e8fcf1f623f0c101820504ca0b6c71c8053096a050473f819f1d46156c08f853d145d050601b817d053e05044564803824e01a405580a50052010401f803d1e2239fc71c86351006203c7ba8833845a087c7ec84d71e85203e0d884071f9e3a8c11a90372295200e0348127014a010478880ab10063f6426b8f43043e3dd40d88fcf08e23f0a401c22d08ee3dd40d88fce828340d40e181409003123c8a589df1f611e26021849501491cd601c8429229612c431a910704ca3c42329c64d0ca60c9c7a146eb80d202822ffc291021515ce05a803d024e15cc788826501c115ce034812704463d0c14890c68a3b1e2c0d58f748a2f3f3c11182271e223dd483f87851fc9140e81e80d0853f00e421440ada09a12942cc84de80130a7c48a40058a3a145a000c009015a0004722848d000a3922213c06522551036338906c868700dc25a834286bf21bc40843438a02231c4629031214a17fa19ec2cd062508fe338821882f3149c18a416185aa1f5a09ec2470c4504b62d185ab09c903ee058813d02c103e62d485b309c102b60568001887e43dc00040f58c261b4a05bc0b7049102c602e80fa815b002400180ad01ea046405840f581ea3b8c24b8ee081eb12342478efc8163002405688d1000201b422d8003016203e4498832b1dce03d46fd40f980da116c246893106563c0407a8dfe8163002405688d1000201b44f08009013e0004036845b0006123433982191e0a01b44988f010e1a200c50781ab05563b041bf8a04815b000c08c8003001200042b0806d01620cac09685ed01f23b8c24a80ad156103e6036845b091e12243398e011da6086405784b504ea13fc462884501f104b6000806d065624c427180030012000403689310bda19dc22d8489025a1c3428288c720621e2c3bf885911f6021481d8e08825b3b5c7798e0481eb1c3404284b51001))))) (q (q (q (ReplayFast.packedGroup 6 0x231e2e280df052922ee3639032916724ac44585ee915b240c3e5485f90ba130242dca8d1622073452d48598d56223c428d0e104a5210e161820b102221d4140483787e22b82419c6690edd20c64998ff1111920be3c8882d902a24d2410c7610f91203e1f788098eba1f22401c2c30261200679087c18cce085a3c4c78f102a249a3a2c8cf12711cde440892a8e6b191c10046f7924e20543ca469f8a5201346fe468b809607fa32bcad501962a52312c63d040115ce10081ff0c12002c10c455d87e60e2420945498c7a1516020820280ab123c84a403380e23fe2014c055005200cc6f280091e8608842a28f10801301cc0044545805200cc6f28229067e3f6228ec649009e080a214c047040501560198de500aa3d0c21482291fb110a60198de500aa3d0c21482211e21140e245868e885300a419fc63d1d7d0ce6025842886431cdc16c43118096191c1888204853b09241e04055805219b473180331bca35646ab82930432085c00a800b00aa1c8c7ec8231045e3dd4788833f067215cc1e0825d0d3e092202ac029052619b410c807b1f62085c0198de51ab2355c14e860b0e0a178c1fd87590a3a3f6402a863d0c763c447cd822b005e3dd419c84111c8e0ae4086824b22763f0c71c84b5015e140c190451d80520a4c33682190016085c0198de51ab2355c118822f1eea3c4419c84110ae609bc15c429d80520a4c33682190016085c0198de51ab2355c28e8fd9046208bc7ba8f11067e0ce414e451da16200a202ac0331bca116c23180550d15145e1848204890f15242a285b4885318f41a0c30704090cee31a90a6864318d482e419d894e1a420c5c6650d1503de166835a816318ec248868c80bb1994243910080ab18ec7cd40299fc600cc6f2805d00520c847ec80b1031638e402480471f363c44110822b0c6a3d0c7ba84d70a32398c751805506763f0c08b80f683170c847ec8029001600cc6f2818b1e860884788804f009618f47cd8e7f033a3ec47e1818f028106760198de5033a04747e1419d868200cc6f28059033a0242202c66509161a321a0c0331bca06040ca8ea3213a3f3a0cec6651042213c7e184b50a021c1c344418b8066379426b906f1cc609d402a80af021e29bc7d8818b012229c440e418b806637940c580331bca146484e8f75033a3f3a190c029001600cc6f28229046208bc7a18f751e22013c02580471f3639fc71c847906823ec402d83211d460d1410a82750522398c057810f14dd0c860198de503020c821a0c62b0066379423c82311eea08a47a18517222e398c7518055021e060407bc0911546207a02ecfe3006637946ac8d5700ba38e407b83411e2202c47ec8229046211bc7a18f750c4a3ec21a0c0331bca08bc7ec80b181623ec40198de5232e3e6c23a8fc281ef00cc6f284290a3a3f6407b8f11044208ac7a18f750a32062e0c28ea281ef00cc6f28d591aae18f4102820307ba062c75180f71e8608947ba825d068103de03b80f68683062c751817d1ab2355c17b83c1080a0d041c9418b806637940c581811eea0c1c73f451d80663794214817d1ab2355c1148231045e3d0c7ba8f110a3a005c03b8ea3030239fc18381508a3b15cc8a38609040a080c17b825d051e0f0419f8214885300cc6f2802b1ab2355c2148fb10a3a398c02a810f0122207c40e8829108a15747ec8229046208bc7a18f751e22189603d8673228e15ce131830103fd15760198de5021e02bc02a855d1e2208847a1807b0dee41ba2aec0331bca00ac31e820304960344258855d1f3612d47e1455d890e10f228ec0331bca00ac28b8fd91f86135c08e8f43044201641128f1101223dd431e881f040a40c41848fe5232e44847cd451780ea00cc6f282291e860a44263c673043110a60198de5064305047e1429d840a080c180826f84ba0f020a0c65700b600ac08e82350e8902c60198de508d23f0a02ec0331bca050478882211e8608bc7ec84d71cc601541158f750a323a8c0178fe300ba18ec7cd8115030a09bc13a8fc308ea02c4418809080bb00cc6f284d71cc6015428c8ea30cce3f8c08a818504de09d4190914d063e017440e829d012109be28c8ea3006637940c284d71cc60454837807b1f62398c0198de500aa3f0c234826e867700cc0c28de486433f8c26b8e6300f63ec40198de50a323a8c13a8fc3022e11a440288b721f602c20a0c0331bca0cec7ba81411e8608a4190433b8066379411883219fb209940ae41419ab2355c0a08265040643ac304860b05ee451c1478015042e092419f83c084df201411acfb701210506180814083c305347fb41df82ce04da0c9c06b1ddd057631e820282b7142486240f38b960a5202ec05d108a021c2ae80f282ab168c2fa414184de07fa099c50d026d04be33084c681ef199c31e914d043208148058202819f1924102403382aa00ca02fc649040500ce019814100be43dc7a1403380be3d0c03681331cfe0504731867313c6086413a80331c7200f409480a5091212342478f9b1f9e3f647e1833b114e21143c58f75068a3a8c08c80b0806705047318fc30226017c7a181331cfe00cc057806d019e17b47e7848d11ce153c751805d025e260440440cf826639fc0e181411cc63f0c089805f1e8600cc057806d105e12d47cd848911ce1f74559405f826639fc0a08e6302aa) (ReplayFast.packedGroup 6 0x249c43b83630e8638f2260c4c10b2217ba71ec1f304a637be1cf82ee906f216c588886d071638f2261c85b1622186c593886d04de20dc38387eb09862bcc1c582a914b61a3c50380ab0cfa3912261c85b1622130c36f861b164e09bc56686ab07a61d0c33e87a71fe61c4a41bcacd106e2ca435583d31bde1eac2db85bb164638e63f586309bdf2b8471c8911106e2ca411e86ab07a624a443782531bde2c0c1f6823d125221bc12983f706c607cc7268af30dbe0e2c2618a5b1646178c33e856f0fbe1d5c3c94def870a37ba41bcae10d560f4c41b4e479c9a1eaa71ccff11c8d37ee37187c691ef0b0c1b482ee90db216c58888f716520fdc30d8b2704de2b3435583d31c8e24a44378e3908260f5c57981f31bf6094c503823d10d938e61378acd10b62c4430d8b2711ee2ca47238929102e0fdc35587eb164619f438987190dbe13ec2788a07163e38e42f184a514b61f7c26f84e50cde149408181270372153422c48f78c362c9c1378acd0d560f4c42d8b1111ee0aa45708837906e1b8c7238e4d847a2484494887310de205c140825304461c4a47bc61b164e09bc56688f71c8f223c54648f790b62c441378acd0c362c9c5038dfb15e60f5c1e989271256205440c8a8d0b86031452381c903e204e41898319059a1cfc581902311ed37ee0f98a8d148f1aac1e9888f018a37ea404c8190391186e1378acd0c360f44546461b90b62c441378acd148e1fc43f787e516462c945948e390baa296c4048af3151a0e2c0e98a070d1e19f420482a915c220dc11e86e30f9637c449b8b0310ea0b34142828101da082430d835906ae149427148099012216c5888a470b9e09bc16d87ef164a0f6c566868f06f219f40f984111d8638d610086470c861802523c80910b62c441ed826f159a1ef436286cb164a391c5918e3914b6291c59483f708260e2c347820115e619f40f98f0e948f216c58883db1012391c5918e3914b6157458185cf1c6a391c59185d51012216c58883db0f7a1b1459285cf0c5a1cfc1f783690cfa291a723c8090b9e43b2722c0891bc1202642d8b1f10122c8c5888e098fe223ee2e490ec90132024546486d85522b82404c5cd11f624cc1378acd1c8a216c58883db03a6073c5038a5b05522b8411e8e47206618b42ae86a50e7e2c0c1f6886d07ee2ca42ea880890db104c704886d04ad391e57087ef0fca2c9459486ad09e21b8c2ea8837115923ee1378acd1c8a216c588886b11f61fc43f78b23164a1ab47218ae1151a074c1548a069c8708f412b48fb90b62c441ed826f159a23ec35286ad20662c942e48a2f96462a340e982b5140d23ee42d8b1107b623ec2e6862c91f709bc566885b16220f6c4358e4511f621e439f8e0914b628bc2e48e39164528be1378acd1c8a216c58883db145e390c5914e4581962a32721c73f10f221ac42d8b1104de2b3447d8e091c7b296c71cc1cf151928be39f887910d621241ed87f1145e2a3406585c1039223ec7048a5b027638d60758af29c130d8c2ae838b16062bcc16181f305dd23ee20983f511f6095a702c5bf0f7d37fe25284ce945f1a9435690330fda2c92436c87710d9216e42d8a2e9bf7438412d4df987360bc242dc5c510b523ee11e8ae090b723ec200885a9bdf07cc5794a378fda43b2137c26f080228dc42d481b9036246a551c4ad154537ae0a681b2841f083c8694a37920609bc517cb2303aa2a32361c6c30d76188a48ec3eb11bb175c51b48bb8e7e14e2137cb11151a09bc6f58b2284df28bc5948a8d16220f641378b270fe222ec2e48b25206618b435286d10e7e2c7c46e8b030aba296c15781cb140d23761518ae10dc620dc18f875d0f8e24d449b8815102e24741b188dc923b2474469c4f50e2909be58882af04dd1ee63f984458b0617ea137ca2f16522c441588b2505462b843718a8d140e072c52d87a307b21a3c33e8def082210246f88b03088a09bc30d82cd05aa2bcc3a183791eda433c3aa461b86ae0d640b688d284df350c6a08f6b1e7e0de410f8af31e120b34137444596220a8c5708a2f16520ac459286e30d1e19f42088df1160610245468a070396296c1ec8df906f22bcc16684451a86350489d83c11c6a1ee40888e60888b19b449890af0e0a05a430d81b906b615f42224df99ed600248578e57022a36b26f8c31f04160dc478e8a4b1ed537be570855d1606408c3ae820b1ee23f848bd8f40945f2a3458883d907ee37bc59187eb0bba0ac415782a308261d645928a0715c245ec0e58a5b0aba2c0c3478a2e9bdf2c445468deb83a60abc503485f915a1c542c8885f11fd37964948d91902e28b26acc5ef1116246246ac6e311a9355e2ea880e98fb049c05e4c7786e2082c78e4ab181b62ac25d5c37308052ace37187ca956303540134aa381fe02f2540c5a509a529fe80987a88e6f100c4f887aa89771cdc25d4a718cfa1e4a45dc5c9117529be10b81c70dfe138a525c66d042d291e3ae87c9105a1e3a45dc7ed117528de3ad87c8945f19f41058f40945b19f438c47a5a0221e92510c5090aad27860a6873f062d25fe1058330925f0b0c3ae820b0662221449a880e923b1c1c157868f144219f41b88f70922b15f4849490b829a0c5a481c5c511f7160c84948f78eba237633e878e91b71b8c45648d78cfa1d0c1bc8f6c91a3176c467c5c50bf1)) (q (ReplayFast.packedGroup 6 0x30407c4c179a52088c6524be19942088c68b49c58b6616a4851481f98e6088c67641c5988a088c61e40e384ce2ca202fc05f1a35034e23c826e8147118c137405f8b6616a40e284e1103e038c0698c170092017c24481c1037e107403780270c2207142d485b31e22139422c8129117e028c69e857908f634b240fc0e300be1224137405f80be071407c431d837e07040f5807b004d038e0e280f901a6305c071812900bf2f840e2805f191216cc2d48221195a01ec15340e38b4216cc26781c500be32240698c170b52038c005803d17c2088465682a7926213920e2c05f1912034c60b85b30b42070409281c500ea0a9c08584cf0522038c656803d063907160698c17024a017c644833900d22f8403981c4867316cc2d481c102160a6426f42a781a6305c0248125043a017c64481c100ea042c7888291054e32b488882231a7908762d985a10382039c0708049099d066607684e080bf034c60b8265008e16cc2d081c101d2017c26740d3843a30d40cc80d317e232b20ccc9c503322f842d985a1017e134c22d847502ee33c2069c19917c2016410489c5043a30d41128fe919a618f419c8c4901a601d40388d0918ba06040a08d4e81a7271419c8c490c7a06645f0802b023a06fc0e0905b19e212d40e1818f0122207c81888292242034c6a9824b1dd13bfe3328688938b06645f08c89138a08bc69e4bf1852201cc4988bf0938b087461a89c509ae32b24e2cc8903320c761108be0838b08846564199843a30d42d985a1017e134c2d48069038a0a641488127195a137c20f89251912088c69e821f19a60c740cc900f1dfd24960df81c11f6d087610e85b30b4202fc2698ff317c216a407684e1201e33c425a811308b6123c2468d3d1a5a2494042421d8b66168405f84d31fe62f842d480ed09c2403c67884b500de107c272900d195a06fc2d781c1138a009c01f80411912088c10e8d3c938b18444e288bf08e634f2807c06f00863f3c2448611087940367f98be101da16cc2d490af09c93fce7f980ed0b6616a427280ed0b6616a4149900709c1145e28b8205060e14b27f9ccad01da16cc2d48fe90442322431e8ebf09c9353e75f8d4e9fd332b41148d3c9dd7047c6a541c5838201a40e24bcf97ba2f3c1374c0d9cca429a5f8c5b30b522fc24b0c5b30b521c7c7f9896105222fc680384de92c31cac7f98729181a049c4b08bf0981b1cac3948ff3181a16842d485f91a963bac08f8c1e9dd7070468b8ca117aa01a408582a71dd63b6e1118002981b16842d485f91a96048408d8c0c9a973fa476d4cb9891a137a4b0cd4b045232e24adc5c307aa1eaa4a3d00d12b6251c0ed8960a01b25e4805c1cd1291401e03d84c69ff321bc44f4ff7991a08bc6a04ff38e3e3f8a7f4c9e903aa28327f1c5b30b52139276dcedb144933861378ce11fc6118423b8d0099c33384676846b19d13f8e7f18d049fcb183c30880269fc7117c6944fdf88ce11cc6704fd9883e137a775c0411dd53f3e0df81c1083a010c0134fc388ba33b27dbc1e90082009a7d8c5b30b523e6e03184de9eeb13342ac4f6da08e1b527b5c6370e631cc436b4f438c6e1b5c30986869e7f199c344449f893e09ba5e7cbcf08f211fc6724bcf97aa11cc5e74f2f8b6616a426f491f80c245a2452c44b04dd05460df85a10b5e247c0a84235846a2292790c1bf0a9e05ca788c1bf03824602786c45d04dd3c2e30986da9dff16842d78efe9e13191c7744eff807e14aa77cc5a10b5e14aa77bc14100053bce2a6835a800f07ac0034eef8b6616a420f84e09dd706fc0e0820303d2183c0134c079dd612dc2598c069dd7303425c8ce481d717341ef80ea9db3077476c4ee986120802773c6b90d82188a771c6410c7e14a234ec69d0b6920d62ea8799037a16f441a4399883a1084267425b8e921d3c311425584b60e6412a40818bbe02042744ee18baa2c7276dca051db3074c5454ed79f1237342318f9e9da711d42398de09da33e3c6de847f1f313b3e081845509c529c649a881514e13b3644d84029d770f147214eb79b2e3c1c1148eb28f7f16e445987be9d6b02fc0954ead8d8a133a731c76d1cc53aae0b581b89d5317242ee87e30bf128de2e48a369d471fcc2fd4b1f8b922c7a749c671042d3a3e2dd888c918708f44614e8d87ea0aea745c1f306f219f42088ec29d1321cc4344e878b0617da742c3db20653a0e1eb838b082539fe03982149cef08f43568e758196095a739c67d1fbd39c611e820b050139b629288e706b1398e0b6835a9cc321dc1774e5387ee1f942094e51879607cc1bc82f49c9f12b405e4e478d5222b627888ac9653190c1014b278b861aac7234b1f8fe240ca581c68f1f75152e30a854a95e716fc3d54ae18cfa1c4a52dc7990eba0b0c85d87c8945f1fac4684a07922614e2436c5e30f75216e03b8214906f190c100461b85c20722261ca0703a62a32137c4c3164a216c588826f0c362c9c51787f3159a0ad41558a0715c208f487685c711862c7a261c26f159a186c59383d310b62c44355886d06c6130c5948e4f15e60e2c1c2883714b62c0c591875d0cfa394440a87930ad61f745904e51926a249c407858b0f55393e1b18e458d560f4c3a187a7124e24a443b886f1c79130e2618b23106e2bcc30d8b2710da09bc56686ab07a616ec3d5892910de) (q (ReplayFast.packedGroup 6 0x31ca041c26f011e020c40f8ced01f6118c4774945986208bc612492598b208bc62748ef9a0a08bc63a48058d0209ba247c48f10092296452822b044a319a452cc99044231b2414cccf045e31b2066c2310199207e40f8ca90442321240fc229045e319a402cccf04523262263cbc704462f1207dd117200e19cc4f1807b18b209d41488459063e30c429a80fa891f08c41128ca8833708b41188bc4819b2f741158c8480ab1aec066819b04de01540f5806d1f9e06242478673098d123e02a90af0b6616a4193848f09d1131e17c822d1fbe000a17cc2f91a2d123e0368c48838b05b40db41898e52199c47740558336033435d805502e230fc0c4419b819a1aec02a81bf0b5216840e081c502e2062424784970bea131c40f821f1902000c2f6819b131e334c04b809d0672009c4028c24903f16842d485f5194a32842f6819b194206fc0e0898f19a6025c04e8339004e309c402c1191289071606685a90b42071420f848d063a17d401f809b013a334c0cd8191188517fe0e085fe838b42bc79740cd80aa16cc2d481c5215e2294402826f019a137c2d485a1083e123418e85f5198e00f404d8eeb1805201603681eb1f9e312440f40cd80da3124492845b07620ea4209872b215e16cc2d48cc3019a0a4427440cd8d7631b403681eb1f9e32fc01d90af19ae070410c810b05763c44615824b04da00fc4028c03188222d40578111038620a4066492580da0aa404d8f110431229685785b30b520afe26b84e4838b1aec02a85b3075216a41d881c102e2333c39488a5185601a4093810b0532071415f84132132123c26f41c580d2049c0e0810b0e5209b415181c5124a27140eb4925980601a409381c5007e31040e1892518a605fc4eb89c5813a1a3a0e2c0a5038a0282492c069024e24940e18c41007e067c0504925824e27a2452c0550d7605c44528cce923f018c15048a581da16cc2d484e50c6e16cc2d488a4917f09b407048a5917e123c270481f999e330c2308cbe84e3190c1388202838b125c0e2465592fa255c0ea8992838b06fc2d485a10382027c2fa81c5131e264c013432b8cce22ba108c1bf038226e44dd80268313321410f8ca882e305c4116822718cd05c66368223193101562d485af02e206c40d289c5031207ac69b8fcf0ab2015410888e719c108460f581bf0382027c04e8f11004e45341c4894112fa07444ab41c59db2352a02ac1b10b5206942d78d370ab216cc02a8f9a831305c40d281b10b5216bc0e281890c6e123c7ba8054831327140e2841f124a05c40d881ab0b4216bc0c4852b138a05c40d885a90b423f3c24485f504de15b44c741c5938a03e409383388313305c6404171831206fc35d8211189e01ac0b9817106920d141958c6717f619540e28c850006207c7908c8108f6229240fc5350b6616a42d085af21161554233806711f2438c63946558e563252108c5b30b52070432a832b19e2084232ac1890b6616a4034806d00de01ac628822318b2018c27442118b6616a41088c35098f16cc2d4812709c10be67e18d04842306240e282110caa0be41a2834906561aec7908c17098e247c053826f00862f84238881e923f088c6088c170b6616a42d0848909a217d45f0881f096a17b459644c78b5e32a4878826f08f6328217cc5b30b5216bc62c822318a242bc69b855f0ab2131c24682f909c919560df85a90b5e05c462c822318a234dc4f1855e84230cac0df817318b22fe41118c5103d642bc69b8fcf18be318462a86551892315c1088461042a09d4148891f1845312685785b30b52131c4a3c29109c908460f58fcf18aa42bc62b846104de08441938219184609d448fc0af0222247a108c5b30b52070478882110136042c27441c5837e0ec41db8637203e07140b98689128e199c1b049478726104463146bb8082038a0e2c68f0b5216bc24784970aa906264a381c50d2e322435d81888ec7075c4ec41898b6616a4624803f00820ea42d485a1076e06242fc85f508221d8c85a4c89928e071434b803d007e010402185b30b5232240c48c498156049c27241c5928e002c01e85b30b5207040e28c4919e31c7c4b082b50556042c2724c498b66010c2d0803d007e134402083a9076e312462e4c898b660ea42d485a1076e13442fc872b1893104436c83950f5e0c6a61fc7290d1d0626005803f0b6616a404d8cd30312123461ac33909c107164a3800b007e01042d485a1189202ac6448c3508220a8c2fc821919a605fc0c48c3f092e071261ac03d007e010402189610b660ea41db81d71a9621fc61a4189831205fc6214c899892251c01e8041001633c44b08c8899e302ac2d485a10382104415185f9021633c4247848d098e11440008c170312334a678c1c1021603e2669c5fd13b132263048947007a010c64488b10da532264a3803f00820ea41db83950ea20c6a624c947007a00fc02080430b66168415782b309a2312430486d319121ebc075839499130ea41db90b49893251c01f804107520edc61acc350c7e42d261ac3a9076e1b4c85a80110026096c1ca4947818230d4053832b0142312464481c1037e029c2d08eef004e16a407c848d128d32b60df81c11fc9251e2fa8946991316cc2d482b5055e104462e88b10912138262ec3a90b421b6436b863f0c5931260df81c10c3a187c0134c3580de) (ReplayFast.packedGroup 6 0x112c2714c578b3616ac26a4c5583de2f82540c59915010ca6194828098a701a40524c518d5630d611e825286d7214c439820b06d630d2627c5e30d4502ce059852a98930b040984279873e09e41984c43821244ba620c7ff0f6d30fe0f8831294df39fc5374c3d829a0c4a61ac97f073e09fa615c0770431309e81686b4928b172c4a24c2587d22b9a611c14d0631305e1b68b0887770ed41d383bb027930460a1802697f70c5418b804b04052fe640b889e97e31aac5ad4bed8b7e170c55a4be589561a425f0c2cf004d2f662e58431119214a25e7c14d121123be3b588ee9797172c2674bc78b56137a5e2c4a7095209225e1c66f0ee92f062d085b3043a134a09ed021027a0f025cdc3e716112e66023815c96db011c86d4af387d22bca58fc14d07252bce1f38b6e95670b441e0464b886a1d4c32548af915e0c6a53ac3c12042090c31149c588423f624ddcedb1e6926e62f187b692c301b410a4947873e0a024a2c431099d249605c8248921310c42c2852e85ef0bdc1e048ef8ece188a0cec2430339239e4378eba880f011c20348db8d5213d480888be919316ac26748bf8d522bca45ec44f09c522be1da82728ddf1bbc3798622914b21bc12b48598bbe1392422c3f111b520e61ea8858868711741a1453d87e22aca17cc4a50a7909c613882f890530fec731482186f239120a0c469028114fe1f7853e903f176c32e481d8b8e0a5219dc03b06751f6e03c8f208e7b0f6c729473187924022320c3db163d17fe24a88388b5f01ec4734207809e081a2afcdef04a115661ef814d0ea20c5a29fc5d7104114f685684d0898b1ffc5c243299fde1f2c3e38595065204c2221c44309c9127e36887bc8887431c03a84de866f131426485b4866b0cdc1cd8334884f172c252815a863b01c40bd42a788e609ba138cfdf19fa118467242118abe17e42c4419b83aa28fa0c6c4a104dd057e2d483b1076e16bc39e87af0eb10546023827080bb18dc8b3402d80be00b48c285a9115e199402e86df0b66137a02ec0630656017431b8083196227146988d5f044a099c66b8ee90ef63572066c7331191017639486371e7e015404187290c6e01740668bc317822f640c18bc70b520ec41db85af203e15641b08bed065a14fc0da8a74819b015402e8bc3178e020c5ec87290c6e0eec2d483b1076e16bc0878405203e15641b08bed065a14fc5cc80cd0422018c5f287df17361b8c5b68109054103364dc89bb00aa1ca431b901f17da020c0e0800b12120c2c0a5839080bb0154066805d080a043e02580e280bb020c3948637037e16a42d7901f034201740a8800b02e63bfc2aa405d80aa18dc02e40cd80aa020c3948637019a017680f8bed121216cc2d4805d1f3503ee02780e2819b020c77c402d80be00b43218267019a3ba404180e3009e021e025852e805b03340418055098e00b45ee80fb010e2f6207dc055098e2fc403d80f8810f34dc3bf8bec805b020c0668055098e066c492802d010e002c039894502be043408780fb1821057e04180cd00aa131c0cd8925005a34a4043807b1a0a14f42368c85005e063402b8442810f020c0668055098e066c492802d190a00bc694818d00ae16a42d78d371a8e15641538087103a024422d846d11ce3412043c53f031a015c8528845010e1f6c682900713c609d4148831f128a45dc0af42a78106033402a84c703362494016810d0bfe251408b8d16833706fc2d485af00ee0c0c1a29117032b15540bd402d810608bc6408055098e03340cd82a7187a065424085b30b5200b4005804912622fec7fb8ef718ea251c803402d80ae020c1178c8100aa131c066819b054e30f40ca802d083a12040f585b3037e16a42d085af03820c74013908b00e619444a28427117a2094048810d021e03ec5fd42a79902149c3c28c90833708bc6408481098e127c03d8d370efe324a066c055054e066c066882883372f2c0cd8bdc854f0154071848f00161902041c0550b661684041881f0c86038c1338047009e1344398848f17e20a9a247c48f17ba2f1c1138bca854f16cc40f80e3001616a4153481f810601542d985a9080a2fc44528bcb0336207c5ee48a580aa020c2028bf10b6616a4452881f1051229602a8083080a2fc42d985a9019a207e0c4848b09c110164528bc5178e087c5e5408380aa16cc2d48083103e101431b88ee903f16cc1d485a10382190c0718267008e3ba4005804f09a2207c31686d90e3e2584155810b1fc5207e3958e3a880b16cc2d484c717e20a9c2d485b32142131a07dc1c1117d020e202881f04da020c00580e300aa03ec263481f8106002c07180550b52207c20284c700f601cc87444058c6e10147d849c599620884646481f8106002c0718055038203a407d84c70c6e1cc207dc0730255020e02a81bf075216840e08083103e038c133804720b63ba407d89c50db218b420882b9020a04aa4e2c2b512c11cc63948730903f020c2d985a9103e23be2028f9a903f01542638641926216a42d98bf109c9020e02a86090c16190431b86430c7e32b407d84c704320ab404182a518b9131e40f84c717b903ee2d985a101ba1342041c2ad055204342d985a9010603ec3fe88ef035e0144092904291df0ea41db8395029e0c6a07dc3a9076e161c1ca831b020a01140954083979e09bc041822f08f2)))) (q (q (ReplayFast.packedGroup 6 0x154139473b874618b216cc287021a212a09ac1350e760b62425cb8505750a1e1438b408f7b1d0c3d64287a0f20a1c1ed8b3d0bfa15743de82a310960a8c1ed855d15ce2c24371875d194a24d449b888510ea251e1058371128e25fa7e3c21512c201dc0d947bd850e0f6c2fe855d167a2c2456987bd1f8e0fd474190fb15f207cc3ae867d1e1e3c5c74a8f129f8f0f6c56987bd0aba2c24573823d0dc60fbc7e350fd837a2a4a3dec6a50d5a1ef45964fc7994a24dc43a8817050a046438a4287850e41e27b6cf6d1f8d41e658b81d1152529c6801853e93e327c48554287850e2cfa523c56b1a121d6c5384287850e291c15190fd06c617f45738b0907162be483c8a92a1fb0e242fe482d905a1e4a143ca47167a0f6420983f305462b9c584837104160a1c87bca4b1e4d291e59e85fd148e0e2c59f910315a5291e59f8ad30bfa2cf48868a4721ee0fd47418af8a1ef0f4c87b4a47a21a2cf435582db03e643f45238367154d44362fe83f31d062be44108b3ca213438412a51078f021c4a881c82115f143de5848ae70dc61e64355823d065221a447e8e43023e1c52497c16b00d206e2423c36707e224ba1afc1bd108e0d7c0e448db8cfa236a83cd07921ee24825b1c1f316c543fe39a883721d6081c34590469d1b3a3420950fd9eee20dc76550fb8e6a20dc30248438dc608f44214cc38d561cc213ccfef0f32330c13c50f987921eaa87bc3cf1cc33fbc7308595101d1c76337871ca18b0ecc213503f847a0f2c4054bf189561b5a171c86b10160b8c129492392461a5c8624bb997e22ecc5b286ad17712fc681f86a917e140fe81f8b62893f0f8424f50ef87c20f02873c6430da51b861fd85e321a21bec3ef46798dc219e438b50e38d7a1b34477480387da200a868c5e30c4623bc37f87dea12b434484a8b82a1a30dd41b48b9085ab0b541ac42f38b320bca16bc79f05ae0f02730c2c31cc10a061cf82c1050143163048704a16b0b4c1ad4e618f321d7413c43a19cc20e8253ec37506f629f2856c6a50e2542863528e8499a70fec669509d8cca188a84dcb83070229ca84ac36d1701422e7f7853c86bf0b9c16f835f04a1211e1e5884696df21dc1d0484b9b362dbc1f78b7c85c30b841284847908e212c098886f21110a061ac8209050142261cf82dd04a13db631f8f6ca10b178c0b6876d223d41f631e8204a0f3405457c42878dc63de2141c287073a0a0a83bc8172031392e1158e4aa0e705b42ef911e83070b0c499893510f2221440a82f10666060c3c850719d26292c3ef506d845e3dc2067c04f019d41ae3a88bfa976f011c0228312972f2edc5cb8b9c976f1d743af8bb6a0d31f945c250658936128c2268688a0bf0f14129505d878a095a82dc86b04ad2fee1ef8bfb0c01415e18b804b062941563b98f7aa0a3008400980e0a09300f406150478b9613542d58530a08740b402083129b4b089c6d2503f8d622ec281ec63d0c720c6281dc157166940e62bb8509206f10c4822491b8c7e1b52444c889123540d61228e4ea05f17843ef502d86263fdc1015027a1c20962811c6fd0e02188a80dc5090aee172c2188528a027184c36a500d8eba3892559c79f1565402625290909ccb399427e47458e8223b22a1c7450a85144628885b49fff40946a344299fee10a41894ff39c0a43847f94ff78626191c18b47ad87a6095c87087ac97f70c543218bfa9fe703243588254978b2f141e04fe98b9a1b14300485f8b82031c42f4fe58c86248a194c3f110e60ca27f1c0bf0d4a03ca13cc3ed1fde214c13c81309e430fdc7904fdf847a0942624c3ed18913f661fb87e91d053f0e863800b21b53ede3f784129f631b8c1f88fff0a790cee259833a9f370fc437182849eeb19ec38c4d4f9a9e09426d0d00709c5366e1f683f117390a761f88b40817716c405d84ab053936366cd8d8d045a3682797c5ad0b3e14aa790c7e918e537ee3308dfa90bf13d41f886e310bd353e0f88d4e841f05a41074ca587da3292788c41101d529de1b8838314ed3bfe33687049df3178c35187590df623ba77bc26706293bbe3f780ea9dd711342714ee98d863b6e5f286229cc71c0c1504b978eb62e5a729c4611b7d391616683569bdf0f746f744e9894a13a271dd0b10d1237ee33187de9aef112c6bac5df09bd33966728da4978f177c5e348af8c6e18e44574d739ae635d41168d769bdf07f431c83149abf337c6a6822d192d357633880730431194e03486529aa71a2485886630fb1353e09c831289cf01a427380a49a9713e433d871690db1b7c4364d4787e2237269ec6630eea183434442fd85fa0f02698c24317c934b67938da504563ae2694c20b06de366a68dca4b1d261f62684c5d70a79341635284d299fb175c59a4cf18bbe0fec3b68cc699db292c676408180ee0202676c1c71cfe138a672cd9904463782670c3c90f51334e3b687de998f1bd43ef4cc38b2a1f2265fc3c7078a2a72656c5cd0c0132963ae8dfa84f309e43e341c5870e07125e3cbc70aad328625586fb0d2115661c382cd0ab1326621190809927180439f878e98bf17341ef8c5e99231e3c3ab853692131d444844c8985821562642c7af063132063a8816e98eb0fec639c6f5189d31b62f1865c98cf1b143de4c638fc203aa630c3df0d8a173c62fc7510c013176024852a98b3) (ReplayFast.packedGroup 6 0x296a71ec3cb1c7939b603c8e6ca2df183c34642d7837e0b5a8b5c957039e25328b4c3f112dd43161d890c4a2cf295c0e78a88a2cb0f4c3d45161951214fc54c515f960214fc58e5147a28e25e28aec1fb1df90c7601185e5063a1fe43958c5e8177050c05d515b92fa07544ab515995320f1488a431d856a0c72892c5d50ba62cea18ed135063a1c94271912507ae0ac420882ab08121624803814d0af216140a381b30a4a01e4830817aa2ab147c18b51538baa284a8a7c5a70b6213922abc5df0aad452e03c8458a28b005400580e0a28719cc3114da990b211626d3cda708c236a2897cf4d08c63d4a774c62304863ba2766c7ab1fe20fac76640b38b56167405985309d9f182422c4cf18b5616742964ce18b0a128218ec31d0bca338401182b10ff11f5e2d385b109bd0c7601185e5063a1cac1558cf0863b1cac3eb80230bca317c3fc83d702163b3c2c4814d0af206cc81682cd063944963eb8ecfa00a1622167c3711eb1051e00782cf028e40b2678cc5f0ff11f5e89a838b0b11058e286816285a30b443eb4ce18d8e317a62ec6430db52ede89289fc8c9718e431e83148b1317942fe89d9086b073c4f443e5902a1e4a12dc3df04b618020efc5cf099d0656295852d0ea610f205dc50d03bd02ce0bb83188093031c54140238fc21fa437a85e30bca454c4e280230cba139427185ab0b3a12b4395872d055a0acc80380b30ac202ec21a814d0af24514024806f0436069c04c8ce108b1012655b812b01d2003c005804902f6116429881b30cde1cfc1b187df07ca065413744358dea178c27284ad09c619742c48cf11d9e15341c987df075a0e8c21a812b1076410a21acbb701d102ee37a85e309ca12b4255859d0b56138c32e89c51dd61234242812b01d200440a780470a62192c3a5862281670acc37a85e309ca12b42d9859d0b56138c32e879d01763174095806f016605340a780a68177178c27284ad086a128c095843701d1008e8a987e10fd2008c39582b3024a02ec0798561033615e4137912709d644bc0ea8acb162a446458d512f952e2a0c88c8a90a24303740134f0b859a0fec1ab4ce18fbe18648a147d1894a2f2c8cb84de832b33848a54163859e058a05dc5850335008e37a9153020a040c3f485e300463c2c26f85ab0b3a16cc25282b3024e44840cd814d036a4014295852d0ea60c1417d843d0176003c3e88194a243066c1c390049e171cb401186f522a6041453787e909b21cac092812720c6066c802912f229e09ba76dc6430a89077e16781de9b2718247854c5d81d2053c62e4023a2a6008c39681270941008e8a987e9004610d604f819a8047112c8a987e90046128c21a84370dea041453782b30406364c342d12103aa15945484023889a112c8a981030bc61bd44e287e90e4e465c342819b029a06d4802852f070e1d2c2f1877502f61f7c01183af1db5454e3f49134a25f0c1c89740b3816614b255bc5bb0b7a16e455b47d78e961f5a8a8c3ad0fad29be0398a6e8a373b8c36d410b801a002c08545158a3614528a7c56d1b2529d61ee8a74a2972b2c58d83d30f521a0437b4ce1953e07542018a9711363fc4670514982ca06ca8a3c1d512a545161fd913d070e01e47225143804e0eb409b51418ba62b426e5cf9d1f6611bc6e54a6f8bc629bc11f83fb0fbd44fe603805ea24f2c4c0ea8a8e8337066c52c81cf1515066e0ed819a982300fc60880a69e730dfc89342d587f61d9c16a4efd8292014254fc3c7078a0f2454f4e6f80de010405243018602367e06480c5151d0c0650480cb13d10bde18082f69b2b1e741668e6e9b1b36547588d9f044608bc6c64eb19b2a08c41138d8c9b3f363c1148ea69b2b36546cf821f045636326cfcf1d044236b26cacec31d6208946ca4d939dfa364c111822f1b3d364e6c982291d5d3bf677e8dd504423ce289ec6f50bc633c41fd84590ed61f7a89cc1430292310a89bc2cf028604da89aced9140a07544f45131878a0f244d8512f82ee0c242974be1a0422f841e0512d84163c6a3d6c6b10f5944ae1f38330a24f0dc458051259c0a2842891c8c3159525fe1f6897ea243159458a511d8bca29144ec81db1409446e40a856f0f2544662e987bea22f129406f90629eeb13b47ba511587d6400c46e508ba116390a841c5cd0bc6420c3019033211a0e8c37f86a2a1370fac5a0483995f2426c1578b3d10720f6c889cad310422cfa41cc8390bc61eec37d86ff167a263c4c98ad31042440c59f484387de0f2c3cc8842a22307cc569483990722be2593c6e307a22c9a887d0eb00a54436000812aa1431684850802ca2071734846862c90732d0441c8a92a117422c43448399072426c1578b3d05520f6c87d8ad315ce07cc371867d1e2a40ec7874839a1360abc1548b3d15a62b9c59f81f3047a20e2866c6ad0196095284dc287141940ee85886612199392e29e9025117d29f6161903e851f0d34147434f869e2c22443c67b04dd21b63238754863b005c18e434fa076298209ac34f02690b6653e909a850f41e416c828707ee0f6420982a306c62b9c2fe8b3d0cfa15747418b0915f20b0c1f6820b10da392c44383310eae1d7c3ac85e11669392e4338875046e0454141486d90da0a1a00bc01d002e042a6b9cd730462392a72ace411cae08bc6b94b859caa39041118e569097)) (q (ReplayFast.packedGroup 6 0xd0e38388b70a0a10fc00e85b10b4e044c39291a5068634fc655862f1067277c38d43438b4e16c421f88b7234a14140308085114e429400e879f0f3a32f43198535068620cc8c94343887e30ec0608d628227468c36d406180c2044c1a14c9d84ca1e1e09480e68da71e843cd90e68a0b468c21f87a10f361414677863d0f0e1b4c67947878a0a33bc673843f0f4216c42d3879d0f0e1c1c3858cf5185b19843828c09853213823c3c787116f10fc3eb47878a0a33bc31e8ce723461e843cf81e90cc2188c3c38c09096e1c8c4e847878a0a197c6774671887e16c4865450599ce468c00e91b9185a46dc45b884f0db633cc38791b519f21ddc60484070c8e33dc3c38cc10a0a19c45e8822919391dde25b81130a011b6e3d0879b0c86099c36d4505803a1aec83f8cf30e1e46b467d81b108221ddc2f281d70a0946e621f91bb1982089c8dc51bb8cee10fc0608bd1045246e664e80090fad03060208069024e030405281b1093146de0309132a34b002427050318cc21f5a38dc03723491b4e369871b0fad22d62cf85ad0a5119c63cf879d0ce20d1c3b84341916a40c41a0511d8b3e16b429847818f0232aa77fc7a10f3a0a4c77f4d6397e6209e1148cbc8683358c67d88271899012e02583408fa31de41888d3488af33541188be286230c44797401d88b600743e8817708ae4474234846319cd44765eb845d17a1115e00e845b0fa205dc22b8bd319c611d467f47d1a23a116c2d391a30a3a4164330868f0d921f428d1c5b10b3e13440a884cea23b447400e845717be341c2348d18a23b115c00e8c7c9a071e6c3ce87f4999717f42c48a0c944b291488e89e5144a07344fa4c7d99962f5c2378cfe8a9b0abc8cd401d803a01a42d384570b62138200ec04108ae116c053801d083a183c30b820508b60eac1dc854d199a46dc8808b7f9a0e33bc22e8d18803b116c02080a707560ee400e8b7f2376033a00ec45b00820294681801d014e115c1d583b903d2153441d81b118fa2ac421481fe98fb010422d85b1077a029463e8d038082116c1dc85ad03d2009c09b8b7f88b6010405284570a9a1474159868f16fe33ac67f846b1a3133ae23d84651a0d2dfe6818d2b08ce34522a6c54d16fe340c22e8d1496ff11c422f8cfe8a9b338c673846519d5115e22d83bd0b62167c1dc85ad03d2107c22b854d16fe0104737806f23721aec094812709a602f40bb8027234604de885883b026d46ee28f91b6a37342748dc454d88ae427422d854d237333bc66dc1770b62167c07d8b9909a51e061128cd08a9b115c23f84810a9a46e43c0877919b621b469051b98b4e107c0f4859f0f4216c41df86490e3a348a2a6c79f0f3a33ac8da854d19f146d63c08779198221b467b46b58d2a1c2435a4b7fa13a1a045ef4457883e1e843cf81e9236a188c22b91b516fe11cc23b847908b62f5c0f4841f077a0ee42d680411cde080c68a910b107604dc0138ab1154546de41d81b1062d46d65bf847308f2109422d864717ae468c690804100de029c0d891b18f0e33225bfd09d23622f7c02091b50c86191c6a28d3f08b601bc05384250b620eac1d9859f077234642678471096634ac885883b0362086c62d835b188e3fdc6688d49064a0bac5bf51b5a13a46c45ef845b00de0104737841f077a16c41dc85ad03d2080c68c84711a56442c41d8137004e2ac463e509d83d218f484e51b188ea3462779c9e31de616ba8aac0310855450e3d0879f083e450a65bc52122a932d63cf879d0ce21dba653d1b1194e21b465a91b30ef232da8d9c79f0f3a15328d8c41f0f4216c41df85a70b3e07a43bf8cb70e3a191c3c28cb4904f118441351af90da2faa2a6c66f0a9a1dba8d6ccf70f0a33aa8d5c47919cd21b63cf879b061221b284ec7a10f3e107c84e51a9808e0994861c1252185469e3d085b1077e169c2cf8cf919c6107c38e51838f0200a266dc7792306147c66d51a58972429a8d1d1a319d611cc68a51a388ee11ec67351a19a461e04664519da26a41e4506519b833629848cccb17232b0734549519399be1e046b24ccd999a119c2398ce2999b33fc2308ce6981b30346664e658b3e16b47325191891a09ba8c7c5f50eed460e3c0877f199941663d0879f03d2107432486229ccb191c2944cdd8f161dfc66e4c0d8f0234e251ec4b30c5e3034283433b867612cc7324a3587b6460a519ca35147a1ac45194a358d5a1aac51a490d921a14c27d5c5c721d9215625290588c6b18d442a4dd99bb2463c7d584691f71463e236847d1f4937666ec8dd308ca3722696cd2d044a087c6cc4b9984ca147232fc265173118ce32f863296c72d8c5c543a587460e9429285af06ad367610f8d9ca31b16ac2ce8528a317074c54a4683a28a1a0a8c4d1891b2e36bc10f8da2a313462411582251d65462676282211e3d461e2e5852890ab215421751859eee3c4c10f8f448c0b0f6c30251838fe218b2814c5c30bde40a429c51818cfa0dc43ca490b859a0e1c485517f87b61fbc633517d8b7a27a28bdd0ff22f307cc00151778dfe178c26f517386ea44528b8c6cb0e9a1802216c7e5085942ee3cc823d217614f272ac07320dd36a66d484e29ae735cc72a504983fe08040058609229924260a68908a06b04a48244bed8b762fb2083c1072069157e1e5855e9be309d46f84a5b87de) (q (ReplayFast.packedGroup 6 0x354433680ae8097007407d80690c92012c6258b991832063c0a04069803a416408e801d19b6169c2cf86dd003a01a466d81130332034408b90590f361e743fa87d70cd204da0ccc79b0f3a124c3fa8bf28227007466d851d05660ac408985810b0a2892089c01d0a3a0ac408b86a50b62169c2cf8199234a044a0ccc01d022e41640cc82698cd21f5a0f2c5a70b3e463a0ccc01d022e4164324841d0f3e07a43778674826f464c6a64117803a336c0348649083a1e842d883bf0b4e167c0f4871d090a12245ed80d119ba2f7a089d18f0e5d01a6034801d01a2336c08990590c9207a408b811da13a40c208bc07f0942450c3c04113807219dc034807f003a416422684a081a30074324804f0b3e16b428b4085809614b2034c01d20b21e6c3ce8039092201a433680850b021fd44138d4c810b00740348649083a1e7c0f486ee80f70acc1588a2480d3007401c84850fad00e666d801d80d20074803807b0a0900760428069213a00e4068801d022633bc65580310c5e12cc85388ab109e045c1128cd10f361e7427f85010bca1c1c6a684110ff5045e034909d007203448d18117023a30cc8d48c12822701a401c82290462329c64d40af845232ba042c069213a468c09b803900fe01a484e8085094601a401c91a304621b6c66a886d067d0216034909d0072468c2d886db1a7e08a465790070ce601ec49882911b5101a68d18069010a1b6c685408580d2338c0428d070c56034401c807f093a10548d1801d0b62169c3cd84b322aa2ea44e188a7046208a46628c9f10da46946878d0d0d2a193c3a24085807201a4671803101a2468c00e81e90c7a0214685862f0966429c45588f30226092c0cc8d0d015e1c1c85841998e1609a2089c06919c603440428d0b096600e4018801d0c5e429c453863d082a1e843cf81e90c4a057400986230cce0d0464f8d0f044a0c2466240af8f421e7c330862313a21c84689408580d242748d186d30e4e344a01cc03900d242745e985490496338c31e80d1234600743d085b10b4e1e740f486db080e342c605862f09661c6c45588f3010a1c1c3858c2d1a1902163d0879f04d23434330872313a2188a01cc0d100d2007401c8ce317a6341c0898d0b09661c3c0578c0b010a22ac427811f0a0102be8d18c9c8073468c01c8199015e1b6c5f140af83ca107c8d1879f03d20c441a187850efe35546b086d3015e19bc3614343883e1e842d883bf0b4e167c0f48d2f1a6a190c3bc871d1a71079600e9190833300e48d181378db634fa01cc41f003a1e843cf859f0b5a07a401c8199026e350c33586230c8e46442944137803a04dc67a919103d21e7c3d0841f0cd6188c32391ac826f01041d983b9026e278c1a181e48a0b24c4215c291229d0d0e037848d0436029c88581b106b507960f481371cca450a09bc0d109661c3c020801d026e32cc0f28d33068634cc06891a30b4e167c2fa85ed1462046408f8c392352306a1a1c10d0252306c01b85ed14790796037848d014e089c0d88cd8826f07a43cf87a1083e19ac09b8622833300e420f87a10f3e07a45ef8be70cd6188c32380c197d61de43c28bef23662f6a01cc0d1003a1a54385803917be2f44313864f096603045de8085114e22ac479884f0d6606645df81e517920a4480341e597a210540f2822711da2f343a091ae83331c2c3bb40c18dbe468c8d4914e80731b7c01c8609018201bc2d88e6f08b2049c42c40c18072191c2d6859f091a14a201cc0c10082080c132806903d2066402082030496169c20f81e90b3e1e842d883bf0e3a189c03780d109661ad447a9053010a10ac60e80390efe1f445fb848d1075030602080d10e161a5400e8cef0c5e12cc09b8203080e092c0608c12826f01bc020841f077a0ee42d681e90c8e22d424681371cde009c0948aa28683193433086630cce34346888c9f0d2a1ccc0f288ec867f35543bc91b3005106668da91a681a301a467f909d1a3202840348cff213a346420f87a10b620efc2d3859f03d2191c38e886d234102be3d0879b18b9028669087790f0a348c8d98d1480d3468c28280690142346421f81991a421b6c057911d0d160c1c8d840af8496141403480a11a3218ac00e8d1d015e347c34a870904ca303c25c80c1984e1c6a057c069015e099460740af80d23474125850501423464315843f003a16c42d3803709721c6c45591a51056328c114822717ae33240608c2f015e044406841998c5600742d885a70c8e1b6c2038d1d181e12e438d88ab11e60cfc12586b51a3e46946518229044e066219fc64704063c240208cc904622f5a0cccbd720fe3322050c43f0fae01a431e90b10e42349a034c8b7067e22dc2828069096612d405091a3087e00742d885a70db61c948d28d3f183232bc13284072352089c8758647186e33541838341236d02868d1843f0b62169c36989df183101a645b85052346066403486d31a7e18bc00e8eff195619c48d48833182501a60cc91a3087e00741a18ba709321274020867100d2049c2c280a0868722dc0cc8eff23461b4c21f85b10b4e1c3c6578229044e2f8c66a80c109c106661a188b7234610fc2d885a7234a30ec0cc8787235230041148227177a0304602478798522fd411482650f0e2efa0ccc43f0b62169c0cc4c3b887e16c42d38c1313bf011c13290c309c1) (ReplayFast.packedGroup 6 0x6c210841d024602b2012c269132613dc4cc4021856a004e003811d083e004c20e802101c202b2003c26913261954003862b0f021522003c6550c2e183c34686550c3a183c012801b002600840cc86d7056a0aac07180e5014a001c001871b0be205020ccc1990caa107c20e8fa11f163eec23084570c1e009400d801300420aa400382031375115e4e389a7002600840728e2f128506663498655023a1a9422b84770d92066433f899888ef1fbc39744578d26195400d801308ee115c15a80a50e35066632a80250036004c01084b9056a0aac0728007033112e625c871b0d93269c4e386ad139512e620e8f890026008439380030e4226ac25c86c88e4f183c00982028e43004c010824d0d9338b409480e48d871ab442246938c561dda343cdd304423cda32ac505083e09a44c986170c1e1074315916b013e1a2424e462b856a1416134874488af271c4d386b11399108e233847f1b6909a608e8340826f4094702411d823a04dc4c9826907331fcc4684269826e264c85c85830c550666009860f0406000c20e8141049a26ac25c8f2904463e220a0ce0f044638b209bc727028204dc39c4141856a047209bc1990d86047437c8141026e175436f84231272222c2f783990ac209a2211d1690f950e662f7845704dd05068b5811d07320504275826f083e107404f872309390e660cc8986828306640a04137823a04dc4d242719eb23d2c2308f50846b36f43c18dc88333108420e8bcb023a1b243528505026e26944cf819912663fc42dd87ab07a625a20ccc5d5023a1b7c3e583f10df225ba08ec779046a066413885c5023909c630b860f083e10742d08e390c56161c343827104dd06664c981990c2e183c20f841d0e8a12ec4cc84f70d121a4c13741998ef208d40cc87210fa20e6432a86170c1e107c20e85dd084618ac2c3868704de17e42e384771f423e2c2308fba884717243c583a920650e663e8872103321de411a87d3073217cc2e687fe87331e74211805f073211dc3f186548fa3066430e860f0daa1c8432a8ea90ef11e0e2308de08e431de40cc879d046a18743078421083a1c843c187eb0fca1b543e8842300be133c23b47d18b96267c4c98561097615e44b48987223226323c1c60f046a185c3e885c509761614343878304dd1f4639087790f3a349421147218bc61de20ccc1990e420abc32a41998e421de411a82af0f3a185c307841f083a18ac2c3868704de09c40cc462b8c56255a390c7210ef11e2e2e4811c8f0f037c827419983321e0e20f841d1f1e3e942308fc08f0313dc27589d08eff3b4c76847798c3a185c3bc85db0e0a1dfc15486548eff1de42ed87448ef3185c30e8705083e1084604447788ee267a3bbc6170c1e1a223a2c7271325117e30e860f0842107482884d100a6173c36a4235846a117a393c72712ad1d061e488be8e7325340ed897c8e4f074c4a047218bc6107c00d842100421ce426f471b883e107438d8ed708c21c762378db68e37107c20e8f7d06223e7a384c02318e51b6e3f08c748da70e142094137883e10842f181368d8716f42dc895e8d6b19f47ed46b38b96053429845058b9e141233ac675225e36b234ac7e510710bb65b782ec8c6b0f5c31a4693813e127233acda708de11e47a4467186e2082c792466187ae0e2c74183ad055e40b2327c3c914fd193604f81ba8c9317342954635859a0e1418b462f859a0e141f983568c5725f40e6894c8be325744e380cb134d15264e384f11395145e83d85ee84d3107c20e82688a0b108420e8eac8a03171c84944ff822204546b744999af2046c6f6447788ee274435889ae88ef1aa435589aa88bf12641374457883e115c27f845f08ee11c47cf44998932140422b84fe8a031264238847708be116c30b860f083e1a347cf44ff883e107427f8f8108f63df227fc46b08ca3e2225dd16b1325126622d86170c1e107c24c84bb0d1a3e9a25dc41f093210747bf84731f39126622d86170c1e1a3424c4123824636a224cc41d09323e1c2308fb28933119c22e8f9088af116c30b916e885f17842da4343807618d211ac60f0c2e107c20e82348683176c4e2433f8c2e183c343431188f2394a184c5c30976256a134c09f093508d63448498833317cc2f88422828325042798986826f1bd426f411d8f3a177421141178c12184c36b41138cce18ec63d906e80af015c11a40fb87a61aac2dd87aa81a31a4c25a882b115610ba057c6450a55021604f826e80f713ac89340698cfa1a045d6404b8b9228d201cc66f1151007602580391a2a007482c80cf00f633241848d210f0a1dec034407b8f061e2c034cd230cc63462025c04b003a033c1d583b9196d012e01c801d20b2012c08e8d188097012c01c801d1a46033c18487791a41012e00e90590cc619bc00e80390a3a1e6c3ce8cdb092633842c0807b0fea349a01cc01d009600e42498cda8073007482c80390cde09a201cc03900d2337401c8c0d00d3012c00e86490b3e16b483f80848073012c00e8039092a01a407d8d3e809700740258069015e03ec68540af815e007466d848501a102be0258069003a192420e87a10b620efc2d3859f03d203ec6858cd5213a1c74057404b80d2007482c80fb17c6012c66a8457044a34fc3338cae815f460c69f404b80d2007407d8cdb20b203442488d3f0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25d23c5c953039a1e2c48189508f170fac3c587ba8fa3161c22c47bb91ba26223c5c3eb12a60f1c801478392b207544db47818baa1f2a3bec799047a1b8c19447798b764592265c51309951dde3a189708dbb02842d3859f0db91dbe3b789b1135a1aa44d447758c321844344476f8ede275435689d28edf1ac435589ce8ed316042fd47458ada3f2a39cc7f31f551c9e8a3898e8e4325e40e889528e37266c27fc6ab12c9126627f84988ddf1ca46ff46b78e5631ca348c6b70dde1a8c2cc85a520660e9c34846ef87460ebc819859d0d211b8612790748d931da431941e18ea2078234bca33142a28643548a1a8d27177c22590e88ce70b341c383168cd30f0c8b9406180c21d6232dc7690eca015a32ac44b0aad19163528c5e8c6717843db462b8dfe1bec02b4629867203e204bc09d012e009a313c46709fa425c8994623816a0114003461d8a3a3b6c02940618cd240cc34b80608c1f1a5c33580568beb014c10380028be3171c2fc45af82ca05a423045ad8bc612ac37d84e480671dd46ca876e800f001c019458d800e29d22aac0071dd1096e003825a88e3001c62a442b800e44e21ddc00717c10ece003910286b7001c608432d800e420a193c00721c50c9600390d08647001c3704307800e408a174c0070ddd0b9e0038ef8857f001c621413d800e04f2134c0070775093e00388ee8297001c0a54211800e3b9a0f2c007156106de0038be8834f001c84640d1800e1632030c0072101015e0038622804f001c01340318062118c02b4037806e3f343958fd2806f00dc35282b5055a0acc0d38fc9036e3c0428e81e4806f0ab41598707006e069c7e440379f6a06dc3138f010a3a3e4c1088dd70252010471981ff00c200dc7d4900701a23cec73e8227060e3d92108c4730452455479d88a7200e42948db8fa883cb3f347da8f9309663f242398e5f024e04946eb84a31c66014c114823116b22dd45cf8283049e0fa443a889f080506de111822f1e76375c8038268834f1cb47e9419f88ce3bd48db40c18fea0a1a058c04300de122422c84270879028605080b1064e0302061c23f06b60852060c01d0186030463840c3803a08b41138c6a818308b41118c9a8163030c00e8c8701423344058822b17bd02c605080b1018242bc3be82bf00860cb413740c1803a321c668821f195502c60508d19003a321c66883ab0b4e0ecc2cf83b90162067c0d38313188e34ac2fa82e70bda2e1c5528ceb038614946098d49206a32ac1ac8323170102c62d3826f0142346400e8c8719a20eac2cf83b9016233bc0608d2b0bea06dc2f68527062a35141748af8818302842d3826f016233bc021801d190e33442d883ab077206b41898c4705ce0304270812718a5030662d8cd107660ee410d8d4906b60c9457740b198b6346400e8c8719a20eac1d983b9084a11c41968d2b043606b46a4835b0626311c19282e715dd02961a08ad2814309bc05880c3064e10ac00e80a1190e32ac052821104422f7a052c4111a3216c42d3859f0f361e74695847108fa33ac6778bdf00de010c2fa80a4814302c4050841103c9028621582110142147c060847f08e62f42060d1ab17ad028663e80c108fe0282108c5b10b4e18a427240a58ff60294411872b02520842223d03f113510ae208872509710c9e05883270e4a3bfa196cccd16fd0c9e3eb82bf8856401a108c4d30b3e16b4322411388fe09ba061d0990163044c06180b11e5d044e05885af0c3a2fca058c3271a9a0afc089801d192e169c2cf85ad0c76133419680b10cce32f41108bf311f206c4108432d800e0afc68983271a9a044c31d84cd1aca196c0618c4d003a325c3d0879f0b4e16b469d85550a7617c422389c91172188c8798667197a08840338bf30086064c632832d1de117c669d82bf1a26119469344478c66111c65e80650a3231922d7c113057e16c42d3862909c10c9e15f8d131a4e119c13742bf803a325c2d882bf1a9a088c1178cbd17e642bc2d78673064e216215fc0c30b3e16b433291010a62167c2d680b10a59044e66f801d192e044c1158bf2831318243b74113803a357c0898cdf003a325c15f9035031217c2089ccdf003a325c08982bf843e32f2089cd2707660ee485781131a9a119c23d84731a2634ec67d88f91de5044e2d885a7057d030e00e8c970c1e337c6af822b043e2fcc65e806d007e030c0c490351076044c2f88d3b19f611c4693460f800e007464b87a10f3e183c5f9822f0442353465e81eb0cce188c31d861d99f6349c30bc47504dd183e2d885a72146208a2f8cd5b1a4e007464b83bd0b620eac2cf84d3184209cc25b824d16b1152685083c08a0b0fdc81744bb876a0e9c189441f883e2b4a25cc79b0f3a1fda23bc1f304a9118600380d72241117e7338d7b02fe361222bc00f21e910868938b2c883f2a0c0ea8aca86832a0c0e78a50823b0f0c5d54007823a001c1a08992800f001c8ad441d89ee145c29e433f8fee43b2134c12709c5001e00382af0a09038e1f980e283330e1483041418baa14f2091c5171aad03963f287ba81c70e1407b40ad99ca08841178f40804b08c41168d9880430fc485d401b911a159445940138e8640a2003c41f083a001c00d8013013e161424d401b84d212ea003c26f0042001c19f80250e35001e003802108be001c08e8617083e) (ReplayFast.packedGroup 6 0x20ec45a87f7107607b40f788b50c321844310879d0b1a1e0c3ff878b0d121d544df88d7138103a627f801f0252049c3e9833b0c32184431081ef082203a43ce877110760ae42a481e90b1a13fc093883b0822186400c87ff20960e3c04f81b11056116446c41e983da07a41d4884a81d31f4c20884ff003e049c19d861f0c32004400c87fd0fee1e6c2e490930362029c1ca848d07be03e427182972041007e19d87d3003e03a427f86190c2207b431081ef0fa2041441d87d70f3a408420782b9116a163413587830c2218843ba87550e4e1e2c40e89bf138226f4354867d0e863f5a3ebc83b01d2186430881eb03da07bc0f486891b1a104415c88b50fed1f4619d87d3003e2162263c3951b1903a60f581e90eea131a00fc4ff03d600440f781e9003e04943ba84c71b1a104439387d710761f4407484b922751f462ed861900321404874857d0fa1216609584fe909f34b47938ecb044236ca3e9c1e90676186430881eb109e13fc3e982af024e186400c87270fae43b42fd809f21be15f422c47d3867613fc30c861110b2049c09486891152187c30887d31f5624f4058879b0b3e1b5414a493d8c3e18442cc82950daa05c439347d38c3e184436b87d28163186430890e9127a0a5402985a1016124f630f86190c221b5402a85cf01624132454c1e9192a00044ae87751e1e109c0f480030c3e184436b8f1311521c3c4e748598676186430881eb03d2213e34480ac8fa71f4c1118fc11c6e25347ed47d383d6254a3bbc21f1e8111ce7b88f2704463b2a19dc33b0b96216219dc01f09fe0acc00880e906761f4c3bb81eb03d2384c7058223044238dc6b8872305e6213a19dc01f09fe0acc00880e90fa61ddc15a86190c2207a409588590b3e168417990df0e461c7c058895f0e0e0cec1118fc1127a3f6a19dc1eb1e6e3d147a08f2d228e11cc19d48598fa613fc15a90ed0e4d1f4e3bb872505e61f4c427c4e309fe0ad430c80190fae1c9c48a884e8fa713fc3bb8725056a04ac3e9881f0e4d1f4e27f82b30022007c07447778eee13fc0928127056a07a442c87d31292257e4548982929313fc15a8125024e21643e98777056607ac4a489539e8a3cdc709894d849a12dc4d4494989fe0ad4092812710b21f4c3bb82211ae2374c6f3893d896e260a3bbc72d0e56252427f8125024e0ad415982ad03d607a44a687d3127a44c44cd896b13e21dda4a4c4ff056a25e249eca370e4d21461e98e050d62214245bcd71049a379a454c0031c1612dc789485983d607a43958729015b02b46728eb904523c3a3e9c81d0e4d1dde4c18e0512c91dc60f581ed07fa398a38dc59f0b424082382c6f518d913fe42c893d09fe1c143108611056200440f4801f01c2266c4b28953039603144a4871b12e21ddc0f987551c0d1c6e38d87048e430f746ca471b87ae1f4a27fc99509fe21644cd44ff89fe1c16390893c89ff2164308861f09fe0f6436a840f081607ac0f4871b230913fe27f87711152408445b896b1342257c38248a9805a13fc3b8893d0d52260c4d384111f5622a24d3c96b08261c144d087eb115113fe42c861f0c220a8c36a89a709fe017a4d3c8590c22187c15186d50ee207ac810895f09fe25a24afc41112bd26962c390928ee30fd41fb83f308121dc44d0495f8c3218440f58cbd12ba088c3448d4c8e0b187c30c81eb03d21f0c38286e312be408466b8cb1043e32324afc95f19b2087c659496992d2335410f8cae933f0dd432740878a3a021a4ccc5cf0c01264e3ad88dd0ad620b21a8c1fb08e10d2e1a8834b0781263e31c8ebe931b176c42a450b8a162152489c5bb0e86244c44649898b9a18e431b8602930f0e243b9497d827207224bac3f1164d0dae1f6836a83c315e40f0431188e60c42348c7e10d2106661f9819892df173c8b84269875e09a20cec6bf033925a600e8c8a92bf0074647495d803a325a171c3cb05c50d7e1e8835e83070da40c149598f3632624a3c3ed128d0a061cd828086531e64194455585d21552192c3fb0649255e1cb908892a30f4c62842f7803a0bda4a6c3631d610ef676c907885cf0fec1734269877a09a24a1c431013e16142514941884e03e40e081bf08aa1184013843b116123ee2f0865b0eb123d62f0806187b60fdc03048f38a1215dc32a40618fca018407248ef8fc2319a476c2d302ca434a45cc5830fad22de0f681ef0f3a0fdc1e048b58f3643ba455c45909c51f5e3eb89788a931f8c39341718a92102430c85490c221a243f283db10b21e6c30f81eb03da07bc0f483c1098e0aa420881270e0a05c46a08c31195209f44b5454987b61e6c0f681ef0a92265442c82a907ee26841fb83f30ee3187c30c87050c2207ac31081e90ee21a24455875d1e2e3d1c1118fe0915726cc3718e7290b3216449e42798eba09e242cc8591153263c0e98952914f1754422486d8af6424a42cc8fb0fe21c8241dc4090e4e25e43c587e30f16172441d8952909f027c22c483b878e402c48a8989134220ce1bf91148f071e0c4da47d387161f4a3c1c7830f171f743c5482b83d607bc3b6816d06c11e2e3eb878b0bba209e2c190d4904713b413747d7a016254a3ddc5830a011e2e4a987bb0f151f4e0f781e918791eee4cd89a113120fac0e688dd12663fc429c89490e7e07a43bb814d070e0c623c5c78b06da)) (q (ReplayFast.packedGroup 6 0x2a14544820b06e21d6473f8a4b038e13a2399c67d0b7613ec25886a90f4a1cfc2848579029a308c2978cf10e6605da4a4ca9511ea2a624a0c5bb111a248449389291fde205440b8141153224fe3a183790cfa40643c7893d8dbe1d5c282465b9402196c501416782ce009a47dc56f0a2d23d6371814120ee24da184c57f0611236e1bc867d0ded0c2601380971d550b863dc81d10fe223d20fbc86b07860fa411e82e1207d07d60fa81f70611212e40a8c908d9b032435682568d7b1b3435e80568f732ce442588f503a21ee446d48078c1a201a46dc8fb1522282c59b83d511b5074650581d11629236e46d8b2a83a30744548491586da42aa47dc8f51096160c28088f48ce70f7433948f5901a2cd246cc88f11834384460480d9416074c5484309901a0c2246bc3fd0e11233633e820b1aa63d0245cc2311b49181e12e826307810c26184860691530c248cf480d86122032425c84b14bd0a6e14d817290ab144c42a48958ae2216633d87929097282c41fc1cb152120f61fd87e718e5163e7f8879721f242a42c782e2897b109425e483b86f6244a019cab3006520d60478dac8eb33c746fd86890c6e18e431d863d1e3e3c8c78c8ea70d521d0c1a1469d8e86267a301c6e31c8d165e4f888be883707fc39a808688330fec3b68758882f178428485cd0f36180c819874d07460ea430c869d0d45105639f890a86130c244aa8417039e07542de81bd083610644bd89a312961e642ea8835107a24cc4958d5712ee10544ce90150a7225cc39f83d7121510564aa8417039e252c0ea897b0612268c20d8419106a24cc6ab897707120fcc0e9893f07b6104c15487ef12da05044cb430992aa105c0ea897b0b2e1744184854313390c264aa841703aa25ec2cb8f21132e174c4c585e70bd2073c4a5879d061226142bc84148b2f20ec4aa841703aa25ec1fb81d3127e073c4a585bd037a106c20c883f0b2e20f4437892b1096267480a853912e61cfc1c58e830552308c3f4896d055e07c44cb895112cd212e41d8955082e07544bd83f703a624fc0e7894b037a1f941ed8e83055215744b9896d055e25dc1e682c312ce0fb411e88949077255420b81d512f60fdc0e9893f039e252c3cb899d0fca0f6c154855d1a3625b44bb820b197520c62e681a70c0520ae05f88298d4a0a523ebc0bf1a091f4e1ed87e50c591cee04f843109451bb63f0873b18e51a661fd87670fbd0cee3ce86a300aa0e8c19d85b50d3240ca348c6ed0d21056e2bc85cb02b51f4622584a51ae91d662f187588c1f142434984a5206e183c84847bb847a05c23acc7590fbe1bd43ff47b593e238123c5c1050c2100462f1801082df1cfc0b74771876a02f22ecc75b0bb1150e2e68010866b082c19a44179322150c4bd8417145e268a20bc41712a917661bd8790882f150c4bd8771130a23c42ec84170f16267220bc1bd0b86105a3c5c7f11f5517662ec898a8ee306f42ec85c1131623c420bc4170ad2260220bc7990836105c20c85d70eb623322ecc5750bb1129e25380568bb3150c4bd85d90a0223c42fb8ea3132e1dc44ce45f78b921fc42fb45438f16150c4c2478b8f7625540e6894a882b1054213415b894a056c28481c1037e1ba40b5845514411ba60a58027087614aa20ac1bf0382105420b8d0119d2115421d80268afb002c21e4543a17215f42a189a28afb15f42e286e88afb15f44b18583039a253a3c1c74306ea16fc32745438aea15842a1898a8eff2fe438c477591e209ba2bec955096223c40e6894b0ee226742e490930ac215f4754898b0a86268a184c41508320c223b8c415083226044c2895509da0c222a1c3eb0836105c3ad88dd0bae150a3b7c2cd070e20a23aac5dd21c91cce6bb87cd21e11c9e04f812a8e371aa44ad43098d520c22370c3d7216d11e62f18cc688df3dc46f082251e81118e2378f9908c63eba237c47908de3e1213fc3ed041609fa36bc5c90c0101ee03d826e8c3f173430f46d5878a100a32dc5bb1062355a315c22104563c92311c5db22c51886278901080c318fc34c805680230044030461f802223d230cc01111f5184600889408c1f004431145af80221b8204bc011012d163600885ae8aab00443074549802218aa27fc0110cb5118600884608073004401c40078022001a215c0110aa9096e008825a8767004421543b180220eca1adc01106b50cb6008832c864f0044193432580220c92191c01106450c1e008830685d3004417442e780220b9a15fc011057d093e008824e867700444ac421180223f3a0a5c011029507be008821083cb00440f241a78022069a068c01101a1015e0088056804f004401341ed87fa0fec10b41eb829a16144a285ab206d07a639981f882e30fc4800413d87fe0eea074c23d1f3502c631685cf0dad01561d885a90d45007e7138f61096e3dda00cced10efe3f0423c8dd280230cec27f861f0c2207ac3e9801f025203a40088171055e103c20486d50e360a543b7805f12d24082008c4ff003e04a4093833b002216a41df80f900aa07a4058900f227e260a008c33b0fa6007c07486190c2218840f781ed057215243cd8011027a1ed439388b92125004627f812703da0ae43b8861f0c320a5c3fe84e305e61864008801914f21234053891508b1152627f801f024e0cec15c87710fee1f4a0f6c1ed03de) (q (ReplayFast.packedGroup 6 0x1e5250cc5c9147e0f1c533837f222a286c8554a158f4625e63fb88d092db29745318a59143229843d189790bb616fc4b68a151251286652e8a6514c6298452c85c9143229441bf86ad078a0fac51086d49447226c4b5496987860dd44b44a21a22a286e44f8a5f102e21b438a4a1994ce3aa453247759eea1dd250ac81713e73dd4872826e93e3353c0e4465b926e21d449a88850cb525a64b4893a93bf1d6c52448bd879a296a080c1010e0622f242fca3f10be294a4afc95f1aed276e1ca89b5072519962518665093527561f889d4818f276c06480c71481276e4eb80cb13b50a063ab828093a71d1c3a6832493472674599899d1346076c58949cf8b9a41aa4d1c9d3139e267459789a3070619f44c983f113bd273e4ce89ce93bf0aa457149d58dc639324e9c1db133a268c15a8b129077159c41d49cf81ca2caa4cfc99d133d27360f98c3483f30b2c0fc49bd870a0cf24cec1d9139a066c4ce80e51386174c2b389cf039e17944f480a50706274c54b873d056a0e144de49d39e421efc2788a94939f03944e185670ba6273a4e8c4f11165273e0e785b90bca27a40528a8707960aa415a8a85152a08f427886ad03e640ac2f745438bc6150a4e6c9cd033526f60e785b913862a2454a85d30ace1d7c278867d137a17ba4e6c1cf055e27a24e5c25d097527263f280ea938f09144da49c592ae40fa071c0e3033201dc0b9499d933a16224d6cd9111c926764d680e5224a26744e1819b0b72159c0e78a9509e217bc46f8fef02820aa4542483b8eb620ea4e1c1cf152127063af8b0e937f0f141e38a9a882f17347718416937b446c4714809925604e440449bb8552332a4dbcad50d622d0a072c0e50b1126d61fc90b6935f1c0c4d740e581ca066a4d9c37714d926c636f89af820a3162171c87910d60b8c71e49ad839e2a62072c2a901c926ae27887be81cb03944cfc99f14b903962c480e511eb268452940e591ea17840cd854301c9269e1e880cb085b1ab44d540e581ca066c21688f48e2b3dd4137442d9e42299451f8a6309e21c6c3548de481cb23d42f0819b039e269c15a80e5085a0abc54a86df15122a0c27887151ff626a24d3c19b134e23d24d5c4f1098221c472149a987da39c24d3c1cf152e3c8454a84f10d520abc5418de51c09268e50481d914b923d64d188f514b9268e47a899f839e2a3a47ac8f514a623d44d048fb8bca430450744c18b72222c44084c091eb267c47d8a6309e2299c47a8a6291f7073c2dc8a95153213c40a085d511f526860e78a84933f16244cec2b50335266e15a8cca932f23cc13749958ada17ba3e2c5d50a2e1f124c8c3f10f3229f24c5c1f304a101260648048930b2d0c7028ad49307073c54a498182ee08d2336c66d185525ee0e78a9692f31aa43568a6892971aa43568ad68e3b0fc45294527878a0f245ae404d809a149a307c3630e3915562bb860e8a97152c2aa430d8fc2252a17ec30d05f91b861f986e08a171e7c285427987da09e2363c3e10d8e18024bbc3e907d62bb24b9c139205925c662f8a5492db1aa487c47158d5a1c52426c36d1aae21344b5c3c521551ed61e487b492d3228c85541238baa048a2aad0cf0aa91b4e1f986d292cb112c4b2415b8bbe02840ad445188a21a2232ac1670ca9259e0128de092cb15fc4af464982da23ca217c79d085d156e284864888a31144331855a92c71664894495f8942126c31d90b092b300245374955a15e3682293cdfd0a4e1802035c06b00de28824a9c5df02b50c86007832088e7000c2398dab04423c6a239c22b1b39071e23981c7044e08b475c446f88de1c746d982291e4d253e00187778eee08b410f8f328eef3d641118f1a838f1ddc78740f58c1203d2040c1c71cfe292c10a8e93010125362d88d770141252e34884ff00ae1bc431946558afe19520f0c5cd03c123262cd88c8908f053481c476588962f1a364c753108d10ae2ef83dd0dea008c38486c919a618cc1d68765085607f43a9831b163e0c524a4c3eb07ce2c3a453c4fb114d25062e7825a8d7b16ec2de8aac834f173425584ad034e052c29641618c02058435e493f8ada3ee2288c1bf0a2124be25284df05f2152245cc4f11445155e28485568d9f1b3c35f80568e3b22e423742fd803a0bf2231ced706221c747be423588c608d2423c439230d05ae2ce80bc82cf05ac0b3416f82de27ca32dc75d128d187e1b8897e89d317948ce82a309d217948ce861f0bc2196c2a18a108cb713a42f2919d0c3e332c4f482b1141e211c1c5865b1401211e27489ff0bca467430f85e107ee332c4f482b1141e092c33e865b1402252c501837104161d64282ca4b1d26141232dc67d202a1d0c1bc89271252205440b893f0bda1e5230fc5e5233a0a8c2748a1322a61794665919d13fe187c1c583891402211c501461f89d2284c2f2919d19960ac450789ff028224dc40b86e30c3e284433e87170e2613c427b86a5141209bc2e7857f052a1a4c49790c68c3f284c2f2919d19960ac450783d90f461fd4151855d13fe280c32d86e306e2082c1c590f71ef113a62f2919d0546074c2f2919d09d22a5c4a0861f153125060e98a8505622a54399c4fb11e913a60e98a850bca467466582b1152a13ec1258941150e0e2c4a483f70bc23a0c3998a8f09d2252e3b687a582da038a274ca950cfa) (ReplayFast.packedGroup 6 0xaa405280d10ba2173c1ed8e3515f2173c41c801108222d04357837b03e619f4761903b1d8e1b8c57346af94d607cc33e83790dc61a56761903b1d8d174606882a90ba22b4c57c8ae7165a2d041e5823d0d5a1b8c0f9825310d623fc570467f95422a945608843154d191643588ff0e25060e0c187c88c33264449945d18d2a03422b4c23d02e203b475a908a84f309e4886450f87a239da068c0d1162d13fe5be820b173913561c1867d13250a063cc8fef10e604c414087c6860f104441c40d1967a0344200841e84bf129412f85b50a1e0c1a14fc5cf0ea2053c21d890c81a346540684279840e20dc26a40d181a20a7c200802f197e2d0484d82790f362c2427f8af90b9e041460b86d50df6227c59a881704be1a4c36f86fd0e022c8c12d867f215913fe1b286fb09fd09e614f8b41213629840688401005e173c3cd81050ad22be41c382cd17f61d3c3a4830704be0dfc13c456986e6047444c8fef0ad21b7c4a98cfd0f9515a6082825f04f10a1682f882b04a1034614f80d1197e2d045738b090efa22720b0c40321560fac5be40d18ad20a7c200802f0b9e1e6c0b08ae7047a2d0484d90fd080200bc65f80d1166a0a1444c885e850b2b9c5a086e321363fbc43987cb050a1744076842f894a10ba068c23d0f32175c6848021126624ec43588a30806034441589568ad310048cd429f880200bc194829e8a9315a442c44ff8f162cd2217c511085d134e07f8103004e118421d84d0885f177c12f90e90a9611542e0415f8bc2173c3cd84a50cba43a428885ad08aa118426982f90a9213fc287815f085d0ca62f181050651170623082948aa31b2c4a043298e061972165c75b105e351a164c75720e509e61e2864483ef06cc2a881ba83cf00bc1568ae7083e00bc30c81f7131617045498b09182e25c429a80cb047a0f1c3ae896b1132226c4298279065221ac0f382cb05921b9c3728ebb0d5e22a4420836b220a0cd24b8c3c70c8b445459a45c1971e2d9c56080cb173a0db411e83c512d6226c435864504ad07de20f861907d200bc4c5823d12e217040fb497195821d1e1e1837512d622647308b088c330184017898b1526105c56980cb047a0f1c2e083e915f20f7c166838712e2226c424886b13e1105e56985c107d208f40fbc0cb16821e641af8a23078e06f442481f703910cee00184b71d890c3634887e106190bce3f085e30faa04b417984e30cde0cea186c417061a186427f874722a1262e5738c6315f21b6c65f8ad31526032c4c5889b212a25aa4c5c23d10d6262a4afc5b70d39227644c8914805f00bc210466d8206009a017c02f162d0ec61e8908a805f00bc0308b3d0cda0a941bf83b08f1f2a8455387658dc61bfe32d8ca487630fac5738a930dc60f1c20191151132227c59a8fef102e1f1c80c875709da0ec459146fb87d629c2336cb3d0cda32fc1bf83eb0806227c40b8ad30d5a19f488a8f750e262cd44d88b228cdb32fc1f58ae715a62a4c37186ad0196390c434886b1fde226c47f87c7220e1b52003c00703710b7626e812a805f00bc58b4243848632820fcc585037500be01781f905ba2cf43548b3e85bb0a9459f8ae7079216fc1f4837f0e6d07e65a0802f098a0ae2080c093004d03461e1886b10160b7482f402f967a04045a082a515ce018454980d102c20f1c12587a316122be41b689151132227c44e885310ce205433e820b046608dc01781f903c22cd20fcc36d0ebe44ac0fc878e8763027c2bf844b202e257a197c57f0ec905862ac8af881a32b9c0688b9b06ea0f1c201889910a6178c58482c3041625fc19787570ebe054c88f8b3481a32b9c1ba83c710be227440a867d07f6178c2e680d10fbe1bfc37d816084770fec1f0823b189e1bfc37d83b0869b0fec83080f70cda1f7a11dc23b0dfe1bec3e6816187c217344e981608477178c1fd83e10fbe0c9c2e686011a62274a080c1011679069e1ba86d48203279c0308a931682107c0d38af907be04041bf86d50ab22e6a080c5370e06041435680cb07fa0f1c2e0889b113e21244358817039241747ba813904762c8c15081010e4e3bac69b914d069a10a20d3c5370e0604142f186ad01960dd423b886b113623fc36a8f7517362c8c3b581010b0a04b40d384e494370f144b849e795260f1c20f8ae701961ab475d886b113621b61f4897090bf0dd485545f78286052401344178af2142420b424184822a8a08bcb5701962aa2068c3e10eae0c9c649406194c2239c4b68060818f1b7c436406187322974531806114ca1aa44ec84f5147e379438d406194ba018415180d114ce279c32086a510be2762030c04b0e8e19043f8811701ce031c0308c1f0bb6012c3cd85150bed279e85f89e692db239c4b6839914c128662e487f10bf121b622590bd10d925b647382af14ba29844738e090bb6439413786d914c6252c276867b1605239e4738a58826f04dc46e48e78ec629744b682b312da239c530497186fe100a473c8e7055a294a473ca3714ca25c452886b11c0a032c473892892e329041bf87b492db29844b8896c942b20541bc879292e31d8c5318a5912e2297450a85dd079222fc49488170d5227ca4b8ca5914ca29747548971054a294a4b8ca190d4a0f842e486d70e7e424c2b08a3f078e299c50d837512e1286e8559115113a297c40a886d110e)))) (q (q (ReplayFast.packedGroup 6 0x227c4358867071e0c7c1ca817d005607cc0018d9904660824014846908ea3bb48cb8edc80572d943c18b5a805304340f98f131b323c5475c821700b2196446288cb10ae2094106809100563f7a00cc2ad056a0acc00a8031003202941b185ab044e426c5a98403113621ac44c8fef200e1fe41ca872f001233841378dd90af204ac05f852700522d9c46e8b5e805306b4014422796ae07cc066401980620ad41598015044e081c8758018819b2d5c34f8ba0803302943fc80190e5e03341374227814a0ad400a87f90159085e052810d03e6000c28384b70359033616e849c80630ab415980a50e3e364c0189007043201cc2714031856620dc39580ac801f003c005817a8053390c23b8b6a803f36bc0c78e78802b029400f82af05520ad436c8bb9060e00542248129006200a42ff8217044e2d8c10f8e111e56033479a422797721b6470180031daa12d45ad8bb3171220845d8421797721b647628e1f1eb63d3c5b180cd896a2d6c5d98821171100c68578632805300a4018822d043e3cf2018cf07044e3aca014cf691d8a088c78f4015803e0abc1178625060e029415a86d91772017c154879d0f8604348c4906f0cce401c10b8c2b002a0c7c41c840f0d1e455c22d860b0c7218ec1248353005200c4351822b1bc637140668d888d473dcc7aa80cd1d3900c67628d971dca3a4476a8197006114c62c2868e845f0c1c052801f056a0abc5dc86d9055208bc10081ff0c12002c10c82318d4614c411382311b4514c679e82251bb508be298822f045608b46ed422f9b5e08bc7b445319d8a3c1c1188d96860f007c15a8306803f007c8cc802e803f007c09482b3055a43ac29885990e5a1c8c319884e8b33363437a86328a630e3c1fd83e30a6106b61e581ac8a63007c15982ad025214c437a80a50b4643ac3198598835b07cc3588ba3035a2dea293cb5b1742149c5bb81f3035b25ac7fc8fde803f007c017817d035a029428d87ff072a3ddc357cb3d167e1aa459646a39ed236bc1148f1e88f32e343548b8a88d737346e5846b1b7d0d1e03c8172803f06b405282b3055a0d1c23c872d0c4a168c1bc8ecb003e07cc5ad4479868e0ab415981ad014a168c1bc8479040e080439a81ff0d1611243048087233606cc2bc858504de452c33a4479965a11e45694633a00e256427145a397060dfc2d5419f833e000a23cc37903e60cec6fb4347871e0fec1a383e38e5a31ca1a3c38f07f60d8c15682b3035a1e740528479068e0e542d586330256168c10382010c162494210913f07c6435a34fcb71174618fe11e88508c671bd404f8093024e44f427145ab971a2d445c48b6b0f6a2e0a2d1c4212222000c75b84b71bea38041148d688b3b2b4c0f98af88b33107c21081f31d6e1ac459f41ad835a1664159809b8b3a00ba04ac09b012a009a2cec17d0729166605281ad0db214c61c783fb0d6d06b605281ad054a0acc133802f01ea05f416c451b86ee0df45c142d98ffe0b648ba8ecb1ee2071c117821900da36ca0d6c1ad2332239a0cfcec3033e3af20f6c07300da04aa0d6c1ad014a1b6441b872b0e520ab438f8d930a3607b46c6809f0132024c6fe85310c6615e431f852e8a63049c455451b8d461f642d185990a36027c04c8dfd0c7e14c228dc8370d2906b605286d9106e1ca46c9869f075e07b46c68093024e06b40a580bd095e16ac2ce851a8d3f1b6441b872b0e520ab438f86a30fb2168c2cc869f0c7f18fc86c469f8d2a027c0d6869e8d2b04ac6ae8d8c83cf401c6c64035806a07a2052c0a5055e46640f34691926e21d449a8885128d19fe7d68f971e1a3efa0f3c1e7014a0acc01782af01490b4e06f86d10dfd079e2e780a501be1b4414a40a5814a0b4c63081e6850b226c435828483cf0b4c0f38eef0149079e0f38b1685e71bd41794663a08606ca0f3c1e7233513fe7fe89a885a72b4c57c80a5056a2c5c05282ad014a13fc0f382d307471b143f0869111de20c41d186f10fb2198c39742d385a62d043a38ae68c8b081c88742d385a6029420bc2ad15cd079e0be81e708410b4e1bc84ff1526105c58b413385a605140994417814a1b6c5a083cb0f36105c88a842112a62cd22b4c80b1106187a27fc0a501a30ad48cd40a5967a034415480d10cfe02941c5873d0d5e15a427f8ae68ad31a545b344ff81a219fc052838b0e7a13fc3718b4089ff1abc06880a50cfe0e2c39e867d09fe1e3c32285cf07a21bec347903b013e15a40ef829501521b5609284e28c8b19f436a86e50c8a143a2b4c68f0d4a3dac2b487d119f91bee33e8df1161113fe5ce84ff06e237c481d88008dcf24cc644880a8d5f1abc33f41df894a077a33fc0d1060e1b9c37d867f0d2b2d2c3b28b548cff2b9c06886fb0dce1cf41ed86e30cfe173c71a86948cff43f433f83d1165a143c434877d16111a5638086948df71bec56941f9813e07e237fc5cf05291bee57380d107b61cf41f986e70df6173c71a86ff0e030de457c46ff8dc61a5657c81f30cfa1a5237dc23d0dc60fc487e8a9307a20a04434850f16591b9e068873d16811b9636a86ad16961bfc5aa46d596ee1bfc5ca40a581a20aa4052425f820a177c12f40a5814a034436a8f110e7a2d04584876515cd1b5605286af8d5e0342365c385059a192c3448f3f0cc60662357c3850ba30b344e740a581a2) (ReplayFast.packedGroup 6 0x73c2d58a648b63039454b85ab8d5600b416c45119306298a14fc0e50b9e1e6c2ef84a502be144408180ff08c20a7c013443794a207644fe442b847a230407d4259924224a4098886f058230fc12c41c5804616ac0e2436d933a297a0e2cb150047008c21b80e502b6111c2f2858f0b6207542bc814d038a46748938a8906da1ed420f842f085601ec13787f9127d16de1e4886c8b63163c285c1d5152d008e21b8b130b7203940ad84470b1e2c6c2858579029a0714580842f00f62c442b681231f72008c58e450b89d2448c50240558dea1c2401185e300aa458c3db83fb0a162f0a0f7c5df03de0efc4a94437886e16be58a85ab83aa2a422d1c3df11dd10de2f284368b3316ec2de8a96886f10dc8cd444b933e297a106ca3f14a2223c532415b888e44d410681d5152208340ea8a95041a112c0ea85e5152e0f242dd819b07d2056c21084f10d52235439b8a9906da1064544420d96322c54225820d0ac2066c256c56d085e09ba106c5e51636066c54583d5041a3b842f4879d12a610843548de5117d083654583d50b761794256842109e20832256c19b02b715540ad444b83c2066a21bc84702b510be28485df0896027c24d84370caa12b407f84e082bf177c3cd85cf02be10ba2c7c1e101c9155604f89650fa1146e3ce8952888f2b6c213c8f5084e111c28d84a68a4f16ec07d84f71165146e28d82af1589146e1c5814d03f209bc28d82b515d1146e07d86ab0cf613dc8084007813e0e2c26b86930afe052407f80068a0f410c80244d78afe1932213c8f5088e2bac21382b5094f2a140e989fe884f109c54281d313fe0abc54285bd15d20e2c39e8aed0ea2317c2ac8c2315ba190c0918407040613c414f8ae288f31a94121c2cd0bc60d343ab878d0e7e0c5412181fd049d111e56f81d51509109e575856503c22b9220bc0c30c5d0f0e4e8871a871b3f1c3384353894a25121a2c84f0c4a11ba19dc3190a3e3bf219ac75f06e20cd44448792860f053c19e40058a2a001431a42ed8b622f1216ec94504da424216cc42704f30284124c55511e507be21381ef129908e62b282178eb6085a117c5650eb61f12113c5d50dc61ab4456420987be08220f7c6f3094a142c17481ef08722f2a10bc6e309e21f12106c8b3117d08263a880eb1fd21ff20d6c73f0595067e3fc90548303170c3cb83cb019602447028921125604c440c861a82c30b0c1f682ec819b172c374409b8b1a04cc23040918d62032c8138e04802b2be400a8091055e02948894091802a0ad459e405b800620dc2fa4015802a2c5a02cc4a50b96418c864904c8063059485a401595f2029400a8b3e80572a8c336812a80331a9488b4015878600540158019054a037c1b9816111363fc40184019802a0064015909b167a0ae405287fb0786107c1b9811d0d5607cc44d873712ba21ac2db84a5020a1e2c23b80bf04f100ae01582a5184a00540158059003202943ff80df05ce257c17c40598786005484a8b9b0806226c7f8802b01be00c654985cb1052256a017c68f1ee100ae00c801506520ae200ccaf9162e029459f82b3083e0dcc00c909b055a02941598b5302c2226c435801503e6105c11e8fdf1fc6163a00cc01915f100a6223896a80332c5c00a82b300321914014872500562b4c1fd801505660dcc0528b5303e6105c4b5889b10d63f7c05f8a810fbe1a643b5805320c610e4253402b8e5a0ab400a838f0b32049c382402998ea00641b982b3222200541598645071e3b2a00cc373014a0acc5a982ad002a1a9438f872b0d821ae42d78af30806226c435801916ca27345bd4019855a0054360872b0e3e1ae42d78af30d4a1cc200ac029002a0abc569401580320054052802f0a3600ac5c68b8917062e3c1e485bf08f23b32015c019005e146c0148015014a00c41528bb916ca2d6c5b38b57079e00aa018c019002a029415c803104ce1abc017851b014a1fec04d8f768063006400a80a50d5e00bc28d80a50ff6026c7bb809b005e05f405280f505b100a600c8015014a092c36c8bb900520aa40188059171a2e245b58b8b171e0f4c4ea8e0480b302941258bb90db207cc3fa8f12806311242b988390c4a10441184029814a092c5dc86d9005e1fec0be851b1eee0e340148f1303e62e345c48b83171e2d3c015c5bf1d9900a6345862508923a047ed8de7030208a475283451e89006615980290c4a1c8c394872d00320ab415a8015014a00ac28d805b12da087c01881290bfe024c83791851e6e3cb470984b3049a2d6a018c84f09ae3682015c5ab1d96089c0f9909b005500a615a8031014a0acc15680290b4500c601881290566112400c82ad056a005405285ab044e01647658df70e560cec5964031855a0ad41598015014a00c402d822d04561fe46f0405b819a0dcc5c68b51171218fc5b540318032005415982ad014a0ad42d5822700b200c42b987f908dd016684d80a503e600aa018c2ad1b1a401c383810d1d963b0c6c78003033e3af43958d7300b604946fb833b0c4d00a61b98b1680330d8c15682b50566005405285ab044e426c015801505660ad41568019014a0d8c2d5822721362d4c201889f10ce112403f81f3000608e43fc8395013e06c4137847b1e0900661b182ad056a0acc3838015014a006433b872d0e521c8c31285ab044e426c5a984031136)) (q (ReplayFast.packedGroup 6 0xe2c16d82a9000e02142e9842707ae17945418ad504560fdc74181ad0cfa2b241c68acf0c3613dc13785e3094a0d343e6865d024a424230dc41520510e3638d86a90c4108ae56a87a30fea2b642ae853d0dc61d6c3488ac880671b04319822b1fb217d435580fb1252205c15d83f71fb217d41eb84010cfa00b4516871309ee13c436f861b0bc614dc252826f0fa2197401984de845718cc3d1838b07ae1794115869f071a0b342ae831d029a410a1c6c2db000e14d421387730d8a074c501875f07191b1616d80070a6a1dcc2138a9915121d6c1c6c14d07191b0654181d313f91a7e2f286330f460e2c1eb87f51d1918ce31982b5071618cc16d82a9000e02142e984270d8a0f5c372869f16862a5c4d38b31029a051c0fc86c083470b341ac80f7200e068c25046e5871618cc16d82a9000e021421386c507ae1b9402740858ac2158c04290048dcb0b6c1548427047a001c1c586e5152a2d140de83d10f320fc43738d468dcb0aa421386e90ab20aa421386e50da51ba64d385048dcb0b6c15480070ba6109c28b86e5083a242413746e587161b92027c5e50fea2d0c5a3855d0dc6013c58646e58a6a1dcc587867d06e2082c3af8f6f1e7e3c92369cb33160a1b8c02746338bd23bbc2fa86330aca0784406463387161cf42ac867d0c66284c501875d1aae0dc4416463383a613ec54481231531186e319861a8d8b0e2c56b8a830e7a074c0a68eef03c22b6489289fd03f22b5456882a904de159420e84268d87449c03d87be8d8309bc27b85ef11ca205c80c86df0bc61ae6269865c81e7172c6ff843901e603741018c228d6f0b044f0422b87160f5c15582a904563a32357c4d3041b06fc286820c8d470ca4893469f85b61cf41c58699800a0aa42c446598d5a13c44d685ee8cab1aec2c742ed8b660bb2322c8df11c23fbc7f886451c0a2c14595853f166519165868b470a7e2ce231fc985165d186e58982a91411182e16683870bce410a115c7f905561fd2012c02512ce36ca012c02520da3b2a012c22b004a3c3a2f3c2cd041e112c2fb45b18bca235c262458f83c2053462f875103660c640078b28889707044e340e581ca159422545518cca128c34486390c6e2f6207ec24501fa12a406b80bc8a2f182430585508617406c185903880670a2c337803289ff1a4c14c87d0876311a47d3439784121fe219ac46f02ba213a002c007000a111a0e2c5d309f6145c6844005800a0e5c2f28ccb066a066c53383f111ba24cc7f882b50bca332c15781c4872f001419a819b1dde299c1f888dd1272222c2e98565147e16f42f78a6309ee13c41378a5d18be320480486a514a202fc1d8433583363c84002819b0aca174c5318589139229941578a510a4e10ac4d5826f017e402452e41ad8b7619f42b285d30ebe0dc43c9890f1222246443988531fe2222c4a3897f0bde1c2c1cb87aa800b066c2d880051346066c1eb8567039e179419a83f3059a0e1420987f50b9e16241578bfb15320e0c0d64335839e2a5454c8a8907e223743ad86e30d2100160cd85b103361e741eb8567039e267c19a83850d962a541c1867d199e178c25280051ec50cd62b381cf152a2a2433e8157066911e623c8a2c89a7172c25284d284b30f5c369420d8f3a178c7f641c5841a298a003c1c5000e096415a880c86db270c52f4259800e071412c8446859f027c8024259966e203412c8b2b06da0b3c1578ad0859f0e2c27886ad1522032c4d3842b0bce2ce4422873d1675096659b880d1522073c52f82af15a20f5c54883d1047a0e2c0de825916721e5c4478921125221bc4a881f1029a0b3a12ccad107ae203454883d1047a0e2c2de81bd0e7a09648928b3b00421b8c0a082c102e224cc49c80ed1092222c2f784f716421c9c05f80dd12e60722167c33d0626312458342598ade15b43a88a5f179e2c82003c1c5088e001c16782b5096203947ec838b0b720f5c22384e91dde17a4322879707e2186c0de81d307aa27f45db823d0196096449544d783e230f2167c655055e163c32a82cf09ad096640c897d04b1135e25880e507160f5c2f287f509fd0b3e25880e507161dbc2bc814d200a135c094826f0d1e13ac16786810c7e195c7164655896203941c584e90bea195439e85e90c361c6c0e9892913fa21bc28746558bea13c428281d322a627f43618a1284b338141e986b104b1191654c81d31425163e258858e8c3727a454188c3152d14165418a99152a0fc411344ff9d060eb427f429f8cfa1d62003c1c5088e0a7c30d8007056a2cbc2828b33028224cc7f881e1166203ec1578ace8a0b2cbc1c5876f0e7a2c145988505055e082c1b88acf0db21aac78f4007856a001a27fc579029a141a027c3f109fe1e02003c38b07ae1794322804f0fea1574157800704de1a3c34082cf1ee218fc1b88b0a809f0f5c1c5879b009d19161c5876f0e7a1414157800704de1a3c34082cf0c7e31dc585463f89ee18d47ac837115910b3e3408b43161a13dc1674635902603ea30dc61b141218ce0e98a8e8c3707bc1c583d70bca146c0f087f5218a104a2fad18b141d17a650881d3152d16fe04c8100809f129405d85cf02be040c07f8461004e17dc2688099009e06cc0dd8313076e151a14fc1c5053e16c615a85888b5725ec532429f8b120a7c28885ab055e0d022d5c0e50b62) (q (ReplayFast.packedGroup 6 0x156c34240d78ac21a142b6811d04dd00a60148acb005e2bc406b85ed0ada0f9206bc2b900522a2c58c8acb005e2bc406b91270d5a13c406584c110e211da06bc0291632035c07e809f08621614393849b089e069a06bc02f04de13dc168405d813e10c480483530936035c2a5812d00b9047604f843109361e7428485e120720474229814503c307040f041a788c2143402e411d813e10c481c849b08a6052a014c0290a16047489385e5083e1ab4017820906ca17b40d383979b22227a1b2c3eb07ce0fe42aa90850d09047601485ed02390d862de85b9151d0b962bc842e80bb40dc227814a805300bc2f2841f041207541e2850b00ba449c1cb8a850a0a10b405f802906c20b92014c3e90b2616542e985af210a1554161836500510d8627886ad06c10e5e89384f1005e08242f2841f072e0f96137872721d645e21cbc5e5083e00bc10491270d5a0e5c30d85370eae0dd47ba867b07ca24021cbd12709e20d862dc85ef11ca205c7ba42e984de1a941a9405d80ba17ac08ec02f05a1017628582b9005e08242f2841f023a09bc04f84310b0a1c9c25186650cbe07cc1a9805d1e09047622d80a1023a09f64a985ae823b13dc2e9811d0bdd00de2f68e4915be1c9413e803685cb1c9c137427d84fa3684757411d823a0ca41fc411d91d6228c1f5811c84a708f47ef8253017e12dc095844900050b7e1fd836085a308242f2917b083d082657881d5150d07862e585b5095203320e4c3690ebe15220d1cfff1d1d03ce11e8933101621240e482e505be0b2a017c02f0bca466c16d8698805f00bc07985b90b7a16ec89a8a8f152e0e2c28b87510ab205342c78545063103ce01785b901e62adc104912681e700bc0f0842701e6068c16889c90b310b4601785bd1515068e01785eb0b7a16ec2f28401083e2a5c1e285a318be1564484850b0d4a2a24137867b0efe2452079c02f0b7a16ec07981a30b3208261c5814d18be1d442ac86550631068e2f281a281e7179420080f283c300bc15483290b7a16ec2f280f28347082435e40f384122a5a017c02f0066066a02ac8a3143500be07982db005e001c0d181e10a6a01520f0c033224e00bc2f2841f084e08f40f0822b07a638143588929125a21bc45185b71cea2a2a0f0c1a318c603ca0d1c033005e0ae2079c2d1070e068c01982db005e001c2e982cf07f2109c0f085e5083e351c49989391fe2222c2f7807b0ab208ac1e987790f561cfc35280f285a31794019841f05b600bc21383f9000e03ac2aa884d15160f4429a877303c2174c0d182cf1272222c2f7807b12663fc4137841d0a1608242e582d1072e08ac3bc87ab0e7e1a946ff80f308720d8c17485270cee1cba0f0c03303460b6c0178007059e07841c3831d829a07e2167c5350d0907860d181e1013e0b6c0178007006616141fc85550ec214d43b9831d1fa9078601982db005e001c07589331fe20fe421383f10bca107c28580fb044e08ac4849126805f00cc0d1802f0f3a0ff40f08387059e0f7c2f282ad0989078601788d7095a00bc019826f0a1613dc2aa867b0ada07842d785d30ebe17bc47188151e721e4a0f0c1e10b6112b601785e50066107c0d182ad095a26bc34244ad8d46142c4d785af0ba619621fec02f07fa1c2425645559602075454444ad805e1794019841f0346142c25683290a1609bc33d84f70ac2449c32c86350ba608ac0f085ae895b15842bf85af0ba6196435143f98c162c72075d15f03aa4582017c033034603ac07e802f059a0e1c1fc402f805e03ac0d185e50066107c15685e50ffa142c25683630cfa15a42aa826f0d1e1d122b4c6850ad216ba256c50b1e7219f47b38f710d0a211c347402f83461794019841f005e0d8c1c382ad0ac217943fe850b0cfa15a42d7857f095915a629381d522b1149e58e8b010eb620b429f402f834603ac07e8033005e0b341fcc20f0bee0ab42f287fd0a1619f41fc84ad84de1a3c27b8fc087f3083c1fc80fd013e06cc0b2858d004e1c9c219829100a60d6474a846e805f068c01982ad0bca1ff4256802f04dd12b62f287fd0afe16bc3b98f391ef61d6c4e040eb834600cc2f2841f224e03ac1b183870ad2149c30d8659095a1a122b4d1270c3615842b4826f00f61a042f788e311d6205445187930c662c743ae8b008c67252450d461b8baa3b84305c1d5153115a62b0857f224a1964293c2ad0a150b3e2f3860b037503ae07581a3055a00cc89385e5083e1ff428586ad059e09bc2b6867b1fa23d0c7e542cf859e068a075c0330bca107c2b08579224a03ac2c286c30ab208aa285ca950853075458c40eb83460ab42bc80330bca107c3fe80eb224a158432285ef0b0a01ea115c50b163500be79c8681005d07760a4809d0375068e0199134810b02144fd81d5145502160e981dd155d00ce16d8033000a0aa42c4803380660ad41c582db00660aa40038085084e18cc1eb822b07a608f40d18a950a4e2c2c1668569029a242c2e58429208606ec28f904c8ad30f4c3d1863f165e24a435886571149149e0de879707da0dc43af8a070d6e15a20d1c633006608ac1c582db0552001c04285d3084e0f5c35580fb0856149c49480bf04de21bc04f895103e204ac30d83f70d22357473f8e5503460cf2348c0bf0f464024310c6d92311186e3d185e50fea1574676884e8457) (ReplayFast.packedGroup 6 0x13a06bc743111a1a041bc86f680bb07cc54c8a910eb6159478189870245013e02e804f01ae00a41fb85f5005e07cc410867d0bd20f6c2e687e50fa638d4787874d1aa5035e014804f0bea017401788210bd20f6c2e68e3500f61a3c079802900ba013c2fa88210bd20f6c01785cd1c6a01ec347858503e60e2406b80fb08221a3c2c285cd206626247b58451034240e207dc80d130e15943af8f0281e716142e68e3503e63bec09140d79406074c54440878ada13dc2e98d590391013e027805d079600a406b8a950b7a07cc154808706f203cc5a18743111a249c494887710de0bd40e1855e81e72ba41fb83db0fca15745858d1b01e5035e07d810100ba013c1e5802903e6021c168858510422a5c57583790cfa06f411e814507122c34161820b07da08cc430886310a604c443c833119061dec06b41458b0a193409c81f307962a5c5758379024606f411e8c6f02c2159458690851671021e02e8029005e081c0ff86250402112439a800b010e18242c2857904de11641bc8235082219d207dc04f0a8600a203dc67d044d013e027807b1686017454a81bd168a040457483f1047a060459785990bca07cc3fa895d111a24847f789531a8e2cda027c101009e01ec02e8029005e17943fa80fb081609f207dc4490ae6102c1a2404f80f6017401482a91042013c575407b80ba00a401783db0b9a040403d8a95168a2ba40de85d5047a22f458583891c6a07cc1bc80fb013e16140dc8ec102da159459b40fb964a1a3c3408ec280f7051408085cd00520f6c02e802f1c6a01ec2f6917880f70f6c168858501f60d8403d8389024707cc1bc8ec080f7175403d812309e21b4c57142d184de1a3c33d822783e63a2c78740fb813e161407d414582022bb401485cd07b601740178e3503e63bec33e837903e62a640de85cd028a2c3c1c48ec30a623b020a2c67d06f207cc11e83db07960b0c1f6820b028a08cc39f88610c5a04c42088c6e82030aa401440fb92de10c4832407b8cb22c1202ec029005e2bec129805d15fa01ec07d82a90202178c22385cb041a10ac26980bf00b2197207dc2530ac215b42b2826f085e2bda03dc02f15f600a402e8afd01f624847f78253055201ea02ec25315f60f6c2e6805d07ee1f943e982a90aba1d342238aef1a36233202eca870b7a094c57d8aff0baa0aa4223807b047a1b8c1f889371f62089c40b80ed15ea01742b085ed0ada1c5c13786770e7501762238aff15f603fc2c2805c859340940a0428581ce00bc5008d9f15ea13cc718427d83e60de476542539402074c54341ef8cf613dc3c6893d0e21077e747892710ee1d0c06b414581ae206c8c04101950e2bec57a89a7088d03fe2ea841d04dd03ce1058eb881d7174c58a40d7879607cc47b4037a11e04040954029a26a035c014810501fe040c07581450b7a00dc01785e5083e082489383d115be032c11e80f303be08ac35887bc83bf173418686db0fc21bb42d786850aaa0cb439f83690ebe1a943c8811da0b62442079c14b047a032c0de8ee107f222f45808133004e02640798579203903ce1f8879907a216f40de85af0d0a03cc46e40eba26a00a408280d7028a06f401b802f0bca107c1048adf0b9607bc26985af026608342aa83f90c3203aa06bc145006e00a42f2841f226a142c0828adf01ae2c6c21580cb224e09f428585e5083e00dc06b8b1b005e082435587ff0e863db47e240d7805200dc0a2850b226a041456f85e5083e03fc08180d7224e032c35684f1134e143c2b088710296220408e84be81af00a40768037028a142c89a810515be179420f823d04a6178c06b81df04fb13dc13780ff02060a120efd1350f3603fc081827d03be09bc142c4d3029610c42c2850d2089077e33d81de84fb16f447285ef0ba609f20efc4a510f6205c38b87190dbe1a9426f81df087e109424142539dc23ec458e41a78b0a06e20a2ca8b006f075401b413382ca04ca03dcafb15fe05042234037a26a051401b8361005e2a1c541802901da01ec0828a8507d20dd434e896b045622643f08c730faa0fec3ab836b0aa901ee01b8361005e2a1c541802901da186c1fc81a7150a08f40b886df06ea2134334896b0aaa16bc450816d11160cbc137807b1329069e0828028828b00dc5478a9509e22a0c35683c5005e2a1c0148105150a0e5c42f4037a26a00dc0a283f8806f00dc2f2841f078a00bc104802906ea041454290ab11363fc474783a30455051601b802f041219a40f785ae806f00dc2e9861b0a3616ba01bc5e5083e142c0178209005203b40828a8507d208f47d88a99198608ac2e786ae805344d42f2841f005e08241e58037034e00a4545814515be08f4129912705e62c6c0f9809084a700dc3828028806f05142f2841f005e08241e58037224e069c7708a8b163a2b7c0de83f1047a22f458081f304a621a47f78d470f920b242d74037805200bc16890ff055a17b40178209034e00a458e8adf006e16142bc826f0b5e1a041bc8d470eb620b201bc5e5083e00bc10481f30bda00dc78241a7850a05140d38029005e08240ea8361150a0fa434e82f304550a160a28977034e00bc2f2841f0412075489383c5150a0dcc0f984031ff2094a009c56d0025069e0a285cb005e179420f820903aa0f14542823d06e607cc142896a828b0ab4014411d884a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c84151801111f6299441084368027150c009817d000a01340c0c1cf150d01360d68181009a004c02e8f21152a2a442b7837b1d1e1d0c49388150f2a19ec1248a8c835b073c009404d802606042b3817d1e420134288418192f6004a00dc1d90869004e0098181055e1622009c007094e06e42dd8007030213a43dc85d307b23c842f281230026074c27d801b0aca06b433e82530bde2a241c588e511c6205c40a847880270f6400385e51e42048c0098565035a27b41c4855d0bc60134129834d0ece1f340a681e1859a3fdc19e89cb064a099c5f24013800e179479081230ba60f642b281ad0cfa004c5018a09071215742f184a503c2094c166834d0ed61d9c3e686cf033a090c02b891103fa3fc445d831483c3174c2b28013141216ec00d84f705ba09ba0dcc0070bd10606008802f1e4229541a085ab1042144201bc099024e00da0adc2c3047a07cc105836718d20e8209cc02303e6294207fc0f30d7103ae49a867d142900ce00385e523362a1c019800481cb17942d5917f233500ce1518032810f0ad400c404d8e86236c7474029800e017400c82a9056a0abc52e8a3f14a6298c52880e5134d008e0028a548033001c0cd40138b7a0f0a003c011054a00441578011056601342f18029010e111c04f80190bca07541048429000e19f400987ff045606b41c6855516260e1c17382cd069a037c0fe8def0d29004e00c8011010e082400385650ba60acc214867d009a16f43d1801309e217bc47188150046155479c875f0f25021e00882af0052021c02681e1003210a42b285d30052006416d85bd002216140dc912709e2006c115823b0aaa0da41c78f56809b004415781e1009a08240ad804d088e00440f08029003216f42b281d516322c74371875b0f8a13c40c08b12809b01340f0801901d62c6456f8b1d16360b2480a40eb83aa0062026c1e10f46004c014804d010f0b942d7404d803207542de856507f2142c10b8ade805309bc00882a503de07842b680190b7a00a416d815b0ba6142c27b85ef11c23fc4043831f009a04e2043c5d3003216f42b6850b09ee17bc47188150aaa1d7c79c8548809b078400c802905b6056c2e985bd0ada004428584f70bde238c40a80ff00470e1c0114029803207540f0856d01fe1794104850b09ee19ec014822b0e864054814892701d6205420c879506d21552014c0190a1619ec27b801104120f342b685bd0f460f84014801303fe15541b482c3010e01342d741ff802208ec07fc26f00220a9407f4139802207541158b01202a14e4104814d0e7e19ca026c5cd0af21424026873f0f2a244448c887910ba222c17885ef0272070c2c884bd0a5501362e6852d009a14a207fc1ef07f2078400c856d0b7a075458c80ff15bd07be157801083c30acc008401980220acc00c41df8e7e308a00cc011055e00620e4c0d50cd9060606f90088033006454540238bc60f741a6867d064e090a00cc1c903be2a448428019224e142c27881df004606045428a9106ea0b6c2aa838f010244b2011ca910022008c54341df8a16072400c91270bc6174c27885b9059e17bc47288e3102e205480c837f0cfa1b7c3c987570ebe1f7c1fd8a8883932a2c2858a9903920604542896902810726008850b0032449c54381c91522008e1528022839313c430d8a990b72004416785ef11be3fbc29e82a51509006600880190373037c2e5911701e64134269843b04c200da066c1e101990606152801080332a2c00882a50962004c2dd8a990a162a140a089331fe2006487c4161870e179a0a2c5cb0b8104c61eb86ca824717d459e40fb803a181a079c5cb0419001616d8004800f0b6c00340d782fa268a06ac0d5048101760be899e809f178c497402985a60042009c011224e0b4c1154011809e1b0401482b5002616142178011009e0174079802f158e2b5c5678ad515a213c42e9801a802700a4008804f00ba09bc06b8f21005e2b1c5418ad7159e2b6427585d50025035e1378011009e00a402e80d701e600bc5638a8315ae2b3c56a871b129613ac49389291256205440b888b0ada1d0c2f781ef2281035e008804f00ba03cc5418ad7159e2b6456a871b09d61754495888b1329004602786c1009e03ec008826f0b0a10bc568401180520ad401485cd0022013c56c856d0baa035a07dc0290b9a0044027805d01e60aa415a8acf15b22b1411c8ad481af00a42e68011009e017407980d715b103ce2de85b91535024613c895280bb02442de85cb009e00a40178ac70d8201740508acd12a62b442e980f315b23c840088ad515ae13dc00d40f3809e00bc01486c100ba02844a98ad1159a15b4563875b01e62b5c1bc891281e7013c04880290d820174050895315a2174c566856d0b7a45fc06bcad5083a0aa45624091809e2a0a02ec2b5013e16142188550809f00a40278f2101e6035c07d81010796166402e81230e86223449089271fde21dc0e98a1306f207cc72882ef02720e7c1cd809111ba282481c87b88247017407980fb03a6284202ec02f01ae161420d80f301f604040148a9703be2a24324805c820300bc12940fb81e600a4027917f0602039c3f782850b9a0f6c0178e3501f5035e07984c30ada00bc07982530202166406b85e8820303cc0278029005e0f6c3f7917f21f6039c18080fb83e6382a079c029056a) (ReplayFast.packedGroup 6 0x2b411a863b0c72126c18d807908e1050e00a80d50286040c093814a8287005406a814302c616fa0a1c015014a0abc3ff80d50286064c11a863b02ce126a11ac68921623baa0cec3dd115d064e0a184a102cf113c0a5c5f70369050e34780691f823f2c6f0847d050902a606a80a902ce06940b680a5002a0acc15282af03f602043ff82e5027f1a3c05640a9815203542bc81b5027e11540a5413f8af2155a09ec23504dd02a606a85bf0176005201cc0df01aa005401c8149028616fc0e4812a80730abc00d82a5002a00e40c98ced027e0abc15984a5014a04f41b191170ffe1a940548004827b005401c819307ba0abc15280df01aa272c0ce812b01f243a404980990b4e178c09e419d802a0f7406f80d50206049c0dd911704ce0c4c19d847083270f7406f82cd070e0c4c13381fb052a437c0939149039104fe0528012800b0014096c3c90e6d02a62e181cf03b20b8c33e820b05ba1a3c7a040398072099c88b4039869e00541ee82af054a0acc06f84a501aa0294054812b0072040c26d805309a222c477e85f704c2166c2cf802b08e20eec89b83130636059409f8c4107fd02a604f80930132049c2df835b08e204b489b8193062500e615980a901be0a94157834f033a401c00a83dd01aa0294095810309b617dc1b087ff189e1edc1d6803906350d8605287fb01590d3e00a80df01aa1374095809f012616fc05d8ff4868b0f7c16687af0ffa0e1482b4005800a3092052c005014901860028060822f001408b40c1800a03021a0c0050c4d01a60028068866300141a74287800a0a1a197c00521f90cb60028bb8864f001453b429d800a0a72186c0051b350c060028b9a85eb001476f42f3800a2982178c00516950bbe0028b7a85db001451c42e9800a2afa173c00514610b8e0028aa685b300145c842cf800a2cd2165c00515710b260028bae850b0014591427d800a2c2213cc0051679094e0028ba0848700145c44241800a287a11dc00514e508e60028a16846700145ad422f800a2d5a115c0051539089e0028aa8842f0014560420d800a2ad2104c0051549081e00289f48403001427e41ff800a27920f7c0051475076e0028b7683b3001455041d5800a2dc20e9c0051761073e0028abc838b00145d241bd800a2ed20dcc00516f906b600289b300c1068e25a8e2a833717744674181963605c60e68a96812b02f404a416f800a01840ba816e80af1e7c3d0805682df082c1b78e9702ae2c520afc0051681050626c84868273240c00ac005002903ae0028a9281d31f0c4bc40e58d5a2c4a06bc0050b39021e002837f06f22e0a042c5870bf501760028b2c809b00145694033800a2832017c00515f100a61b48e60804700145cb401b800a2c5a00cc00515cd004e0028b3e802321ac4e240079072001600281d503b628fc0028007080244d2002c005010e004a002c011000a00a41a08511039e0064011802f14aa208400d402980320a8c011c0110335006600c801101d6004a00cc019002200140e780230036068c5294019802200140e780e880271624008c01900220ac400380110bca467402680070bea001400d801303a6001c509814112663fc429c873f002213a450585d307aa392c50485bd1d1e1594129841d179e09ba00dc0330b1200a40728033003616242f282a92335006e0028033039e008c1e68589005206f400985e5233616ac5298a670a220f6c2e783f10f3217540a0893310d6006c1a0823d00422644160916707e60bb409c837905c61f5c7ef4033800a0044019805d03a6001c00884e9141616f400985e5088e46742f4825314260ac42fa86e3045e13c46408a0880670044019805d85460062019c0050066001c00885e9094e0ac400981d3000e284c2fa86e3002213a450585d30b7a1594117841d09e209bc0c08a08806700140e9800714520044003800503a628740198013010a13a450585650b9a1b1c39f8379059500ce0098005000e02140e98a270dc600140e98007144e004c042801109d2282c2de85e50ffa08bc24f88b8800b001402e8032805f0a8c01740338b7616240198589147e004c54c80d7107604041b640eb82be0db2074c01314cd0176002801900220a8c00882b101d2001c253805d151e004c54c87a3002213a43dc85bb0bea0714453856305d1017600880070026017454c40e9800e27a202ec3f10f4613a43dc85d30562180c2fa4019800e44d2002c005210e017400882b10031017600281ad0032421c08680110bea1ccc026c2a3094d006676c8005809a001400c917f00ba00a44eb82b1002101ee2ec890f12223fbc43c8df90f910016002804d93f2001c2d54005835a00640b782a9035a0f6c00380050052173c2ea80130a220134075836d05a60d0471a80e913421b8c11e807b02e21a3c81d80ed18b103a600380e9148503ae002804d0aca03ac4d08377148d03ae29a8a4313be03ac6a3416f8b12004415189eb13ee050449a88150dc600442748a0b22fa15943ad822f0cfa13c40b7878c8033179400c89ee835b004c54c41818da20d4a0afc02902030b640df83bf09a61842074c029000e29345278a4902820b4c0af8937148203b443a80e88033001c8cd401380260064009913480370b4c01440138026006c1948028809b060452a401b80360a8c009401b8202004c834801b0026)) (q (ReplayFast.packedGroup 6 0x3e15582a9024500361558287081e001c00682a91a06004c1e986ab1996003c13e80c106e2077c33e87a71096249a023c1cf10420822022ce4100630464001401f8032007400f80470062011400382ab050e103c3cd800d06f2003c01740458062011c00382a306f2174411d4031808e0aac154812313760aac143879b081e001c00682a3001e011402f800d000e1e6c1558287081e003c151868f0062027406b8d8f023637da018c2ab050e1a3c1fa8007081e1e6c0188107012f009c04b8169034d00c60df88ed051e00c2022c2ab050e0034003879b081e003c15482a300be45b415582870d1e0aa415180e70b9e1e6c2078007001a0fd4058804501c2070412284a902121254267832b123d0426347800f034e0d2c084404581ce003c022803d03660424195828917820d2a084c47301ae046472040b1801a001c3cd82ab050e103c00787e505520a8c1fa828b007e02d486d83c1012e01140dd81b30afe04d417080d702b2057a023c2ab0552048c179867d001a0a8c1558007050e011c3f282a901621dcc0118ec91ede035c34781091c4a039c28b9157046a18ac86d809d1b61042608f8f5e81630a8c155800d000e0a1c15480470cfa0134058810904de1a3c0468ec31b5a1a0c70e8111049a395c7b483b31909042605d857f09fe07740738107061102c6026805f0d1e035c07580c51bee0924073405f8cfa035c761404786e209f200fc897003b06a400c400f82c20cf2003c2ab0822001c154838b1995003615582a905460fd400e800d0822102c784828705da003c016801f106e190c59482f700160a2c14682470162067200fc2390a3a07c430281ef021e081a007c6a5003d003615582a3001a20dc39a800f050e103c0238cad21fe0cb2023c00f05460034224862521d620dc11882910931003e151800d0e6a20dc15582a9001e007e11c82ed02121aac0f783db1331003e00682a904820a8c39a84490d16189441b801d04624124144800f1eee3a041758fe6801f017c207801f069606cc0ff400d8552011c103800f0552011c0f782ab05da0a8c11c800d0a3a07c4087c6ab12b624a44378255219a02fc02982e6808f003c00683d7003a07c415582a90546043c32f8047080e182432385fd0246039c8a280e101ea112c11582e9229a1aac1188bcf0d05043e155800f001a0aa4151810f0a3a07c42fe812301ea08ac17486ab1fe61264106854518ae191c359410f85560f5c151851d003a07c415483f5051600fc17e83c105fe048c07a822b05d23fcc823820c81eb068402686ab0025003e62f800d87ae0a8c15582a907ea1a94594810f082600343f287b1068a00b40198edb1652190c00e85fd036606ec0078547094a2fc2006c3f507ae104c08782a31652002c0068edb0c861a9400e82ab100e05cc7f28269035217f40d9802d01ea177c0fb87df0fe9068602681a1002506a6154803283430314884895a833b0fd4403817304d20a84370914c832740444ad4191894a176c482854b09c9062e2ed90e50a0212948318bcb0142132a0b9c6092025059e0b38b4d0d622de20b3c6ab0d522d220a5c94b159e1aac5984143936e2cba084c6970c820b9c11c86ad05d900fe01f82a905460aac0848411214200b40a186971f56332a084c03f05520a4415182ab02120ea41db814b0016059c1db83a90296002c247864b0d121a3c226833882971bac0a541678a66410a084c2ab05460a6414882a9007e16cc0df83b707ea04240b3835706b201c40b985531ae9059e208802d2142050c34b8fab000d050e2d485a10bf20a1a084c03f05520a4414c82a3021202ac2d985a90b42332c65c909282130e440c8403f807e0e2c08482ab0822001a084c03f0b5216842088e86807f0aa40e081bf0212009c0a183a9076e0a4415182ab0c52059c10886831cde00fc4588313031600b460381d304660b44121418b8b52209a0b3c10902860a8c15586290322123c1d9903d0315050e0df82a905220a8c1558143057d052e202815d091d050e0df81c1012e16844d28193050e10440a1814b02ce046c5ea41938b4208e4176802d0d5a1a9417384331bfd06462028625091d059e5ea8bff044a300a0a5cb6d0809050e08f8121177600b4352821c827f0ee400e831281eb26d400783ba803f104400f40f39ade047c6e7401f803e065c0c88d7e810f1d5c3ad875d05c21e9413e407d81e6134c382403980fa005418e82b3055e02943ff82a50566021c03e80390d1e01a47b8826f0c1e00948038980810f0abc03e803901aa029404f809301320acc3ff868f00d23dc404383dd06b611c4189812904ce0672054c37105b101f61598015054a0e1c67682af002a02940a181a903621ffc0a5813f015a122c054812b18fe01f489b81e48153029415780150ffe050c0d8814b027e02a41c380ad092206bc01c80d50206049407a915d08e1052e00a8143035206c413281fb0256058c0e44143814a0abc00a87ff070e0a94054803901aa050c0d281a110b6003c0a58103024a072423881bf02ce02b4133819d03fa08a479b8f450326384a0fecd711ba6064c6f3419d9f823f6c71b8193896e10820b3c7ff1a7a03d407d81fd07fe42c44dc40f59a7a0f7418d819d131e1a2407a8273075e313c0118f171e8e08846f4414b814a0abc3ff801507ba03540958265027e) (q (ReplayFast.packedGroup 6 0x1b606f824b07160a8c036801904fa082c15882790206057c1fb85e320e203e2081c2a3003201b43b2827c81eb057c14e86e30f8e24dc43a88170506046480c406d81ea05a41c5862f00da37aa07ac03905460e2c06f83d901ea0424081800d056205b40b2827905c234240af8131020e066416a87cd03c205242fb81b703821c82084c2a304fa085408440f987ee1fa43f285e301f209e2084c2a30032082c1c580df04961024158827902121f942f180f882130a8c00c876502bd03d64998ff101be0f6407a81090fca03ec07541098562037c2ac87f4820f19f410c8355126218543048613064a057c3ad86e31fb9040e16683f3082d03ee00984150a7103d601c82a30716037c10a80f50fd2003407d82e104f2085449a888504fa19f410583710ebe3c74338861f0582040a07dc3f7001a037c3f482790fca0e2c12585e104fa082c07cc371053e004a07ac2a302be006413e876501c30ac413c40df81be00e401940df85620a1a014c0290019036e410827881ab0f6c7db40c387ae26f2060c11704a501461e483d3045d013e13c804f0182004c028806122fe2912028c013018209e4061805105620ef4060405181aa04340738051077a1fbc1ed800d21f6013419780d717fa03ac11e83d104fa00bc128880310d1035608683bd05620aac1c58fd901ce0144006815f04fa082c1b88e0d1d264032061c2790182004c8bf83bc80a3043402840c180260294019405180920304119404f8026029444b80328077030c7854027804e013c01d80511b81033e30681888193172405240c181820b9c065820681830324062820c814f063c0c28e6880df360c0bf8d8a80bf017c0ea83f10389017e1f583e90371014602784671ba9013e013803b08f611946e1403b88fe11f41d8402b849e0d62013c46b1b9612042368f9e8013166c0aa400180be03ec004800100c2037c2e382f88003002400082af00be0e5407d802b020e0acc15289b30b021a3c01d804f0f0e1a3c4d98395004d013e30480cf0a42117c6158d8c8077160434788d1072a04a40938955009e138c01d90cf0f9a23e41ae400981f6041c15980090b021a3a004c2af00be000407d80090f0e01844d982a50566041c0158051072a1604013c061004e20d41374009855e0a94159805f020e00ac07d800100a20e5403782d31f56231c00487f70d7e401c16a832480df160405340098c462414004806e814f0e540308521087a26cc22f857508ad01be06784c680a30e54094812712aa013c482803b0086124c21e404f891a086c037835d014e153c22b403ba09e01844d98395021a009c0278f591e3a3d4c7a68e1d08b603d2013c061100a00ec2bd81091d52009a027c06113660e547a6839504de06b4138845d1ea500d606084630622108a000c05f00020b4c030838300be00041698061055e0acc07d8ea9054a00d43ee8026806b00ec58e8adf07e21f7401a40018002017c15780fb020e0acc152805100c20424027803b0b0215d4347826f08ae023c8858dcd09da2c4a028c2af01f60f7401581070566037c7d5881d0fee09840418d94804f25dc0e680270cfa2a5201dc67d009d00d658a89931639009e0e68a9113262a62000c02b059a0f7407d810705660abc468800101b607ec0a7831b0a3e1d443a9874b00a21fdc19281270b5900061598107055e038407d88d10972058c01582cd0bb603540e4802701f200043fb82df0f9a138c272821b0b660adc09540018566041c15780fb11a212e42c0826f0d1e15d41ee82db0056092c3d182d318be1d44136826104ce020c6fe812b21ae01bc00086810cfe00d401d810f03d23ef201acf95006a38a2087c45d03460d0a070c02b059a03ec08380d505660abc2c088d102c6028408781c9004e03e478587f70ea2038207cc0fb0bb600ac152900701f21384271821303da12ac14b913a821f0f740fd8306820737bc80f40f5896a0bd2015c0fb00562342027c103155500ae02f802b00c20e0c083804f01ea04a4157805f07260a94676802b021e0acc2c0806102361aec02080a700de05dc091c12304de09c425b84b31c29046e4a7826f09da044654a8103839a2c6207ac4972131013e157805f020e0e4c1528ced009e36342c09098809f041c01582a519da0abc02f8393009e17cc087806101aa0acc1328267025644fc08180f50212060408d90990af605d40888123030e065c6c441239e9e3d6c25a8e1e82370e4c676806104621604137808f0d522dcc6948b9281eb098c12e82670fc618041ff8647116a03d419082048223018408481810d522dcc0b78b92809f04446c6858102ed00ae07d805f055e129416980df020e0acc2ed8fab209e20742e3826104d61afc08d812308660cfc242802b22ee013c26f829705ad048e827843b0142413c2ed802b037e215208dc4a5024e124c0218a7b014d04462489098821f017c0878061039a2a3a087c2af162504260308181039a0df41e48a8f150a165c54a4107a17203ee02f854c81eb0d4407d40e187c23bdc36b40c188c6030423a845d1b8503066dc84691f0102c6180801a80bf017c2c18038813b14bc33290670945017e02f85c50071017e8498038808f1f7455d401f8e861e2480a401d8706264a007c5c51349003600c801d003e0a8c026800f001a0aac15180d701ea011c174400d801a) (ReplayFast.packedGroup 6 0x161402081b50db2379c33e8fdb0a323d1404e82210a3a3c4a02ac2790d561a3c034804303261c64113890706020152021cde10c2e029c7cc8faf0a3a278c05640418b0a10c404e402b803200348cd8001002a006400680db063a029413c87ff0d1e01a47b8801b059a083c1bf8b1b045e1aac7ed86d902e6026c08284a500b236a200cc015014a000413a80db07ae00641c5814d03f2043c3478041059a157448590431fee141c33187f50e9600ac181832280570b341eb8199091e00ac3e78d950d421452020c27501b6005400c838b029a07e4347810f00020f5c0a380a51f8e010402187f50a1215e42f0900500d6141c0938129013216fc06683b502d60652021c001002a051c0a680431b1a12ec09381291c9e16fa021c001002a051c0a6851d008606cc0bd80790069010e0008147029a049c09485450b7e1874821875301661dc2020c38b0cc2071c020846e803309d406d8279002a000400c80430822020419881750cfa3a843e080af1d3102060528081020209e419686d90d69020613a87c10d1e0c2c19686d9015e3d12021c275003209e40528001015202043e0868f008610c428e85ff065a1882040c27904ea0064054808104f20c9c33e80af1e39010e2848001002a036c1eb8147003202943e0868f0aee010c1fb85e11c761d4c325863d0d9218dc8c683b5065a46240938129012902a613a833102ea0c9c05487c11d2e02be105827c815305d419883270cfa3a6a00cc01501b60f5c0008131070a0fcc0a38097015200647228347208200d200cc01501b600041eb8385028e02a407180a5196a0062054c0db002a0e1405282590fea17843b6834c812f0b3428e81790679010e00682b5053a0294000815f0026010c03fc3d507a62a0a021c2790dc60294080832d17da1eac726804c807b08bc12980c10f59006e1bf80a8801f18ec0974009910e283a003c009001e001a004c01b000e06c40d5800900fe010c01e407f8362001c00481ab11d100f62e280ae80730e3c1ff82fb060a0f0200dc00703621402003c0070712006c8ce4031819e133200dc007070e04e2003c0070066006c1c580148037001c0198039000e00cc01880a5034a0d8c1c7801b0602013400983c50806226c0b18ff10b7e381407e805c8063006c0d280070066027c049838f014a0d8c03f8301007a2a7c13e820b006100f605282f105de025c09681630d4a1ac40a281da8063100c44f8867100a08da003c3bd0716007c224810304fa06ac003800d12c2082c73580311bea070c0754031821a00f486d80311c7d040e1c58102811b0234137411b89de09ba08bc57104dd045627c826e814f11a4137406f814e01ba015c3fb0055030e061825a821f0eac09f410987e20a0207cc1e303e9036e15c80010579023e0478e5d022a3732047c121216500b617081d11d0a1ee200cc2f301d609e40268013039600cc447808f005e0f5c494886f0d560aa41c282cd003225440f88315026219f401683831ed21b8434d891a811f004c06d804c805300bc13e815f011e007c02683cb005203e2047c7fd0ff21c1c04740f982120cbc07c4109924221a40af802f0b16175c44682cf009e004c38380a50ffa00cc00f804d02121b34048805c821300bc490858b111a042207cc92104fa00bc0af8a5b01f20bcc084901501d5042602787070ffa007c026823d001903e613e815f0eba0fbc1b482c30f9224d4442833302a6243c0be80f90662013c44a899681f3057c3ae87a30e860f3c3fc80f90b161ea401489208117022c13741078296050a07dc39900c503d61e9831706261cfc0f887a921c20942076c8c30025018e026810d00c60ef4009805d1186003206fc14108b102e60eb80b9140903260528062818703242e4806280cf073454440659c32116c25884950926122470e8e1b1c2e030c328829501be08041a088c500ca019c8528df31c1a11043c285350a76388c2068e2481bf1c3471086bb215e37dc1118e0c8187385c70c84b10b8e132485e8e1f0e1e09e41a086f30df201940338df318563832047c7a3009d008e011819e80db023c1374035893a00d413740639996018c01987a3233a0e2c006873d02be156413e804f0e0e1b8c14382e10cb614fa031c033018603d400c919d0e7a01b40af829d00c60fcc06a82ba80c7018c3d1827d009e1b8c652893710ea205c86e8d4b01be03b4137869300b903d61c583bc818709d4006919c810f087c0f88103003e01341eb800d01d60f4406280870026170c1b8827d0186202407d4087821a1f943f7815f04f2021c07a4103803e035a07cc3ef030501ee1bd856b0eb6175c03d40e19c12029206fc6ad11a503662ee87eb0be102e60e689e8804f009c0c640b5900a3e6204bc5c303b1018e086804d1996007e07580e1001a19f4036802f06f2037c07c827d07e6018c36f86e302be1f942f187df00261d5c00f4063807200cc036802f06f21c1c33e827501f209f41c483d907e60f3419780df00c6040c08c8115203223f447f89011fe2219480a8237002609ec13b87e50502057a031c0330cfa1c1c0178379002e042c0318f5909f213d408f826f00ba387406c809680c71a3c83e8097017202d413980631c42047c7ae41039cae396481d887d0fca396c3a1801281f309d4105876502be037c1fb831f0496178c838841101f1)))) (q (q (ReplayFast.packedGroup 6 0x8e0628036802f01842e385db2126286401c80170552008c40e904f05f205cc864851300ae197401f8336802f00e403085c71c72176c50c800b0b8e008c40e80250322188c00b83468073176c03085c72126002c36e80390fb618a403890e88073171c84985db10aa427c0c54037847a2362015cdbb1e1a371a013cf8d1f46028c6e8400b804e00f401c800b007600dc015804112ea2cca020c03d00562a3a01ec039001600ec35583d3000a22fc49488170ee900ee000802b159e00e400586a90cfa00140008a83007a064a01cc02b007203840058037000a00040a58ad7166219f4287886b11fe010401d88d080831b8c389403981c22a5a015c0050b8e00ac3f5841101c20ad415480010082009401c4041800a00ac3f58411056a0aa400081250252129440f8905000e40ec0f3403d91e2208a01cc039000900ee07080050fd62d1a005c00b056a03845a1400b856a00ec5978037000a00f411e86b11c0a24a4437800b008228bc5614041856a00f401d8b2f006e08f43588e05125221bc005800507e204dc023403d806e000415a800500561fac5b483f1007617143ee8b61212616042c18805003a018201dc0051206001415a803b0fba2cda01dc2b514c600142ed80d9006e0ad45a2803b07e2264c872880480770e0c531403785520ad4574800500561fc41548aeb000a00ac3f582a915da0ad400282a9000200dc0b38ac515c62a1433e8e050196064c490892911b2208c7f78817073a237438980c715c900de00082a9158a00140158411056a0aa43558a850cfa223c49488170e261b7c01b4039856a00de28086230a0600141548001103e049c31184a5200e001c6c6402b91a20012013ca2f0009009649182948007000c15a83990065008e22b91450535001e28e854102a221fa001c0030e72008a001c00d000608f400340039e420ad415582b10046009400182db133600ac87f8389004e0034075829d009a1e5c2e180c506be37dc7e180448057000c16d8023056243fc1588023001a00940018027065e0aac15a82db00560854039914518f2016a015c04d0e860f3c13e83ed02b5009e00181f3000f0ac402640038bfa00bc006802707e609f410582b1009a1024012807f055600ac01b80030a3a001c79b4037847a047c08c82511d1209fa015c027075a0e2c1eb84d6804f3f641c583d7004a0ac4006802305560ad474187250e5a1cac026802703e200ac01c8119010e00dc8038d8d170a139c7e1806500a500e61588023001a00941eb838b1fb23a0c395804d004e3a0c395872d0e4a0e2c01182b105560ad43bb9007006f458c2718fc3150100ae08f824d1f7608b47ad4027804e02fc08f80530a3a000a013c07f047a0944434886f1fde053401385c3042e351c04882ca804f08f403f879701ea0b04166830d065e2042012c02322fe004a011c02b0562008c02482b501ce0aac01380250a3a00dc6b58d6d023212cc6b380f302162ca201bc2b1004a112415880fa804b00ac01380250562008c02482b501ce35a401b87f305560ad4329808509cd00de01282b1056a039c63c80028057003479082b1004600941978049056a332c026815f00c608f43cc802f07963f7c434880304fa0fcc1c480d501d9009601287f3088a009401387f30562008c02482b501ce1da4055811b1ad9009e3f98089011a021403040258562018c06b40238732017200dc67d07061d6c26a856b073a04743c94019900a1e4a00ac105103e207436f90ac80170f4473a4007a00e1f044b08034800b006415a919b0002006415a801500460ab40028421000e002c20f400780be1dbc05840058002006415a8023055a1c1c002800700be107c0058253037a0b244df88328017029400980511c0a1ac4494892d10de228c50d800a800b013c00d805117da108420f8e050d6224a4002886f001707540608e42800f001c00a814d00020064166838707f6009418c851d0a5e1614005903d036639b401a400b800214741fd8015070e0b3415682030016009c73683e30069009e1fd82cd0075009600a8387029a00641568001063a1d4c1668025012e40b400585e3069a1dac3468459006900963a983fb059a0c3c015802506b203dc803807720de009c28f8034804b1f3c3b5868d004900ae1a683a50ed61a346c6823f0afa00d2003c015029a00641568001024e04a4003809f00560b3409990430b7e0e9c05e85a5095e02cc1a68753049d00ae0498099013e001c0948015029a006415682b50e0e000402780b100362fb4210802b0e7e0c6428e815d0d76151476781228057193c11781d5047a00f2011c019056a00540528001005604a430e8039029a001c25d8037017604cc00d807d004500e606880188057006415a80a5005601f43fc402b80320ad400a919b0056250c39481ea8057006415a919b100a00ac0208039016a185c6f0403980320ad405080150b960ab400087230e52014c4b18feb1192133c06e80b70d6616cc31c9101099a199c3db8335070e00e2020c5cb0dde3f02015c8050002147421c802b1f82000c34686670d0d00ae000851d00320ad400a88052336107c02087230e52465c0158d990daa22da015c0a7005501060218387004900ae8cb868d1dda199c1108f30803300540008019001a00ac8cd8387029a001c05282790ffe004c20f86ab00aa) (ReplayFast.packedGroup 5 0x2a2c58e8b190bba4394002800b00022b2c2ee80171626223c49488170d56221c0104017911e24a440b86ab13e60012009c015000e000400d8013020e07340038a97002e2a3a009c037153200142ee8015152e006c0008a830d56004c003838121ca221c0118907114642ac1948a84804700142ee80218e261b7c07f401b800e002c08840158016001c01c80290222008c2b58a8b163a006c3ad80db000e001433e83830f26005448b401b8072002c0008acb07a200a458e80070222008458980cb003500e60028007070200040099115006e3aa454c4037839a001a011c007000200147548023005b0e040099115039a2a62011c0051d5202fc2e48007001600040888a8b163a2b2c1e8801b0d4a008462f8af1027601ec39f86010752062a00dc00b00022b2c00d8007800a00b42c1800b000e296200ac8170029001e0038a67000a00dc3f3802300160ca406d4037800a001c01185c70c62299a003c00500463eac0118007005e1f0c00587f70f36008c002881d0b8e0be4017800114a20f14016800b01060dfc06d825f222a297a003c023005e129400285db0f8600b40058001024a04a4874881f0cd600dc0c8828d0526001c04187f722ea1e6c3d989db1b1900de01680050bb6008c09290e90b8e37fc40f866b025200bc25287c3001600043fb8891006e294c14986fd000e030c26340378016008c017827501b500be25280050bb63eac3958725103a0494272402d800a1404011c00500c2160c01140299d520012012d0930009008e85c800480432b2c0728b1880331f740024017800201fc0028741125224b440b88a306fa1c5420183eb0eaa2a62009c3c7078a2a0a001c0030d1d004608b8018801b0134001800d004609e414380170d4a1aac35686a70812103c20880290026017406487e50b9e2664017815f053a1cfc02686e30f320f2c11e8275021a0cbc7e180110bae00b43498887022a1c5c47e88030049004619786e30f320f2c3dd80210a7a03c407782c5058e24cc49b886b10f2004440b855f06a603e408a86788047013419780228053005c01b8c150047000c14384110812005c006823d04f204340758ccb00460f44009825701921f94434815f00521b8c0844037800609e435586ad00261bfc02e4025821209f200bc0c501d5003e17980611f561fac533800b0fe6005c3f882e114ca00944888ff1001d00963f98a630bb6018487288870eb614042b085d70f1a1d0c52a800f12423fbc46e880f11261c7452b86df0c5e0a4440f400f8fe6298c2ed806121ca221c4ec8115147e171c252888f12b6294435282a3031620746ff8d17001e110a00bc01705e5)) (q (ReplayFast.packedGroup 4 0x35f40188d80801b00045094009800200240058a0b0eb6284a004c001003a002c00481d1107e003a004c75b003a299c0e58a98800b0004012801d005e004c290801d000202ac347800d00c2001400488051b990026347808b001200aa006c001002600cc006808d0011003601985130a42000400980a10d1e0074005800d188a00a40c7800e8067144c000801301421a3c00e80ab00662f74006403380262012015c18f1cf5009e013802b0c2e029c7c1402f803200a2016c07501bd007e00d801e805302e43b1400d931a0032012c8d10019008e025800c804338e4006401fa126003200ec5830019006e2e2800c80331fcc00640178fe2003200ac015002e37441538dde802f034c30b8fbe802b3e5c6dd81131f19004e2c0800c802343b4006400b8aea0032002c00500162822006c00d000200ca006c3bd0bfa007c00640078706001c3e4400b904600145074007926a20540084005822a046c59740018016001c0008019162a07345484001800a0004005800700260ab400a802f0a6a05f400b802d107a3ce40ba83931d3e055c03340178fce1fb40b883c90702445456c8aed0f6a2cca00ac013055a001c005800515be005458e83f10b8a00942c088050039005600980050fce066c00240138016001400a80e9002a002c00280131636) (q (ReplayFast.packedGroup 3 0x4c0458009000a0004055801b100a0284003801117ba0054047866f00590046347801900210036000801d0051001e002801d00260004055800b006a00c401340038012000400e800b002615845058003001e299c4ee837f123a20144164003803a0004014802f001200040018a110046148c00b8005003a004c00080ab005637a409e852500dd000e004800d005e00ac00580011416175c00e801301562014003838307de280c001817f004a148c6ee8dad0e860e14500402b803a004c00080ab00161a3c01880191bd1000e1c18805000600aa017c01300d900ae6c38ddf1b5a0d243b94025803a004c00080ab0016) (ReplayFast.packedGroup 0 0xf800100360084006400180060074005800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35137 : (runProg 6 (evenMask 217) (s35137,get4 s35137 0) p35137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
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
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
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
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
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
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z931 u84 84),(R (R Z4771 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u49 Z2491 49),Z6953,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u20 Z147 20),Z3572,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1170 u24 24),Z5047,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1838,Z6374,Z1838,Z1838⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7286 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z332,Z3828,Z332,Z332⟩,⟨Z1344,(R (R Z5247 u15 15) u79 79),Z1344,Z1344⟩,⟨(R Z2053 u39 39),Z6574,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2832 103),Z7548,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z567,(R (R Z4215 u15 15) u79 79),Z567,Z567⟩,⟨(R u60 Z1432 60),Z5593,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2279 106),Z6762,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3061 60),Z7735,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z992 20),Z4839,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6988,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3618,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1200,(R Z5110 u78 78),Z1200,Z1200⟩,⟨(R Z1869 u104 104),(R Z6418 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7387 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3873,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1368,(R (R Z5271 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u106 Z2177 106),(R Z6620 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2871,Z7584,Z2871,Z2871⟩⟩,⟨⟨Z594,(R (R Z4250 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1483 29),Z5720,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7771 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R Z4906 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z6190,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),Z7084,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z250,Z3672,Z250,Z250⟩,⟨Z1254,(R Z5186 u78 78),Z1254,Z1254⟩,⟨Z1948,Z6496,Z1948,Z1948⟩,⟨Z2772,Z7515,Z2772,Z2772⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z3984 u15 15) u79 79),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1392,(R (R Z5306 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2209,Z6658,Z2209,Z2209⟩,⟨(R u60 Z2947 60),(R Z7622 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4546,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5962,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6849,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,(R (R Z7807 u64 64) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3508,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1125 88),(R (R Z4932 u15 15) u79 79),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1821,Z6286,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7159,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3759,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1315,(R (R Z5225 u15 15) u79 79),Z1315,Z1315⟩,⟨(R (R u103 Z2025 103) u104 104),Z6534,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2794,Z7532,Z2794,Z2794⟩⟩,⟨⟨(R Z537 u15 15),(R Z4170 u78 78),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1412,Z5495,Z1412,Z1412⟩,⟨Z2242,Z6704,Z2242,Z2242⟩,⟨Z3018,(R (R Z7711 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z803 16),Z4742,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1535 93),Z6010,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R Z6873 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3292,(R Z7842 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R (R Z4775 u15 15) u79 79),Z936,Z936⟩,⟨(R u88 Z1641 88),Z6064,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2506 113),Z6957,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3579,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1175 88),(R (R (R Z5061 u15 15) u78 78) u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1848,Z6382,Z1848,Z1848⟩,⟨(R (R Z2676 u84 84) u124 124),Z7311,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3847,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,(R (R Z5253 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6582,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2841,Z7553,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4230 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1445,Z5620,Z1445,Z1445⟩,⟨(R Z2293 u124 124),Z6774,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3068 60),(R Z7742 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨(R u20 Z999 20),Z4857,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1734 u42 42),Z6120,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2524 49),Z6995,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3633,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1235 88),(R Z5143 u78 78),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z1906 109),Z6426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z7491,Z2748,Z2748⟩⟩,⟨⟨(R u88 Z391 88),Z3877,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1375,(R (R Z5276 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u106 Z2183 106),Z6630,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u88 Z2879 88),(R Z7589 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z601,Z4334,Z601,Z601⟩,⟨(R u93 Z1487 93),Z5759,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6830,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),Z7778,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,(R Z4915 u78 78),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z6214,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z7088,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3691,Z263,Z263⟩,⟨(R u29 Z1266 29),(R (R Z5210 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,(R Z6504 u104 104),Z1967,Z1967⟩,⟨Z2776,Z7520,Z2776,Z2776⟩⟩,⟨⟨Z499,(R (R Z4054 u15 15) u79 79),Z499,Z499⟩,⟨Z1396,Z5422,Z1396,Z1396⟩,⟨Z2220,Z6668,Z2220,Z2220⟩,⟨Z2979,Z7688,Z2979,Z2979⟩⟩,⟨⟨Z696,Z4566,Z696,Z696⟩,⟨(R u29 Z1504 29),Z5980,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z6855 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),Z7819,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1135 88),Z4964,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1825,Z6351,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7187 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3763,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,(R (R Z5231 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z6542,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2808 u39 39),Z7536,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z546,(R (R Z4196 u15 15) u79 79),Z546,Z546⟩,⟨(R u60 Z1417 60),Z5505,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),Z6717,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3042,Z7718,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4751 u15 15) u78 78) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z6018,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2444 16),(R Z6883 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3299,(R Z7848 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R Z4782 u15 15) u79 79),Z980,Z980⟩,⟨(R u88 Z1650 88),Z6078,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2510 113),Z6966,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z163,Z3594,Z163,Z163⟩,⟨(R u88 Z1180 88),(R (R (R Z5067 u15 15) u78 78) u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1858,Z6390,Z1858,Z1858⟩,⟨(R (R Z2680 u84 84) u124 124),Z7315,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z3859,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1353,(R (R Z5258 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z6596,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u64 64),Z7559,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4235 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5658,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R Z6798 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7748,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),Z4871,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u106 Z1749 106),Z6146,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2530 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1242 88),(R Z5148 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1924,Z6434,Z1924,Z1924⟩,⟨Z2754,Z7495,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,(R (R Z5283 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u106 Z2187 106),Z6638,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2893,(R Z7604 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z611,Z4362,Z611,Z611⟩,⟨(R u93 Z1491 93),Z5807,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6837,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3198,Z7789,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z87,Z3472,Z87,Z87⟩,⟨(R Z1116 u24 24),(R (R Z4922 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1799,Z6242,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z7093,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3729,Z270,Z270⟩,⟨(R u93 Z1287 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1972 u104 104),Z6512,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2780,Z7524,Z2780,Z2780⟩⟩,⟨⟨(R Z506 u78 78),Z4118,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1403,Z5438,Z1403,Z1403⟩,⟨Z2225,Z6676,Z2225,Z2225⟩,⟨(R u106 Z2991 106),(R Z7697 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u16 Z791 16),Z4608,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1508 29),Z5992,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R Z6861 u104 104),Z2382,Z2382⟩,⟨Z3244,(R Z7826 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨Z1829,Z6360,Z1829,Z1829⟩,⟨(R u113 Z2616 113),Z7206,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z306,Z3773,Z306,Z306⟩,⟨Z1330,(R (R Z5236 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2044,Z6550,Z2044,Z2044⟩,⟨Z2818,(R Z7540 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4202 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5537,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2262 60),(R Z6730 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3047 u124 124),(R Z7722 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,(R Z4758 u78 78),Z883,Z883⟩,⟨(R u29 Z1568 29),(R Z6026 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2467,Z6918,Z2467,Z2467⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z985 u84 84),Z4809,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6084,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6984 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,Z3614,Z178,Z178⟩,⟨(R u88 Z1184 88),(R (R (R Z5072 u15 15) u78 78) u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1865 u104 104),Z6406,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7331 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3863,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1357,(R (R Z5264 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u106 Z2170 106),(R Z6608 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7578,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4240 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1470 29),Z5694,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6805 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7758 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z1015 20) u24 24),Z4894,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R u106 Z1755 106),Z6156,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2550 113),Z7029,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z5178 u78 78),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1943,(R Z6446 u64 64),Z1943,Z1943⟩,⟨Z2763,(R Z7500 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1388,(R (R Z5301 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2196,Z6648,Z2196,Z2196⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4490,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),Z5864,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6842,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R (R Z7802 u64 64) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,(R (R Z4926 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1815,Z6270,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z7124,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3739,Z283,Z283⟩,⟨Z1304,(R (R Z5221 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z6520,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2784,Z7528,Z2784,Z2784⟩⟩,⟨⟨Z528,(R Z4138 u78 78),Z528,Z528⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨Z2238,Z6684,Z2238,Z2238⟩,⟨(R u60 Z3002 60),(R Z7706 u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4734 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1528 93),Z6002,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6868 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3259,Z7835,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z4998,Z1161,Z1161⟩,⟨Z1834,(R Z6369 u104 104),Z1834,Z1834⟩,⟨(R u60 Z2633 60),Z7243,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3824,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1336,(R (R Z5242 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2049,Z6564,Z2049,Z2049⟩,⟨(R u103 Z2823 103),(R Z7544 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4210 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5555,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u106 Z2272 106),Z6743,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3054 60),(R Z7729 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z908,(R Z4766 u78 78),Z908,Z908⟩,⟨(R u93 Z1590 93),Z6038,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6949,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z932 u84 84),(R (R Z4772 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6058,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6954,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u20 Z151 20),Z3574,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R Z1171 u24 24),(R (R (R Z5058 u15 15) u78 78) u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1839,Z6375,Z1839,Z1839⟩,⟨Z2660,Z7307,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z333 103),Z3829,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1345,(R (R Z5248 u15 15) u79 79),Z1345,Z1345⟩,⟨(R Z2054 u39 39),Z6576,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2833 103),Z7550,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z569,(R (R Z4218 u15 15) u79 79),Z569,Z569⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5603,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u106 Z2281 106),(R Z6763 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u60 Z3062 60),Z7739,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z993 20),Z4850,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6989,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3619,Z189,Z189⟩,⟨(R u88 Z1229 88),(R Z5117 u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1870 u104 104),(R Z6420 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z7390,Z2731,Z2731⟩⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z1369,(R (R Z5272 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u106 Z2178 106),(R Z6624 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u88 Z2873 88),Z7585,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z595,(R (R Z4251 u15 15) u79 79),Z595,Z595⟩,⟨(R u93 Z1484 93),Z5745,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R Z7774 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R Z4907 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z6206,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),Z7085,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3677,Z256,Z256⟩,⟨(R u29 Z1255 29),(R Z5189 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z6498,Z1950,Z1950⟩,⟨Z2773,Z7516,Z2773,Z2773⟩⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,⟨Z1393,(R (R Z5308 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2210,Z6660,Z2210,Z2210⟩,⟨(R u60 Z2959 60),Z7625,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4553,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),Z5966,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6850,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R Z7810 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3509,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z4933 u15 15) u79 79),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1822,(R Z6290 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z7165,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3760,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1316,(R (R Z5226 u15 15) u79 79),Z1316,Z1316⟩,⟨(R (R u103 Z2026 103) u104 104),Z6536,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2796,Z7533,Z2796,Z2796⟩⟩,⟨⟨(R Z538 u15 15),(R Z4175 u78 78),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1413,Z5499,Z1413,Z1413⟩,⟨Z2247,(R Z6708 u64 64),Z2247,Z2247⟩,⟨Z3025,Z7712,Z3025,Z3025⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u78 78),Z6012,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6875,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3293,Z7844,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z941 20),(R (R Z4778 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u88 Z1643 88),Z6068,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2507 113),(R Z6958 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z159,Z3589,Z159,Z159⟩,⟨(R u88 Z1177 88),(R (R (R Z5062 u15 15) u78 78) u79 79),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1852,Z6384,Z1852,Z1852⟩,⟨(R Z2677 u84 84),(R Z7312 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z347 u79 79),Z3854,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1349,(R (R Z5254 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6584,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2843,Z7554,Z2843,Z2843⟩⟩,⟨⟨Z573,(R (R Z4231 u15 15) u79 79),Z573,Z573⟩,⟨Z1451,Z5643,Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R Z6778 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),(R Z7743 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1003 20),Z4858,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1735,Z6126,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z7003,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3635,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1236 88),(R Z5144 u78 78),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6428,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,Z7492,Z2749,Z2749⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3878,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1377,(R (R Z5279 u15 15) u79 79),Z1377,Z1377⟩,⟨(R u106 Z2184 106),Z6632,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u88 Z2881 88),Z7592,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z605,Z4336,Z605,Z605⟩,⟨(R u93 Z1488 93),Z5774,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R Z6831 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R Z7781 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R Z4916 u78 78),Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z6216,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2574,Z7089,Z2574,Z2574⟩⟩,⟨⟨Z267,Z3696,Z267,Z267⟩,⟨(R u29 Z1267 29),(R (R Z5211 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,Z6506,Z1968,Z1968⟩,⟨Z2777,(R Z7521 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4055 u15 15) u79 79),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,Z5426,Z1400,Z1400⟩,⟨Z2222,(R Z6670 u64 64),Z2222,Z2222⟩,⟨(R u106 Z2982 106),(R Z7689 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u16 Z788 16),Z4576,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1505 29),Z5986,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6856 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3235 u64 64),(R Z7822 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1136 88),Z4974,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1826,Z6352,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z7202,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3764,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1323,(R (R Z5233 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2041,Z6544,Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z7537,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z547,(R (R Z4198 u15 15) u79 79),Z547,Z547⟩,⟨(R u20 Z1418 20),Z5516,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2252 60),Z6721,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3043,Z7719,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4754 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z6020,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2450 16),Z6887,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z4783 u15 15) u79 79),Z982,Z982⟩,⟨(R Z1655 u80 80),Z6080,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6970 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3595,Z172,Z172⟩,⟨(R u88 Z1181 88),(R (R (R Z5068 u15 15) u78 78) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1859,Z6394,Z1859,Z1859⟩,⟨Z2681,Z7317,Z2681,Z2681⟩⟩,⟨⟨Z357,Z3860,Z357,Z357⟩,⟨Z1354,(R (R Z5259 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u106 Z2164 106),(R Z6600 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7560 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4236 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5659,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2304 45),Z6799,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7750,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z1011 20) u24 24),Z4872,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z7018,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1243 88),(R Z5152 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1936,Z6436,Z1936,Z1936⟩,⟨Z2755,Z7496,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5284 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u106 Z2188 106),Z6640,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u49 Z2895 49),(R Z7606 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4374,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),Z5809,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R Z6838 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3199,(R Z7797 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨(R Z1117 u24 24),(R (R Z4923 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,Z6250,Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R Z7094 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3735,Z273,Z273⟩,⟨(R u93 Z1292 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1974 u104 104),Z6514,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,Z7525,Z2781,Z2781⟩⟩,⟨⟨Z512,(R (R (R Z4122 u15 15) u78 78) u79 79),Z512,Z512⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨Z2235,Z6678,Z2235,Z2235⟩,⟨(R u106 Z2992 106),Z7699,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u16 Z792 16),Z4614,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1509 29),Z5996,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,(R Z7829 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z4986,Z1146,Z1146⟩,⟨Z1830,Z6362,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z7207 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3813,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1331,(R (R Z5237 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2045,Z6552,Z2045,Z2045⟩,⟨(R u103 Z2819 103),(R Z7541 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4203 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u20 Z1424 20),Z5538,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2264 u42 42),Z6734,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3048 u124 124),Z7724,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4759 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1580 93),(R Z6028 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,Z6921,Z2473,Z2473⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z986 u84 84),Z4811,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6985,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3615,Z180,Z180⟩,⟨Z1186,(R Z5093 u78 78),Z1186,Z1186⟩,⟨(R Z1866 u104 104),Z6408,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2714 113),Z7347,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3864,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1358,(R (R Z5266 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u106 Z2174 106),(R Z6610 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2867,(R Z7580 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4246 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1473 29),Z5697,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6807,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7761,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z4896,Z1042,Z1042⟩,⟨(R u106 Z1756 106),(R Z6168 u64 64),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2551 113),Z7039,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z5179 u78 78),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1945,(R Z6447 u64 64),Z1945,Z1945⟩,⟨Z2764,Z7512,Z2764,Z2764⟩⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨Z1389,(R (R Z5302 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2197,(R Z6652 u64 64),Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z7614,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4492,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),Z5954,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6846,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,(R Z7803 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),(R (R Z4927 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z7125,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z3741,Z285,Z285⟩,⟨Z1307,(R (R Z5222 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u103 Z2021 103),Z6524,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2785,Z7529,Z2785,Z2785⟩⟩,⟨⟨(R Z533 u15 15),(R Z4146 u78 78),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1409,Z5476,Z1409,Z1409⟩,⟨Z2239,(R Z6688 u64 64),Z2239,Z2239⟩,⟨(R u60 Z3005 60),(R Z7707 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4736,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1530 93),Z6004,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6869,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3260,(R Z7836 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,Z5002,Z1165,Z1165⟩,⟨Z1835,(R Z6370 u104 104),Z1835,Z1835⟩,⟨(R u60 Z2645 60),(R Z7266 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3825,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1337,(R (R Z5243 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2050,(R Z6568 u64 64),Z2050,Z2050⟩,⟨(R u103 Z2827 103),(R (R Z7545 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4211 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1429 60),Z5579,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2273,Z6753,Z2273,Z2273⟩,⟨(R u60 Z3055 60),(R Z7732 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z926,(R Z4767 u78 78),Z926,Z926⟩,⟨(R u93 Z1592 93),Z6046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6950,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z933 u84 84),(R (R Z4773 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u88 Z1637 88),Z6060,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2493 49),Z6955,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u20 Z153 20),Z3575,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z1172 u24 24),(R (R (R Z5059 u15 15) u78 78) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1846,Z6378,Z1846,Z1846⟩,⟨Z2666,Z7309,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z336 103),Z3830,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1346,(R (R Z5249 u15 15) u79 79),Z1346,Z1346⟩,⟨(R Z2055 u39 39),Z6578,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2835,(R Z7551 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4219 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1440,Z5606,Z1440,Z1440⟩,⟨(R u106 Z2283 106),Z6768,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u60 Z3066 60),(R Z7740 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z997 20),Z4854,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨Z2522,Z6990,Z2522,Z2522⟩⟩,⟨⟨(R Z190 u84 84),Z3620,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1230 88),(R Z5122 u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6422,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z7391 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u88 Z382 88),Z3875,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R (R Z5273 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u106 Z2179 106),(R (R Z6626 u64 64) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u88 Z2875 88),Z7586,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z599,(R (R Z4252 u15 15) u79 79),Z599,Z599⟩,⟨(R u93 Z1485 93),Z5746,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R Z6817 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),(R (R Z7775 u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z4910 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z6210,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3689,Z261,Z261⟩,⟨(R u29 Z1260 29),(R (R Z5208 u15 15) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z6500,Z1956,Z1956⟩,⟨Z2774,Z7517,Z2774,Z2774⟩⟩,⟨⟨(R u106 Z489 106),Z4032,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,(R (R Z5309 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2217,Z6664,Z2217,Z2217⟩,⟨(R Z2971 u42 42),(R Z7626 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u16 Z683 16),Z4554,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6851,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7811 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3510,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1133 88),(R (R Z4935 u15 15) u79 79),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1823,(R Z6292 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z7174,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z3761,Z296,Z296⟩,⟨Z1317,(R (R Z5229 u15 15) u79 79),Z1317,Z1317⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6538 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2802,Z7534,Z2802,Z2802⟩⟩,⟨⟨Z541,(R (R Z4194 u15 15) u79 79),Z541,Z541⟩,⟨Z1414,Z5501,Z1414,Z1414⟩,⟨(R u60 Z2248 60),(R Z6712 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3037,Z7714,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨Z2435,Z6876,Z2435,Z2435⟩,⟨Z3294,Z7846,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R Z4779 u15 15) u79 79),Z962,Z962⟩,⟨Z1645,(R Z6070 u104 104),Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z6960,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3591,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1178 88),(R (R (R Z5063 u15 15) u78 78) u79 79),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1853,Z6386,Z1853,Z1853⟩,⟨(R (R Z2678 u84 84) u124 124),Z7313,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z353,Z3856,Z353,Z353⟩,⟨Z1350,(R (R Z5256 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6588,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2846,Z7555,Z2846,Z2846⟩⟩,⟨⟨Z574,(R (R Z4232 u15 15) u79 79),Z574,Z574⟩,⟨(R Z1460 u84 84),Z5645,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2299 45),Z6793,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7746 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1004 20),Z4863,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1736 u42 42),Z6132,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2527 49),(R Z7010 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨(R u88 Z1237 88),(R Z5146 u78 78),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6430,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R Z7493 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1380,(R (R Z5280 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u106 Z2185 106),Z6634,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u88 Z2884 88),(R Z7596 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z606,Z4354,Z606,Z606⟩,⟨(R u93 Z1489 93),Z5779,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z7785,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z4917 u78 78),Z1114,Z1114⟩,⟨(R u103 Z1797 103),(R Z6232 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z7090,Z2575,Z2575⟩⟩,⟨⟨Z268,Z3719,Z268,Z268⟩,⟨(R u93 Z1281 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6508,Z1969,Z1969⟩,⟨Z2778,Z7522,Z2778,Z2778⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4056 u15 15) u79 79),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1401,Z5427,Z1401,Z1401⟩,⟨Z2223,(R Z6672 u64 64),Z2223,Z2223⟩,⟨(R u106 Z2989 106),Z7691,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u16 Z789 16),Z4584,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1506 29),Z5988,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6857 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3242,Z7823,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3530,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1137 88),Z4980,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z7204,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1328,(R (R Z5234 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2042,Z6546,Z2042,Z2042⟩,⟨Z2815,(R Z7538 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z548,(R (R Z4199 u15 15) u79 79),Z548,Z548⟩,⟨(R u60 Z1420 60),Z5526,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),(R Z6723 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3044,Z7720,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4756 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z6022,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),Z6896,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z983 u84 84),Z4804,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6081,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6982,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z3596,Z174,Z174⟩,⟨(R u88 Z1182 88),(R (R (R Z5069 u15 15) u78 78) u79 79),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1860,(R Z6398 u64 64),Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z7318,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3861,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1355,(R (R Z5262 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u106 Z2165 106),(R Z6604 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7563 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4238 u15 15) u79 79),Z580,Z580⟩,⟨(R (R Z1465 u84 84) u124 124),Z5675,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2305 45),Z6800,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7756,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1013 20),Z4874,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u106 Z1752 106),Z6150,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2532 49),Z7023,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1247 88),(R Z5160 u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨Z2757,Z7498,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R (R Z5298 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2189,Z6644,Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R Z7607 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4426,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z5810,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6839,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3200,(R Z7799 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1118 u24 24),(R (R Z4924 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1809 103),Z6254,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),Z7096,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z3737,Z276,Z276⟩,⟨(R u93 Z1293 93),(R (R Z5218 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6516,Z1975,Z1975⟩,⟨Z2782,Z7526,Z2782,Z2782⟩⟩,⟨⟨Z516,(R (R (R Z4123 u15 15) u78 78) u79 79),Z516,Z516⟩,⟨Z1406,Z5449,Z1406,Z1406⟩,⟨Z2236,Z6680,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z7700,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4714,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1510 29),(R Z5998 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z6863,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3246,(R Z7832 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨Z1831,Z6366,Z1831,Z1831⟩,⟨Z2626,Z7208,Z2626,Z2626⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3816,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1333,(R (R Z5238 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2046,Z6556,Z2046,Z2046⟩,⟨(R u103 Z2821 103),(R Z7542 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4206 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1426 60),Z5542,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2269 106),Z6737,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3049 u124 124),Z7725,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z900,(R Z4763 u78 78),Z900,Z900⟩,⟨(R u93 Z1581 93),Z6032,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6946,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z4815,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6096,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6986,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z1187,(R Z5097 u78 78),Z1187,Z1187⟩,⟨(R Z1867 u104 104),Z6412,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),Z7348,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z3866,Z366,Z366⟩,⟨Z1359,(R (R Z5267 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u106 Z2175 106),(R Z6612 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2868,Z7582,Z2868,Z2868⟩⟩,⟨⟨Z585,(R (R Z4247 u15 15) u79 79),Z585,Z585⟩,⟨(R u29 Z1474 29),Z5701,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6810 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7769 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4899,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z6178,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z7054,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3651,Z244,Z244⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z5183 u78 78),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1946,(R Z6448 u64 64),Z1946,Z1946⟩,⟨Z2769,Z7513,Z2769,Z2769⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z3982 u15 15) u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1390,(R (R Z5303 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨Z2942,Z7618,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4518,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5956,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),(R Z6847 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,(R Z7805 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1122 88),(R (R Z4928 u15 15) u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1819,Z6274,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z7146 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1309,(R (R Z5223 u15 15) u79 79),Z1309,Z1309⟩,⟨(R u103 Z2022 103),Z6528,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2786,(R Z7530 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R Z534 u15 15),(R Z4152 u78 78),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1410,Z5479,Z1410,Z1410⟩,⟨Z2240,Z6690,Z2240,Z2240⟩,⟨(R u60 Z3006 60),(R Z7708 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4740,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1531 93),Z6006,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6871,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3261,Z7838,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z139,Z3568,Z139,Z139⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z1836,(R Z6371 u104 104),Z1836,Z1836⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7274,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z329,Z3826,Z329,Z329⟩,⟨Z1341,(R (R Z5245 u15 15) u79 79),Z1341,Z1341⟩,⟨(R Z2051 u39 39),(R Z6570 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),Z7546,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z565,(R (R Z4212 u15 15) u79 79),Z565,Z565⟩,⟨(R u20 Z1430 20),Z5580,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2275,Z6758,Z2275,Z2275⟩,⟨(R u60 Z3056 60),(R Z7733 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z927,(R (R Z4769 u15 15) u79 79),Z927,Z927⟩,⟨(R u93 Z1594 93),Z6047,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6951 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,(R (R Z4774 u15 15) u79 79),Z934,Z934⟩,⟨Z1639,Z6062,Z1639,Z1639⟩,⟨(R u49 Z2505 49),Z6956,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u20 Z155 20),Z3577,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1173 u24 24),(R (R (R Z5060 u15 15) u78 78) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1847,Z6380,Z1847,Z1847⟩,⟨(R Z2675 u124 124),Z7310,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3832,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,(R (R Z5252 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2056,Z6580,Z2056,Z2056⟩,⟨Z2840,Z7552,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4220 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,Z5612,Z1442,Z1442⟩,⟨Z2286,Z6773,Z2286,Z2286⟩,⟨(R u60 Z3067 60),(R Z7741 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),Z4855,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1733 u42 42),Z6118,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2523 49),(R Z6991 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3632,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1231 88),(R Z5133 u78 78),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z1905 109),Z6424,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2738,Z7490,Z2738,Z2738⟩⟩,⟨⟨(R u88 Z385 88),Z3876,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1374,(R (R Z5275 u15 15) u79 79),Z1374,Z1374⟩,⟨(R u106 Z2182 106),(R (R Z6628 u64 64) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2877,(R Z7587 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z600,Z4332,Z600,Z600⟩,⟨(R u93 Z1486 93),Z5757,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6829,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z7776,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z4911 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z6212,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R Z7087 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3690,Z262,Z262⟩,⟨(R u29 Z1261 29),(R (R Z5209 u15 15) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,(R Z6502 u104 104),Z1957,Z1957⟩,⟨Z2775,Z7518,Z2775,Z2775⟩⟩,⟨⟨(R u106 Z495 106),(R Z4050 u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1395,(R (R Z5312 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,⟨(R u106 Z2978 106),(R Z7632 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u16 Z684 16),Z4556,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1503 29),Z5978,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6854,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3233 u64 64),(R (R Z7816 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3512,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1134 88),(R (R Z4936 u15 15) u79 79),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1824,Z6350,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7177,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3762,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,(R (R Z5230 u15 15) u79 79),Z1321,Z1321⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6540 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2805,Z7535,Z2805,Z2805⟩⟩,⟨⟨Z542,(R (R Z4195 u15 15) u79 79),Z542,Z542⟩,⟨(R u20 Z1415 20),Z5502,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2249,Z6713,Z2249,Z2249⟩,⟨Z3038,(R Z7717 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4747,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2442 16),(R Z6877 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3298,(R Z7847 u64 64),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z4780 u15 15) u79 79),Z979,Z979⟩,⟨(R u88 Z1647 88),(R Z6072 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2509 113),(R Z6963 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3593,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1179 88),(R (R (R Z5064 u15 15) u78 78) u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1854,Z6388,Z1854,Z1854⟩,⟨(R (R Z2679 u84 84) u124 124),Z7314,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z354,Z3858,Z354,Z354⟩,⟨Z1351,(R (R Z5257 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u109 Z2121 109),Z6592,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R Z7556 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4234 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5646,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),Z6795,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7747 u64 64) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1005 20),Z4870,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1737 u42 42),(R Z6140 u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2528 49),(R Z7011 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1241 88),(R Z5147 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 Z1917 109),Z6432,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2753,Z7494,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z5281 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u106 Z2186 106),Z6636,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2887 u104 104),(R Z7597 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z607,Z4356,Z607,Z607⟩,⟨(R u93 Z1490 93),Z5802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6834,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z7786 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3471,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R Z4919 u78 78),Z1115,Z1115⟩,⟨(R u103 Z1798 103),Z6238,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z7092,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z269,Z3722,Z269,Z269⟩,⟨(R u93 Z1286 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u104 104),Z6510,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2779,(R Z7523 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u106 Z505 106),Z4107,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,Z5432,Z1402,Z1402⟩,⟨Z2224,Z6674,Z2224,Z2224⟩,⟨Z2990,Z7692,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z790 16),Z4606,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1507 29),Z5990,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R Z6858 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3243,Z7825,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,Z4981,Z1138,Z1138⟩,⟨Z1828,Z6359,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7205,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z303,Z3767,Z303,Z303⟩,⟨Z1329,(R (R Z5235 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2043,Z6548,Z2043,Z2043⟩,⟨(R u103 Z2816 103),(R Z7539 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,(R (R Z4200 u15 15) u79 79),Z554,Z554⟩,⟨(R u20 Z1421 20),Z5527,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u60 Z2261 60),Z6726,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3046 u124 124),Z7721,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z6024,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u64 64),Z6903,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z984 u84 84),Z4808,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6983,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3613,Z176,Z176⟩,⟨(R u88 Z1183 88),(R (R (R Z5071 u15 15) u78 78) u79 79),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1864,(R Z6400 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7321,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3862,Z360,Z360⟩,⟨Z1356,(R (R Z5263 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u106 Z2166 106),(R Z6606 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7566 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4239 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1469 29),Z5693,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7757,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3386,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4889,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R u106 Z1753 106),Z6152,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2549 113),(R Z7026 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z5163 u78 78),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1940,Z6444,Z1940,Z1940⟩,⟨Z2762,Z7499,Z2762,Z2762⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1385,(R (R Z5299 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2193,Z6646,Z2193,Z2193⟩,⟨(R u113 Z2928 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4450,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5856,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z6840 u104 104),Z2329,Z2329⟩,⟨Z3202,(R Z7801 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1119 u24 24),(R (R Z4925 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1810 103),Z6258,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2587 49),Z7122,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3738,Z277,Z277⟩,⟨(R u93 Z1299 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1976 u104 104),Z6518,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,Z7527,Z2783,Z2783⟩⟩,⟨⟨Z522,(R (R (R Z4124 u15 15) u78 78) u79 79),Z522,Z522⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,⟨Z2999,(R Z7705 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z794 16),(R Z4733 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1527 93),(R Z6000 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z6865,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z7834,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z4997,Z1160,Z1160⟩,⟨Z1832,Z6368,Z1832,Z1832⟩,⟨Z2628,Z7209,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z3823,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,(R (R Z5241 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2047,Z6560,Z2047,Z2047⟩,⟨Z2822,(R Z7543 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z562,(R (R Z4207 u15 15) u79 79),Z562,Z562⟩,⟨(R u20 Z1427 20),Z5554,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u106 Z2270 106),Z6742,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3050 u124 124),(R Z7726 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z901,(R Z4764 u78 78),Z901,Z901⟩,⟨(R u93 Z1583 93),Z6036,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2484 u80 80),Z6948,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z991 20),Z4833,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6987,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z1193,(R Z5100 u78 78),Z1193,Z1193⟩,⟨Z1868,Z6416,Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R Z7352 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3868,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1360,(R (R Z5268 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u106 Z2176 106),(R Z6616 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2870 88),Z7583,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z593,(R (R Z4248 u15 15) u79 79),Z593,Z593⟩,⟨(R u29 Z1477 29),Z5708,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6811,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7770 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4904 u15 15) u78 78) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z7082,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z5185 u78 78),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z1947,Z6494,Z1947,Z1947⟩,⟨Z2770,(R Z7514 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z3983 u15 15) u79 79),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1391,(R (R Z5305 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2199,Z6656,Z2199,Z2199⟩,⟨Z2946,Z7619,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4538,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5960,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R Z6848 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,(R Z7806 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),(R (R Z4931 u15 15) u79 79),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1820,Z6278,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z7154,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3758,Z289,Z289⟩,⟨Z1310,(R (R Z5224 u15 15) u79 79),Z1310,Z1310⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6532 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2787,(R Z7531 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z536,(R Z4156 u78 78),Z536,Z536⟩,⟨Z1411,Z5494,Z1411,Z1411⟩,⟨Z2241,Z6694,Z2241,Z2241⟩,⟨(R u60 Z3009 60),(R Z7710 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R Z799 u15 15) 16),Z4741,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u93 Z1533 93),Z6008,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6872,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3263,(R Z7839 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨(R Z1169 u24 24),Z5015,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1837,(R Z6372 u104 104),Z1837,Z1837⟩,⟨(R u20 Z2647 20),Z7285,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z330 103),Z3827,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1342,(R (R Z5246 u15 15) u79 79),Z1342,Z1342⟩,⟨(R Z2052 u39 39),(R Z6572 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2830 103),Z7547,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4213 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5589,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2277,Z6759,Z2277,Z2277⟩,⟨(R u60 Z3060 60),Z7734,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4770 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1604 u79 79),Z6050,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2490 49),Z6952,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3316 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35137 ok35137)
