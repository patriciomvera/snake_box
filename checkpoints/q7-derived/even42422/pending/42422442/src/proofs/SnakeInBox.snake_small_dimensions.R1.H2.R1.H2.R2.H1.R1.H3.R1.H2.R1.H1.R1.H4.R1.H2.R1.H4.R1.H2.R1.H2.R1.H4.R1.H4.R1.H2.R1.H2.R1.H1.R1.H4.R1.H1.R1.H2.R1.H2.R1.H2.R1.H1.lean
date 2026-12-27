import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s36634 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 127551939608584) (lf 155653)) (node (lf 319523) (lf 11678277678) (lf 9076897092324469669996) (lf 319523)) (node (lf 4362575925) (lf 112160789856286) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 85222084313108) (lf 2056415) (lf 2056415))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 8560081961807954444302) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 16912769148) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681079912863791333380) (lf 9298122879135705120814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 891809493645049904) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559501) (lf 3277173) (lf 9076590807967389319204) (lf 114910844559501)) (node (lf 4362477585) (lf 139647641436176) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1062963871671484496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 918817891968114712) (lf 828759097049808944) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 1135001672419213340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704933445) (lf 747682759690207244) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 1071939182068416520) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3244303) (lf 6493992581253686394892) (lf 1335443)) (node (lf 1026919682161262724) (lf 900825483422752832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1135012671898681516) (lf 7896026213243641315372) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369933) (lf 1098963531296833558) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552868493) (lf 3342663) (lf 6493929535256949604372) (lf 112711552868493)) (node (lf 97318390243469) (lf 864770297587531792) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 109963242962996) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 882806692436803640) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 3506557) (lf 882795695508586532) (lf 29139004465171)) (node (lf 12148170899) (lf 86871619387416) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 117661971955796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 204809) (lf 98966985670684) (lf 7674737348549831868472) (lf 204809)) (node (lf 9076653869361651925158) (lf 918834384642424860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 1098963530625744908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 936839987327189000) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 7674674273965792755724) (lf 13221666949)) (node (lf 3825524773) (lf 918844288233209928) (lf 3825524773) (lf 3825524773)) (node (lf 12819292335) (lf 116559775957036) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815))) (node (node (lf 87420906365063) (lf 3490133) (lf 8781478922788425629716) (lf 87420906365063)) (node (lf 61026184060943) (lf 9371657637358869921808) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416069) (lf 9298023804341949300790) (lf 5436416069) (lf 5436416069)) (node (lf 7986815079) (lf 138001058365496) (lf 7986815079) (lf 7986815079))) (node (node (lf 810731505810817156) (lf 878288798419763216) (lf 1071946879858491428) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 8264961083723387158552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879004368910) (lf 85222083428360) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017630382) (lf 738667307118723080) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1946329101) (lf 1335324) (lf 8781541999571487998020) (lf 1946329101)) (node (lf 101717107974297) (lf 13422362652) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 891797947900542990) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 891813885987192840) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 6789140487533087719438) (lf 13355901063)) (node (lf 7046897713) (lf 14227767331) (lf 7046897713) (lf 7046897713)) (node (lf 106115624304824) (lf 7822284274044454305838) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095056) (lf 1044926383417786406) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26939175854089) (lf 3228003) (lf 1062931984022339606) (lf 26939175854089)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 7896107289032050409536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 1130517868967493702) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 83567380234264) (lf 7674728331454972461094) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 139648178307096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085524113) (lf 138002668584968) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101521842143284) (lf 78073915621384) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 4362330137) (lf 13087522846) (lf 8707908146763358076998) (lf 4362330137)) (node (lf 1548467) (lf 6420241643651337650206) (lf 1548467) (lf 1548467)) (node (lf 6510256153) (lf 1130494775867523092) (lf 6510256153) (lf 6510256153)) (node (lf 115457138711704186097745982) (lf 936857579513495560) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 129750962896904) (lf 1106053)) (node (lf 1368227) (lf 864790095440904244) (lf 1108019657342632052) (lf 1368227)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1130500273559961622) (lf 1728667) (lf 1728667))) (node (node (lf 24740957921293) (lf 3547567) (lf 8560117990604973473806) (lf 24740957921293)) (node (lf 59926403915789) (lf 17046683715) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 138550143057966) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1044931880975925296) (lf 1925315) (lf 1925315))) (node (node (lf 114361021636750) (lf 3252619) (lf 7674674287159932289060) (lf 114361021636750)) (node (lf 106114751783057) (lf 963853888912588824) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114947084) (lf 9298113886230101524552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 1130538760359821392) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13745439023113) (lf 1008895936929988632) (lf 8560181059691454447664) (lf 13745439023113)) (node (lf 101717107957911) (lf 900815587817930780) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 1130504670935449612) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798732086116386258998) (lf 792723697592205320) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 872488965) (lf 3162391) (lf 7674584201973245181964) (lf 872488965)) (node (lf 3691307015) (lf 954870336271843392) (lf 3691307015) (lf 3691307015)) (node (lf 4362592287) (lf 7896071249239915102252) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 7674584206371291693076) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1008885487810871312) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 116560312827956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 936849887965347896) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3408255) (lf 8560226089090658467876) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 94568200896536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 139652204838996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 1130538762238869612) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101165338640532) (lf 105557613084700) (lf 936849886153408568) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 12214255644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 85221547442188) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 1098969576328445960) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 828739305840508940) (lf 1006706695)) (node (lf 3288653833) (lf 13423370312) (lf 3288653833) (lf 3288653833)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 90170356400164) (lf 15101321431) (lf 15101321431))) (node (node (lf 96217938911367) (lf 3277145) (lf 9076861015148939018260) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 7822194185559232315408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899512329) (lf 9371846809433940754486) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 1130517868833275972) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087049461892) (lf 918841536031588368) (lf 7674638259462424887334) (lf 954862087049461892)) (node (lf 101716973740197) (lf 9371810764144247308312) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 90170355646472) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1062926485121237000) (lf 16577896691) (lf 16577896691))) (node (node (lf 34636696838159) (lf 139646432993308) (lf 8560226106682844512324) (lf 34636696838159)) (node (lf 12416639129) (lf 1144026463994478620) (lf 12416639129) (lf 12416639129)) (node (lf 999917328870719638) (lf 1062934733740933134) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926889558125) (lf 1071957873766367240) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1140924421) (lf 3506485) (lf 8707601871202370748430) (lf 1140924421)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 15101296848) (lf 1071947981182058534) (lf 15101296848) (lf 15101296848))) (node (node (lf 26939175837705) (lf 3228009) (lf 7674593222366639472676) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 8265006115321614434320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 630859) (lf 7896125303430559924288) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 1130533262130511942) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 878288798956634136) (lf 8707908129171172032550) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 954849988058529820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329702032) (lf 138004547862536) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576213) (lf 792714901499052040) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6510092319) (lf 918828887084204067) (lf 9076870049835984470086) (lf 6510092319)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 1549285556453179416) (lf 882790749048438804) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 1148555360443678910) (lf 1098987168514752520) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 6789041407241773760524) (lf 1597573)) (node (lf 3557138469) (lf 1135006073083625524) (lf 3557138469) (lf 3557138469)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525))) (node (node (lf 42333143932933) (lf 3260741) (lf 8781541969884674048014) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 5829855753602429288464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 8264961099116549947444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1071953478740197424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3449251) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 864788446912544912) (lf 6346391613663047041048) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082829) (lf 139651399532616) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590572) (lf 1071984265065775208) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 204823) (lf 13087473688) (lf 1044931879163985968) (lf 204823)) (node (lf 135802505339063) (lf 11677319196) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 936838887815544840) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 9076536751577721241612) (lf 1409392645)) (node (lf 100617059360903) (lf 1008913531800387648) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341879) (lf 109962706092076) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1130504672546062372) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3408207) (lf 6494001592850987663380) (lf 1171471)) (node (lf 8707709976289488486564) (lf 6346391609265000529936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 1062950677531951160) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 9076734923155465437220) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 7084360455804573614104) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747471) (lf 9372081014206750490710) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 1108016360619688046) (lf 8523735087) (lf 8523735087))) (node (node (lf 12349284502) (lf 112155286855708) (lf 9003074058645175894072) (lf 12349284502)) (node (lf 31339772813337) (lf 918839882200645660) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986667591) (lf 738675560569667598) (lf 7986667591) (lf 7986667591)) (node (lf 135256306679992) (lf 891809487940616200) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1543626759) (lf 3506477) (lf 936825696897597452) (lf 1543626759)) (node (lf 7046750217) (lf 13690830883) (lf 7046750217) (lf 7046750217)) (node (lf 70922862534705) (lf 139649520484396) (lf 70922862534705) (lf 70922862534705)) (node (lf 14967038111) (lf 828753601303609382) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206245908618) (lf 3391835) (lf 7674584207470803320854) (lf 783713206245908618)) (node (lf 105015240155303) (lf 7822203192758487072784) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874249) (lf 117659958689846) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 1008895936393117712) (lf 9002803832771928522790) (lf 47830836387863)) (node (lf 103916265447589) (lf 7822338305145354944536) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 138000520839176) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 747675606019325960) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 918821190502998046) (lf 9076861041537218084932) (lf 999903581552459926)) (node (lf 12953526425) (lf 1144030862041055260) (lf 12953526425) (lf 12953526425)) (node (lf 9076798001593970114710) (lf 1098963530759962638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 891820483057057800) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4899151881) (lf 3424567) (lf 6494001589552452780046) (lf 4899151881)) (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 9371846805035894243374) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1107976778201088038) (lf 942147) (lf 942147))) (node (node (lf 44533509398541) (lf 3244397) (lf 747687706687225892) (lf 44533509398541)) (node (lf 3288719405) (lf 7822338300747308433424) (lf 3288719405) (lf 3288719405)) (node (lf 1053954476615417994) (lf 116561118134336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108541542600) (lf 1130537660177088582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488019) (lf 810737553325326360) (lf 9076861025044543668262) (lf 100615985488019)) (node (lf 31339772698647) (lf 1134993975837704220) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 138005084798984) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 936830091722391560) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362313745) (lf 963864884028997667) (lf 9076861048134287851600) (lf 4362313745)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1044920335634071572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023841377) (lf 1062963868517138440) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597575) (lf 3260681) (lf 7674512144379207122956) (lf 1597575)) (node (lf 125905692565637) (lf 918834384642531382) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980123837) (lf 7896017206044386557996) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 1130531059885998102) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743115) (lf 3211591) (lf 9003056021156922195982) (lf 95117487743115)) (node (lf 97318390292621) (lf 711647907975233552) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1107982275759226928) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3391869) (lf 7674728330355460833316) (lf 14161207443)) (node (lf 3691421747) (lf 7084261376612771282968) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 9371909871923351961676) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677893641) (lf 89620801110044) (lf 7305793459875714990136) (lf 1677893641)) (node (lf 135801968418967) (lf 1008905279020367900) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 1130531059214909452) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 90168543707144) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 7305703363693911605260) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1135012670153392192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 936838892849070116) (lf 794719) (lf 794719))) (node (node (lf 3154370575) (lf 3539279) (lf 6789194534027151147028) (lf 3154370575)) (node (lf 8707709976289488437388) (lf 7895918111459421437968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 7527136373262611120182) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1130537659237564472) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 878285499884830736) (lf 1044925282094219300) (lf 99516071190661)) (node (lf 64325255864341) (lf 98966247473176) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 85221546491912) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139654017663206) (lf 134150821511284) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 253979) (lf 117653516083228) (lf 1098979472739041336) (lf 253979)) (node (lf 35737953542169) (lf 12885426204) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003799) (lf 1130500273023090702) (lf 65426781003799) (lf 65426781003799)) (node (lf 16376463544) (lf 1098975073886666760) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 8559955861018387841038) (lf 10134610055)) (node (lf 3825508361) (lf 1135019264605519939) (lf 3825508361) (lf 3825508361)) (node (lf 106115691389105) (lf 100067235512366) (lf 106115691389105) (lf 106115691389105)) (node (lf 794705) (lf 891803996086911014) (lf 794705) (lf 794705))) (node (node (lf 9346855575561) (lf 3318163) (lf 8560081966206000955414) (lf 9346855575561)) (node (lf 131403519221903) (lf 7822230214356251344912) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 9298167919530025418806) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1107993270875504708) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517438318590189256710) (lf 13087408144) (lf 8707691956389057855526) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 117657945423896) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632368042000) (lf 138001863180296) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13724936101522781798484) (lf 936826793187459080) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080612369) (lf 1008895937332641822) (lf 8560226107782356140102) (lf 2080612369)) (node (lf 516139) (lf 15033171996) (lf 516139) (lf 516139)) (node (lf 6510272585) (lf 698140415546802196) (lf 6510272585) (lf 6510272585)) (node (lf 9335178535360133824700) (lf 1071964470836232200) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11476770955) (lf 3440955) (lf 8781397854696597929998) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 15033720928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 7896161322331974303790) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 828759098861748272) (lf 1990885) (lf 1990885))) (node (node (lf 5436219409) (lf 3285391) (lf 7674638258362913259556) (lf 5436219409)) (node (lf 3288719377) (lf 9371900831738748370960) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710733) (lf 123158187999296) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 108860242092102) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 864774695835664408) (lf 7305739412282139934768) (lf 118209782210711)) (node (lf 65424633159703) (lf 918828887084204060) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 16845373448) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 1107966880112607240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6509764625) (lf 13087637548) (lf 8781713156148537688168) (lf 6509764625)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1098963531162615828) (lf 2056413) (lf 2056413)) (node (lf 1729453183866765376) (lf 114357799878664) (lf 1729453183866765376) (lf 1729453183866765376)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 1071986461069115400) (lf 286725)) (node (lf 352291) (lf 11677491246) (lf 1108015259296120940) (lf 352291)) (node (lf 4362575917) (lf 7896161313535881281566) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 738675561106538518) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 3375425) (lf 9076590795872761413646) (lf 1155085)) (node (lf 26941055082509) (lf 16912449603) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 9371909855430677545006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130512369932877872) (lf 1892547) (lf 1892547))) (node (node (lf 96766755192972) (lf 3309941) (lf 792723702961012772) (lf 96766755192972)) (node (lf 11215908654132681342992) (lf 711652306021744664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344827939109294114947140) (lf 112163608428616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1130533262801600592) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 954846689523949592) (lf 7305793455477668479024) (lf 7896026205551489900678)) (node (lf 93696104730989123407757334) (lf 1144008871808172060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433491) (lf 1130494775330652172) (lf 7852433491) (lf 7852433491)) (node (lf 69826975260727) (lf 1098960780235292680) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1597587) (lf 3178773) (lf 6789140486433576091660) (lf 1597587)) (node (lf 8412526040113556504708) (lf 918839882200670272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1107970730551590934) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835717) (lf 3375437) (lf 6125057704176870785044) (lf 112711552835717)) (node (lf 130304007577765) (lf 900799095143366672) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044231) (lf 8265060178308352278580) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 1130511270958104632) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3539325) (lf 7674737337554715590692) (lf 46731190509587)) (node (lf 16308936883) (lf 9371657641756916432920) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 9371909876321398472788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 1099008061853302892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 466969) (lf 100066497314844) (lf 8781541992974418231352) (lf 466969)) (node (lf 9076653869361651925142) (lf 954863182198259740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 1130537656284774412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 1044926379994693640) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8707691942095406694412) (lf 13221798021)) (node (lf 2617548809) (lf 954873077803057219) (lf 2617548809) (lf 2617548809)) (node (lf 12819292319) (lf 9298113870836938735660) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 1098968479434702884) (lf 1040479) (lf 1040479))) (node (node (lf 96216999387271) (lf 3408215) (lf 828743703887020052) (lf 96216999387271)) (node (lf 91276186993368266130636814) (lf 6420241635954756255760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 891820488761327684) (lf 7047274567) (lf 7047274567))) (node (node (lf 954846693886673028) (lf 864780748316999696) (lf 1098968477622763556) (lf 954846693886673028)) (node (lf 93091568007182266614972436) (lf 100065759117336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 137998641561608) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 828739301008310280) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663780156267462668) (lf 548892) (lf 9002902928456405270596) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 954875276826345500) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 1130512367651176462) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 936849882931986440) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 7046832137) (lf 14228414548) (lf 7046832137) (lf 7046832137)) (node (lf 106115624304816) (lf 7896071250339426730030) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101313244) (lf 1130531060959739942) (lf 15101313244) (lf 15101313244))) (node (node (lf 44531361898505) (lf 3309923) (lf 6494001601647080685604) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 100065222246416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 127556839325892) (lf 109964048269376) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781927) (lf 1044943975603830854) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 107212584484888) (lf 8781532975879558823974) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 810734797835190300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 127553751547912) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549875) (lf 675621309442588680) (lf 16980549875) (lf 16980549875))) (node (node (lf 6509813785) (lf 1134996726899245086) (lf 9076843028238220197958) (lf 6509813785)) (node (lf 1548459) (lf 7084324430306089467934) (lf 1548459) (lf 1548459)) (node (lf 5704851481) (lf 792718756500865044) (lf 5704851481) (lf 5704851481)) (node (lf 115457101795695841518534718) (lf 1044943972181000200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 130850474541064) (lf 1138821)) (node (lf 1400995) (lf 963869282075697204) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 138549069316126) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 828747553654112278) (lf 2056395) (lf 2056395))) (node (node (lf 42333143965709) (lf 3178821) (lf 8781478919489890746382) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 17047249022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111478853765) (lf 139649654702126) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1130531061630828592) (lf 1925283) (lf 1925283))) (node (node (lf 114361021636748) (lf 3277175) (lf 8560118002699601379364) (lf 114361021636748)) (node (lf 106114751766673) (lf 1008889885857382424) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939107644646129676) (lf 117661166649416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429613) (lf 138002668978256) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31337759301653) (lf 1008913529116033048) (lf 891809491833110576) (lf 31337759301653)) (node (lf 135802102669491) (lf 918829986595848220) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852433477) (lf 882790748511567884) (lf 7852433477) (lf 7852433477)) (node (lf 13798700558169410289718) (lf 828752495148040200) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 8707601870102859120652) (lf 1409359877)) (node (lf 30239724199943) (lf 963875884313002048) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 792723704772952100) (lf 16980386013) (lf 16980386013))) (node (node (lf 918828891648401546) (lf 3490125) (lf 8560027921910960783380) (lf 918828891648401546)) (node (lf 130304812884133) (lf 9663905808) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1130517868027969592) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465157) (lf 3441023) (lf 8707800041680603316260) (lf 29139004465157)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 123159664394326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 129752775000172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268885140) (lf 107215269134364) (lf 8707908139066776682552) (lf 10268885140)) (node (lf 1515577) (lf 1135007169977434140) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 137998105575436) (lf 5839151175) (lf 5839151175)) (node (lf 16577798329) (lf 91268055351304) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543577607) (lf 3375405) (lf 9076689873965052117004) (lf 1543577607)) (node (lf 7046832167) (lf 1144024264971190339) (lf 7046832167) (lf 7046832167)) (node (lf 17114325151) (lf 123156845821996) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 137999716188196) (lf 17114603743) (lf 17114603743))) (node (node (lf 6420178585566483398790) (lf 3293529) (lf 1062930884510711828) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 94567664025616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 7896125297933001785398) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1044942876092203076) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087250813060) (lf 954842291477438480) (lf 8560081975002093977638) (lf 954862087250813060)) (node (lf 101716973740181) (lf 7822320290746845429784) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 91269867290632) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 1071933684510195720) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 864780749256523806) (lf 8707908145663846449220) (lf 86441664369572064459407374)) (node (lf 106115288703129) (lf 963886874261880860) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951382) (lf 1130533258372415502) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 1098979471933243400) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1677860873) (lf 3522869) (lf 8781388847497343172622) (lf 1677860873)) (node (lf 3020251147) (lf 14362632278) (lf 3020251147) (lf 3020251147)) (node (lf 581699) (lf 7896107279136445759534) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3260777) (lf 8560036937906308562980) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 105562780467216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 112163071557696) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 1071965573368102982) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 9003056034351061729318) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 963857187447488540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229187940496) (lf 130852286480392) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576181) (lf 828743699054886920) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946361873) (lf 918828892922937388) (lf 1071965571556163654) (lf 1946361873)) (node (lf 1564843) (lf 95668115193886) (lf 1564843) (lf 1564843)) (node (lf 1549291054145536024) (lf 891797948303196180) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1148555360443547838) (lf 1107994367903711240) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 8559928838321111941132) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 7895990184446622285868) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 891797948437413910) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217805837) (lf 3293509) (lf 9002902898769591320590) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 7084234350616960499728) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7822338331541218279556) (lf 100067638165556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130534360165761072) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3187075) (lf 9076626836764408348708) (lf 12013707411)) (node (lf 105564995960976) (lf 6420178589958019465240) (lf 105564995960976) (lf 105564995960976)) (node (lf 130305886871749) (lf 116561923440716) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 1130534363923857512) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759301641) (lf 1134996726496591896) (lf 9076861030542101807152) (lf 31337759301641)) (node (lf 101717107859607) (lf 1135002771930857500) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 936833944040112140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880279) (lf 1044925280483049480) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 6494001588452941152268) (lf 4630618117)) (node (lf 127005875364007) (lf 12886237248) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 1135030266232471756) (lf 882795697320525860) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 25840603766799) (lf 3440975) (lf 7231871355800711905300) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 6420178585559972954128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 9371954894725486215220) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130533261190987832) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371656237060) (lf 3211649) (lf 936838891037130788) (lf 83418980840616371656237060)) (node (lf 64324987412501) (lf 7379508360984463310872) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449698319) (lf 138553498501216) (lf 7449698319) (lf 7449698319)) (node (lf 13503584176538450182190) (lf 1130538762373087342) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12349284500) (lf 116559171977244) (lf 9076861034940148318264) (lf 12349284500)) (node (lf 4362543159) (lf 954868679756480540) (lf 4362543159) (lf 4362543159)) (node (lf 5839052823) (lf 747682759824424974) (lf 5839052823) (lf 5839052823)) (node (lf 16510779576) (lf 936845484885409800) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 4764852231) (lf 3522861) (lf 8707908114877520871436) (lf 4764852231)) (node (lf 3825606693) (lf 13691543628) (lf 3825606693) (lf 3825606693)) (node (lf 8657575993) (lf 98967723868206) (lf 8657575993) (lf 8657575993)) (node (lf 17114587295) (lf 1130504672680280102) (lf 17114587295) (lf 17114587295))) (node (node (lf 783713206245908614) (lf 3473755) (lf 9076536757075279380502) (lf 783713206245908614)) (node (lf 97318524477583) (lf 95667175669776) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047028745) (lf 9298122883533751631926) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 1071964473856475204) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447000599) (lf 1008913528579162128) (lf 792724802472640550) (lf 47832447000599)) (node (lf 103916265447573) (lf 112160387203096) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 101165472088072) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 792711602964119560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 963857187447529502) (lf 1062957272789778500) (lf 999903581552459918)) (node (lf 864792845495992472) (lf 14362001436) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510272597) (lf 1130537656418992142) (lf 6510272597) (lf 6510272597)) (node (lf 1139548161054703804) (lf 936856480001851400) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 79791760533807327459983364) (lf 3473719) (lf 6789149494732342476814) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 1144031961552699427) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 7822338317239982850094) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288473609) (lf 3260781) (lf 6789194542823244169252) (lf 3288473609)) (node (lf 35737416622125) (lf 112159850332176) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1107994370387132486) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532435) (lf 819744752580083736) (lf 1062940780115361830) (lf 118208171532435)) (node (lf 65424767508519) (lf 1144001175226662940) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 135250333057032) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1044916484389896200) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509797393) (lf 963864884029186092) (lf 1062963869859545168) (lf 6509797393)) (node (lf 1466523) (lf 100066161770526) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1130531059751780372) (lf 1827037) (lf 1827037)) (node (lf 70927023841345) (lf 1071971067906097160) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 8707529812508821061644) (lf 1204363)) (node (lf 810742502000967812) (lf 1008906383028650038) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1062934734277804054) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787531) (lf 3227975) (lf 1044913187466313742) (lf 112709673787531)) (node (lf 130304007577771) (lf 783705503086903312) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130538758212337712) (lf 7047258149) (lf 7047258149))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 8707745998485074772004) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 7822131139562495524888) (lf 3691405331) (lf 3691405331)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 204821) (lf 107212987154460) (lf 8707746009480191049784) (lf 204821)) (node (lf 135802505322647) (lf 12080021532) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470204565) (lf 1062934733606715404) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 792724797103849480) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 8560081960708442816524) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1144019869408149568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 9298077842039919706156) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 1130517866685792292) (lf 8523620447) (lf 8523620447))) (node (node (lf 81604190059559036492267526) (lf 3244369) (lf 9002803822876323872788) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 8264852992934283558928) (lf 1433647) (lf 1433647)) (node (lf 7047028807) (lf 7822284278442500816950) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 1107986673805738040) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 89619861569552) (lf 8781713118765142343716) (lf 117108257235077)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920481182422974478) (lf 137998104625160) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1144045712696983726) (lf 138005084897396) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302683) (lf 117660831105052) (lf 7674737355146901635140) (lf 1302683)) (node (lf 3825639449) (lf 1135012667535654940) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 828747553117241358) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 1107982273275625480) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 6493929531958414721038) (lf 11208351879)) (node (lf 7046897701) (lf 963886874261880867) (lf 7046897701) (lf 7046897701)) (node (lf 106115557171377) (lf 9371765740242601426990) (lf 106115557171377) (lf 106115557171377)) (node (lf 1056865) (lf 1130512369261789222) (lf 1056865) (lf 1056865))) (node (node (lf 1140973581) (lf 3514795) (lf 8781478923887937257494) (lf 1140973581)) (node (lf 96218744414351) (lf 98965710602256) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 138550679928886) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1130538759554515012) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546404981246148614) (lf 1144003925214478352) (lf 8781478932684030279718) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 9371909843336049639448) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 108862053597192) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 1044913185854963720) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 4362330141) (lf 1008913529518686238) (lf 9002947965552190685254) (lf 4362330141)) (node (lf 417835) (lf 16912449564) (lf 417835) (lf 417835)) (node (lf 6510272537) (lf 738675560972320788) (lf 6510272537) (lf 6510272537)) (node (lf 2089087) (lf 1098986069003108360) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624254603) (lf 3473723) (lf 9002758783581515202574) (lf 13624254603)) (node (lf 1417261) (lf 15033172035) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 116559910174766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130504673351368752) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015053) (lf 3342703) (lf 8560081973902582349860) (lf 97316511015053)) (node (lf 4362477613) (lf 117657408552976) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 138551351017536) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 138001997889606) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 878307490654584856) (lf 7674674293757002055728) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 954857684640038940) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 698136016963354636) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 792716001010696200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6510092313) (lf 864786796906020910) (lf 9076861061328427384936) (lf 6510092313)) (node (lf 2056347) (lf 105563719991326) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 1062977062656868360) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 1099008059235991560) (lf 155659)) (node (lf 417827) (lf 13087653934) (lf 1099009159552991342) (lf 417827)) (node (lf 4362575901) (lf 116558836432926) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 747682760361295894) (lf 1728715) (lf 1728715))) (node (node (lf 24740957888523) (lf 3408193) (lf 7305739393590442262542) (lf 24740957888523)) (node (lf 59926672416805) (lf 16913031292) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 123156980039726) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 936845489918836784) (lf 1892515) (lf 1892515))) (node (node (lf 114358941237388) (lf 3162487) (lf 7231952429390097743908) (lf 114358941237388)) (node (lf 106114751783085) (lf 810731499300290584) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 7896161336625625464904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 1130534362313244752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026205551422750854) (lf 963859940656201752) (lf 8560172052492199690288) (lf 7896026205551422750854)) (node (lf 93696104730988573316399126) (lf 819750793317302300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135158341) (lf 792718755963994124) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 82471962198024) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 7231862344203410636812) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 85222218530838) (lf 8389369885) (lf 8389369885))) (node (node (lf 774698310208405636) (lf 3391821) (lf 6493992585651732906004) (lf 774698310208405636)) (node (lf 103915728511117) (lf 918813493921284112) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 112162266251316) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 891813891691561016) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3359103) (lf 8560181053094384680996) (lf 29139004497941)) (node (lf 12282388627) (lf 7527046284777389129752) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 123159530176596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 1130537662727225452) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3825410057) (lf 100060054863900) (lf 9076689898154307928120) (lf 3825410057)) (node (lf 9076626847213796245654) (lf 963870381587218460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1107970729880502284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 1062940778772611080) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 882795696851353733) (lf 3522847) (lf 8781478918390379118604) (lf 882795696851353733)) (node (lf 7046750245) (lf 963880277192015939) (lf 7046750245) (lf 7046750245)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 1130537657895387172) (lf 778271) (lf 778271))) (node (node (lf 96217938927759) (lf 3178841) (lf 8781532965983954173972) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 7084324422609508073488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1130512371275055172) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087250813074) (lf 900827137522073616) (lf 6789194543922755797030) (lf 954862087250813074)) (node (lf 93091568025196665124454420) (lf 8265006119719660945432) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 85222217662472) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 936825693675814920) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 1597468) (lf 9076689904751377694788) (lf 1302559)) (node (lf 106115288719513) (lf 963882476215304220) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 1044920335231418382) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1044936275599491080) (lf 2056427) (lf 2056427)))) (node (node (node (lf 891803995751956615) (lf 3424565) (lf 7674584203072756809742) (lf 891803995751956615)) (node (lf 7046897673) (lf 14227767363) (lf 7046897673) (lf 7046897673)) (node (lf 106115624272048) (lf 105564793733166) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 1062940781927301158) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288473615) (lf 3178857) (lf 6789149506826970382372) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 7527136352371890192400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 127557309112518) (lf 9371846814931498893376) (lf 127557309112518) (lf 127557309112518)) (node (lf 15503777959) (lf 1130531063107223622) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301511) (lf 734173610880778264) (lf 9076689888258703278118) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 819741997224149020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912656949392) (lf 138004279394312) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662549) (lf 738671705165299720) (lf 16443662549) (lf 16443662549))) (node (node (lf 4362330129) (lf 1144001175226966046) (lf 9076861042636729712710) (lf 4362330129)) (node (lf 1548443) (lf 7527046288075924013086) (lf 1548443) (lf 1548443)) (node (lf 6510157849) (lf 828747553519894548) (lf 6510157849) (lf 6510157849)) (node (lf 140204310388927) (lf 1062958370958917640) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 135248521117704) (lf 1204357)) (node (lf 1466531) (lf 1008905283517022260) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 139648580960286) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1130504671606538262) (lf 1663131) (lf 1663131))) (node (node (lf 42334217707533) (lf 3195205) (lf 828740405352136718) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 1144052852273938499) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377247941) (lf 9372080992216517935150) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1062946279485440048) (lf 1990851) (lf 1990851))) (node (node (lf 1204243) (lf 3309943) (lf 8707691955289546227748) (lf 1204243)) (node (lf 105564995961004) (lf 10200776728) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114897932) (lf 123158724870216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1062977065811017832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677910037) (lf 10939990040) (lf 9003056039848619868208) (lf 1677910037)) (node (lf 105015777091751) (lf 963865983540641820) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 1130511268005314572) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086115580952630) (lf 882795691481792520) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483101701) (lf 3326231) (lf 8781388846397831544844) (lf 2483101701)) (node (lf 56628540203047) (lf 963875879145463872) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130500274499485732) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891447050372) (lf 3539277) (lf 9002749779680795328532) (lf 918828891447050372)) (node (lf 130303739076749) (lf 1134986279256293392) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 9298122882434240004148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1044936279022436408) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 3473791) (lf 8781587017975575740452) (lf 46732801187861)) (node (lf 64325255864371) (lf 95667712540696) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747527) (lf 138552827412566) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413527748780) (lf 1099009161364930670) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101165338640532) (lf 109962102112284) (lf 8781695115361749106744) (lf 101165338640532)) (node (lf 35737953558581) (lf 1144014369366392860) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667603) (lf 698139315632504846) (lf 7986667603) (lf 7986667603)) (node (lf 16443580601) (lf 828759092217905160) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 8707800028486463782924) (lf 2617319431)) (node (lf 3825524745) (lf 954875276826345539) (lf 3825524745) (lf 3825524745)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 792724804284579878) (lf 15101321375) (lf 15101321375))) (node (node (lf 711647915559436422) (lf 3342681) (lf 6493992586751244533782) (lf 711647915559436422)) (node (lf 97318524510375) (lf 7084333429808762830864) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047094345) (lf 112162400469046) (lf 7047094345) (lf 7047094345)) (node (lf 7986798663) (lf 1130531062973005892) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 954870333050617872) (lf 8707655927592038826022) (lf 1237015)) (node (lf 99517816152213) (lf 7896107267041817853976) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 137999849668616) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 1098955282677071880) (lf 16443662515) (lf 16443662515))) (node (node (lf 855771350710796430) (lf 864777994370547742) (lf 9076843027138708570180) (lf 855771350710796430)) (node (lf 12953526453) (lf 14227767324) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 1071941932995690510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672121417788) (lf 1107986671322202120) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 9002749776382260445198) (lf 40133852274697)) (node (lf 11745468587) (lf 14362001475) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1098969578946330662) (lf 942181) (lf 942181))) (node (node (lf 3288473613) (lf 3309929) (lf 8707610890496253411364) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9371810759746200797200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 9298077853035035983936) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 1130534361642156102) (lf 15638257865) (lf 15638257865))) (node (node (lf 118207768879239) (lf 783715955561054232) (lf 1044926381605847078) (lf 118207768879239)) (node (lf 1499191) (lf 1008893184392282140) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 138004682096648) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 882786895388639240) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362313753) (lf 918841537910636588) (lf 1098987169320435782) (lf 4362313753)) (node (lf 1564827) (lf 9371729702649489375262) (lf 1564827) (lf 1564827)) (node (lf 1549291054011318296) (lf 1130512368053829652) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1148555359906676926) (lf 108860241657864) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 8707502790911056789516) (lf 1204359)) (node (lf 99517413499013) (lf 864791188510081078) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130517865746268182) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 9002947934765865107470) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 8264825971336519286800) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1098975076504469552) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3219847) (lf 828752499980042276) (lf 14161191059)) (node (lf 105564995944592) (lf 6641539518842936737816) (lf 105564995944592) (lf 105564995944592)) (node (lf 112713566560397) (lf 9298113888429124780108) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1099005862830047336) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910025) (lf 1144003925751349272) (lf 1071953476928258096) (lf 1677910025)) (node (lf 135802102669479) (lf 1144009971319816220) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130517865075179532) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 1062939679260966920) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 8707610877302113878028) (lf 4630683653)) (node (lf 819750800901554310) (lf 12885450816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 7896125292435443646508) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 891802896575283236) (lf 1826911) (lf 1826911))) (node (node (lf 2080514063) (lf 3457359) (lf 8560036929110215540756) (lf 2080514063)) (node (lf 8707709976289488486540) (lf 6641539514444890226704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 138550545711156) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 734170311808974864) (lf 8707908128071660404772) (lf 99516071190675)) (node (lf 31339638464533) (lf 7822230218754297856024) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 139653010145376) (lf 7449665551) (lf 7449665551)) (node (lf 140203773485231) (lf 1108019659154571380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 117653515821084) (lf 1062950675720011832) (lf 1269787)) (node (lf 3825655833) (lf 963875879145439260) (lf 3825655833) (lf 3825655833)) (node (lf 7986667543) (lf 1130494775464869902) (lf 7986667543) (lf 7986667543)) (node (lf 135256306679992) (lf 1044931877552914440) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 8781713105571002810380) (lf 4764917767)) (node (lf 3288637449) (lf 13690830915) (lf 3288637449) (lf 3288637449)) (node (lf 8657575985) (lf 7084369475098456277038) (lf 8657575985) (lf 8657575985)) (node (lf 1843297) (lf 882796796832153638) (lf 1843297) (lf 1843297))) (node (node (lf 783713206178758790) (lf 3490139) (lf 6789149499130388987926) (lf 783713206178758790)) (node (lf 131403519221927) (lf 9371729694952907980816) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614661) (lf 9371909859828724056118) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 10939924496) (lf 7231952430489609371686) (lf 30238650327059)) (node (lf 101716973625493) (lf 7896161310237346398232) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 138001057775624) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 828740400519954440) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 963857187447791646) (lf 1071964472044535876) (lf 8191210140077751713934)) (node (lf 499755) (lf 1135024762163740700) (lf 499755) (lf 499755)) (node (lf 5839167561) (lf 1107970730014720014) (lf 5839167561) (lf 5839167561)) (node (lf 1139548161054572732) (lf 1044942872669356040) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 7231871352502177021966) (lf 1006739467)) (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 112161863598126) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 91269868027942) (lf 1892581) (lf 1892581))) (node (node (lf 5435957257) (lf 3309933) (lf 7231916400593078714404) (lf 5435957257)) (node (lf 26941189365777) (lf 116557896908816) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551710789) (lf 117660629778496) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 819738699561877528) (lf 1071947979370119206) (lf 100615985488007)) (node (lf 65424767508503) (lf 819749693805658140) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 138005219033096) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1071938082556772360) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092317) (lf 1008900885470511148) (lf 1071971069114302544) (lf 6510092317)) (node (lf 2056371) (lf 9371765731446508404766) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1062934734143586324) (lf 1810643) (lf 1810643)) (node (lf 70927023611969) (lf 1098992666072973320) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1335435) (lf 3195149) (lf 9002677717688710758412) (lf 1335435)) (node (lf 1026919682631049378) (lf 12215148598) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16980091061) (lf 9297969755648862617644) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1130533258909286422) (lf 8389369941) (lf 8389369941))) (node (node (lf 95117487743109) (lf 3260743) (lf 8781713106670514438158) (lf 95117487743109)) (node (lf 130303739125925) (lf 810727101253779472) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839069255) (lf 9298023803242437673012) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 96767426166832) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220629) (lf 3441021) (lf 8781532974780047196196) (lf 1220629)) (node (lf 7717969971) (lf 7895918115857467949080) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 138004279591016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677893641) (lf 94568939094044) (lf 9002893914660080746552) (lf 1677893641)) (node (lf 135801968320663) (lf 1144013269854748700) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 1130533258238197772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 828753594659684360) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 9076590794773249785868) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1144019866924638272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 9371864818334892130348) (lf 12953575583) (lf 12953575583)) (node (lf 778327) (lf 1044925283906158628) (lf 778327) (lf 778327))) (node (node (lf 87420906365067) (lf 3391829) (lf 792714906867990548) (lf 87420906365067)) (node (lf 26941189316623) (lf 86871082516496) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899528713) (lf 8265006136212335362102) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 1130538758749208632) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 107212047613968) (lf 9076861023945032040484) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 7822239225953552613400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 85221680726024) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 131407344877742) (lf 138005219115126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 123156241842204) (lf 8560181070686570725444) (lf 1269907)) (node (lf 4362543129) (lf 1144019866924613660) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038389123694614) (lf 882790748645785614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 96765613572104) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 6125057700878335901710) (lf 13355835527)) (node (lf 7046733833) (lf 963886874261880899) (lf 7046733833) (lf 7046733833)) (node (lf 869299194305118384) (lf 7379562416274619760686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8657838161) (lf 936839992360697894) (lf 8657838161) (lf 8657838161))) (node (node (lf 26939175854093) (lf 3162467) (lf 828744803398647830) (lf 26939175854093)) (node (lf 131403384971407) (lf 7084369458605781860368) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 139650191573046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 138001863671876) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546408279848181766) (lf 1143993478645571600) (lf 9002839861568947552294) (lf 84023517546408279848181766)) (node (lf 134702859460757) (lf 123155503644696) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912724066449) (lf 138001997414408) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724936101522781667380) (lf 1062927584632881160) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6509813789) (lf 10940039198) (lf 9076734941847163109446) (lf 6509813789)) (node (lf 94905178124558540946620442) (lf 17046683676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5839069209) (lf 1130493676355878932) (lf 5839069209) (lf 5839069209)) (node (lf 70927023792239) (lf 1107993268392067080) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11476787339) (lf 3506491) (lf 747675612059320334) (lf 11476787339)) (node (lf 24741897609229) (lf 15033983072) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943860034904130) (lf 9298113871936450363438) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 882802294390292528) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059469) (lf 3482023) (lf 8707655926492527198244) (lf 114908697059469)) (node (lf 3288702993) (lf 123154966773776) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1044949473161969744) (lf 16040943819) (lf 16040943819))) (node (node (lf 7895918115861830975622) (lf 900803493190197272) (lf 8560118009296671146032) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 963864884028997660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 698139315498287116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 828744798566531080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092305) (lf 864786790463569966) (lf 1062977063999078504) (lf 6510092305)) (node (lf 9224227824150015983770) (lf 7896107270340352737310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 1107970730417373204) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 1071984262045827080) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 1108015258624950280) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 1144009971319988270) (lf 1108016358807748718) (lf 1351843)) (node (lf 8389140541) (lf 117658348077086) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 792718756635082774) (lf 2056403) (lf 2056403))) (node (node (lf 42333143932939) (lf 3522881) (lf 7674674275065304383502) (lf 42333143932939)) (node (lf 59926672416781) (lf 17046986878) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840344261) (lf 9298167915131978907694) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1130517867491098672) (lf 1990891) (lf 1990891))) (node (node (lf 936845489248256140) (lf 3211639) (lf 7305739405685070168100) (lf 936845489248256140)) (node (lf 97318524526737) (lf 864774695634042904) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827885064449117683724) (lf 116561655005256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 1130537660848177232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 963853888912908312) (lf 8781532981377116962864) (lf 1253401)) (node (lf 101717107957927) (lf 864786790262095900) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 828747552983023628) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386390102) (lf 747687700647411720) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1089541) (lf 3277077) (lf 7305649320498383061004) (lf 1089541)) (node (lf 3691372583) (lf 954868679756505152) (lf 3691372583) (lf 3691372583)) (node (lf 4362592303) (lf 7822284272944942678060) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 137998776664086) (lf 15101305045) (lf 15101305045))) (node (node (lf 918813498284261508) (lf 3440973) (lf 6789140490831622602772) (lf 918813498284261508)) (node (lf 130304007577741) (lf 954842291477118992) (lf 130304007577741) (lf 130304007577741)) (node (lf 963880284776317062) (lf 7896161325630509187124) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 1130512370469748792) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3383707) (lf 9076689887159191650340) (lf 46731190542357)) (node (lf 16308953267) (lf 7895981166252251250712) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 138552693194836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1108015261108060268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 105564055535644) (lf 891813889879621688) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 1008906378532012060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 1130538755796418572) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 1071947978161569800) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1105927) (lf 3227941) (lf 9076626823570268815372) (lf 1105927)) (node (lf 3825606695) (lf 13422362691) (lf 3825606695) (lf 3825606695)) (node (lf 12819226783) (lf 9298122878036193493036) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1107975678689460260) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911371) (lf 3211609) (lf 9003056024455457079316) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 7527046280379342618640) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047028805) (lf 109963377180726) (lf 7047028805) (lf 7047028805)) (node (lf 7986864231) (lf 936856485035114564) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230218758660702340) (lf 918813493921603600) (lf 7231916401692590342182) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 105563317338136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 137998775795720) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 1044912086343319560) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080563215) (lf 138549404860444) (lf 891820486949388356) (lf 2080563215)) (node (lf 12953526455) (lf 13690830876) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 1130531059349127182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 1062950674377408520) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1140924423) (lf 3473717) (lf 8560027918612425900046) (lf 1140924423)) (node (lf 1400875) (lf 14228676692) (lf 1400875) (lf 1400875)) (node (lf 106115490054320) (lf 9298023799943902789678) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101313232) (lf 1130533259983028262) (lf 15101313232) (lf 15101313232))) (node (node (lf 1140957193) (lf 3211625) (lf 7231871364596804927524) (lf 1140957193)) (node (lf 8781442908838841073806) (lf 7822284257551779889168) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 127557309112516) (lf 7822338327135587500096) (lf 127557309112516) (lf 127557309112516)) (node (lf 9076870068535266164902) (lf 1062958374113345606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985504407) (lf 711652308504789016) (lf 936839990548758566) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 864777994168942620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734800) (lf 129752774836232) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662517) (lf 747678904554258440) (lf 16443662517) (lf 16443662517))) (node (node (lf 6509813777) (lf 810742501865848876) (lf 1062958372301406278) (lf 6509813777)) (node (lf 2056381) (lf 94568603549726) (lf 2056381) (lf 2056381)) (node (lf 1549291054145634328) (lf 1130504671472320532) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1148555360443678942) (lf 1071965570347876360) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 6124958620587021942796) (lf 1335429)) (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 7084333445201925619756) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 882790749182656534) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 24740957888517) (lf 3227973) (lf 8781532962685419290638) (lf 24740957888517)) (node (lf 90673421184014633310388236) (lf 684626310076760080) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1130533260654116912) (lf 1990819) (lf 1990819))) (node (node (lf 1543675923) (lf 3342711) (lf 8781478931584518651940) (lf 1543675923)) (node (lf 97318457409680) (lf 1143997876691763224) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724082885) (lf 138551887888456) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 1130533264412213352) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1677910025) (lf 10201096216) (lf 9076843016143592292400) (lf 1677910025)) (node (lf 105015777091735) (lf 1008901980485435420) (lf 105015777091735) (lf 105015777091735)) (node (lf 7852433429) (lf 891797947766325260) (lf 7852433429) (lf 7852433429)) (node (lf 113039213249465437307715638) (lf 891802890870751240) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 9002749775282748817420) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 7527172396562072010796) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 828752501791981604) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828891648401540) (lf 3359055) (lf 738671711339446292) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 1143993478645252112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130531062167699512) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840616371656237074) (lf 3506559) (lf 9002947946860493013028) (lf 83418980840616371656237074)) (node (lf 29140480991253) (lf 6715425574329711493144) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436399631) (lf 139652339056726) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 1130537662861443182) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640532) (lf 109955995164700) (lf 1044936277210497080) (lf 101165338640532)) (node (lf 3825655861) (lf 900825483422728220) (lf 3825655861) (lf 3825655861)) (node (lf 6376054807) (lf 698140415144149006) (lf 6376054807) (lf 6376054807)) (node (lf 16510779624) (lf 882802288551657480) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 9002947933666353479692) (lf 4764803079)) (node (lf 7046897703) (lf 963882476215304259) (lf 7046897703) (lf 7046897703)) (node (lf 4362543153) (lf 138550008840236) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 1130500274633703462) (lf 17114587351) (lf 17114587351))) (node (node (lf 783705509597364358) (lf 3359067) (lf 7305649325995941199894) (lf 783705509597364358)) (node (lf 97318524510351) (lf 7527055287578597376016) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416009) (lf 116560447045686) (lf 5436416009) (lf 5436416009)) (node (lf 7986798631) (lf 1062957274601717828) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 963877532305375248) (lf 8781442903887011250214) (lf 30238650343447)) (node (lf 134702322573461) (lf 109961363914776) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 96767425511432) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 738668406630367240) (lf 16577880275) (lf 16577880275))) (node (node (lf 999886538786652302) (lf 900806791725080606) (lf 1044942874280263748) (lf 999886538786652302)) (node (lf 12416622745) (lf 1135023662652096540) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553853078) (lf 1130534357884059662) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 101163660148744) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4899086345) (lf 3408183) (lf 738668412804562958) (lf 4899086345)) (node (lf 11611234443) (lf 14362894422) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 109962840309806) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1130537658029604902) (lf 942183) (lf 942183))) (node (node (lf 5435957261) (lf 3178861) (lf 9002758795676143108132) (lf 5435957261)) (node (lf 1450033) (lf 109960827043856) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 7896161332227578953792) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 1098987171132375110) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782161559) (lf 783709902542848024) (lf 8781713119864653971494) (lf 118209782161559)) (node (lf 31339772796967) (lf 10603446300) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 134150821412872) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 891794094777597960) (lf 16980549845) (lf 16980549845))) (node (node (lf 6509797401) (lf 954857689941966892) (lf 1107994368575193158) (lf 6509797401)) (node (lf 2056383) (lf 8264952079822667284510) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1130517865612050452) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 1044949469739221000) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 8781289767206029213708) (lf 1335431)) (node (lf 125906229502117) (lf 900819985864613942) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1044920335768289302) (lf 8389402717) (lf 8389402717))) (node (node (lf 81000834017453136398098436) (lf 3162439) (lf 8707908115977032499214) (lf 81000834017453136398098436)) (node (lf 97318390292645) (lf 83572547584016) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1130537658700693552) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3375485) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 1466419) (lf 6715326495137909162008) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825410071) (lf 1143997876692082712) (lf 1107982273947287600) (lf 3825410071)) (node (lf 135802102669463) (lf 963869282075574300) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 1044920335097200652) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783975) (lf 1098968476816801800) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 6789194529629104635916) (lf 4630814725)) (node (lf 1035927981531652258) (lf 13087801408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1130512369127571492) (lf 6510338135) (lf 6510338135))) (node (node (lf 3154255887) (lf 3490127) (lf 9002758786880050085908) (lf 3154255887)) (node (lf 8707709974640019669132) (lf 7084261372214724771856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416071) (lf 139650057355316) (lf 5436416071) (lf 5436416071)) (node (lf 16443547845) (lf 1130534360702631992) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 684626312694005776) (lf 9003056033251550101540) (lf 117108257235091)) (node (lf 64325255864357) (lf 8264952076524132401176) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 139654889193596) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140203773452463) (lf 1130538762775740532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 237595) (lf 117658683621404) (lf 1071957874974769208) (lf 237595)) (node (lf 4362543157) (lf 1008911876090232860) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 792718756098211854) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510681272) (lf 1062946276330831880) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 9076861010750892507148) (lf 4765048839)) (node (lf 7046832165) (lf 13691805772) (lf 7046832165) (lf 7046832165)) (node (lf 96718788228421268288241712) (lf 7896026214343152943150) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 1130511269750145062) (lf 8657838161) (lf 8657838161))) (node (node (lf 1187857) (lf 3539291) (lf 7231871356900223533078) (lf 1187857)) (node (lf 105015240155279) (lf 7084360451406527102992) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147973) (lf 123157516910646) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1098986071620747332) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 9664225296) (lf 8560118003799113007142) (lf 47832447049751)) (node (lf 134702591025317) (lf 116558433779736) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 107762541953032) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 891790796242665480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080612377) (lf 963877533244899358) (lf 1107993269063565380) (lf 2080612377)) (node (lf 516147) (lf 1144031961552699420) (lf 516147) (lf 516147)) (node (lf 5839167513) (lf 85221681659918) (lf 5839167513) (lf 5839167513)) (node (lf 1139548160517701820) (lf 1062957271447273480) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9597722763) (lf 3391803) (lf 8707610878401625505806) (lf 9597722763)) (node (lf 15771984011) (lf 1144031966183538774) (lf 15771984011) (lf 15771984011)) (node (lf 1728707) (lf 9298077843139431333934) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 137999850405926) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3342701) (lf 7305703376888051138596) (lf 44533509398537)) (node (lf 4362477615) (lf 9298113855443775946768) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 9371909865326282195008) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 108862054072390) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 864780748853870616) (lf 7231952435987167510576) (lf 118208171532423)) (node (lf 65424633258007) (lf 864785690750451740) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916691) (lf 10402922504) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1098959680723648520) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362280977) (lf 11544059948) (lf 1107999866133332048) (lf 4362280977)) (node (lf 1400987) (lf 7896071241543333707806) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 70926889394241) (lf 1107999865461932040) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597579) (lf 3244301) (lf 6493929530858903093260) (lf 1597579)) (node (lf 1026915284114751620) (lf 13087719478) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980091053) (lf 7527091331768779194412) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1071941933532561430) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3293511) (lf 9076861011850404134926) (lf 112709673787525)) (node (lf 103915728511141) (lf 819734300642738192) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 7527172400960118521908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 138000521494576) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944596496403) (lf 3473789) (lf 9002893903664964468772) (lf 15944596496403)) (node (lf 12282405043) (lf 8264852997332330070040) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1071986464089030764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825410069) (lf 95668450738204) (lf 882806690624864312) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 864791188308672540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 1071941932861472780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 882796790993436680) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 792710508821479436) (lf 11074183301)) (node (lf 3288653861) (lf 918844280247222307) (lf 3288653861) (lf 3288653861)) (node (lf 17114341567) (lf 7896161321232462676012) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 1062939682415673380) (lf 8523604055) (lf 8523604055))) (node (node (lf 96216999387275) (lf 3424597) (lf 8707691946493453205524) (lf 96216999387275)) (node (lf 61026184060967) (lf 9297870661063897497616) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 101165472677944) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283269) (lf 734173610343907344) (lf 1062939680603734052) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 7896026202248525037592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407022094) (lf 137998238859272) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139654017663150) (lf 639588113840177160) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1269899) (lf 123158389325852) (lf 8707755023276515573828) (lf 1269899)) (node (lf 106115288719541) (lf 918844280247222300) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1130511268139532302) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 882806686598234120) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3326257) (lf 6493992582353198022670) (lf 11208417415)) (node (lf 3825606665) (lf 963886881576763476) (lf 3825606665) (lf 3825606665)) (node (lf 869299194305118384) (lf 7527136368864564609070) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 1130517866820010022) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1140973577) (lf 3195235) (lf 9076861016248450646038) (lf 1140973577)) (node (lf 105015105872015) (lf 7527091316375616405520) (lf 105015105872015) (lf 105015105872015)) (node (lf 114362699792580) (lf 7527172407557188288576) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911015) (lf 936857584546742342) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 89620398440472) (lf 828753599491670054) (lf 87421443301523)) (node (lf 134702322458773) (lf 138548666662936) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556881) (lf 114359611817992) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724904574675183108148) (lf 1071934784021839880) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080579601) (lf 10603749406) (lf 936857582734803014) (lf 2080579601)) (node (lf 1564861) (lf 1144052852273938460) (lf 1564861) (lf 1564861)) (node (lf 6510256201) (lf 747682760227078164) (lf 6510256201) (lf 6510256201)) (node (lf 115457138711704186634616894) (lf 107760730013704) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13624270987) (lf 3522875) (lf 7305703364793423233038) (lf 13624270987)) (node (lf 59926403964965) (lf 1135030262339436640) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926090784102505085681668) (lf 117659421818926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1130511270421233712) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559503) (lf 3195253) (lf 9002803831672416895012) (lf 114910844559503)) (node (lf 35737416605713) (lf 138548129792016) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 9372081002112122585152) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1130531063778312272) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 918823944382414872) (lf 8707691961886615994416) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 11543085084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 738675560435449868) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 1044917583901540360) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 1008901984982138926) (lf 9076870070726705397868) (lf 303139)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130538756333289492) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 1099005860212703240) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p36634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b7e00d80ac8b9f1b5c96f84d7223211a401785cea5bf11cc25592990afe4b7a9abc6f70e4d4d561ca823aa6a711a40178482a6a31bdc39e52858fb61f74942912ca61b069c98652df8b16163c88c92df21514b9e13a83fc8953446426b84a88f1b4b9c44647898f1a19bc3c4534f8dae11cc3d087a7095644bc26b9119269b00bc99a534ba6860b4c9a4d12d0a6a41929a3c6d9255d4d1623586cd0b62127a9a1c2d525514d067c880df20ca016c12890e8a67f112c99ec65303a10a66152829907f94cee9338898a66f4cdc37553398bfe148299bc8d911d90e461528390a66b11a435185cf8b16120a2e6c5cd0bfa173a999c04103514a060319280a66315cc2e553298b1a120a39fc4710e7d0566235849f02b24ca444e4b4d832a16cc5a643a78d9a16ec24f43a5874a0fa41d3532f80a2071c0ac532d801a00240bd532b801205f2252c47309494ca647c882aa64f0174254436b8f321e6c0bf436786d60f841b353258c4e4c8e3248660a4cb018c9324c9d82d219442e54c1d8ce61e1c46f8915120d305e0c18c9d0822305a0c1c4070802100c60e417f830600540bf52ad8f364ab2990c2070076086a59dc3bb075e0edc59d531f82220502396c6270cc11ca639686770e514c7648f884f91fa213a98dc54916a5214e4448852a63309a416453178d76088a98ac5950c1d0e4603b80a483a70f941ef864d03a50e2e1c8838b07f94c4e220839ea62304440be530f914a246c458521d85921ef490e530d8222051a985c07701514c0e30083fca46306ec918860e847b1b8c11e52c1a58207ac58681d916414afe23886270c521262334d2bf2605199e33485f30ccd4c26498887f87ba222443f530786fe4c164958871922221c2981d3031616076458f530383be07ac5b65301873a1ed297fc1eb03ee2ee23a4c74903fa07e40f98b06a5fb193433052fb80ee029a97cc1bf014d4bde44c92f5922a23fa979c20b04de0092978c0170d214bbe36f873ca5db11ac02b849e920323e448052eb863e0ff2974c2090dbe1a42973c91510294b9644b8913102537ee75c83351bf54b8e48e88bf922222fa970caeb1556076c55e474f8d221f0c3a7860ea5bf010424b52d3a5a64b0296ecbd915fa076460452db884e115a96cc46909014b5e4898896a5ab17ec3068522a5a707c40f58b468e971f0c3a552d188d21a6426184808e971d2c307477d8efa1f52967c11102854b3627486150a0902be329844b0fd902ae055800b015d1d062218740a59718b424285228f471f0432787a30fd54b2621f87798f821e443f547698ef21da434847d788221c343e641d1837607422f7c7c1087e192c3f586db083218ac3eb86f70295143632592c48a0f141c2f7850ca58f1efc317876f0fb14b163e0843f0fd94b0e2fd85f303a54b0658681df16dd4afe0fc81f303ce2c0a95eccf91a6a1fcc69947498e922c2c0f88b448e9307ac0fb8bb688cf18c43eb414b8f7e1f543eb87490d621a420a2c145001a052a232c46707be1192400c04109251ffe00388010ffd4ade03092b6a5771f043c887eb0bfa1d4a95cc30524894ade23985c50dc212b295ac6ad09214ace35786f0a5634a3c40c52af84120e4c11d52ad888a495a955c6d904754aa610486d904714a9e3168526a54b1ddc3da52a388e6136436b84aa91930c7c1d04805900a23242f447ef8f821fba950c471040e010c012529f8afe17a26e7c4d72529240e13682ae904b245441248099012240a6e6cdcf1b9a183a94ec6bb0086125294dc8d911254a662d485e8a52f136494ac6d725192d2e2c68b4a810306fc040529385a20b341fe5291811602345bf528f91f22322253c473094d4a3623984a8a5171b7437282e4a5130824944528188e64a02944c23b0db21b9427152878a72486e4068840916b486c45a52858dee1ce2941c7c1047a1b7c37187eea5031b94254527f8dc608ea93ec11102f549ee2ad8660a4f304dc09d8024a4ef18b42cf52758dc249ce23984aca4e311cc37284aca4df0824372823ca4db223c40fc909103d49ae20c8462915f249c45748f19122209e47c882690d724244784811902221aa934c7bf0fad499e48a888ca4cb1b9411d526391e22424447480d901a22d2426c91b109922ce43889111165498620b923aa4bf17a492ec88d122a231a92dc865122220ca92cc1690361495e3e087e8a4ab06ec0df80cca4a74924928c6f70e49493e43289111239493613682e4a4971a043438738a49319d433b8738a48f249448b5245882e1172921c3cb241949061d4923f87e20bb291ec20b041a0ff291dc26d056948e61f182eca46f1efc20f87210fb148863dd9220a44710949114831923620c291ad22508ad48ce06481d2a46304640e848639236218a917c47508ee183a916c0a3042a0ada915c4730dba01842545229863e489e136841b07f9489648c8884a4470c641bf52218c4a1f2a90fc13d03651d060dd816703a11cfe35b849681a71cfc33f874081a3034400980d291bb24c422b88879022221a42ec81110b91ff63fe88dd0ce5487690b87e0a43723f449652198592485e496885991fa216242ac92710a948560888024a42706ec0e952118ae6168248cc91b123120ee493883aa41f24bc421c8db108524964938924a41b105422e483788360ac2407c80f106d482e38083f70c1d) (ReplayFast.packedGroup 6 0x43a41048265221238ec87c86e9109244c42dd84e5169a0f2411a82d105a612b211dc209047608e41c39292a233056c1b691189093082442448bd923622f2636c4690d324ca23a5c46b18d904663a5860f023215f2899c06324e144be08a860e8b33166498a512d8b221bee234848285371bec14d51298726017c88cd119046908f602f8209073a08f288cc2d305aa4d22814d34100cd38ee03382631f21243e104890e98db16cc24f4b49809a2d2410490e897fb08241ca92649693013402590e921a2243e1c9926490eb017493948498dc64d52033cf91225221d436b8067095e13244244907821e06340ad44a98b8212a2482c47300c21714255489b8c5a1682446c6d30de12126424911890eb448c03384bd1f21212635686f0905b1a8c2c8875e90530a1c34f8501269d199600d80d4859f192c332422f924e21d41ee4067a252019c02382cf00c6018402e90e921a23e44832820110521eac3d69131225e06541bc86cf0b6a1d1c3c5890b121e23e44408849103220b4117815b02ba000405980729053018c8748f91049a4422002c191000904c6087818d0b1a00d409842cfa252019c16791231f221eac8999131250a16c444b8913118a4daa2e7c19d0b1e17a216fc1c501a10b3e8848f9105be44247c8804700be016c868906501be448c2d98f91034a44cc1678001265e196c41685cf0bd50b3e2d981a500e6206c44088cd059d208635493568fd31a1c39e406780ce3e42349c469033e1a4a3c3c20924c91cce3d083a48b4f082495545a38b4617d42d346938b1a00d42f488c71196245446c888d121a120c336878a8b9f220446644ada1a238e483281cd038e2ff224bc7a10b9902ee99d9334800b014c23585b3038e127c0ac889b000a242441080ba890311c424b438f8cee1cf21a9c3f105c50d2e489882880cf44a4240834b0dae019c34987330f5a44bc351935922310d2e0d09123009e241439942df849a43a2034c35306960ff2033d02900d601a439987ad225e019c48291230f5644c436b82df21f21fa487486cf08e644cc06b838f0cce037c32d906519ae089c256865b0e8e0b3c46388cb122a2364446890d266a1e1c88c87dd09ae44b416c8c6c871f1eac89887ad225e1fa487486cf1c7638e41b683c70b9e16d4868838f07124d7a3f4c6d704124abc9a1823b21a244b41b685b50d8e173a16fd131226601ac71d8301049203848749065041208e411d82df05c20f241e387e9225a1f745a449058f5644c489993450b62225c48988c5059d1cce884824d04be43a439990f88b9f1d1c3c58907120a2454489888d118a173a9afc2990629173e2e7933526bd4d8e446858d122a231c2f6534f8dea1c4a9a5c10f02b540a60739028a2570b4c95447898d061a140124733a5520b4c366c0df20c912a62df860e890344a4240866b0cda1a4c9a791310e6644ac3c491090f5a12a4899912f21d21a8c02691190d9a1b5c3699123225a4d142d887dd26c51b3602686f109ae1b348914733a69e1a7489787ad2212093487486d90e664d2c891534f8f4e4d3c897869d22554dae0d082cf8cb617aa14dc2cf053601f413c5363913e4d8c3c3536982de06c29b3c6f726b71ce4986c7910d214a160279344890344a424086a9269e1e2488487ad225e12a4874804d261a446494291230dae4d6626b86f0a50b12049a791310f12442425490e90d9e01343d6912f0e8e44cc9a285b1250a227c36988d9225a24343ee8786a61b00bc9ad9334a50b12049a78789221212a487491310d9e01343d6912f0e8e44cc366d3450b62227c46c890d250a1e1a254c7ad225e44c410486d904764abc1b690d10d9a448c23984a9032a012c98646cd832a1b349ac4789a69e44c4354824d04be43a487c82090db208ec11c934306da0b4c89686f120ca01240d2934b224611cc26b9119005e01cc40d8881121e44cc3ee8789095b16a4256534f8d521b543d59109049a06949a590e92246082411d839d269e4344378888d0096135c48a9119102a00bc03948df922a237c339478f8d9a11ac1d385bb113e1e3c9b1c8d912191d6e104823a890344ac3ad84730dae4d8c898848121d2093488487ad226644bc3a387c909524d96017858b266a1d64404c809112523ee489890489031d6c9b191310dae11cc895820904760db43999109255e43442da848109511cce36b820904720aec898825f034a43e49a182d3225a419402487331b9e4462399c6c70dea00bc039881b110223ec89987dd0e654d8e36b84730f56442412690e9041208ec9b0c7a109594d6e4468915102a42a60d08072890306540258469005e01cc40a8813122a244c4468829266a1204241815b225e14042bf858d021a40a4854803906b20522986c02f266a23fe3c680728eb744ac891846b0eb61af436c86d30daa43a489691310402093437a91090f5a44cc89785b10fba1d1c60e475b809e4d2c88487ab0f5a4d6c8999131225e43a436693450b621d1c3e48899113e245446c88ff121a1d643ad878b0afe162c2c7832b06f2446485490d100824c329a5c24d04be43a487c8209269608e29afc6ad22314d66027846b0b66127c44b889d122623e4409882b26b14d7603b80fb019d4d6e027846b04121b64957823b21a20db41ca9131074e16ec44b889d122623e4409882b032a4d66039800102b5)) (q (ReplayFast.packedGroup 6 0x40429891f09563401c12c91b304aa464c5488ab104222ad41e58314a76b12bc37853b1a2564ec495453b3831e401a9d8d09f2713018c9c442a9a00e4ecc8d982a922e2094412493b0a767401c12f82652763464c8fd82a127490aa68ff90071e523c9c154919304c647ec9cb93af80c6016c8f28535213d0aa615482a1043e4c8433a8677069208ec9498013046e09e41c683fca5cb4b9403942a986a20aa29d6c6b904414eae18f844107454ea62f985caa74f058c08d53a58d5e087a9d1c3cf0f694e862fe8660a73f4a5c8f8539d8b1a1bea9cdc7770b454e6692387e085530aa410d53978db21abc9cac75b04720884415821ea7271aec1105391882e11749c7c3eb05694e3635d821ea7170a8410f48058e9616cc0acc805113900c60878075006211ac0ac874a800f00d4234810f000e04c29c4c53523c94e1e4488827038204ca9c2c2d9019d4e0e16c935c8a5721bc1bf45258a4a17dc295536f806a4dba489c2e11225434e2d990d28e9701543a553818ec61a4246ac747266a1e2c46a8890a6ff13cc391537d909e21da9bdc41506c54de62da878a8b37166c24c52838cfe1c8a03cc6ff00f209e2867d283219d4dde3bb859ca6eb1b4c9a8526d8d3e01d40198287012a49b496c52d189f64b429b9c58d031a17a29b8c5ed24ba11fa9b7c58d08fd4db6947889ca59b4d142d892cca6d7492c3d253658c561f429b1c6950dd50e261c48180a6c30d642ce535f91ce1baa9aad36311114d2636e9272a68f163c2f653418c4e167a99dc6270c1d4cde225932f8ca6484a5a2c03316894ca635186faa64f16d48805317887a073298ac0352669434e2d890d2a59b227494785eaa5872b8c0ab8afaa573167c3028522917717fc330455991761562941c5b30b6a449a920c64d039d1cfe2cd873ea467194c0ea522389da020271bce351c6e183a905c44124814426933847e98db1aa43784b4589fa4b4258fc6b309292c2e924888c924f1934909491b8bfa168248ac2d512271b7c11c4007904e001a488cb45163e076c585490b961a07d45a349098dca12aa47ec6d709550466917811891f313249b2478f80aa1e3a471c209250523863e2920a91b711c4884439181f60e421d3c46b074d1f5e3dd87d68efb1efc3be45ef8bde143246cc54725991f3e3dd87ce842707fc10941c3836e070a23ec46908f911fe234847e91af0eb491141cb8372072a24fc46b093d230622392328fc71ef43f147df8f7a1f7a3e5c7bb0f951f363dd87cc8fc31ef43f04889898e31b2422c889108920e6444883890fb236c43e48b791b62302455c8db116d220646d88aa90172204405485f9102217a40dc8811035201e46c880691972364465489f91b2227a454c8fd11512196488886490f7246c43d48039236200a452c91b1149233e49388ce90db249c43648d591f2242a45dc9091175207648a881c8ff7244c3fd467391c619ca469c8e10ce517c646b85f091a3234c2f848cf919e17c243ec8d50be121ee46885f087bb21f41ee487990f20f7243bc87b07b9200e43b83dc800f200c00347fb8ff6001a403c807000d202e4058006a56b1a1c39252af8dba1292942c4bd25094aae2399326a53b081c98b44678f7e119a400c471100149fe21e92c2a4df10ec95c526588e24ad291bc05f255d48a636c92b2823706f408d47538f861d4a13cc20b04f11f9e3e087e68fd71f043f547ed8f821fb211cc209047108de104823689e311d42784223840e088a110c20704410876103821c843f081c10f4235841208d2249c4710925126623884988e031f1438047d58f7e1f523e9c7bf0fa51f463df87d0895711cc2554329841a0ca22bec4770af9086e103821a839f06ec0e741d5837607520e6c1bb03991f663df87d8a443104c910449588e21252248c4710921057602f815c920b1b84482513180be4d1a14dc20b053544ae02d912a8f4711143d140af8f8202ba894c06324dd448e238929ca23318c491b51098a32125287cc3f107d60e82874c0250d0608e2868c5730b8d41960af8024a0530d3c1fe42b986da1e1a159c2b307c60ae27c8d33524ba17b271dc6e1251938e6239936098db00d46364b498036029244bc6dd2519224e37b87229057110491446cd8bea171a256c38707f9120e23580350b22120c1ced33711250b7e36d86f70d210576104839d24fd05663ff889880cf019c7c88265221205640278b49224505660338f9104a243a41048265221238ec87c8e3902b2243c03186e524ca434411c838d05a641940ca815d039a071c590415d9f22019c132910904a243a40ac8209079249920acc06722463e4412890e9041209948848e3b21f2056489490d082b33e440c7806722461b0c2358f91097e05642d4849f113a23e441588971226204c12890e902ba016c814906500e60004997415d80ce448c361846b1f2212fc0ac85a9093e227447c882b04a243a41048e3b21f20574000911882bb3e4403391230d8611ac25f81590b52127c44e88f91056225c489881304a243a471d90f900e6035c36685a904120b4c11a836d05be05720acc0671f22448c12890e9041209948848e3b21f244a40338f91224612fc361846b04a243a486884ad00b641940ca85b3093e225c48981c701be204c0ac800100e52d3610483950dc608da256d0d100ce3e4489184bf04a2) (q (ReplayFast.packedGroup 6 0x41660e081d720b24efc0498b5323e20f1420c90890e52426468e53bf965247c41e2841921121ca4627909984b2425c3e49067279642629d7d3af23e202e45c881d716594ebe20c8729017231d460a8b911912024c829c70d20a5418621c83c708c2105420c9061273f02e43948c75182a2e44644809326531c3482182651e91497e049870d20294186830826504b6093c7a792151ea141867aa825d04a241848399215843a086c33a80090471480e03084a6a3f70f440d851f188720f1423051d18b1a17b4947803511224e728d9c19f0b1a00d492f86faa327016490a4115822a0092332c0590cca06128b8c65103a144f6164885910ed432632587eaa13f017444b50078da64aca794c59126512ac629e82d7901a23420c7cf29031e401c489917104860b5c89e491380b6244a16bcf29200e01341268251049246cc8fd919327ae1abc8648ab12406067484f82d7044247c41e786570cce2d7284fd3d72192401c0ce939f1e52063c0058009008647449d78895103601cc06b93849e53401c7949171213e090c9df803f22794ebe803802f275d4f3e117884b05214efe84f8f2922e2401c121824d04a244f48d9939723f51fa634087e8a13f3ca48b89007213e09348d95359805613249ce52018d7208728f2c6ad26b1427e80390c91e5245c484f825123f5437e35d93bea13f3ca48b89007213e090c89e509f831e1b4c803802b213e01243578ab10f5a480c900819d0b1e437c03988151032499c94793350bda474432b86a723e1437e06f90069e53401c84f80491e52464c07093cf23f64f548d9939f22621eb486f920127a243240c48255227a48a42578073102a20642c79267251e17a499a85b323c94f469e791fb27aa46cc7949193200e4f449ebc03f272d4f568038f2904be464a9e9c65124254f4612a913c8e9b1d3419451e5a3a2135c8f253cfa00e3ca41319192a79b00e40a453958d76010c9ca53cb807e1ae41af8220a793151c5ae53c7807a124a2e1c5c324e54f1635d804309314f0e37f82789e53063c16a86df071e063c16a86df0472017c0318009046e401c0c78f291e4e4f0c8d98259227a087c110829f052e0c7c1fe844501a54f0e86f91e5200e0f242e685b3032a2d6211dc2d304754f061ab8220a77f010c240535d85a64d729dec4d511b54eee35684db11b51cfe020873e91b700f446d53b98a124ece45488d0a68f1ab49a353b182b616a4939539fa00e009c016802b227a43249cbc6af25270d5411051ff80c6373a896c0612529415e36b93968d4f136c37842a989d61c02152c31f074508ee07f830e83271eb42d1418fa3fe401c7948f27031e0024013819323f64a4c1549057007a00ec01c91d1227a4324121825504b21a9c8b8919323661b64895823b2262427c22d82a521be01249d9912d23e2038c039881524ce4e72896c10106290aa60c991fb004e002480382a92326092412f825501d245c48d9913d0db244c4021803f0eb6437c8e890c906da012c0c4810f00e6205440992670696056c2d4912d23e24a8c2d991e4a25b14b489691e48553064c8fd80270012401c15491710486093489e91b3008600fc8e890c9273e0aa48b89007009a0674039881524ce4ebe99a87ad24014e7e0739006a72f1364955512da52e47c427e936e855344ac84f8535273e47920c9c0270012002c803825104c609748b89193227a010c01f803b23a2432482b819323ca14b429a91f1213e0b4c07f80ce83271a6480384cb04ba44f4131919304ca46cc12891711e523c9c9d8890f0dca427c86f823b009203640c4829f06a201cc10e88150d72499c8969200831f47fc8038f291e4e0aa482b818f032644f494991fb04a2099413184bf22e246cc8c993bd23c94a4e0c9913d0d5e2ac62579007097a47941c3c6d70de1064e80384af04ba090c8fd9171032647940319294832712f4803418fa00e0e1c55891fb032644f4121825922e246cc898818f21bd064e8038f291e4e1abc110819321be4e5c8b8824d252646ca9cbc05f272d4a4e8038355033a43220c9d007032606248d9835521912ac68038f291e4e0944132826304ba45c48d99193227a4ebc9dd823b0cea088410f8349052e4a4c1fe838d04690e1e80380291e523c9c1c391e51562427c02480d900e6205440e93b923f60944132826304ba45c48d99193227a4ef603186e504764eee14f835104354ee680380d900ea4ee489e824322e2018c9cfc531273d4ee636b900700521abc10f827b012a13cc9a391d109fa47c49dbc4d90de14d1e26b84949563401c01493b123f62ac416b919323e244ac075917104860134126913d00e646cc357881904424a3c1aa8357219248049018657268d4ec602e900704a2098c8b8919305a64e263728238870f401c7948f270a5a47c429a909f05ae47ec128826504c609748b891b3232644f402d82d3046a08e41c3838d0cea088410f8351052e0ff216bd0071e523c9c558919301fe44ac8b88243049a44f48d986af0442087c14f829706920ff416b845906252ac68038f291e4e092412a9171227a016c9cb42a9a3fe401c7948f27055244f412e824304aa09648fd9171232646cc89586d9213e2ac4152938904752ac680382a9227a090c8b88255232609748fd912b213e09648d9913121be47fc06f818f038e4ec416881cd1562) (ReplayFast.packedGroup 6 0x198a090c83d0abe158422c812104fa33346528d1d1a3e0c6420487bb08620ebc13f812b10c221a4432886d101e24741ee82291a2618743e78bc7036e09ac117828103850f76218864d0c92300468b878502ae0dfa13fc7550eae344c31382290bfa19242ce85a10082125433c86750d5a1e943d7412b82562f1a13ec12108b213a413e8cb51a6e190c5ed883d19b610c43de84090ac2150c311809320d2349c31383dd0a12141423c827f105e070c08e859f0bfa198a1a2c7850fbd09fe31381b7107a336c21887bd08120c64467822f0ada09fc2cf859d023a1d540e1925b06890f7631381b7081220f466d83190ac2228c456883b119e08bc41c856d04d2070c644811d024a0c245af85a10b3e1adc46d8103035602c4062814d0396302a13ec4e9024211642a187bb0c421c34208827d196e190c5cd81b70126142445188ad1152233c41c891f0ada070c3e785890eaa32a4313850684fb1044386862109d220f42b0854320d20f743e78917123a247c43288a90a12140c049847917522f745e683190862189c20887bb045217f4326859f23460474117827d06890f7620884e90eaa0f7418484650756214c5d48bcd0c4e198c84485fd114e08442d08865023a0c6419e485388221c3431080930a1222b441c81c3024a0f444298b5687bb1d54208870d0c420f741348b9118f6024c429c627045217f428343dd88221c3431084e907ba41840498509115a20e442981c306760a4a830cba9085a2e421eec4e907ba1934830822917994186208870d0c421eec0db80930a12228c456822f10720ccc0e143dd88221c3431087bb09d2468c1ee80930a12228c8308331045d0f768d18ba917ba2e445b783190c861cc405c83dd115614f28d1c1b703722dba844c70d0c421424281809308f22f34842c627045217f42ce506188221c343dd88a3115a214c14980931e8e2ea40dc8319045d22ce32486628a0f16742d08479023a22cc2834a6188f63f248308506824310fc32587eb0f021f6c22c855f107a11342b086550a861e64114893309d242146938ccf14ca29845e6812119514216274861b20d232845cd8cb5195611ec0db87bb0e1a18f42b793b30a0541a630d840920d21c343ab87cf123e2484454880f0a063f2423d8bc0a0d3186c6878bdb08f6024c7e490610a093f26204861b01263d5609681c29267340c68b85d51a251fe6062892684d704b468982298c4e198a095c40f04220cfa090c211075e1c3431084090632024c28488a3114e22b4454886d10ca214c48f833d05261f5c095812107b209ac3fc837d126608a43ff48b3a0c2070a22ccc1b107a308c18c856118620ebc7e488b3210a0f44594807108b22c2c7aa8f5b0876118c83483e317ce3e9e06282e89eab20f46118c1b06320ebc2b088b3210a30c41e88b2900e211647aa843b08c63e9c1f1822505c93d561e88b29107a308c62884310c86157c61c84e90a8630541138fa7087a2f9c7aa814f2112426e90d81ca9f4f158461883d1165201c48348be70c9a07448988fa688b303fc22c8309124e034c7ad8be71eaa3d7a842cc2308ca0c2460a80d31eb6089c8ad86d9046d22ce286843f0c961fac39787810f5622cc2324fc98abe30e441e8c2318360ebc18c85431f92143421f864b0fd61cbc3c088b3210a1192459c55f187213a441e8c230a8603fc1848927182a2f9c21982270c8a3d541be88b30a793f262b0855f187220f46118c1b075e30c42a190851f91426642e88b89f93308c2328309182a034c7ad8227235a3f248ad84bf0f0e468a842cc2318360ebc18c84e9210a2f9c21e864d2426074406280b1029a3054216822706f621cc40690890a1a1fac397853d0c7a424e3cc8c44a11331447ad86430a7942161e890699652075c5bf5061915220d2440c8811241416648f88a90a11414e15782710e45410e2d0859d2027010458f501188720efc906500f807e086a41ec83d078e11927b0c78107453d1e5f3809316dd20f621c855f0ac203fc1858101124e20f45b78bff17ce30047a383c708c2105420c90970e52403c6054f4797ce2dbc600809308723d1c1e3846108321ca49948c0a9e8f30045f38f4700e22c848f884190e52414c6054f5b982a1cc4628483d82020c2418580ff0abe15847ad8f610dd220f48344f6188723d849d783c708c210649cf4f61a1363d8413283c721193d6e0808309061603fc2af856120c241a441e93af1eb64164809483d8612040418584390abe0f1c230841508321ca441e90971e7e3d5480780b918e9403e049870d10813d5605c8c149e7f02e464448419e9240ac12c9042907b20f4184830b0abe31d479f8c14907b191421c8561078e118420c841507fe0f840dc8309061603fc2af84331082340c61c8ca51a3a09a43dd8f5516a647ec0a6816b02de072c95192a91a2e20f41d0849d10061e9c842832d2125210621c8561078e118420a830b01fe13a479f8c31183621045948f55877601c47aa48418ac230c4322854323f605340b781cb188a210424e880d0a713cfe2af830b08720f1c23084190e520c2408080ff01263cfc80a901103ae1c345af91fb049a05ac954900ea0d310e45bf8b91178e02e484483c708c2105420c8b9b0e522f6c108870d20d2425e357821ca1133d6c5e08b7f178e01c458691f108321ca45ed870d212d)))) (q (q (ReplayFast.packedGroup 6 0x22ee45d8526a3470dec0e382caa30f016c012511d87a21192862c5650ccd41868308b4ea13b0b2c84dc85910e541860eb8bc0a0ab02e40e54f3f80c249f2499d21b0a79247636d936a915b10e41e3845c914f19343a04877a63a0a32433c319044e21dc42c82c48a0f1ef43c283190a0d20f621c83c708c11fe620c827e8b73111c3fc45878dc212922c2c0b90c8a1ef4398853d116222e4406887b108a24b40e585b90fc50d0e2af8543107a048420b830b20c222b41a18ccd19ba2ea427487bd0c8606dc311827f1266118c62c8bf3084602e4398853d116222e4406887b108a24b40e587e30b7222cc66843438abe048420b88ad0686161c433830b0ac216122c3c587178e187c68945878c36188c5e643438242105c456830b0abe15842a1834304fe24cc23184230b0e344c6838c7b180a13a405c9287116634822c3c121082e15842af830b10ce22b42c2c54304fe24cc231842310a634746878c89181613a445980b9250e34b21a1c121082e0c2c23188ad0242105c18590610abe15842a18423087610f41a18d1f254634421eec64309d2497a1a1c43d087622b42b083dd06862ffc2ea88b3180d0f761ee87310baa22cc63f43438c8e04841858465082e418421d80d3087a0fac2bf88ad10ce20f42af85610a860d0c04180fd013a124c2c385851e7e02e49348c6f055a11ec88e918704aa3f622c2c4e9211e14f423d88b11a1e229493487030a110d0e32391a3055e0ad43818585068613a42c343438f7a14f445883430b0f22cc45345858162040a1a1c20f0756218c452887b0a0611ec2c385851a1e1f541ab8ca106320d0a456c8670242105c18590610abe15842a186110c4e18ac8d6827f08c6349c68e8d0f1a6e302c45683eb0c8613a423d8f3f0a7a22c44528503213a1412433c121082e0c2c830883d0abe15842a1909b0c22189c8d6827f08ca118c1d583eb10ce41548628cb717ba33746948319123943161d584170c8e43146668c931752333c62c84e9081a1d5c0968731017214f4458883110c6070c1a38083041e0aba862c3ab082e0f448628ca119524ca62f18b38a18b0c648628bc1161a178c5e650c5923a075c5ab491d881a1d5c096834110d22194407891d03861f3c84ec0830e060ad2433c0d308ca30345f98beb0e620f3460084e916de104c5ff8c0508f60eac5f883190eae04b41a0886711520f4484e814521894c2639887e0a137048420b830b20c220f42af85610a8609fc49984630846426c68f8d1119ba4a8e6458c0d09d202e494388b31a5d4a1e3228157093a4a1c0e5509b882e118c211846520c24a8c45988a721362fcc5ff8beb180e127427486430e621e14530ca610a6d426e45383d10c8e2cb45a18b5909d21cc405c8157213614f2951c8b32546075c5e085dd17a54a8e5ff85dd180d49fe9278340a4bf1f8445a853ca41b0fc415851e98ae616728b1c3eb0561427623c909d0e06140a84ec4792246141404182b2a0d3020c0e15061887e118a82ac121061642227adc479023a167a530c8b50fc5229e68f8ccd1a0631d468b8c01085e190c398849d0f0a02e43f188b50a7d048609084150abe229c31385610cc617f41e6846107d21ddc1b191230b3924ce21e846301fe249a453c121082a09fc2af88a70c561ca449991ad079a119423080ff020210fc0698a611eb6313c5ed909d18153d6e2b0855f107a048420a827f114e18ac49991ad079a119407f810108c21ca421f8a6101a60fa42f985f520aa06cc8b1813910024e941b187750f4e1bc436b86d90b8e3d6c8309068a0ab47a482a870d186231042f18b28a3d331ec63785e31659458e2b0855f0242150c41e841504fe229c3158933235a0f3423280ff020211843dc877509221d543db8729087e2984069861123f605747ad870d08221f3c48f88a909d241542818c7b08f631ba7adc0d3184630c460a8c411eb611ec113916294c3298469b51ad887a49fc07f8462a1231c345ed4933882a0f342af827f18ea1584681883d199a119423080ff087a10fc60080d31a3e089c05c87311ebe41e43c384bd2121229e2af85611166229c4995089879a1192453c121082a09fc4539089189e0f34232846101fe040421e843f181634dc0698bdb213b3cfc4568093202d4226459855f0ac2048420a827f114e1ca41e6846508c203fc080843d087e034c5309061188241a663d870d20a94186830870d186217546225061a0aa31fc2ea8c6ea0ab1cc484e905501723d1a530cc0d18a2322c5ee80b924bd22b63988c88914f10542f7c7710fa911662b6887a825721f44974121907a157c2b081210c5610643ea92690d621c9c344868b0cfe1bdc2f7812b04fe11646638cdd18b21cc43b78ccf092211ec45984a519a212748e044598ac2157c090862b08321f5493486b10e4e1a2434585ef08b234443b78d29116617546974459824218ac20c87d524d21ac42af87270d121a2c2f7883d0d0e19fc45388b30f4a1584252827f02561bdc38185430de21edc1e888ad0f0a1162456cc451a1632ac69088ad17a5116653084591a0e175c5a74a6198f630546298c6f172222b60498a60914f048420c862b10a71dbc3ea4507a6121f8a22cc731093a47a21eec73118dd09fe184827d8876118a135c43b05d104ae3aa8ccd194a30e468f8319075e04ac430886d07ba) (ReplayFast.packedGroup 6 0x1fac60d83351d7e313c61587f318a10cd660883351c0130462288c2a91ef23dca31828713d60f941fb82b50c1a06f42fd8609037e4a8401f86af0a52097c608945b0b4a092472a8ddf1cda14042c88c329823092472848f784be0c0c36980e9050e0f941fb82b5037a06fc489875b11ee4a8484b9229078612bc6dd8ea113d3140493648f78da61d6c1f283f7056a180c3048e2f226221247018e470b9616d40ca83c9164d23be1f98609109251f2181c9eb001e00441f283f7056a183430183ed0bf60fcc30488e118220b94a3c825504c6097c47b83031c823c444778eb491ef0fcc3048d7f1b2e361c477c6af0db22124a3f43038bf618344f586030c1223841fb83ed18220b94a3c825504c6097ca3d852905d2009c007801107ca0ad414380e911de27a4181850128ca415c7614303850e180c3048ac706063a84761885f921e21242e5927086070a1c0dd8be516f220a447b885f060527a671e8ecb007e140461e8df091df23bc765869f1052140425a88f591ea4a6c96c48ef8d9211ac14386f50db230d47178ea10d5e1a7c41485010d2223bc4f487450ff930d636c83f30c1244c44248c350d5e51fe348947da8b61d4a61ac603093618242e88e331c06391c28085bb186951ee007801107e618240218e3d28f638baa3cc3f707da304417285fb0c06183430488e113d6003c00883f328f211e4a3b825704a6358c6a9947b8db21ab442486910f5a1d4aa3ccd39050e0f941fb82b507da30441748d6b0c1a17ec0df81bb0a52355c414850111ee2de45f2885f019a0c0e15d80d703b60c0aa3bcd5700863522a39c39326593046608947328eb3524a31826304721b6471e54739822518c12a825704721b646b15471a8ce040a9a5c04b03124d2aa37c0d51b9930464f583e507ee0ad430681bd0bf606fc950803f0a5230447698d9f1bee14041438c3d83822de2608c5fb0c1a06fc0de92a10a520f941fb82b5182234e41248d8104721b641318d96982306fc0dd828728de14046088c3d01aa51aa61ecc110c060fb411c86e30fde1cc461e546f9aae092472a82390db251b61318ecaa1d30824874546ba8d60b0415e8e68a8d7183430185fb0c1236cc15f8dcca8cf06fc0dd80d493db03546db49eb87ca0fdc15a860d037a17ec0df89ed1d1a3614a338e2b13d6149c2948471004a082472686850cfa09143538e8893d738ac14481bd037e27ac2808e7d08e200941048e4d28d3090c6a7546787ca0fdc15a945d837a06fca3349eda8ba0f941fb82b5037a06fc4f68285050e35fca33c21f040e19ec01249ed87ca0fdc15a81bd037e27dc4fc802493d706f40df89eb13da0092a32d46509fe13ec6c554659b2614047635463a8c608fc12a8d4aa8c738a41248d48a8c327dc012545d837a06fc6cd945d004a081c71f828307ca0fdc15a89f6a8bb0f941fb82b528ba3994a30823f1c7d518633d821ea8bb06f40df8209004a19eca2e945f043e38faa2fc2551acd5176a2e828513f1517633d945d050e27e2a2ec21f1afd1df6317841d0ef905662d88159268951160fe9444a8b70d5c10e539b8f8a1bf4307413f827e4e6aa2cc1f503f62a3aa2bc17302ee0092a2ac63b0f7a06dc30c887aa8a715cc2cf545186be088a3bdc6150a111dae3b5877b0d210bd613480b705e905e6221865102f20742a27c4e709be1b5c939544d8886059c0e6544b8ca205a40e754498ca205a40e842f585ea0f5621a873124390a56221817503990a3e14a83d5051d511ea228ab79542077455b544583e6079c5b35443934e07cc4a154418df213c29f1c62120b24f8a927cf95226a09448764347a49e0d1a111c6b90445500622482eb8f32193c3f542e785d60fac1734121824250045ff543f8ade233aa1ec16d036150ee32584490fd90b2605c8731059150e621f942aa0c318ac9344121a0c22ffca1c8bc103b2199c0908aeea4331cc490c87e2a87334340ee8bc0a86f1b8c11b54358eae0d02a19c43b061d50c63148564a7a3106431593d10fa950be20c91f0a85b1064934520f8c8e10dc3c2920ea85710541e58460a853016c11a542790ca0cfaa12c43f08c1508e32792c488bb10ec184845ca8431ad410f50998592426429e540988765022a0fc40f1f921d5c41c892327c550760808666a8370e4c02f927ca8331054230520f82ae1f8c90781ca909708bc425828ca82f0f34230541580be08d2a09c6b5043950463cd87eaa81f089c161432f865e070aa06c62711652146428880f0385502e10e86b90d6a1f62a04c30924854f8e38686210f9d1f5e31087d6a6271d5c9f1450989d21422403c231262519ce4038672a80f10ac3ef5405876e4b6aa01c40d0eae1f2a830cbff20c250069fb8ce2a7ff126c2e353fd8abe18a433053fb813a026401253f98bfe149a9fbc1db17814fd629193f38d6612029f8d2350f954fbe40a8072a7db115c91287cca7d7107c31587d4a7d34c143ef450389d2140a9f3c13d0b414f963258662a7c7103493f87ca907f21c441f53e18dbe08da9efc05b05d14f762bb811aa7b7090c8a553d992321f2a9eac3d108b941563229054a7a310fc32584610f521faa9dfc43f082e4ebe1e8846084fb105c182827ca73f15cc2e4536b844e0df2830d06126d607645e0536b87a211941858aeea5470d0c33352878c5622ca8d6c4e90a79)) (q (ReplayFast.packedGroup 6 0x4f2c6f84bcb8492097c73088491d5928a63698738929f1b4c10986f70c060fb4514941a929b253c2e9894c94531b4c10986f707ca0fdc15786b5037e06f495085fb07e618240dd87ab0f4e1674514822106ca39f439c81b10f321e6c0c24a298da6081c008935a80a70cd461e82130dee0f941fb82af0d6a3b1c0df81bd2542081c2fd86091aae358c36992971ab628a40128691007e08546a0859f0b1a014c6a5805728da356c30186091ae6171c5e540539ab6180c304875b12261e5469e8d730b8e014c5e5c5b102b2329c0928bca94534a5c36981bf037a4a846ab86b507ca0fb42fd8609002251f46a5875b04420f0c6a9947b0f4e35dc22f859d1ade11442c58a28a8f7356c301860928f551f66ad86030c1251b4a3dcd7328f3171c2d88a6ea8db1eac9b0c2471aa53b1e0df81bd254212bc44b84d11ab612c46ab44d1899212f476144b39ab612cc6ab44c38986132c2688ec68987357c2618d56987b30f4269936126e60cd29b0cc3d037a06fc9509361098e355aa32c0f701d2364a070c0e101d235eaa2fcd5b1ad614b46af541b8fd61ce261ec335037a06fc61e93611aae4a849b9c2571a914d861318334a6af010498f4c3d987a0cd2963c04f093d30f61318c3c9cfb06f401f8142987b098434c8d391aa600cc12b824b1a92352c61e8889266a35049e58d6e987b21246b986c107392d4637b92e8866b0cd47448b511cf209946a74b5184260cd47448b51187a06ec09081bd037e30dc01283351d12081c1048e2b048a393261bc47108e6138a5a8c3351d12180c3048c371c9a212474c92c71c0e172c5a884af097624247404b518b6a353c5a881bd037e097471592a1007e39f46f1935924ba4dca963c1bd0c0618240dd8e018726061448785c6987f06f42fd860902864d840a04c3d895e131c2668e7d1d0a1e263598788986f09446a74c35909230662e5927297cb19fc3934b518d321a6c73e80431c5527ae10a82ae8f13145c24a43359b0a06fc0de83350f1227ac0124b278b1605624f5c4731d02353c02784711cfa12c401989eb158e39e40d28b24958f11cc74084711cfa180c2fd86090f5a1eac74a859d1d32171c2c585b114bd1e263c48d4e91ef27640ed8a2e8f13081c7158209048639323bcc1bd037e1e2219ac2130d5236141fb83e507da00440078027066a39f46a784c9158e1de4593867f0da61b6436b86d50e4e39341728e811d320abc02688f7250a00fc4508de3103606740394b279a9e39f426486a90de21364740804f13d60684592c0e700e527ae26488151026499c96b934d250a3a543d38e988ef31aa430183ed13d61bc426c855d1d02495459286f70e721de43484b259b6e14d47484ac7866a39f46c28e8525aa13f456348f98d4623e2563ce850c0617ec74e865f13db195c68d433584260fdc1f28043055e0cd24f5c3f707da06fc0dd86d30db21b5c74882e51d0214d44f648f7837e06ec06b80d9019636da19ac3350d52122426d84d71d0a3a0429693571d210cd66a780410bf6182419a851724ca211e394876f0b410cd674284cf0d41084e1fb83e5056a27ac1098e8d1b0a0cd473e8d4f0082378c0ce80431c560a24301860904ba096412188471d1239e4726884922621b6474c85cb1c0e1d6c2da8b7d164e30fc09683c11831211e6a780431c5601042fd86090b42097412c8e890f5a39e219ac2131b0a3a344f580270c1a17ec30484790d3e14042948335051238ac01f8d4f1bc6167c264819d26b216345a888951786340440d808900e6013c026804b1d0239347039271094205bc3ad43358bf6183423c852904263614746850113d60f941fb82b5066a00fc6f1847918790cd62fd860d08f214a41098d851d1a27ac01383e507ee0ad47158d4f008a0cd46a78e2b04b239e219ac5010d3e0cd40c381a71c0e132402580e711fe4b6219ac50103762c941218e4d28360654703421384260cd46b346a18376048219ac21307ca0fdc15a833504c63c3219ac2551c7e1abc124825f043a399475886d907861d6a181d45f1c7d084e1f283f7056a27ac47b8d39050e1a84109850128ee355c0208be509e617ec3049265066a1682109c8f7060627ac1f283f7056a34e435088971ab60a1c01381bf03762b1ca3b8d57008235041098847103e037469e8e010199037603a80dd01292b1e30685fb08f212c42948c2e8d4327ac47b8d390d4218342fd8c3508f214042948ac6986b51dc6ab84db17cb095c6b14ac791ee0f941fb82b51a721a841438be51a7a03740818ac697cb06ec5f28b79037e03342b081dd186d1a8614383e507ee0ad430685fb0a4e357c27f80f11869084e35082870426094c12b833b1aa6358c3d68d6e9c03083c081946705c2518a61ec5fb0c12167c2c68c3291ef23dc18182631b2e1b4c6cb83e507ee0ad4124825504be36046bf8d870eb61abc1e1821c93d3519c17082491b0123de18189eb07ca0fdc15a88f7187a38044f482631b8a519c170929b849239824f4c26313d23b2c021926d84aa38f24f4c0e9096a27a2700ce0104c63b8a76fc50109964b62700c2870c1a17ec36e928d09aa14a4a368501187130f647b8c3d09fe098c77e4c3d8c1a17ec29380e9050e0f941fb82b5186b042c56348f784aa23da608c4bd099e3b7a19ac4f324ca0f9430183ed0f5a1ddc3d392c708be) (q (ReplayFast.packedGroup 6 0x30f415c80e10426097c270481f92263952270c4e1103e180c1f6852d0a5e27b437b86d30f56506a4f6c60d07ee180c1f685fb0c1206fc0dd82e528dd207e0df81bd0f1b4a84335c4df245113860278029049239443c6881500e619ac447881f09c119ae0c381bf037a4a8475081bb25b211fc335857f258e39f42d48de502fa0624705478d903a138606e8dbb122614b475a411f80520cd40298213187a0ae407086a90c1a06f42fd81bf04f60a0c08f88151026499c96b84e10f1a4a842918821037e06f4950945d007e1ffc2968ea51d8637aca2d8f291ddd1ffe76984b91d6a3ca4a2d8f2c8f1b183430185fb0c1238dc717804f28c644c44248e03074e391a270c25f0669131623883e50bf64a6c974411f866a014c61e82b901c2047c027804d0096396470991312151047e19a82830052014ca328c3d05720384039824904be047c72c8e351d4a44c49eb8e13031237aa08fc46b066a097c1248283037a06fc296852f023e4a847148e4128ea0b846d8411f866a0a0c13d8c3d00a60ae407082130c1a17ec29188211da6047c25cce411d6a4f5c6fb411f8052047c5e34123a262387a08fc085024e047c23f888b14a21fea070c60d037a17ec0df81bb1b2e358c77e8ee30052519425c846b009e13143c682831c7a081c950852309c23b2c5df8a3f14820214012803f1be2048c40a80730492097c0c381891cc203847564123a4ce1ffc091847e8f1b365c6b18efd1dc65194262804f097200a430681bd0bf606fc12a8e3d040e4a8429184e11d962efc6178a41004a00fc10a8df1193e049409680730f1a11fa262c1bd037e13f4a338eca857330f419a81bd037e27b46b19467066a30f402989ed1dfa358ca3281bf037a11cc5e58209004a009c3728ecb098a095471e803f1be2373c70b82b91b51373e48787789b53012c087818900e6204c1a593b09b271d8c3a94c73841251aa4f6cbcb00a6180c3048dcf13da243c42485cb289e23f24f6c33500a631cc30685fb1b9e148c1f2860307da117c32f8d9304be3aa47508ebf09fa27b26c9c5fb0c06197c6c98d871b52114432b8cf898e7183402985fb1b9e148c19a8d391abe355c27e8d5307ca0fb46bb845f08a233aa5e5d3b71a96014c6af8d3917961b5c1098473066a18341fb81bd07da17ec30481bf048e518c6a9820725424f5c2918d571a82167c27e858d28d60b946b582bf18e551ae35483f30c121bdc34887ad0f561d4a9dbcbcb00a60cd430681bd0bf618240df94650492097ca318d811cba394495093d70a4639542cf8ddf09fa16340858af0a5371d8c3ea4c198dae47925e5cc3d066a4a6c6b14053987a014c6b193b7066a180c304824904be2f2c7308ead0dca243c60c53b7987a014c6b18335037a06fc9db9467a54249b29dbcee31ac63b2c25a8f3589c61a823bcc25f1d590386a398e1680a7014c19a821307ee0f9435480e1055e3cd469c8779276e356c6b586c9037e06f49508d5700660fdc1f283ed0a6a34f4a3382e50eb60db4a358d7302ba1eac3d08d451aee117c6a985b308a233d2a35c6f1095e16c446a8d6f0f5a4f2c6a986931a811de66b581bf037a4a841fb83ed0db21b5c36a87791a960b9401f82bf1a8235cc6ad8d570c0617ec30485c70b3e16342d88c789e6b0cd479a805328e21b6436b946aa8e30cd479a83f700a60fb417482130d524edc11c946b849239a472c85351b653cd61f283f701c20abc02983ed1e6a12bc91482e528cd3cd682b81bf037a0f941fb80e1055e4a84a358053066a0fb4a3382e50db251c479a804f0096384c91b90a984be3a9279ad0a910264b5c79a8ed31d861b249a2874b1db205747074f35a152204c96b881524ce4d34777934d268a3cb479a86c902ba1d2c71054718db21d6c0de860307da0fcc30481bb0f5a1e9c9e583a30b8e06cc0be546b805200bc6c550a981e642a2477cd8b1b1e36946be804f108f16340ac40e184260cd442388ef01e6014c109884711de51f407083f707da51aca3d82e8a8d7014c19a947128ce51aa070c55d28da0382a41c2f31595038619a80e107ee0fb4174946b95a64aa4a35547d84260f942fd872928fa1f52a40cc6517d6076c5c8547d84261ca442388ef00a60cd41fb83ed28fa519c1728ca70f5a51fe12a825f1c5d51f608186030bf6198c2b3547b8376415c2688120908f1aa42fd86090a2e136c8098847092123be0298d6b07ee0fb447782e528ce34f429a92971ab523be19a805304261aa447787290e4a19fc1fb83ed28f60ba411c547b8de251b62ae925491df355c6b586a907ee0fb42fd860911de329c6a582e5057e51b4a2d93d71ade35042d2859118f551b66538d4b057e354c1f283ed1aee117c2288c64a8a30f941f9909728ba00fc1b24ca787ca0fcc36c909728ba1d6c3b8803f07860d92477c3e50bf635241298d530f5a1f52029c2130dee014c65388eea6b700b40148d7e9d8f504439c4ca78d521c9436983e50c060fb42fd87390faa1e9c3f548ef8426014c61e833511de358a4a7c03f28a123be37b824904aa097c7308e3d1d5a082436f86b528ba23bc483c0110d21014e61e833507ee06f41f281bf055e4a847638053129e365c765802901d2092412f8bcb1cc23ab478c86df12261d6c91b8dc506da385c02481950b6a01cc40a881324ce0d2c99a89071e2a) (ReplayFast.packedGroup 6 0x6740278027095e20549338f2918e23c8a55ccc3527961a842578ab91e1a013478084d91dce359c0278c351bea06740188ecf0b1a31c63d38159031d30d60268f010d422ae47868d6709b23b9c0188ecf0d5e12bc1f283f31e464d3444592d7250a3c9c61a82210f560d9261ac6a1009a3c0426c8ee71ace12bc0188ecf1e464d3444592d7250a3c9c448928f0b1618242fd859d27ae39f47588187049a17a473285b318692ae655c8d66986b057470d4ab98dd230d4773847306062ae261ac0310dd21a8424d84e298231ae49e040318d42013478084db1e1a359c0188d9b18e204041318e8c8063013478086a109aa3b9c6b3804f09b63c3436184af037a180c2fd8609037e304471f92a100861aec61a8df51572099402d805f1d62372470d85c9278216cc0188f230b42163c52d4c35982238fc35d8043009a3c043508d6709b63c34132822106aa3ac2608c04d1e021a846b384db18e51a8661a86a11992372402e8c1099931a8461a8cc91c3601846084cc99ace35ec0a68c35016201946648ecf18322ae26bdc6a1186a018c608cc111dcd33260dd81210992359a64fd2551b9130d661a8f0d0376359c269812098e300f428c92f8987b0fdc1f281bf014e02ac01d82b0986b013478092971dce06ec0908c11897a359a5e5c2ed061d2aee79187a71e4d0c0e0de81bf0412018c012404d809a37241818c10812f025c71f4303957638fc6b380978486097412c8e651e1a30bc758404d957638fc0268d9b037e06ec1818e8d01f6025c02e80cb05a630d4732409786063a340268d9b01f606ec04b82d901a1025e04b8ee686070c0c55dcd67157639940268d9b0a862f2c15082491d192aee55d805b00c630446e44bcb807618342fd81bf015a4e342904abb809a366c01d8207037a06fc01284731dce2aec2978dc8957701346cd81bf007606f4103802508e63b9c48980978a5a3c7a026c083157637245e5804d18e23992026cd67009a089461e802901d62aec6e4824d15723ac49eb8df5012e017402c8ee71c360624039881325ae0e9c3d58f26812f30f49eb8df50d5e359c01480eb037a06fc9508ecf09fa07040cc8073102a499c40e8f29012e3c8c13d945a987b359c71f8c3d18e709747864c7180b6084c528c2d314a130f655d8dc9010630f4732912b00b6014a61ece3f186b090c6b34bcb899e359a55dcd6701062aec5e5805300c63042617d1310db2180c304806318692f2e55d8bcb05aa27a4608c52f1dcd2f2e2988f1e977f4f0411083550b412aee732824d1572090c7588e3f27ae1abc6fa80290a6214bc78f8ee70dba1bc48f284af1d9e3cac0ce84fd0b1a195c9b84ab99cca09447864ab380120352528c1bf0376016c06a4a418c4a104c3e64a3f9d3a092473a49ed9d22092473444bf9d1212fc74049e980c64e2242fc6030c122086031885e903f390412e8f10850706ec1418821103d276e1248db31cd214c472e48219d0a197474e481f955207d40ed8aba850706ec141478d8f1a39341318e608f1b09241288e8889c331c467282f71c9a089c664447f84be394215ec0530012353c15e8d3d00b613841f283f708fe0ad49d2946288ff138402982bd1a7a017402d80591a96353c1fb83ed048e354c3358d6b05ca0afc3d5847e8cd7005c00c86d328d5138602982bd1a7a016c6a58d4f0496358a262c4bb1ab511fe6a28d4b1ab6180c1f683f30c1235cc1d485d10b760de462b42bd80a611fc6ad80611a8a353c0318d4b057a0fb405883f705c602c415c81bb0206071c559447f816234e46a782b900a600241fb83ed020611fc02f8d4b05c60af454d94630496091c0e08d631aa64e5c6a0447f8936180c30481bb1a8a17240e385b315710cd637b86df07da0fcc3548c7325d21e541d142e18f32171a15cc2b91b0a039c6a742b981e603b469c4283a88e2ba208fc6df0dee180c1f68ec681c31b6463640dd931626fc0eb89da80a7014c06e8d5f066a30f415c80e1037a06fc12482551cba1e3403340dd8506037419a8c3d00a60ae40708213098a0b8427e8d8f023e11fa170cec30a5a14bc7698dbd0dee1b4c39e82e104923952262c0dd05060cd402984f3187a0ae407082130c1a0fdc0de83e50c0617ec30481bf25420abc41084c504aa38da262c52d04aa390223fc47f1b1d0a0e06e84f3066a30f402982b901c2084c1fb81bd07ca06fc69c8d5b09fa355c95082af1042131206ec213066a30f402982b901c218340de85fb037e03741418d492542148c27086d30dee081c6ad873d0a5e34f41708d4b14ae51ac9b0428381ba0a0a270c4c51ab50a0e15c8d5b050613162968d6a85070f941fb820f055e34e419a8283042630f402982b901c21aa40de81bf0da6208496a84710de21224a3040dd80a60ae4608833500a630f415c80e1037a06fc06e824904aa36043c68d7e88ff14b46cf411f8a5e27a46bd40dd866a095419a8053187a0ae407082130c1a0fdc1f286030bf6182406e82af1c6e1aa42968e410dee208439292d5098a518a06ec33500a630f415c80e101ba06fc0de92a1049219ac72c40dd80a606fc0de92a1023e00a419a9465187a0ae4070804f09c222644509267103a206c06e809700e6092412f81870a5a207c23f857f024e39f44f6481f9da6207c6de49ed8972377c4898dac89c3014c08f833528ca))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec304859d09ae136c08f945e806b354c0cb814d07ca0fb42fd83f30c1235040d7803507461e9c6b785a106ca163c19c8b34806b053430186090f0e356c2e485b3167d001e1f685fb07e618246a580071a8a00d46a0818d036a354c6d4839f035e09041b88097026251dc2cf858d167906d66a28d41031a352c30183ed07e618243d585cb075235cc1bc85b503562cfa01ac0071a8a352c30183ed07e618240aa8da90f56172c1d48d7306f216d466840079a9600d40038da902ab00fc04b4007837a06ec3d593d7034e35cc6a486cf02aa0db40da8d57187e001c01b800902fa16a43d688d51add06d60de8041078605020aac6030c1206ec93e817f00c2171a01ac3e50bf60fcc3048d41006a04c46d48d490f5a0da46b785a10b1e0cec65441318086025a01acd411aae001c01a87ad1b52025c00487a71aa6352c0de83ed07e606ec1d08d73030a0dcc36785a90d2500d60038d410b1a00d42348d4b04021aa46b786a3266a222c448890100a21eac6b986cf0e8e20b43ac87fd06761f1c3798d7b1a9101461f283f31b520d941519096800f12bc25883871ab5001601881bd037623fc002820f0d6a025c151803f0076516c004802700860874195800700a251dc6b18d411ade1a64263939d0b1a2244413928f120204c44168d450e8e35cc1cb817b030a061c94c405180a237c46cb8f151d9606742c686a3270e4d62028c25109a636046ef8e6d1caa4d340ce8d86800f00c400286b50546087419588ff28b6025c021803f0b46009c004803b041e0bbc30183ed0c12217c5288849122a1fbc2e58051036a001c6e28dad1ba236f42698155269906d670b8e0f1bb2388c2598e20800f001c2da8f191db237f434c935902ab23c40984007836a06ec0038203040a27c44da89d314e6103c0e487bd1095001e0aa8dfd000e36920aac0490b4606ec2618df11bf237a46be84d30d824d342c588d508d201d444a8c0302aa202a261c0071b2e36846c584b389a64d34065c7471011001e0ca804901b201d40038ecb1dae134c2e792b100e5014630186090b96009ca3b8d411a72351469e8d7308d204c42c6810f00ea01442da882314b61fea002c8ff1992207c6b18a511a7a001442f8d45109235cc2da86030c12172c10481bd037e06ec0e38191163a275c0d5802507920104944878709660482002c8ff1992207c6b18d490d36032c5288d3d10be35140318d5b098a1b0c00282bb1b91032e06b84c31a7a016c06544c381ae217c6a28c71054e2d540558039007a146c6a08d571aee357c261818d0cae4742638c0db1a71207e47f8cc910be37d440f8c7100c63b8c02d8e1a98e323fc664885f1bea207c71e802d032a012c301860910923c642e58c7118e6204c03984af097a24247714c73a5ae4a149388ee298e323fc664885f1bea207c06b80cb1c5203640718d971dfa0a9c28d80aa90bf06f430186090376017c0ae8e00903f097466488ff18e2002448a881f18e6217c71a4c738a5a14d40338db101fe032a638c04b04ba332447f8c7118e6376c0ce802b08e2134c104860d037a180c2fd8609037e0c0c0128e3700b61b0c714874b1142206c03980d701b22d546bf4c738d6611c426982090c1a06f430185fb0c1206fc0208303004a38dc02f86c31c0606542d9874b113a4a3c94f93f30932145c2724c7189a63324301860910423cd247fc8ff18e631c46cd4c739aa631cc6b148ff993e083c35a8097054600fc01d8027008608741958d8f047623fca3b8d531a8234e46b1819f1112361e2c6938691ff394402488ff1d5a365c7658df10992069406c8073103622549b784f31cba1ca247fc04909a609946f28d871d42067444480d911fd39761f283f30ee20d926c7cc9f001224545288d8e993f327c6b18d4b049e354a6c7cd8f1cc2397475482651df9398675a82651e2139762988e519b8a09946dd4ca78546329c3944da99b5235246a582411aa52d560df8b549c7f39a41218e409c5f39241218e749b1f357c69e85311ad533266c78cc91ac52026404882c9c37386c40f85351c53371412e8db09c371b7c16a93509beb385c12e8e029b9f0b546b34dc99ab614d46b586df26a135ee1518724993f327c6bd4da99b5209641268e289b5339441218e2e9b373ab412e8e2e98e309946384d8f9b1e39841218e3c9b1f094412e8e289af73ab41288e509acf14d46b54cc99a9609146a44c9f84ca09347304c7384b609946a44c719ac6096471e40cb837e06ec16980ca986b14d46dd4b55854e0292156c6b5055a087a55dc3c90eb52ae66d78e130a6a387a1c3c6a9070d1a8632d92bc84271b6c39e409785465082026c6090bf6167c301814d0b92396472a8ddf0b6616340c68b548063359c04b8ee7009e00c4767804d1c7e00dc35084af09c6084c70d8195157201cc12182551cca3a3489580df1b912ae635080970062138c7738ecf095e2054409926725ae4d349428aba84271a8404b803109c6013471f824304b239948988eb0812f025c026c0311d9e1a84257804d1e022ae40048027007600fc1098d671bea30d477384d91e1a06744448c71112a206c12880731cca01249c482d31b9131c655c8d67001200ec6cd80d701b2327a61acab91ace013c01f8df50076366c01386a1095e06745928ab90d42126c01884e31d9e00fc6fa858d1ace) (ReplayFast.packedGroup 6 0x12fc7408db71bc6361470380750a6a00ac0c48e9100e61bdc40a881d0faa4dfc04a4037806e3a2412e8e2a806f098c9364035800e0af46a78d63004e4dca016c02d04ca098c73c402d8ef23a22003c6a9000e081c0138053003200d436a9367000e009c15e8037005a3a4412f8eb4805b001c01382bd006e014c016806300a2016c29a804c80a342a4740404d9b76097c6db40378f5600d60268007004e014c00486a904420af401a8e9904be092475d8e710cd61b641e18036809b001c01382bd00a6017c0308059005a19ac4f6804d0a6a3a041248e58809b36dc1248db2806b001c01382bd00a600d4703825f0492382c702866b00c6016c55c4035806a0fcc1f686d90752180c36987ef000e1aa401380530012088415e86d9005a0d5c9eb86d313da0fdc1f682e50dae17ec30486ed079a16849f98a3f09a21f742704035800e009c0298009274a1aa41108019057a081c30183ed0bf60fcc30485cb006a4f5c33583570fd616843a986910e3231b49e283c3079e0f3401b89ed147e1f74028805d009a09241bc8e810b763352028c2bd0572014c30185fb00ca136432f810713b60a0a01bc3f707da016c1748236806b1aa4003802700a600241108019057a081c1fb83ed07e618241d1802d00b608dc17486f70d221d9c3a9402d805a11fc726402d8492093473c402780760ab2003c0070db2009c6a78d4904a6354c89882531aa6351430186090f5a1eac2e58d6f1ae616d46bb86030bf631b401a802d1abd00d625784d909b6356c6ab8055074e00dc05d4027800e1b6430686030bf618240138e2b28fe44c4701804b0f5a1eac2e58e431c8e06542da8c6d095e00d426c84db1c6e2c9c71940359c92180c2fd8067005b197c32b8d2a804f096412a8e79005a009c1fb83ed169a4f7c424402787da180c01687ed1d3a3a448988e0703fe1b6410486a907e6182474c8c2f0f5a1b1c3ee8e810ba23a543a9846b0b761d1c3528026805b1b641048ac728d5009e60e8a770de61a42003d4631c9a51a471540058062001401680511b521eb4003802d00a236a41f68603006a009c39787ef1c5e196c2fd8603012e0f4433181a116b9025e2fd83e50faa38bc3018663257901461f68035004e1cbc01686a907ee0f942fd8097054600fc01d8131043a032c02883cd062a0c343ea82ed0e5203fc96a40cb8d520a8c10e80cb0cfe1dc439240cb8d520a8c10e8097001204c401d83f707da31b43b8872925aa1574a368bca806b00b43d58da90f4e025c01f8050804f180c1f680270dee1b4ca0d4027805a001c3548e691c7e3cc4121824d012e0a8c0988eb50972009c10e8ed328b60cac2648f2d01961ffa016c0070c1a17ec070802d036a00d408f847300c6135c26c8303185e3ad412c8e410076148c6534035836a00b400387810f561e9c01a809705460024a28411f805a06d477580e10392183452885fb0c0618246e684af000e047c9ad8e4102aa09640ca81231d6906d636c891505aa006402f8335046d05560248d9f1e6203649729344823f1aa436c80e1095e294430686030bf6182404b82a3007e04c4004821d26861d6c1e18dcd1dd63cc46fb8ed31d6a01240d28846805b00b435486d901c212bc5288007037a180c1f683f30c1206ec08f8097054600fc01d81310012009c10e875b194e0f0c27992d528a213643d385c7074605f40c388ef02aa36ec6ea8dc11b7a36b436385b10d25055602480d90a6a01cc6f58ec3102a1634884411f8db22944003811f0f5605540318e390f0d055630686030bf618240da411f81c2294430686030bf6182408f8db102aa36c426c853100cd047e30186d901c2294400386090376096408f847300c61e1c26c92730606172c0b794731b7614c4754411f800e096452882032262047a101c6090c06171c003825907da1cbc3f7802d14a2047c1018ef31c263bdc2da81950fba33541e48b5a8407001c52880e1095e096408f87ad005a14d46ea8dd71b5e37443ee87470f1d07260df82a70392040426f803d0a3e02b20e4c2a716aa02ac01e851b09bd00b636c8a51000e0db43c3875b046e002416a8097005a00d40e48dd50a6a3bca0e4c0070db20db411b82d50eb6002404b802d006a180c304878714a218342fd87ab036b047c12c8db102ab14d471b411f9b7614d475240359c823cc412c87ab1d6900b6528860d0c060db43c386d9046e0b543ad8009012e017c02380e1095e001c35483ed0bf618243c087ef006a37347208e1f1dd60654942802d1142206c03980d701b22d546cf40358db20db43ad805f008e00643c380350fba1e0c71286c70f020dd477b846b074e226461a86d904120fcc30487ad0ea6392479c869103fe1a9437988de806b180c30485c9006a16d469740359b5e14d47094007800e294436c8d3d006a047c1b687870eb6356c3358d66823f00d43d58d73000e1eb46b787470c0635dc8988d450c12172c07084af14a2047c031866b1ab635ac3ee878e806b001c0708a511a7a180c30480351a8a017c0ae93431ad6047c2e384d90a62357a08fcd3d0db249cc9a18d6b0a6a356a01ac0070db2294469e803506da055201ac0070db2294469e8035023e05563c382371b9e356a08fc1551a9205346a981bd07ca0fb41f983a30f4e35bc1b18337023e05240208d570b1632a208fc00701c2)) (q (ReplayFast.packedGroup 6 0x1dbc3e84b4980722d249e645778aee15d41944deb87fa0b7616e8dea9ccb10c43c293070689376ea2681671bb60ea2730c23105c53976357822087b30b3487c42cb8e5e4ab2163c2cb07b20b1a72cc7a102de1ccc4f485cc9cab1abc1594e518eaa1eca726c12d286939263b98765108d391e3e4833e936b1b644da4e438ee61ee2720c625025a4c4a71fc573193938f60af83289c73412499091149c6f09748d74cbd80864e4a648ce3719220edc65e4e37875e0ecc64c4e358ee61a42719c03b275938be23b84710b391d8601d803906c11d7620e94168cdb1d84336875c908f1cd44234e298e060a3a712c0090285388e1b2803f06c5029600f80110149388634186db13b6009270fc24f1f55386e6b887c91ad1385e3868d1a9c2714bc84646b18d621c92707c20b04120b9241fc83f06f5382e98e82929c0f1ad43924e058f0a1f8a3b3c31f0eea1d9c3fd4e038f8a4b9a700c67f0e4905d60ba8171004937f66fb805f05c523fe3e188fe9bf30bf46254df785d20b8c6fac6df0eb537c600480ce9bd701f49e14445888a50426f4c3610d720d926f2c443074127b61b186b514ed19ce3219218845b27b41fe422b845a08ac3394de384d20a2a6efc62d0a41376e6cb83a29bb33e747c3825b1f45375e30385f90b3d37562bd85c89b93372487d93db1f6937266e4825104ba438a6e8c64324bd23a643588e8900f05ac4034dcfa2c6117a6e6cfbd22a6090c8814dc99f1209147cd4dc5887a11826e0c6df0e7536f6328817703a936ee12f82630492455a6dbc2471f3d1d4e2bc87930ece1d4a6d9d00104ae3e626d8c06b076a3f0a6d7c31f073d36b60e880592425369648b8925068936866cf8d5504c235926cfcd511cf609947454d9b9cf6393c1268d509adf35bc7d54d978dc6016c11c4d4b9a9641222bec57d0c1d363e3e48fca9b170d341fe4d6b886a35aa6c3d15f1f5609648784d6b8e62190c6b592170fc536162be939a866b42749b54217842e0cd26c0d3e1286e495a59ec653167935fe3cd847e9afb162c8cf4d7b888e489a6b5c7311ad535de31084ff0f9935cea1b9129046a017c2e64d6f9f3209148004d6b816e0b2a6abc31f193e20ac3e18d5687b70b0c1ed837a964f194c2258b269a83350466c4d67880e1f2a6afc41d0bdd355e18f882b08821f143fd4d538eee04f41b34d4f8db61e926a5c0d91f9d3526917814a9a8b0fac15b4d41844e321a099c643261104be0998001025d34f62fa86050a5129461068a509a7305341d14cd58be64fe2653c7c504e20ff264fc41b042e1dd41b14c7382ca4192638c15f27b930fe48c87cc986b06f41909226958f03245634c2f842a04e41b34c1d844e453a416c7d7110220b2601c20f06c12f2e10a92fa96b7484c03b88ee96ab017c11c4b4b8ca61d0259ec3fd242601f44774713a4c61c4a416c6210e1a20b259ac75b05d92c9e471805b265d0e3e33a838e960f089c1d99144958f031c0124ab983a248c40c0475386461d4a51fca3f0e492026404931494ef0d8c1b28a73807e087a52dca7d14f21a42528c321004928fe35886a90f69207e3168485103e16724f8c2e5136a0ba24f6c4eb09da09e24edc27305d9275e01e84e693a700ec9d249b580b61d6a484c0510d22007c06748ff86460ff23cfc79f06d123c602f88e291df07449098059019d230600d818090bf11fc10980ae86930d241fe47ef8ca6112c3f748478e6e1a42416c08d0a131524284482784e21c02411c03b2715207e3028520901704f42d147ff8f021ed23fdc6910f1a08cc1d0479f87e20ada3cac34d056d1e3e15982b704da0c4a3c6c7950f3e1a423c4c84f0521072626981c8806f132401b477b898e4d52259c43d09651de635f936281c3077c070472188324eba379c5470ef50bd632182f48d8f07f4a2c46a78d5a1a9a352c0ff27090e2608b83888987191c261434588620d121d3c41d074d1a6e02d935c8d271ae4a2d466b8c3a500a2e8c4192849173e264934c8b871b742e145bb8c564f921c8c0390721166e21e8926869f06ec4604113869e044a0dac6b70369147e021938c8a3b1064830451380c62422270c04325390b7e21f92c505be1faa268c43d289113163268662898710dc3ef43458c7e0d1225fc64b088a1faa25cc7770b4112ce185846288ff194c22587ea88a313a430d85f087af1ddc9f343a982ce110c1cf43a78ee21f4a1c3c419070710f49d74381a42604821b8c2e505d201dc8c34335883648341b14303808216649f942ad8e42119a153c79726190a0e2259232840b144c28e860e84070e0c1eb838083ff00e496f93cc8227044c3a641c98d320e749a641b58082166a0aacf51047e3d3a091d05f20e2090c7a9411f8dba1ce2070c1d703c62aa2065c009251902ee24284e6812f016406a405581421c8a029c451146d014600c92f0809b07d40f48b02808f07745834037833a2d2a01ac4d50f1100b626a80078a2e448a002c031000a001c01a878d006e009c0298063000e00d401b86b5004e014c004821f04f600b4110835706aa1e3402d805f008e0ae402682631be2365c70b8dc50056062403a8ee30d6a0f942fd85350a5e3c4477e86f70faa1c8c2798517012a134440e93ee809b001c01a878d006e009c029805b0d6a002410f827b005a08841ab835500be011c15c83e50bf6) (q (ReplayFast.packedGroup 6 0x4b5696a84c925bf448412c919ea5ab3f7c7cc8fcf096209047f689e91f554b1e1858dcea57b144c3d087869f23162c7c852a1969215a2712c0151c492d2694e855f0c52421495086630bfe14a45a481b29b9f105c6e7529f88724a7a958c417087e143422f83050e793e167c281a50992467a7c2cfdf1f9e12c40cb8fed120a3e128abc41522ae1182950d157285547a631391e8a53f22cc3d2529d8c524ce432f529b88321f4a94cc00b001242a2740c3191d014a262238653266e07440af8ac69cfb39a473e847ea4ff112492b527d8dae1292154c7150551468e02d92a89ea310dc0e54e2f883e3d42707c42f234531c609b8c70826710d40994c5b8c4e1312259c4170965170e03085c287ef0fdc002870307ca0ad2433c42d10cd0dc670783708a0f10c42834585886e1612591c43118a925a6591899b03de25a2591c1dd03c6258a09fcb7303de2c8a08ac7771c5e04fc9bb81150b452d962158427084a316a58bcb1703de2d9224bc16f092d49c667285d919ed2d9e58c8b6686a308541a84c3f880e30fa6a9c3cf1aa549b6009800901590c8609a83209b6f36dc8aa82491f7d36de12f8db6a2ef3ebc8a3824d22ed498e02f9310a4bf174c670525580c212aa919c6e50d2131f663e85d3190148be0ae85c684ef09dc38046698cd2124a912c7cd123210ac4428456a3cb10743ec517d8e1a41328abc3e907be0d8a885c20722152f2e20d82b117960ad28a5cdc906923a2c6a88da184a2393a6cfcda11b3d038632a80e09b43368412f82631d5d36ee6dd914aa217082c15850eb8d6a1caa872c70300090c862bd83209f8b448c24888010d6e0d9a7c5c6ab0d5e0d8a54cc14d0b912a463568480870b10c49f483848f3f186430a8613178519a6021879e81c319a407086550cd22a440f78a9881c303840ee8a8e81e33d0c7d680f11f851dae20e876b0fb136ee6dd8f8b049609847ce4f8b9b763e8c1238fc49bb3027c012432186424e9a5f1c7ef089624140e84b67939607744d34b1983d207d44cc404d85ee3722023c04d008e013458c81ef16cd01360fd804c808f078c02346b38d6612425f0cbe117c50d4609c804486930d441a44a93952643947c5824504ba3762872ca9304ca093c6ec4f8b9f1609448724a93952643ac12082591bb143ae8ab82431f892a4e88590eb049a3e4a363c6550d8e1d2455081ef15251e7e20d803d00821e7a8a5d17d228a452c1328f9aa2fb45f47da824f1f5945f6128824d22f936be02c805b1b5d2adea228ab703ea07a454c4ac39586479460782fd15992b0e1808ac297c72fa41788be2a43710941be5219885a4daa5f0c2f705f62f82561d48305f62b0a90bcfad033a42e2460c01311814836386841127c5479617c82f11589474600a80090291468e3208157039538d63b28e349cd318bc7345113a21e1f74889514f85e2453a8c3c1bb20c207528a7c2690589442642a886d234543e69908524a15349e40d9509d87762d7273ac5fb1cea0012832c3191da541866a583fc9eab0f3c0d94f3584d244f278cc44b1afe0bac0c04d4b87323cd25a0cd4b21192cae0738ff4851f0a3c7914335937a07c4517428f9e320a3c21f841708c209f423182ef0669080e11382c72136080a1c8c757025a3dda19ac3ab078e0f441e68b4107222cac3348319085a089c23f80af266e1e0439780b1066937c60058df0819b002c00480cc920f304435c89069ea70ca41fe4f518e3a1db43e94f3989c615a273ec7151cf93cd608b87509e333c6479147518ea20ca278fce7922393c6606b92dd051e3c6406b911d1cf20c3a147cd351e3e0a3a702c4310f0a3814982936a9e5b102c7964f318a124c3c744428f851e33e2796c61f1ea93cae11a805f03513c9e0db81b916d90a3e14780d71e320f447934f298c5e1672793c41908c210f496e48dd91ba0d12147c28f1e4733e478fc1f117b138e620383ad0cd637e691292da974f485c1634b8f82ae39925a0cb3703d62e62595cb8f03d62caa1c8cba703d62d02147c0d7051e105c78c838325b90a3e78c8c4b1bf234cc06b92dd17b210f42688089285634ac6578211275e0f841f1911d061e116c7778cd708620ebc18c87851c720a3c494886f1c0a0df41bf872f044a053417683912046403c0d74391872206a278ccb5d03d62f6278ac4311c093c46431833c9e1b486c7444f018ca24cc277ed43308c13bde1088c4a9de74804a0987d29c8f1e840be428f881221344318e47051d3bbe1d482d328993bae20c88529dcf10041a04ee3807e0aba76cc4070f993b5e93f8ece8e9f1b843a74ed384d210244014ecf881a1f3a765c3b106810a36426880306620a32763cd331c2f385c62542ad883e0ab2761c41f25353aee20f83fc9d4318b42948ea10a4d3ad615786f71d631ad43914ead8e9a006e00d8015019d3aa624780449d4b1e649984ea1890a15a2193c32707410cfe18c833e9d3b167c2d0877309293a6622386850d161ce47074e958d0a1a2c39c4e9187620cf2702c63f1c09214e31788529d1b10f49ea4e8989d2152429e4e859a6a1cc464245978b2e05121b7c36f05893a060a98e649cfb39c41534879a84e21e2738c6311ce139ee3b787b29cf302bc16c93369ceb1c0ca164e718e361db43e844678c62119c3ea87150e364e02736c6d70d210e8e1f083a29cd3) (ReplayFast.packedGroup 6 0x1e042068dcf19c60edc77b8d070eae467488891b90b1a1fcc688879b198e109418c834110c221b41be85bf848616fa77bcef703ea2f0277bd0851a19373e3d387ab0dde1abc35486ad072207fc2a88dcf1f963bdc85f8f83214e3fc27c1c7ab0d5e1aa435687a70dde0e440ff8551217e1f247c187a70f561bbc35786a90d5a0e440ff8551066e3f0285fcf85066e44843e4911a9def3bdc853c3af197e1e8467a85d9210a33e27e5c7a70f561ab41db8fa10f4e1eac35486ef0d5e1ab41c881ff0aa20edc7e590238f4e1eac35486ef0d5e1ab41c881ff0aa21f248cd8ff189923f1a7e5d19f236a3e0e2648f829f831ab435486af224244fc264931c9f7f1ab43d587a71f4346742648fa09b9f1e9c3d586ef0d5e1aa4356839103fe15446e78fbf19e23f041d78cbf0f42175467a4fc1899216fa7dfc7a70f561aa435683910dde1abc0ff85511b9e0edc2648fa11f063f1a7d0c7a70f563f2a6e7cdcf19e20edc7ced19d1f0b467c3e4919a9f071f247e74ef7a33a385e2648fca9b9f1d5c8ce85d5076e0ebc67a87a1197d07fe1d38e691c5e39c43e8862b03fe33e45a4cce30bbe33c20ffcb49178232846838c311a060edc09682110126429c0ff902296932d241db8e17195d2d266e78b491b62385e2ef8ca89b9f444488a91050b16196c6924db19dee32ba5a4c211261a3bda2f2c3df07c22414289839e8aa30e4435686af0dde1eac3d38cfb1a1e15442f28d271aa632d45a48cdb0f4234b42ec90851a652d261db8d0f06da36c470b8b489b633e142648787220a090c8aa45e59a1e175469687a119b60ecc2df8e171f0916fe7df858b1f9515560ed8c0a8aa3343c5af85e50bba178c6998d2d23d2349a1c8c6ad0d521abc37787ab0f4e4a6c1c8855515fe343c037855116be36c45a485e50bba178c6998d2d0b7e349a6d8c3bb076a32d49878cda8aa30e443d386a925361eac37786af0aaa36c42a88bdb15fe07cc69988a703b2302a2a8ccdb075e15426d8c3910f4e1aa494d86ef1a1e1eac35786ad0aaa2bfc0378dcf1a5a1e846d88f9d0f0e2d226e7c5d90baa34cc8428d269b634a6c6878aff00de336c1138c8917b6373c62780891f7e3d0c26080ab25423f0a2dfc5bf0c4e16725a4cfbf09623f022aad29b1a1e4a6c9518d330bb217946968b5f09a2302c0ee8bda8aa3455c65a43918d5a1aa435786ef0cee19e43d587a70daa0e442a885550cae162c6d88fa11f0642fc88b90931fe24a7c5a45117a28609648dc4f83a63a3f2c1208fa902ba3e0c0cb81b1169d424e2e987f10ad53e862c584b109923fa498e8fcb04824a047d44db18cae162c6d885e308f612c42648b531fd2385e48281b08caf195c3e48fdb223e09648ce4db19a061c34618841725e1155696385552546385c2ef8db08aab4b1c2bf929d0aaa343462585e325f206c48ab8905195e3e14108931c8aab17842ef85d3169e342c26881208aa30e4435686a90d5e1bbc33b86790f561e9c36a8551258e15549828d07253a2f3469285d90bca34845ab84d103ba30122aad2c72536445c7d08ec7068615527d0d117258e3e843f890930e1a340c68f85d90f32345a88bd2e708c9424e6188c510bb2424a7d0c46506160c2497392d51b63340c3868c308caf4b7c7ef45518cae42147f8855115de07cc5e0456b9a221e6468545519b6242147f881b1120a05747c28d8f263a15cc2ce862d0ad615447d082411f853e1626484bd2332096488b4d8f9f0a4c741208d8f1f9d4c767cc87c91f2d3e167c287c91b0e3f7c28984b11fd93e167ed8fa90962144c7f44db19b6242fc9948f8516b2176498e4f859f0a1f247cb8fcb0482065c7d4815d1f054ca65a78d0b0bb64c768428ff0a6231e6c66350bfa17e01c40358aeea17f2a5c0378b4e9b631e843cc85730b3a189c3168ff10ad6154485f8b4f15de36c466350bf8bca2a5c5b0806f0fe23fe232bcd0715ea01bc32b8b570bba3e1469087c90f423f2c1da8cce8caf2bd468390bf1fe2176469084d10cad42fe85f8b4926094c3e18f937aa60f18142fb859ca60b31043868d129b9f0c146e750c583ce07cc5b74dc59b8a119420b830ea17f4a7c862465783ce30121c8c7ab0d5e1aa42328391060a105c876883d286d155e324939e8aab189c9d0859c87230e443d387ab0d5e455a2a8c55515de154457945558aae155468143918f4e1eac37786af0d521ab4982930f0cae4c149838145217e0eec54b8b4f161a2d5c0378390a17f466c85f80371f8d195e35687a7210a1ab43d386a90d5e1bbc7f886570c5a167430285691bbd195e2b586569fe30a3c57e46579fe2084432b913e9fe330e46188acb0aaa01bc7f8530f8f4e1eac37786af0d521ab49828adb194201bc987908519422b6c65785570ad23fc2987c7a70f561bbc35786a90d5a4c146508ca9261e4ca45a490c4a61f1bbc65085df195d4c362ef8c408caf195c0335305a60a1192984cb531652024c58653058616455c983930d260a4c245a7911b09923e52986d30516714c2698282111651427684e8caea60f06c40ae90eda1da3e547e382411f4943b69838259049a43b2983d10d04864562982c1a103463f1a97ccb5716ba177c5a752b184be096487e529f882e18a49d792b1253d4bc66e28120a5cf18b42ce86051bbe040429452e58c5a167294ec55f2539)))) (q (q (ReplayFast.packedGroup 6 0x2404127875f1aaa0d5c6b8402d840e3e846ac86bb1efa353410088f50dba35b430084730bf21f1430583fb0e9e35d435e84af0086385c6b284cd1ac200b47e58d6910d61bd446987471ae230441278d549f9723d436e8d6d224613cc28f827b005a4d3c6b44fc19a9a3efe1258d509f43131c70b84c91ac9385e10386af1c2d3e7637280631f0b139c9464f83805e4b427bec7c50f8611cc9194f358f821ce276fc59d1d7f162c6834cf799ee1cc463140038e0a000c46f4e6d899a3582719c69909964d4a482c7c50f82241270bc7c50f8611cc7364e1380760a8407d930a9c0f093c7334d8f857e31ba014c0290d2a3b7a6c3c50125b12ede3e287bf176d2fe63e287c1023d2ede1518e06922324446ac84bd1d89244625884c91ab9011e023891116db2db40f081d7176d2db65fc81ed16d92d063ce85c69667034404040579d4e015c7294b259cbe015c77049058dba1d0a47ac7c50f86081c23886bb0d21207634e858b09f611f240cd0df0ab64f1240bc4190fa9205646088ee9027050ca1581488d932bfc3868af28d4f0d5499045ef883a18ac2f745e9887e1faa2e0c64d087a07422cac3571c65156640285b30cde17a43af92f5118d01d620d9227194e1cf202dc05b00ea3fb228ac5c10b0d0d3606b8564825f07040974289895e08160ff8d8e812b361c12682411f3101d626491c680b712c425e8fde806b07fc36a93b50f563f3c1a687ab0daa156486e81950096016c8248029006a01cc07586a7235100d63d5855921ba00d48d385b3032a0d343d391b903fe204c40c92d7251e23d43a585e922be1b2440b91b709b646a44898e1280b71eac01a91a7069a4eec8d48e130f560d3475f8ec10daa01d48af912b00b64e548c08255222901d6121911504921f948c040358f560d3436a84d7006a01d49dd91a901c64aac8464075a0922d040759057235100d63d5834d0f4e156486e819509ae24149a384f3009607fc36a820523524ef401a9057209246d4846802900ea01cc40a881d012a0a249599114840b1b543d387ab03fe0d342ac84d721ba065448293470a862c942408ebf1d82081428a8e170b3108161a681ff09ae1e9c3d5855921ba065448284810daa4d1c59285950c5a3afc7608b33040a385e2e084a4966707fc36a85270b0e4a54275879300a12c9686e8195120a12043169211094924168dc804100860d9c0d790c3222a0cec59948178afe163c2408041218515661a687ab0ab2469c26b89048ab30d343d587a7237207fc0ae915f164a15fc2c790c30082126424084db1c2e46a482480eb09e6013c0d086590736156440b4b258f56013c0ae915f069a2c94466881b03420e6c82493bb1c2f46a4297852d211a46dc02c93831c2d2c963d5815d22be1eac5928e1784924602592c34d0f561b5435391a90a5e42340d085ed0caa19648d484db01fe15a23f2c2a10a3d0e6e0148b24869b1eac7e7834d230203cc1cd4657832a16cc2f4439b8f560d348c0919f0f4e46e47e785cf112a206c01786570492457c3f2804b07351f963f28072869b1eac8cf87a723723f3c2e78895103600bc32b834d2352385c86e8195009601cc07180eb211a4124895915f0486445477bc2a113a5385e1a681ff1b1e4adc26f4d8f8daa1bc26bec42d1e690d360ff86d50de21eac8cf87a723723f3c2e78891251e222c96b86571afa07fc26c91a7069a23d42f4915f0fcb06541cdc15d21b90d367e7804f0b9e225440d889112021a8c75f8ec10daa16a42d990dd02ba457c12191151c2e00fc110821f06560d6c1a682970ebe0ff43a2839b0f4a11243f2844b236e19946c74e179f9e00bc861819d00e6035c70b8315061e425c21d94189c2f3f3c15080e7209123d636892ec9053140401988f51051363e29a908c8caf1eac70b45e583223df22a8c44b03a10e46888858b22090df62dc873c83ff0e44377837d03fe338c1de83b3169e331c5e081f51a1a229c090434183b6301a0ffc7a70f561abc35683910dde1aa40ff855106fa0d0432b911b04b23f5a1a0c37d0f561abc3d386ef0d521ab41c881ff0aa20d0425884c90b163fa48028f971b1e09043d087871f5116be31493e48ad718a4459434189621324357839106820df42b583b30bca333c6a985ae8bcb1e9c3d586ef0d5e1aa4356839103fe15441a0837d0ad60ef43d0879b063e0d8c2f28fed0fe634a46a98b608b5f0ef45a1456b99e2354c5a383b5197e1e842ee8cf486fb3bdc3d387ab0d521ab437786af072207fc2a88f9d06821e04671837d1a0e35f484987f31a1a15ac6889311178210946be87f31a22192c2b7861d080e0d9c08e858b236216bc68186290cc516be0db87bb0e1a13d42808c310386327c417831710da233c2d7837e9afb35f48dc4ef78f4e1eac3568e1720463e8270bcef7233d0df635683410f4e1eac3578d530dde3e0c8ce8e1706f93e0e35683410f4e1eac3578d530d521bbc1c881ff0aa23e147c1902306f93e0e77b837d969e07b45e043418f4e1ab41c8834119360df45cd81f5210a32ba77bc4c91f9d373e316852886fb0d041c88c9b0f4e1eac37786af0d521ab40ff855119520df46e7858b1f09373e6548dcf19410df6377834119420e4464d837d1b9f0ecc64987a10baa32aa1bec6ef06823efc65043418f4e1eac37786af0d521ab41c881ff0aa2) (ReplayFast.packedGroup 6 0x4b5c9a24053806e00a478184dd1e0a1bd427f869f0d5e00b400893a504f6014c411845f9b2a1404389803280a700dc0148f0b006e00a47818e8700224e941fc83e7056a0fbc27e8eab08be014a27ec03709fe00a42fc87bf0c0e4f5c2ca8def0b4a3c1c2c887c914d113763e286d31e6900de3e287c10cae28a427f84dd09f613f401b8f0f004e366201bc6570a5e13fc26e84fb09fa00a4554872b1b3a384c01b44dd80522aa424d802d09b914be402852f1b72098c69f48059226201472789f184c63532402c2511f7d1d2e6e38db9049636d232bc52d005213fc554802d0f8a1f0c10381971e4213ec32b8f130d5e295c54a8d028caf13fc29680291552065c79084fb093600b437484dd89ba340a27fc02915521f143df89f11d9a1abc40280291d92195c3a589f11d9a1abc0148ec915521f143e182070da61a445378d8d09fe295a537c9f11d9a1abc4898e57104639fc1248d588e9700a43a58ec88e571f143df86b505461caa4f8c0291d9214b42978ed51b7e244c72b82511ab120163918ed08e9714bc6df46578a5a3b522c6ceb11e0500ce0198d86832f1f143df8eb0822b14b479040378a5e372a014c115093600b43e187bf09c600a47668d65009e065c35c93cb1bae37cc3bf8037033a16341ab81af02b23abc78d824d02ba398a0cbc11500523b346b2849b09c600b42fc87bf0c0e167478b858b0b9e3424445889125ae4a3c94286571e3638640ae8e6304923a2c5db8f1d0f923c3a014c6c3005a00a46ac825104c6395c73f89f1176e3b54768877911ca4b5c942874b1db605747084029832e1b0c08a849b09c61f0c3df880500521a6e35c93cb0ab30d5c6eb877e8053045424d84e30d86065c4028699005a00a435a8bb7121215646b88a6f1a85156613181c91d2d00a630385f90b3a045424d84e30d8600b401485591ae2098c74b45598a6a1efc2c58d090f9207246bc45359ad2098c74740298d8600a479281c91ad100a630385f90b3a045424d84e3005214d42ac8d708a6b00b475f40298c0e17e42ce81150936138c01689f100523afc6b84029805a3404797877911ce499c01485351b461a6c6e94d018d860722402cd9f1aaa2edc351880503923ae2402c02d0c1617e435c93cb1046375c6f38529100a36220cbc6c3022a126c271802d0c1617e41d58265049e09846cf8d591a9a24445db81970d724f2c4118dd71a8614a469d88058b1a140468041979ab20eac6b8858b032e351c0ae87b4832f065c4024d9b8dc6363e1268e6294df0e7498a4759801a00241c981808df700b437540038d321d1c37588e724ce4bd471986fb08fa1d640018d688ce319c473149f18f8a1f044a2c2d51b8124466b48bb71aa1242601f92928d473acc1328d688ab309447374115922215642b086ed040e1f0c3e286af0d22007c02885f90022397408a87c10f7e1a8c4848a851516299c52d858b0fe23b72484c2070f861f1435786910f7e1f0448487a71e762a1454587f114b5242679b8edb279637fc2c68a668ab324442ac86af0f8a1f0c10386ed0d221a8e300849b0c0e1e04a3c4559928a244448486af005a1f143e182070dda1a4402880111cba156473f8edb0f56097c7514559865627c43d387ab0ab205746cd825f0492394a2acca6f04be3a5c70481a50d46162c2ac4a6f9d723834351858b032a15624f8ce9b13e21d6c1e1825f1d7927c674d82491ce525165748bb712221abc3e287c3040e1bb43488011043e0a8424d86010c0e256452b89450b8e29bc2d88edb031e14046d349458f7e2a143d389c5011636746d587c91b4524464848911128a27c4357888d005a0fe41f7820524520b9463787c11a222bbc17c8e9b0fba39dc1248e9e928b2424357888d122200b410389451d2627c65748564928b1f143e180f3128a092434886d91cd52446357888d1212244407f92b30db227c459fce93049239aa4f8c911005a1f044f88a5f8e6234424f8c121018a31ba488c60107de00b41c049098d5e244425c8bb70f8a1f0452f855d14521abc3e283f90f860fbc1038d6d0a6a34fc3768691121200444f88e5d078635546a883e71af222b40294a5f9aa21abc01683f907de22349148d6d1a9a0b946c749119ad2356434f89111ae2356435787c50f8617e43df8607040e297c6ba86d50d2235e42ce8e1b0b1629a252fcd711ab21abc24d802d0f8a1f0c30085f90c0e081c3c0859d0b8e162c2d88d0514be2a5637686909223356401693cb1a861eb43d38d551aea16c48d944b98f8a1efc391402d952a244447a86d50db232f425790df005a18041f783f50c0e12e49eb813d0742171c7d08b3f097a35d259fc4bd1aaa35342d881a306e62cfa7d0cd5d1cb609347534911805a2442574c60b0bf22edc77b85289553182c2fc8523004e148225cc5f90c0e12e254aca95005a359425e8ee4952b00b426984bb1ab91d263a486c7152a2ba40f68aa891a723cc891402d91a600b2736ce17040e1aec7be8c119cc6092474548f38c1617e409887e50a4d234e2698e171f423b3410386bb1efa398c25790df224632f447988d31e2d23ce1ab867091a7181c3aa889b06aa19c61268eae805b3e8470b84af1aca356465e90df005a1a5c3bb8d70805b385c6b28e6d005a19c47d08d59040e1aec7be8d4d095e437c2bf8cbd0656385c6b28fcb11e6)) (q (ReplayFast.packedGroup 6 0x1a7c234854300ba012478986f50ffa1d1c78d86e11f09012616c89048067000c01982511cad00ce01380370006150c55484fb04a209947298535006500de08f80298006009c2a18aa9005200dc77280491dd21cac22f404980523b1401b8ee5004e000c01687c50f823e0c933826304a2239c7418e5b128a1de47764037800600a4762802f004e150c554802d040e1abc0248ee90d3e13ec96c888f10d600dc13d811a806f00a4762802700923ba427d8003005e00b434f92d911161abc23487c50f86081c84b93a500221a4436c82a11cb63bc412683571d4d000e01480370005046e3e287c3269e3bb43698a570d21000e0148d5d004e150c5548003032e35a2024c0270a862aa40cb4033806639ba001c00308e6009c01687c50f86081c6b28d6d1ab21b7434886b91ae201249b188e724ce2072024cd650d8a1b046a68d7500c624544248d9e8007009c0168d651ab21afc0018d51023634ec0248b448237009c2a18aa91c2614c469f4003804e356427d84691aca1afc34a872f0e0611cc2a18aa9005a0fe41f787bf07ea181c17782bf105231d469d8d1d05820b9401d8d9f00ba243c42483710a6a046c6ba8d7106aa000c3ab8ca485830bbc39783f907de0ba44f48c7505821d2a024d267009101463bc88e9269d01264739362806717e4303859d0b16344a013c0290066009c6b280379c2e3572013c033006e009c014802d0f8a1f0c2fc87bf0c0e081c0248ec51dca11a434f86af00a24f5c29a8ded0b4a3bc498a859111160a843488a690f923bea150c6bd0da61b5436c8eed1dea396c37a874704021ff2028c02905421bb40148ea7004e081c3e187c50d5e1a4400893a50046007c02880291d8a097c1268e831cb62ba4895882321d2370c6c883070a0203644a442a1a566072675386d9049a396a024c0331c2e3b340e482a11d5e09347318e1713d20b4c6e38049040e3df435c8f171d5e00bc01681a50b9e225440d80df00e50a8601b80271c2e00cc5fc8f130dea3b3434f85351e2e173c2c5888f112221ac4808f1d0f921c3c388866d0a0209ec19593211b3107260198e171d16367c12484dd1cc500ce014803303923b145fc8ed4839300cc0e482a117f235b2150c0291ab907263748029005a072415085351de217e430384e31dbd0a8601484fc839300cc150853517f23cbc1ca8e6b0d8a07221cac787072a3ccc36081c8854300cc5fc82651d6d00ce01b86e909060e746cf803709060e7435f802700660a84933847d04ca3a8c75c88892796379a23ec037004e120c1ce86bf00660a8493382650b9e3a8a150c6bf0d2a00b49af4033804e1a54016935f1ab2009c34a802d0bf2181c93392f5006634ec150882326421ae41958d710b1619b42ce847c873b0e7435f80270d2a00b427f88e724ce14bc29a84dd0b1a35646b88033262a34ec2ac8d428b1b14d493380270d2a00b41288e571cde00cc98a8d831bc2156615086a68a6b1f0c3df869a8a5f354426e8da089ff009c34a86fa873b1afc0138695005200b47628e831aba13f41ce802d00663644150859526423bc41aa93151bd913f61328ea688fb11f43868c408907120c1318d5889bb18043038820890700dc24180270d2a1c0c016882909ba098c69d85951ae211a435f802d0b16000c6ba824b17fa353226ec2ef09731ba46cf42bf85760afc4f48d4c890700a41318d5c804f00a408f8ee91aba009c7728bb708bf098c7414027976e3a0c0138d910d6a1f143e182070972357407482491cb61b6491486910aba256208fc2071c2e047c78786b5176e3df47458e630492359208fc7c50f82047c22f8bb71da23c8435f8bb71ad200bc01687c50f86081c35182511cce1b943c39237120e0db41ca8e1d1e4a063c2da88d488bf081c22f8f7d0d6a14d222fc45f1c9e0944488445f849627c201bc7c50f7e2aa401b858c80a70984743403780523b8470b8eff09fa00a47708e171dfe014c7838ec90d3200b401b8e5f0f0e243c1b683951c2a3c243a386c10dd6239447d9378806f00a477080371d92385c77f8699005a117c473926700663654150824b1d0d117e36286ea80a700a47708e171dfe1f0c3df82070d724f2c7be85591cbe093c755403780523b8470b8eff1552081c01b8d9508be3c0c0298f070d723df432b445f8f8a1efc87540539d92140402987551d9217e43df86070b3a162c68a40538f923c2a01bc0291dc2385c77f8ec9005a00ec990821f06561ae4783805306aa00dc6f7405380523b8470b84fd1dfd00de34c93151012499c337935e805300b40148aa909fe00dc0298eff0d861a642978f0709ba117c3898d95264213f41aa84831bdd1c4e0148aa909fe00dc0298eff09ba3c0c361802d0d320e7401944dd8e56137222fc27b09fe00a401b80531dfe1a640168f030e263c1437a845f006e00a402988051dfd1c4e01b802900a63bfc3898d95100b0a8426ec4dd1d0d1c4e01b802900a63bfc3e283f907ce1f040418713056914be34c802d0f8a1f0435c84dd1d0e1cac4118f031b2a1404019888f10d614bc13d934f1e0a1c4e4a286579cbe09446b0452f8d2613f675582651ac113761318d6080a700a455486af09721abc01b84ff0052126c01687c50f86081c78180530d221b5436c8f091cbe2c9426e8d9513a60a8474382491ac1137634f80331116) (q (ReplayFast.packedGroup 6 0x21021cec6490b8d0e6e4f081d913890e5652b870d13f10e360ac8a4886e3056461b8a4885c319242e442c1887a4f4a123c24702910afe223944881bb25a406e42a1897a134c26491bc84c312c425d8fd4848f1dbc23884771e51047e327811e832f127467b4159832e12c425e8471097605647ea41c9898e3f8a0cbc47108e612bc341867b032e3f4426386f11fc5065e2388473095e1a0c33d84d309921bc48de4159895e1a0c33d86f08263111c909412f888e074208fc47308ee0b8208dc41508c5015e2e98a6680a720e422840519b6e45da024c1e3006f07745864033978e30040ed8cea805b0e3425640298cea2f92013c62b102d000e0018027006e012475580290afe4f144798e87005a098477f402d806e009c00180290afe4f144798e8700923aac47a86d9048e397a014c037004e0124755800311ea00b40148eff1c2e1b5436c8ee11e122c940ac81a51ac100a601b802700923aac00188f5005a00a49e58def033e00cc78286dd0dbe1b6c7708b2502b23c22019c027006e01247558053004e00dc0248eab00524f2c6f7819f000632f4195802d0fca04c46ca8f030ef2239c412812e805300dc01380491d56000c47a8cbd065600b4783869700523c14028877904c200cc7814051804e00dc00188f5197a0cac78386970dd2239c97a875f0e8e3c2437086e31cbe092c1508e868093009c01b8003197a1aec2fc860706ae242478385a11bde163c1e7819b16ad00a636e86df0db63b8459280291e1100de0248003197a00dc28b87772789012602b8049000632f401b83570a3e09ec35d8471005a1f143e18777278a13cc3518265049e1a546a692e900a235b208ac1151979015e0248003197a00dc1ab88f50d76081c02b811f1c2e3df408d411f9aba072477240578092000c01b93cb11ea00b402b90df278a136c28c8df31aca36640cf804f023e398c3718f1b250a228440d839a823f09346b24057800632f43bb80368093000c65e803706ae4f2c47a802d1bce3554024819d1d5e385c36a86d909b6072475e805721be15fc0ac4049800632f401b835700923a9c26a81158eee437a024c0372796000c65e83571bce35540ce86bb08e200b43e287c3009e012475e928502b2227c2bf88ed278a094428b8e530d464ba43bc8eb6809300dc0018cbd06ae045447a4037800632f401b86bb121217e430385a11032437c9e2855d079a0f3c3a44037800623d401b90df09b601247578d65023e363a024c003006e437c26d88f5009235541278d4d023f1b8c3da4049800623d401b90df09b6099408a87b4806f000c47a8cbd065600b42bf803709b613540248d551d5e3ae47538697009e00a408a8ebc8093000c01b84db11ea0124371819704ca047a0cbc00311ea1b8c08dcd8f1ac90126001803709b6065a01bc003197a23d4024803702364a94132800311ea1b8c08fc24f1a99046e01b8d55254a045637182511ca5012600180070afe23d435e802d1c2e1b4c36a86d9009235547538eb31d6e3af4729846b0dea4a1410088991d721a743a388de80930fd41f786d50db20e8402486010c0e171c6a68d751aba0dcc2d88cc480931b6436a81c9049a013c73981a502b100de7578d651b364a92019c1311d0d00a63a3934525ee1d7a013c11b0006009c01b80290066385c73681311e1d00ce00188f51dd23b9409886d91d06092472d4029806e000c013811b00523ba4098845e805300cc2a18003005223cc02493c48053081c00186bb1efa1ba401480378006009c08d86bb040e35a46ae8131022900ce01380030d76081c01980371aba045670b8394806f00cc0138003006e39b4741825f1d4d00de25c8033804e046c00186bb040e04c47748eb31c2e3df47038f0e804f046c2a1800311ea126c01388d30262045436984e4804f126c2a1800311ea32f435d85f90c0e009c36c84e521be367c1ab8032804f000c47a811f006e3a2c3698026806f000c47a811f057e0b0436980368583092416042bf9aca1b4c15f4029805232f2160c52d1cd5047e3748003197a00a47e0411b80061aec103811f02360b041ca83711ab90e566a88d651efa0e521b8c11b023e0b046b28d5106e20e561258d4c86e3047c00186bb08e21f143e192e9057d0b06001811f058223d208dc11f000623d408d82c19c2e1b4c6ae82bf8a5a35b208dc11b0006150c150c4e511a5065e9528cbc8237000c2a188f3278a32f435d84710f8a182c1fd86010bf2081c3a7811a823f1c0c2a1800311ea047c1508e6d057e13940cb42bf8da61b6459f82bf049214b474142bf8a5a396a150c0030a8623cc9e2804911a6047c47a86bb040e1bb42728f7d0ce1047e38185430dd2047c0cbc0030d76182c2fc86072246437c46985271b3e1654484889a823f1ba42a18003197a1aec10384e51efa047c3f28028823f18040018471040e1aec2fc87c50c160fec2a186e909ca1d3c3818cbd0a4e4f1408dd2a50093000c35d80430bf2181c5df403392121682014c3f907f60fbc6cf82632295009e2968e928007009c2a180291c2e3e7400180291c2e00cc608825104c6393a01bc2491cc500ce01b80291c2e000c013802d040e00cc7668e63005e1a7c27d820125b2222c1268eaf0a6a3c5c08f8f1302361b2c024411f88e61f143e187c10dba4924348411b9b8e14c478940499d9a) (ReplayFast.packedGroup 6 0x3c00b80210d1e06143d281ad1cf605224a9c00f0042199c390894d0ac2157c480895292b30eac007802107be214c4a9c149036525364a681db03ca24ea4a6c9a703b2250a399c16f0e65252627493b8928b193c7524777801e0084106820706c60d843bb81429283156c333493d93ce25ac092899c9273391c1d0491b8a962bba364c6c91595244632a93c916a524260098df6920f09847e840138026002405349058a62448c6a949018c4e1dbc3e888292026421246ac0130012235247dc2290efd23d63dd861d10f523ce32693fc91db111c49342a9893a14fa13ac275055123a6215842719ba165462c48e7888e03140e648e58f2e1cdc93f48df85e64b6a46ac64d0ff603040e748d382961faa008c0bd0021227e2bd81730b95226e2e0888b0b350a361468ece8d3b09b4171923b0d3a0aba44cc64b0bd122562d093570b390d3e326834e8cdf19bc44148918ada1682155c64b0c561fac0a587ec853b0a7415583fc911f1f542f985fb0fd648f4153488b80ee00e40084889882a11723b0c67f07860c7c34086750ec121ae20f8ec31c5e49a438b869082971b6c93486f7029512fe3cd84be908f017425348418c924342415c6490ae62d02414c91b045120960b0816b0d3d208635b87d8802300448c9481d802239f240bc0112511202e00892988ed700443b5480980222942402c01121511ff60088e3482eb00440ba47fb802231ca233c01108cd1d9e00887668fcb0044423478d802239223bcc011158d1da60088d56854f0044153476180221fea3afc0110f190b7e00882de8e9f0044a2b474b802249e23a4c01127f51ce600892f28e5700443b4414b8022052a348c0110d21009600880248e27193c3cc87e68e230f0c464470f8cde245a37dc51720251bd665a8c1b0e1a329236fc0030dbe38c472283391bb91b7e6fd83370676379a365c04f097a4b3235fc2330e711af663f87311a5d1ad652f8c6e8d4f000c72586a71d8209646bc46a78022000c72587c50f8618042fc86071af209741218f1d1cee082489886d91c4e1a443d686ad1e763b742ce82050b16132479e85cb0b6a3412352c011088209b418f882b186a06fc1fb8761004a36bc73046a383fe1bc234fc0110136376234ec0110d6a2d42346c00d26551a261e093aa8153110c0b383c10549004600880a914fa07d44e2468384da11ca33dc0c5289919be49281328b4b09b418382e888e7111c7d343958ca204c206ec64b0fcd004651b80110152169453e401188e600441ca80a901b911d620981c288e7004420b8395078b0c2c74643bf8ca64b121cac959015219bc53e42478872091a1c6c3bf1191097e21d83052499094e3f887d68023271400880a914fa07bc4c84247877e0a9210fc21f21fa443412f8f94843f087c7e3825522fd087e95882531f6d047e6b7824304ba45b2052c38907f9015e132825b1f31008e1e2801f82ce06c2008c01f00220e3405486890cf60e1c01180a50e4a11d42b34023815229f400f84d1002225340f980571375007e0548a7d003e079c4f0401f8022256200ccefd08c900460548a7d023e44741c680ff015229f4008944d0b4900461c6911d020200640118011003e0c24874847307a219ec10f80a914fa1a0c3468247072a169426887a50f65091e1e8824703650e56344867b0d1a1c943bf8475072a43b2239c0a914fa105423e85a488e310fc92b438d871a11cc23884de8b233fe4121916687f30fe42c8469ba48e1f5a34bc255047e095c7d1469580060aba338d1030caf44e412590f0826303140984395872a2a1223ac47508e2373a2c8c0030561047e0118019023e164432985508b2b031499b4591823e25a21cdc2791ea5047e1cd85950736195c08f86890d06008c00c83d108ca0c240d8873d0b210e6e99b839b12b219be0f989c487371a24341839a8cdb10fc390465793c207a451b45a593c207744e245958b2a266c0f989408b2b079c0ee893c8b234ab40c245519e3215422c7c49d0a6d163622582ea8ab302dc74445358886059c15245318eee202a297d33707370e6c05744ff865237aa123c0230022091a27ec44b289113ee20e836489bb43fc87782491f2d12e61e881b2895b101c9f84483881a48d4335447788720e7a06ec0dd090612cc4b18477137d120e06e8483131607ac0f68953096628c2241c1f303ea07bc49c84b312f511f621e941688ef07ec4d543f5922e19aa1cdc0c50e7902a633383f512b202a431586630c9a0e6a06dc0db1e96037c80b40db81ce036c7af445f898a04821fac56107190dc606d80df1e9105667ae80e7202902a6054815914920dc44ac83ef8ac2199a1b8c9c50032007c0f881eb073628dc4c893370a1a199c352911c815305642398471149202a44ac856109bd02a654280a91516056452486890cf611cc23884df06e2156c398872314ae281441689f901ae004400f89c5014e07c451b830524c10dc605486890d061ce41b8865502b211cc23891d523d6402c0d0802f009e3e4496692050f4e481a054ca8b0c862a140ac8a490d121a0c39c83710cf6006400f87f30cce28dc2ad85610e46295c4ac862101520fbc1ca827d082e033c5028239107a02dc83c8227143d0fbe80180e701be3cc2054c95914ae1fcc51b867b0022007c3ee8731140a09f410f839513f202a40c7808d0f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27744aa87f3089a1c8c20285b9015a24a40998a00815b18941068207106224643e58a410eaa1c0c1b38363023a106c0e18083127200762af88ba802f2a044e0801703b6007445389dc803b27042268723002e0f3c0ed81f1150e10ac3f980ad003a2552056c625080a082c106820708360d8c1b08755023a1f2c256892105de203c83482ae803b1fcc2158405089a007422b86710b72277200ec883124a28741a28a6a802f113439189c10d0a082400b80210d1e08341d287a507861ddc1ef839f02fa1134391877708361a2c342800f003a07b40f8896b132a24d447985b90e8625fc056896d0e62024c82243a5889a1c8c4e08405002e00841d2818103da076c480899512e6264c4c289650fe6111c1a2896d12620bdc44392da920307b40ed89650c9a07421d2c209078624041d2496b92d607b44ce4989931a07b44e0495f92b2257c0fa8988927b06ec49e49a18412082c22389a2933318ec3f049718fea2a1a49ec7c1089648f2338ca0113ee0bcc5194199a112066421e867113b91b7e39880b9241d19c60a3911d131a1a2c342867d0d1e078c52d4551925204ca0ccc19907ce118a26ec5610e590666105820d03321064142ce7507f906662a8846308ca10540078021033244740a081470412081c26e87ad1b921a5c4cc819b1312196c3384199850a447449e81990f9228444e38125132506661048207033225c46e6833b0dbd0a160078021223a051c0a0828513411b7e7cc824921e10a161048207050a1f245088211214a428c1248f64850b42bc14290bc83331b7c14281991f311b7e0cc8fbc8aa3001491e911d0dbd092e1258f9289bb13742a8915104863ee236fc415028e1b7a4d3c0932055268e06282e28dbf1a2c342867d0d1e1b7c52d49a1933a27d40f7896a933742dc85d824b218d26661048207214a428c12590aa8dbf26340f789c08ce30824103867085ff082c1068417221643941fe41278cfa1a3c093877f05fe06cc0a386df12f6257a36fc7bf0412081c6d4897b131207740fa896512ee11de21e899a85ff049c33e868f0efe1efc0a382090416083410387ad13320bfc66486df06da0f4c20c83fd087a11dc4b281dd13111b7e36f81ef12b20f1c50d46df931225cc0fa83c712ed0bfe0a3899912be17844de4127828e049c17f8a0f0dbe0eac4cc898912be07740fa896512ee06ec21e83c712e60c6432d8e4113261efc4cdc419247926661e8899911ef2d9c47b89bc93330f444c585d3035605a451581f5136d262e34586850cfa1a3c52d46df8dbe06cc4c446df8dbe081c4c581dd03ea06cc4b28977037610f491e8419082e264c4b58757042242b24c5c1b312bd0bfe09382ff0366049c17f814707a2262c4d08a0d03ea28224c5c3d1025a26f45b385d3035605a44db455184aa08fc7d442ff85fe25c2093c1270aa125664ac81fb03de269a4acc9bd03da28ba2a8c1470cfa003c10381a11eee3d942f0858b141a3db41088757093227d41568a7e85ff04b44af414785fe263417f872312b2003c01081470aa21a1433e86f10412081c477c19b03423d947b982451ecd154600e83ef08ee06ec326843d0aa223bc3318e990bf248f422d897b833606840d18f6a88ef258c00b802108ee0f1c0bd4477802e008423b817b12c5256617f82290c9a25644c6895503be27724b1c19b034206447b14959a5461c8a02ad10b00aa0aba480c209002e0084106817d1bca0602391c723138207b4519472385fe26322a8c017004219342a842ff92b226ac1e883c912c6035c480868b0d0a19f4007868f040e007417f898b098a316c314897b0efe1c8c05381ab0f5e0acc0b483131cf21e924acc9ab07a22664480868b0d0a1eac4a9864b0fd625643f349539466254c540498b81ae25344c589ca9333266c4b18901133226ec4d34999860207944e389a113320edc4538c5b134626cc212848285ff258c06b8209040e0c5451982ff1b9122ee31488ba9337258c0f8896303b224044d689e3147213141e8899a935b26b450489bb87a226aa4d6c96303b226ac1d583c907a2284c4e5831918b6390451249ab92c6266c2628370933725ec0d942ff85fe27da4c5c1f113310dc64ee81d9138105661b8815892c725544b1898b07a228ca4c5c6850cfa08241038a9307de1bc24bdc00f004225ea4b1c90112c62a024bdc6270291258e4b1895512f6262c4ee49918cde4b6a4c5c8a718b6283c4e08a1d14c60c641d68e4092f71a2c34289530a5e27724b4c62727c924e64fb87d714a511de10480170042083421c89390412083423b495988921cf24a9c7f3150d049e093812913412406480896912a6075c4c649538042003c480814112a618ac4af8959127625ec4d949538c561dbc2d08953274125ee2f185d7135a26dc2b0932292b324044af81df12d1254e4a98e690ede145c2d149538d1619f44298e69083e1c9a480c62b098a25649f2896912020f24a17897b131611044a9498b94761a2c3428017003a27ec3a180d50e6202e4845497b92d2258e0ed89c09203240431588b314d5240631588b3098a4f944b183d10d0a1a3c3d28021002e06144b48a0f001e24049f5876f029206aa480c207002e18ac459868524e625ec333894d0abe158409089010baa08444f7497ba1a6433a4b4c62b098a27724acc9dd075625644a949638d0a) (ReplayFast.packedGroup 6 0x11a4235846d13be166c4e180b10c46022c28288a3115e14e431e864314ea1344422c1eb132d14ee4228a350a1a1cbc2ad8543039611ac236893f13a229642cd87bb136202c40db86250a7622c4445863d149e13440f58980927f1434397843f0a86072c234846b08da270c311808b0a0a228c457853b0a6e02c431e859b05d62752422d3d11469072e0e589530b762a220e5c9510c8e10dc4a9862b0f8e11ac23686670a86156c2b08947016a14e445c8845039622cc49f49518cce25444afc56112ad254606b84f30c8e1ef44a9862b037211ac236895f016a14e445888b91116211431181df03ca26a4459895092cb4ecc282496188764eba2dec46f08d61e142de4953950625041f7864512a6257e52a854912ad256e314927a92ab04740d9495392a6189431089b092a71eec0dc846f08da2344406846b08da14e405a895692a310644dc89611c1e47c44d2493f94b2293c4a38e0f02a2079450c8981285e288a486c645017211ac23688b10a7223562a18666919702dc05a8bea917746bc800824d22d9226e274853089f70c7c27d488b88da11bc43d459d8c5a1dbc983859d1bbe15d438a81268fb318ac3ec45178a2e1aca435c167289a06a405e80c106e1003e21f84190c62003a412c3cd1dd6051240ec03f1cb9205e18c931290170fa491f40ad91962432007c00f015900460078010900b003c44547fd801e23523fdc00f1049052e007814a8fcb003c43542ab801e0aaa3c6c00f11351d8600787608d4b003c352469f801e1a7a3bcc00f10391dae00788168ebf003c405474f801e1daa3a5c00f10091d2600787fc82eb003c0ba4743801e1fea233c00f08cd19a600786688b0b003c2c2472b801e1f92348c00f0f1919ce0078778850b003c1424671801e19ca153c00f054d14be007875e85bf003c16f4477801e1d3a1b8c00f0e95092600787488413003c3954127801e1a42012c025001f0824093874305f6003a093c52f024d082623b8126840f09547d5419984923e62093c207024e19c40cc841722161c0c00288bb06e219c44a8820882ab0554124825520b9082609384650ce1081e0938671033209ec1048207001e37323bbc5b1231506763d690fe831b06340ce8f7a8e87049c10482071b991a2e21a921c8d0b1574085437da49e051e0a3916904863fea0a3c25d048a3e92093c147024e0c24500868b0d0a1cf41be895512b61cc42388a86824f28cc09387430ce328cc33881268d1f1654186467d8766115a1bec37d028e1a1433e8209040e1a3c297837107de25443788a928d1f1a3c3a1895286fb14bc1be43ed87da180c3f6437d828e1a2c342837d06121cf428680af127d0df6338837c8d1f1a2c342867d0d1e1ddc52d437186e2262a1bec68b0d0a19f4347837d14b5025604a915f222a090c7e7495b840e08244acc11f0f56025401a493f927e29e24aac209040e45d48a08243201521de20887d70e1a21da08fc11f1ade43c4128913886fb0df4519437195021fc4543414792aa051c51981f11381051e4aa895914f2051c1b8495983e627020a3c47d028d25461e68146929b00fc2d149438f0e48ba3f3d3e1286e1f9a49ec215101124ee26b873e920307fc72145f18c4213a42f842898f660a243dc418b8d561aa43e84181801a00240c0410f821e0dd40c5815a91ef04740e145858786161214ec003053911f620a847c91a706ec6bd4261897a098244fc3b11d011cce1e487328ed3194444f438d88720e321fcc6471ea10f9e1f383f88ecf000c716422b88664422100c20104551c8e6d68ab88ce71efc6a446698dc638822c2c4410ecd141e31f85068a6306e42c243498d6619a219ac4131c990a161e1876884bf10d4339420d8ca62f8a105c003069102b646992c480ab10fc1754011a67a004499b40179aa6147c298400f85de27dc00780ad13ee0bbc1068055002e097c5004017802e082c49e8e98841b0bbc20b841b002e08340a3833512a2250c0fa893a841b26840a388f6802f267c4fd81f5002e27fa056c9f7050a0834519400f883e02b4007420d824e270400b81db001e06ec4ee420b8e46253400b89ca801f082c106800f05fd0a1620b82ef22161c0c00288bb050a015454089c11482245c49282f90266256a45dc20b041a1f0421f83fc85ff1efc75d425f8412097c17f87c11d291cee22483fc80ab1a2c33e820b040e0152093ca7903ea2702010c319171d003e1ef82850e861cec429820d040e298c0078771079e0d8a007c00f0042049a12bc23f04ae45b239dc95f12b225da142c4190f7e082c106828511761fe43458685087e1cec21c8a01150e2874113852f04121cc48ba452f8a5e11de4808a3308ee24fe4ee81dd138114be34586850cfa1a3c297874314b514be226877711762c6434586850a5d049e0a48126917722ec4aa493987860d8a45dc74311760cd249ac771223124063a1898a866b0cd406b81fd288522ee3a184771316079c4ee42ff88760c1417f477792e228ca3a1c5ef028d11de0dd87bf08ed1c8e39189cb127e07f44ec47238e4607a40f389428e4728bc0f289508ce3005c51943a5879239621cfc7f106890df63fb8a80802f26244e081db13ba113439183cf24b2270400b81db13b9005e00b8685015e2704345837d03e22552056d0e52215005e54389c1002e0eac54081db03e2)) (q (ReplayFast.packedGroup 6 0x1c7c38c812693a332f4271429f853e22ea181c5230606149a1acc7af06b21eda4e7c0031b15273621584351645272e37686ef024d27263c9871c92a315cc3a48951091a4b924e3ccfb0cd633c24e2d281213e49324e1c3b3044e4552344c16f0d1127061d68ba8936f05b44db49bf881a4f624dcc1dd15551b1e4dc81dd0d8e2aaa4dec3af063226ee113837a937326e4363c6c721890f5e2b9862d07ad26e63638abc936f058c01249b3981a1fc460548c3886602e446149b1886a230a4d6cb610fe22d7a4d2c03f056d0f7639883dc8d8f1b1c2239449134926ae0fa8aaa8d8f26ac36381fd03e62ee2363c9ab0d8e05e4a2580b109fa26c454d8aa1153e2abc17b82270fea26b24d8c9ab135f07d457549ad8e622e9c0994207840e43c24d5c4d1134b269455589a983de2a5a4d2c1f303f22c324d1c41f10a5268671782a6933f0a9c93f499d9c5e02bc23f89978f221caa38ec71d0e2e049a468c59b11a217024cac901054d263e11382c692fb25f4696498d8cf24ad24c4c7b3040a1ee24bec97d131e2f4a4bec97d130a26244c68bd30c9a0f44262847d045249bc3148d1719563484a0f8c44931f263c57d4993a09e03d47a6498d930a2f4c57d898d131f0764603498d92fa0f446e2498b93ae4bea4c2cafb130a33d24c4cd2b15f607cc5e94489891214924c3c3d124dd0a2e145831926f90a7e1328e1e852f0a5c14f83fc930b07c45e9498382662f5a4c0c1331a5d08063f98d2e8397072c100497d96b22bec0f58bd292f318743ab8ece859f18a42ad82ce92ef0c6490c4975994e461c00d832892e707bc5e94971887e505a4b7c31f1bb5259ea14823500be4c5a1c6c211075e4452123c24724c60e324abc44711da0744468c15f0ce5220621f926a8de7220437948c38e62151c1ee42ab883e0aaa2f0c6db26a20e9a1edc86d10aa109417b822707b516f6244944e8a7718b434f848f257111be370896688db02c4a25446b883e0ab424886b30d6e1f4a0e5c9c3039607cc4ab89c3039607d44b98619036e11ac46885e1147a11b429d89fc88db11bc23681cb13865154461863b03de07d44bc88e7072a19ec0a68a2d0b7a28522f0c46b11a2270c0e581ef12e618640db85e115060e1c3fc89970a7625ba2f0c46b11a2270c0e581ef12e618640db846f08da1eec4b889970c76515429d887d118625bc49083090262239c1ca92210bfa17cc0a689870eaa16f42f08975202222524b8c3d112e225da1e2c417078925de4b989c3039618640db8a890a76280a4b8c43d0612239c22e80c50cf605941f18df691a3270c0e581dd13bd11ae4e181cb03ba277c0e58639138607d40ee89730c3206dc237846b08da4cdc05880af08fe1cbc3cb8541101a23444b889671df1082631782090fa125ce32d81ca92e301542c689cc92cf49cc95b805d050525963ce87b292a31e743c981268df31be4934494582d225122f0c9650bc225424b2c9830bb629724aec4850aba4c1c29149518ba6261a008c44b0021252e9718592921b50f4012488b8fae0bcc6fc461f8182187a422d44d052a187e05e80248a0b111c33981cc89f71d0c99f429581820a52234c3c309f5072e53d890d0c3e2624234857f0a0a072c4228a4514ea192c9e8843f14e225c43319439275e18a45058417149e507c4f94845908a071423481cb0baa0482422c61f131211a40e5894b1496273c325859b0bae199c331897d0c52447407f85648c3f11a442289c3036e187c4a885d50c7e1ef444588c3131211a40e589cf0b8205342de85d7142e229c4be495183960714090884512971754234493784d24262486c84508d2072c2ea89ae908b14145364469908a25442348a3d12d2289a422c46914ca25a44e48667108a265c2a181b70c4e11bc235846d04523bac88e84c50c6a2a344f287bb0c4a2344445880d121a14e450380b506122572422c1cb149614142ee8a7488d3270c234898913be07644c044699312166c32688450f7a1414333911d045213142a180ff14ba18a44a5863f08d22932422c9890a0a072c42289711485211628281cb0452193442289d5139e17744b3484583b2075c951893688d3188c234846f08da06dc04589648aa713ac09345058ad619244a881cb08d211bc2368977130a21143de89731352288451181b70aa6022c28288a30c86233a4b9c98512e6270a422c98512a2262c02a89c9108a076426889e4931726a451e81eb03b225e427e89cc9313254451a498592a228d44c0d2a312ad25de3088662908b21144e4497383d607644c784d113bd083699b909f0419254e1b88025091e167a4a8c97312a625443148a5492a325dc97e895092ff30fc494497792a6157c52a497392a629544ab8629098a07944ef496d894a129c33a80090929254e4b6862727ca254a4b6c1cb148e270c532896d0baa29b24b6c9530b1a25b24b8c9710bc6177452e4971930617544c3495392a625424b6c1db13bd254e326822912a514ee3de846f08da14ea4b5c62b0cc5254e4a8895314c9257e64e85c90f3a4aaa4a9c1cb1512291c2f1898f0f7a175430d846b08da29b4a2580b10c86151429c88b1111606dc4e1495193be076c4e141cb87de072a49fc1b710f5072e4ab89c303e2072c4af86668a7704cc321812a8397199c0e585430ab614ec49f49478c56131249fca3514aa) (q (ReplayFast.packedGroup 6 0x1d45098b3910c20c641d6833482331efc315841f27d6268c08c944124d1284e31e943e8e1f1c3c5a3893f952e07c4586470f96ba29f454087c70b722d4c5a38b2d145624fc5b08a670e1e284a49fc5b9165a109c5a9862116521eec3269337089602c427490c90fda1e64397822916b24c645ab8b0d0c7a215c2b7893e95032d7c3158b2916a619342dd8b610f7a17bc58688b304522ce45ac8b570c7e014a261c5ad098529f653e8b20945728ac5a34a7f8c8e09a4231c73108c529f65a381db1619163e31e84e90a8a163a029c1b71f9215bc0294a7b87660edc5974a798c4e168253ac249056529be53784a4856f4f1415b4a71a39213247f74a6f908e29ba483c2a1120d29be36e928105cd29b627386d709bd29ae357836894d31e6406e4a6796c229965a387f316bd26862c48b56933b426c2a7471795be022460f45e1933a112c057847f267e17841098d4b194d1b6e057847f0db6194c20c87bf087a06ec6bf8717134226749a88271194e4a6c756918694c712cc0524a5f882a20f252ecbdd0fe22f6a447c319111d0e8e21f879b107a0f1c1d14a3b85e2378a4f6c9ed074d26ee17d8be6877f02c416340a58ca6112c6d6933f266e06ec3e08419077e174416e80a4911f10b44dd471788361f043b883a71c5e1c5c44748d384e628ea34ac41b04da1a5446942a5863e110c0dd82ff04de106c65382a488d31dc423449bb876a26ea52dc419107929660fc8aaa94a7294c6404a578ba630121e1cc150fae3222152c3c30ee2327c711852f02ea0a924b9c5db058225ca52ac309087a09b43524a539dd631e2352c0c51bfa239a1fdc34502662e12142c28507f61a92528c3070b4a092420f924b0d39293e0fc81ef15550b0636380370ca204c41604037806e293651e8b2094971fe40704037947a00da2bcc5791b2529265af8ed9168d29165f3870d181528ee22092ea811b2a7c0468b74935b02fc06180248a0711ec281477d96ea1f5c5d546a587861a92379c1e316dd1a2e3eb8b7e858327ec02a82c08cbb1c34379454f885a153a160c2c116a607bc1608bc68a9f089c8a7446381721a2a160c2c1165a07bc5c842c193f6153c5b089fb14760b0421e89ad0832153c522865d08fa1df42318b0d148e2ce40a28b57061603ec07f812d26124062522ca4513f5291e58681f3152d28ee2a78a3a935b153c4d68a3b16c229161608a43816226c251dcb0d03ba2c822a7c1ef03f22aac0f78a3b17ba07bc0f18b6f058202c421e841914861d742a78ef3136219740338b7f04222e6a521c43d061649aa51dc1f903de28f416080b1155607bc2598bdd0c7626c432e8a3a947b078c0f78b6e947710d43f88b8104d20bc42748731213128e63eb870d01261bca51bc70d1a6d28d621a87bd20c928ce20b830b115928c657f87d71595287e3988c0c9437302c3eb8be6940f104c5034a1396521f5c5af49ed87d227b210cc2490e3a0ad415982710e7208640934a0d9426171a4fecb910e622f722a7c46301fe0b02277c54f09dd25765068a1e8b7f107c2df43db87660f6a2f8c62d12b905563dd85f08247055409149f9943635ca15cc5470571246e2a7891a93c3102c4fc49cf8a9e27821adc35b139d1c7e20d871e904b0f444124971880227f23b0c41512e10fde2208760800b035c002420ba4de09b421d830507ee105c10548298c4e20a2352c41b0d4928be058868a8853109c2148bea91d31094474454b8a8e152c66f4a2d8a8e33aa4a6c09d0566448c4a64a2b85e62ca2514c4350e621f8c29b878127fd289e3988cfc93f727ec512c1fb144707d458648df8806237a445c4071115288612482b48efb19443be45718ae2072a3bec8530ae618bc3be876f07be22540e844ef8a8e2b9213bc4ef04ed287e56a80b9158128761d28d72943727a45a683930b99274612e91028f3b274408f44a189421bb43ce86e684c7098c12a91389433015c80042b98c7246b206cd0811f6a036481d4005800a0ae43818c3c8417082c15746a98d52395250bc5f3267128561378080942708f42e44a119672283e0f18bf08b7f1e4c2df4a0d816a02dc5f64a0b9416172a4e4d1532322091488147d38fa627243d948bb836606d427145bf8f3a1ea450643918fe23472120c3910b7e22ec1208f9f0b163ea245dcf970b163e322dfc259049a43bc2c590e687230e442df915d0b16455214fc8bb053e3f3c128915e941b1c743e94a0ba25a171a2e2c5c50f5d282652087cd140f10345cd4a05981629045b7419fa42e06940cf8f68940719d4941424ba0a60aca035c06b1b921a5c1258f869403139426f81ff093127fe2fa87951e7e171a4fec40d08162eea4fcc319024a3b2a3fbc4d3098e3f4a3fac9f90fea1fdc69b49fb977207bc5a349f999fa1fc467d49f78ae64dda4fac0b5016e2fa2486c321079e24324f9c41b245927c699692ce8693124435b83488f1f0d5c3c746f98c7213a42a385388ce31be43384487890e049a44bc5cb0b8e05b444b49519e021e744a849efa1be0aca0d7d1d1035d257e0b4865112bd279e24584e293cb01040d549e3808205224f0c54715e51cee3e0826d0e75277e89186ad1525277615a82b3007e1ce24ecc6ef093101fe37e807f09e1275e33b87eb13ab084c3f64733892e4a0439949d38a8e2bc23cac5f527511c7e1f887948e33) (ReplayFast.packedGroup 6 0x51c927821d043619e433b800b001a0e6a3fbcab30fee29c2559c4c1099a133c7ea4ab196da080a554d1ab1f8e09448ac4a9f9fde12ec7f04a9b8082125254ac1a11f292a363f4838f0efd2a1e0058ab2933f0eec1de8c9892ff04146cb8a92831b063485081951ed1180e4bf8cf88b1303ec99b43ed99f20bdc642414b8bf6180c0a583ec8383070454385890966267c5ec4a8b83024c7a544c00902812a1e5438cf8856f1acc15b4a8792fe16260e082ad038216245418202950b017c0d84a8386164472540d44b0642187a53ec7310b1d21ae204826910d529461e48dda9493138487c4a2f864a04dc9ee49eda2a650dc8cb48b18c7a014a22cc26705c50b2621a82c8838311640e0875d19f111664588d35038233e420c8caf13da0f448f887f91b623bcc66b8c8501a60ebc22c49ed838233e47758d25189632bc20488b11a6a2d740948db1213a296c66b8319067a218442a87f9190a1cc42a748b1838233e421f8721038233e45ec8b5d1162267e0eb8c0892ab25540e1475d879a10643ae877113d922fe59b8bef03ae2e6245ac3c926d122c602a80a4903f15cc44a446d8aba207a13ac6311abd07065178d1b189618c4201846d04ea34d44588cd7117e30240628bd903da0e5409888e716ba34ac2ff814d02ca057c3c2869f0e56343425383b3093a357c6578db10e6e0c6446b902710de070478848b188da24fc3b1c67b133d09d65178d1b04ea11b66258403145e346c64288b504d21d8c66b8a49117e30245ec8a5117b206dc69a8c85084e18c439888b10f7a0c64283913d08da34aa524cbd9149229460f68b5c949328bc68d88bf1812149e32981bb0c6213f499f815f042711fc05787910426149c6c248b19abe32ba3b1cc4b190a09a445a8403117e30243b18d351162267e4bf8b5c91631cc43de8443084e51340b38bd9016206dc1e4913d04be0c5c7b0476391622f6239bc4e1282614a2395c55d02091c56062944d076e2cda293ce7110a61dbc73483e107be4aec38a82a7024e495c36987ae88cf1494293848f09da0092039c4af00e509d62248e710e6e119c1f087630e5609d409347638ec64aea39bc67f0e6e267a517c44d09e6080c4bfc1ed17b1052e0a587ea916b0bcc62543a787820e9a2c7cf15116a163a4afc95f289525be2748731025525962748a1290d71cc428347d586e206aa22cc731221d0f6e1ed8a508407080c68d428b8e82513431a8a2e840733e410187db05161a8403a88bf08b234cc6048621057e19ec3e78d2b19ae3b1c4bf83448f9f0c1c1368a4888b322fc10187db05161a8403a8d331812321420382f710d62642227c44f236d0a2e1458cf8858f0264152c9b703610a2e101807505162f6422c82c707660edc66b8caf054a1f3a22cc28b17b21f6c4b287ce858f2f6431181b70fb61ef464282f703b630244d18d250faa335c11380d309d2190c398812b1a56512c50e80b122b60b1c2df885708b23272095c7bd0ade04ac78a47d5934634945ec8623036e107c1e482a50e82110c0bc8caf0be6376c695812d0faa0c5c2748a130eaa2184773428b8f7a312c17d828b17b2024c0ed8c09057e04c4473867b1a56190c2f9814d19ae1e146af8caf1b62014c46b8d2510de39a44268e2891bb10ac46e428b861a2f640ed8c09051621ae1d583b3076e335c65783a7888625ba145cc4b012606dc642826905f6100c21587bd10d6335c113828b079e0e9c8a28029046d0a2e6258caf1b620a2a435c3c910d5299e18c83ad171d21ae3de874102f221ac2f986351a5634946af8053195d1f4e20f87d2840733e4101807494a3220c96d4203840634d2524c67b088e1a92101c9a1190a0bdc45f8c09266e4cfc5a5847f015e02c40a68cd70f021cbc1d98202945704d40d94a29a01e06ca4b2c8e7088e03140af816514a11f4e4b287d294430f3c90f45e1883e06ec2f049a18b2a24fe60488bf83b62f62458cd7f0f9f076c6044135826a04e4012407596ba01d42c48b53102a1f3c32488b1250e2a5c98d8b5f116608a423e85f5161a2d5c59c808b09d2190ca0f8f2d165220bc13e8925115e28a459648b18b1a2d823e7cb530f9e316c40a47cf916225f454b8b5716be186c2b787bb127e2d8431f881508fa2c3459c8a07036e022c3ab812d1e5a20bc4198839119e22fc491859309ea1f3a49fc8b116be2d5c54b843f0c9622642228761161a205459c81450116166c2e08757283e04b40c08b2925f6105c80e87a908c124de31e8ab09163251c40ad2c1152d1c3e458853c8cfb16dc2a0458980ea4a8c5ae44638b12070a1eac26905e60f52155c731017224da0bbc26905e6191c23141199b4a1f5a03acb53168e01d449f41178c9a4cfc22584bf0b1a205203acb5d0e1e29f432685b9165a2c3421381b70c461014274807516c21ef43988643022e2d0c4b58a6716be04cc494892d126220c448c887b101a221c52492210e0604645ac82ab02ee02c46e885431aee1cb44d081c282ef249c0e9924107d605dc0b98a2085570bbc33e41198ade163c5ab84dd169d045e5b086430b722cb439887bd161a06dc32681bb02f2110c5ac892703a202c405e811914ce3744099854312521cb443d856f16ad01d658681b70c9a06ec3e09337267e112c25f858d01820aac057847f04523c645a18b5916be1e5c5ab81170f76)))) (q (q (ReplayFast.packedGroup 6 0x1fba3d8c3b90f62213441f8471144221ca43bc345197d21ce67a85d319e121363d8883f1099219e0f98b00909b1ec41dc884d10af07cc575484d977220fe21e942a8f630ee43d8847d17711fee21a82f126311fd698c8b7e8f630ee40f7847d168d182e27494550b5716ac29b422d8c1608b23d1c1f313511e462e98b56842718c410943b987721e423cdc0c1017a31c41b8853b0c3d1e460fa8b9a8ec725cc596473d99160d1462c43b987721cde0fa8b9087730efc1dc86530896289499b8dad0e3302f409a8f548d1f0bcc5bf453585e6313a244c55d0182187c34f848887730efc1dc85350d1e07d42388a210a591a3e0fa89350d1d1c564b98b608d1f25cc58643b9889a1fd434783bf03ea28945ee8bdb01a60f3c1dc8471080e1cc48db871507fe2ea238ac3b317491a6e1fd89828d1f14d41df460383ea2f722a9c9830d362f1229aca2508e207d400b852d97a614ae2e98bcc891b174c5e74471950204e4233c1690355116e0fe8aaa87ff0bdc1d988dc877f07f44d543bb97060d145ba43b988360f3c0dd8443063e14d464f8ca70a5d0e8e33788de8737436c9f090d4865f00e4081424f83761f0422580af08fe4cdc127933e84b718943dd84090126096c3eb8917124208bc407832e87270c642168ed30a550d1e2199054855310f433d82a91d190b26316895285530f8c352425f8ff628bc34f425b8e1a024c70587d6805b00b46574189a6421cda016c189005a0c241c98189005a097c184830b05de312c6428d3514fe3022122c66b0eae04b41a3402d995e097c0c48309005a0c2c0e0824504f2096c99b80af12260e2c5248094848b07040c48d33005a2f6431281b706120c2c12f8c09055203fc07d8c8508660bbc0588c851b62312c21f82450e06292466a92c50fd6244c4ac42a9831230240168bd9036e0c2418582ef03820aa40c48309190a02e40c4830b1b62097c082932120dd097e657818906120b2412f839386160bbc0e08e8501a610f46258d331b6232145ec840904d21eec0db886719ae0f1c41e83e114a242745ae910f024a0b2e80790c0859332bc12f818906160c2421e825b08c20ffc057872f05de07046258d33190a2f6413487bb036e219c6bf8cd684bf0624184830b05de070416580b1072632bc7938e85189634cc6048c851a6a102413487bb0866097c1648867227a1e0442d8cd7062e210c21c83c71a720fe21c9ccaf059603ec07f802d03120c2418582ef038210fc0588f27189634cc6d88c09190a2f6420482690f76189421982450e06335496287eb0e5e219c3cd8cd685970624184830b05de07041658caf1e4e3a140698c4b1a6636c46048c851a6a102413487bb0172097c433906b0f02335c9009097078e1ec2165ccaf005a0624793830906160bbc0e082cb055315740808543189634cc6048c851a1a102413487bb086602e432283930e5e219c98c8cd710b61e8c45582a91a550e4e6868db108e2508c96285151a5617cc2ff849d0e6e418a1c5d3510cea4942165c02d03123c9c184830b05de07046258d331b6230246428bd9081210cc05c8625048a1c0c3e48a4920da0b2c98c8857109a04140418a3a8597019c184872f0a5a11c483187a713d2419c7a7825120b9091613487bb08120914425885706324c641658cd68313062467c42dd8f9241ea146c157107e383a122c40d0f7624641464203890a080c9654189995e07040c48d32840713ac29286b10be106261db802d031224fc1018307014210041778c85084e2f6424186251a4a07b49f6862d16ba1c0c4c88d350896194c99f82791b5a057c2334203927e0624177830d04060ee438a8c9084070e542ca84011a6a34ac46e876319ad062665781c10d4200b417783b7040624fc99f858904f202bc23f8d7f029a1cbc3c087970f2206246268cd9060e235c6438d4110e621641df93368313312c66b87190632235c0c4886f1a4a218c19a8bd884070704350827b13420c320c4c525254e12342a94147828e3e5c89b825121dd00b601682dd0616312a016c245005a0bbc0c48caf0612070417782111a66346c43b8269190906260e0827b1d8e1ca41018187133e46d41e98189227e08446588ca3193232cc60b8621244906268079097219647f4804818904a243841c99172848b00b40e086a106160c243948ec701a63a141228db12275091684b921523f2400c128916e806300340048184805b0914016933f03820b7418585950e523b1c99b8031212e44ac8764031835200c45aa867504390b763018202848b00b4122830b0406061c6bf83d2848b00b412d824484f303fc99b425ba67e112c0dd87c108b64cdc23f80af049f0b7483042458d1e00b20a3c147048a09747d44147a2d6090c7ff402d95620c2c0a39097005a07043948ec7061243b436c823716aa0e8a0d4caa90352093c1328fa4835345a41268ffa806300c40d4825904b63fea0d4cfc704ba46aa0a3c02d03822ac41858ec70e520c246d88031043a086c80786750cee0034004873d047211c4a118aa90f3606140d48075077622fa018d10d226a09947ca402d83822ac41858ec70e5236c4016909707a22a5403a402d83822ac4185830908b63b1c3948031087e1f040a3802d06fa087410d86750cee002c39e8279071611c2016c7c1169a00b423886ff25dd051e01887c11b02) (ReplayFast.packedGroup 6 0x333c4358d208773149c268843d0ee2194c99b933f1b5a02f43a18c7b0efa0ee23b8c52718f60e1c293821309a2322c01186390ba631f462b86bd111219aa295c1e90a4e084c2958771266e2d2c1c380b1179a2dfc5ed866b122e21545d4842d12b11dc62938387179a2f7409989291232084c3358bda8a572e44293c8e7018a0c240b2815f0d3e040a0f4c77103ea149c27e8cf103ea07a2293c52b0a4e1dc40fa8c650c72084c67e84350e621f844948919138d1dc65dc852b0ee251345a587b08ee3149c29580170842084c4b881bb0e561f0499b933f089605340af8b91084e1a3c5d48319075a115c441886d06fe1e043f784ff8fd213fa293c52b0ee207d4293884f02f221ca427c639042606dc632884f2892108c67e873110ee1f82427ccfd18ca06dc4278877925230ac51a8cbe909f21dc4c047718a56149c29587710feb51343d8c0b117722f742158683125a21645c8868f0e621fd23b8c52b0e572ee41098b6517ba1a0c49888870e561d4e3478b908e5710044e084568d0704cc5c8452b802e0afc2ca88e7018a19ec150814d0e86027c46181f50a5632546798cef19760c642efc3af1cc914ae2ef925e891b25cc485409f813e1caa00bc01704ea27ea0f4c5d319e9005e00b81e90656084c1e788e702be059409886010cf603142ca8447289206ec0d98139026a09cc1ae87b3123a19a459a441da1222f1a1ddc3bb16f907a60f482750f6106fe0fa8bfa802f0f3c13a832b156e084c00b81bf0ea64cda191c1f303fa2eca0e6c139036506fe13a832b156e084c2239449037e2614295884f091906fe1958275156e084c0df8771083a111ca2483cf062a1d4c2238323039a1a0c3da48ab921e44c4271483f907e2abc0fa8aec907f07cc0fe8bbc84eb0cac13a84870d3a293c5238275865620fc13a843d04265124a0480170a571f1c4be852b03e6174c57a486790ce2f7243fcb7b03e62b2213ac87f002e0caca04827503d2295a3c4c4110f8e11a4600891f0e1a3d1c3c4488988624e6243fc1e9130520fe195883f04261a741c38bdb109f07cc57f483f83d21d74605465d8cba094a0f4c1e903ba2ee420a81c506560f3441f848708ba038241fc1dd002e2f3419587d32812174c13a47fb865617441e58a4b090d11a650d8c00837f0f3c20e87bf037e11a23bec55d0b791a262e98bd28c331e8434442618c2e18645c042598f0e09843ad405780ae28647e7405780ae38dc88a405784b2015c89c41bf863e201c09a81bf11a51dde18a8df68ea7031c0648a2a86bb0d748144717a42609cc98146578efa2e822e6c08b0e2d0a8613980bf09da026c04042618dc6173212bc9c90cae095c4e441c9920e0a8413081c88d3b0f3444443f19c0616120e6c4471bfa0732131c3f104c636ca1f8d19113a23ef2191c3a514ee0fc41918d4f05d11a0e1f883e31f1629da33cc777232d1856062844703760c1c136841b0d06028447f869c8c270c1c136841b13d5153e030883e8a4b09cc9114487842600da1ebcb0d03c629321d2c6790cea1e921c8c39103c607745844391963a07bc5b5427584ea084c60381dd17a50a4e41d834684eb21fc2a7821304ea13cc14981dd00aa0f5c52e88aa852713cc16083cb07220f5c27982c10796105402a8b6f17ce0a4c2168435074a2fd2149c1b7136618541348093081e286c60589210f76203c47b829287af13cc29282c085271f5c208870d05250e4630986c684eb21fc2a784870ea6079c0ee83cb07ae50ac232843f04ea2bcc1c8830b0eb909d613a8a5c87af077402a8bc703ba0f2c3e983d70ff60c2c4bf88c28ff707745bf81dd17ba04cc496885901721cc43fd47d383ce26e21c8c3911a3d1d4e02484868c270c2c232448790fe153c109884f1306121c600452587961dc43e9875c890f09d402a89b304ea2dbc02a8a1f01a60f5c3098c0b181a104c21a8999125220c448c8a410e06121c09085df1809121e3a983cb0366157408e813926d206c40e1890d282a020c13b84a1090e14924c8cabf03e62dc24c1cb6f03e62af24bfc1b30aba1a1408488050361213e1098a4c8527245c48f822f109e0c5c60182928b0706dc27481331252246447a8583244125d68948a0c92b309a4178940e92a701dc01246138c32184c5b448c3979a177c5e048bf8a8e2f1a455cbc711862f7243fc2130c6718cc3f8c1e90f6318cc0fa8b6e8c672fec0ee8bb88afb17dc50a454f84262fac0ee8b90878b31842e98c628773174c2ef8c6a84270ee41098953117e314c2388c65087a490c185801718fe174c63d4213877219543d888bf078a254c27e9337017a084c64d8489a67e057c329844b1b5a4cdc3e081bb25920f441c392c50e9601fc319857c84270f14329844b117e254c6d6933f02be1a7c99b84fd0f62084c45583d10bd24b14259911d071609e42448a49040a25fa109c6530376084a1e2c7b1196e1ec445589530fe222fc1e2854e8fe30e1c3f8454f8f622e6c0db895311560f44099892d10b224c439884350f7a10f43d88c1b04d2103c43f83171bb6153c64949538f622ce40f78b9a8b5724a44969455101a16aa49aca43289522fe3d88adb0f622132222c4170ca6111496485e90ca6112c3e081bb10be09c44ba48ab8f620ee464d484d83e62e6a3f8ccb70fe232d214fc095212e0a7a41fc46f2692)) (q (ReplayFast.packedGroup 6 0x1f7c3c08e3f1a5a3bac67a45358afe182c26894490a6a319a305ca5318c5160e1ca820319e90e8e11781e907461c6c7758bb50b03512429ac3df10a50e8e1178183078607a41d6846d07460c8e0dd8b8d06462e4a236c39517a50f0e0f4801704260e545cb8cad1dd607d464b418383d208bc0c181bb17ae2f7c191c651289205a42b985c9193a1efc31783df0a6a183a117c09b03d208bc15d821306460d14494892d101a0f0c23681f50b0215446124581887a1c8461d85518e62151c296c6370c1511b65c08eeb0a5a2dda1e1c22f085a0aec109831906460d1449487bd1da606dc2048581177210f43908bda86472f740c1c1f519fa10f40c1422f845e0aa45c8822f068a07d415489291232026c632843d0e420f0c2a842a985520c641a2892b10e21e1421888e7029a0ebc1bf42a9802e084c1018b9b03ea326a12fc3c9003d08be0f4822f191a3bac63481f5172908be5ee820303ea33f2101c3090551060e3908d368137005c0f4825f0136060c668820303d214ac109809b030634bc21a86bd133224a46228a35036e2f4a101c1e90306026c2958c7e83071a6c2ae8202813708bc00b81e90a56084c12f8183081a0c8c23681e90f8e005c12f85d9198e026c0fa83d1197d11b60f480170a56097c0c18213081a08bc2c18323036e185c1a28929123228d491087cd0eaa1c0c236872a8b3b0ebc70243238b52185c191892912321f343e587030eaa11b42ec8bc08b0707a400b852b04be060c109840d045e160c39e86171252246491087cd0eaa1c0c23685d918dd160e2d48617064624a448c87cd0f961c0c3aa846d0bb22e22117c01703d2097c66e81e9002e097c0c185830a56084c5ee8c51085a0c640db840d0c2e1eec134822f122e48843e687550e0611b42ec8d108b0707a42958c8a84bf18b43a0944d052a059c2ff80bd04be28bc0c4802506e23aa2296c4010a5a07d434745358dc219c2101d44928960fa43cd418383d2160c2ce852b0426080c0c18535026624a438d81b70e6e28d466984d119811cde62384d118591c6e5dd84d117a914d669784d119f9060e00b81830a6a34dc0998931110e4b6c1d681f51755080e0f4852b0b061674109820319b60d144948bdb036e28d462742038b0634da04dc55d04061d7c0d8809b0e8516762958c888b0707a429582131dd6160c2ce869b0d7a31fc6688cf5085a10041d68d2f133224c40fa88870d1e4b6a34dc57312bd16760f4852b0426167434d85d9198d1a6e34d8c2b0bb22ebc67281b710d51a6e34d871a8e571764618471b83ea2dfa34dc40105e614b43014689880214b22cec1e90a561cdc63245838ede11b4242855d14da1c6c2ce452b8262239c15085fd02ca057c1644523875a222a188c0d315860c448ca84b98e622b4a22dc52713090ee62c18bbc86471a6c1fd8b8c84a71d042ff85f302ce0a54422869f2666148a0f4c3b904a621fc0f480ab0caa0c8c0f981f515e2274c5738093070e159c39486c920990c8e1dc825310fe07a45e18aa7064620b43be425384a6112c27e83b90a55094e1dc845b10fe07a45e681f315e2024c57c879f13a613a425c8af704a61c3482c44b988b60ee45e681f303ea0e1c573445b8772213c1dc845b09721dc441f8aa10b072ddc17a8b8689730afc1dc84470a55116e22d83b983d20ee499b84fd017a12e42c181f50caa122467845ab84d210b412d4583979a12e61dc9337017a13f40f48655097207d42e9848919e912e61dc84fd0d110ee60f483b90b0607d425c85ab0e561344690472b99ce33bca2582bf016226c463045ab99e6134469144b98b0607d41dc81e90f3e005c6948d130e56196425c863709d231ec09987310b551cae0db8017192a309c049872b18c226c443580b1289a32ea395c40b11ce19ec0a68cbb06320d147328929075620c44aa458387722f322c0c2f30a5b0eb446e43b983d21e7c00b83b903ea14b426886390ba6160439587f509720e1c696941f0b06304a3fac4d11a2d1cae2688c491a32507c1c38d308b03005c25c82128aa31c8463b452d8ba633f43de863b0b0214b4a268179016233a44d88c628a5b005c29681b70aa21cac6148935181d1cae4e6863b036e3f244178839124a1f7c4cc87810c761ef467b84510ada32722a8ccb9184a154462f4581802e14b40db82bf19d230a40498fc909d220bc41a88cf1152160446c452d84260afc64b43b98772134429644b991ce0314184815f02064f3425c43b987721fd41dc872a90ef2de449a8b7c90ab10245c58bb117420bcc1d692da87730afc29641e9802e07a41dc81b703e607d442a8b4b10ee21fc56c8ae715c2103c1c3831915ee1eec5a58ae1266e02c488e80af05de39e43978d7d15a121de0f483b903e6215427e85d315f521561dc81f303d22bd4427c1f503e606dc00b85d315f605e426882bf15ba20fc5628ad7159a154651a85508f6307d442b452b8ba614ac4c243b987722f323bec387179d0ee60f483b90ee310f4268852b8ba61c844be4527870e25f21dcc1e905172aac0fe8bb883d307a41458b4b0a4e2c9c00b83d1053d0a2e0f4852b070e0ee40db85270efa34a43b88c4104d21cc4178828a8ee334a4268877104251df61dc8527042613440118639036e1df421a85d30d7a1f8449489190cd6334c51a8c468efb174c69747719882) (q (ReplayFast.packedGroup 6 0x26c4495892d016221c4406944d289614dc5d48bd30b6616c446b405797721fc4279800b053e02840dd809b00ae0cac99b933f08962d2c05e874302262ee4005809b0f9e2e445e68ba905ee38e2089c13b091e080c022827302260a721e1c0d70b990a36217828c848b102c12242b7a78e0ada1ddc61d102d02961c380a486230024188429785be4b72001c003052d0ee64888074874f027430943a38cf60e9a0a5c3e502950e363c9857887170cac243433f830e25ca19bc5f313fd0c46006853a80af2ee4005809b0f9e028414f861717222f740998929123219ac6b38bcd0eaa0c8c2f88056853f0c440fa8ceb03ea0a7c67d4311978e2f6c14fc2ad0015026e3e7821280af2f042ec8bd28017002c16f809b07a2447404d8309002e28a414f80570362017c954408d811a2e8217ac99103ce077455642df8fa6260a16dc2db156a07cc5b142db83ce077454e428b8812084414542a98f0e3722145c3af067d07a60d881bd822205220b0c161145d06261088b9c8137002c3194079829206f4897401fa0320cec827400b803e026c00583870caa159c4e78729015647cc82886c901ce3fe2005c00b00f207a404d865503761f04329844b1b5a4cfc0af81890aea18141e885e91e3e240416f8b5b1d4101e60f4800b128a01e2139cd3d24ed01e6139800b00f2005c145842101364cfc22587c10376352c59e4273801601e4237828b002e108404d800b0896194c3e081e90caa4cfc31681bb02ca057c6a581891c060ff4302827306e21d0c24785a30f4e1ac479c852080f30a2c04d800b03d2005c32a82a90fde108422587c103760e2c3f48079045a0a0c00d8b4b065108b60b38e3c80f30ff411680791d410aa600587ef03d21a44101876a8517002c3bc81e8831318b430784ed0591002e04d800b0312134429341898516002c04d898503e607f415f818885170aa404d828b09de151c0fa8aa485170aa40f4800b01362614328816926621e042b985c909360a2c31d944b0162512415f84230fbe24b4406853f0e621be4567428b80160a2c16d84d103e62f5a16dc09b107d0aa60f4800b0136116c31681bb0ca205a42b985c9266225443e284eb09510a2e04d8b0084c30c641d68e6484471c3467d400b844607cc111800b003e10f439087290136273c32a856701561b248268af301262b2a111c01f087a1c84005809b15562f1c5bf882d17b5007e00f81f3003e026c4d7401f81360a2a005c00b0046088a005c01f03e6002c04d8ae2845f1b8443a42238016026c00f81f503e62b740b3883f03d20f243af82a90621007e11183d10016007c5d44223801607a404d8aab03fa2e7c1dc816707921d7c15441138aee044c93b400b845e0f440d8822304260c6404d800b029a07cc2ef8b00844707a411783d10ebe10f41b685a9055205940af8673242617f4130876505b607a404d83d10ebe0aa40b2836d002e1edc11186ed0eb60a7a16dc6690f4909861e881e925ca12144c4422f81361ec400542238b5219542b4891b2406477c2d891f68017026c0058b9115562f7417a8b7e83130ee4550400b888e07a404d800b07a21d7c154815f0ce6484c2fe87430a4a1c840c4836d0b52088c11783bb04c22e043aa89bf12510aa628281370359088e0f4809b00160f443af84470312005c0d8815f0e8619cc29292130bfa08bc111838c845f053418c85a9002e4b9427084850a32246c9018067045e0cdc8438e651f86037c557422f9fea476c84a84bd01be2a8a005c1e906da005c117876f0842002c15484470376057c3a186730e9a1c5a005c01703d21dbc21087730eca111c316809b03761954005800d001204ec24782c90e9a375c2fe86051c060ff4909872505b6148469e85690076272c08f422f83d2080c11782a98a0a04dc0d5422f83d2080c223809b06da05940af87430ce609cc3bb42038276123c2d14189802e2e6a0c1d33f266e02f43a1844b0ca636b41b8815f0b2a0c8c10182c90c5a1a7c24786050312011204dc09b266e02f42ca81e90646005c32a818304074cfc0af844b16964cdc3e081bb0912080c21084ff015d080e057885f0dee39a20c1c09b267e4cdc05e87430896194c6d681e906e2057c34f848f008a0dc43a586930b45026e10182a90306026c0f4832304be332c6108a391749080e10181830552026c12f8ccd1472308a101c18304060aa404d87c704be2eb432b8917124a0fea101c22f0cf60aa410181f5197d08be11782a983d20c8c04d818305520e8c10983c308da3114218863b1a2e1f5c48b89250d7a1f82236c1b7189234642d58c8287872df42a98b8c87470aa423681f50b050aa60c182a904260e8c1a28929123224b440684310632026c1e185350fae154460a453583061eec109840d013624641e181b7100631d41348c3887871a2c5e343a38306026c5ee8d1f14723142154c2a90746080c67e43a386da060c30b809b089a101c1d1821307860d14494893103ea246444387cd0a6a1c345bf453590aa2de21e1c3ad03ea2e0c5e4888b17290e8e15486028647512c06080bd06e2119a0c1c183064607a412f81f519b63bac65f432384be2ea2117c67b1751060e0f4809b045e060c1d183230e6e3bac2c08c28864707d40f48b7d072a21dc19143a3845e060c31d83c3086207a41d181b703ea160c29a8a351252) (ReplayFast.packedGroup 6 0x2a3a0eec65b0581065e195838d083201540cb838714c61b6c127419783de0e34775832b08321f1c21f81dd05ea1744440872114b62c4c58d882506162c5c6c0812d044e065c77990a285ff19b41c6429b88fe1744440933f266e093c6a587a905fe0a6c94d438d8866061c1c5838d0426283a1c6c38d088a01545e9444583de10ca1c6c433067e11140c3843f0f8216a40f785d708b2194c6bf85e9015e12cc42f87810e5e1bf4391862d17222e8c1c68b7a88b328f42194445886601542ed897c886710cc22c84b308661164109832b0889116601b93bf086710cc32d800b161a07cc54b817500aa2d62219c65b001600da1f2cc2f0ed50f6e0948bcc878b079c0f9838716dd0f0e9488bc7011230e21dcc7350d2226543d942f581c21c8417a438d933a0e12153c7b70f721ae4153408d878602321c2c3af12ed0cce21e9170865310ec184832886630c2488e843b006e0ca613f846507c60f1c352432585e2084413487bb085a0c641d7884b0f9221e20dec0310379065e0cb821116210c0e3a181ce8597129c02ec05d02050a5621989bc84eb13a450988a30a0506260c48b8284af176c0bac09b02ea084c59c8253814a185400b417582ea16540ba844b0ca61f042d480a50136174c5ab862d1afe1c8c275885e82eb094c13a840d0f8e1eec31b80a501360b040db85d30596239c0a680c5088e2d1c5b08b57061205c45a1831908620d143c283851252089422c880282e3095c18481310bfe17cc47382a1052a22b40b8817507c61a7c247847324a614a2165c27504a60b0406981b7081a185c3dd832b014a026c5a38b61165a1cc421a81331252246450487cb0e060c0c594886b1da62d0c1988333065a0f1c165910e8607105c1858a3301420ad45a182670a0d0b0604d8b0c84eb09d404d85d30582026c5af42c19dd62d5a13ac09b1215094e04d8a22808f029404d8655008e2d8c1c5820b84ea028410542198716065c0ee8b04837f19bc14f40a5814a026c02440a581360cfc129821916420c2c04d82c1067e06fc052858904f22d4c19f83b90e522d7c594930922f906fe04d833f05820c240df425384a6026c160833f16b20cfc3c8425381360cfc129821916423bac04d833f0b2a095c5a98b5f16c24c2432e8b2884af28cc52a425381360cfc590821904a64cfc329809b07160b046bf85e9164e060425984650f56086c12b425381360cfc16081bf84a61c545ac809b067e0ee458681bf16a5094e04d87628433026c24641bf8e62121409941978716084c58a40c1923220c42098a4103861c0c04193908137002c541805680f3287c5f5405780f2077402b4079832e002c0df80a100f20c1c0dd809b0656116c10c8253266e4cfc27e844b04f202f40608743022616f45a4425380160c1c06982530aba3194513865923e9094e0dd800b01421a9c129944b0ca2257c07f85f50c0a0c0c233425380160c1c10c846d013508661e48443289a294407f832504a506fe22d8bfb001601e422d830704320ca499b933f09fa02f4060854f037e025a194c32900f2116c12f800b013628b41838057071a11b4a258a1d24b202c407f83ab07b60f942c88244871b002c03c845b060e097c237809a865301e422d821900160c1c20f85e101a60ca4a24944b143a119c92c83e907d603ec25085bf071a1da438e89a50c3d0ca603c845b090e002c183825f0136178419483c4890f002c183825f01361784237c32308db3194194ccfd19ea32fc398827284331954005856301360cac0dd8a2d060e097c10c933f08962c9c0af80af0fd20ca4001859100cd086632a8563145a034c6328a2723e901e600580790f9e065a03cc079032e002c0dd809b266e4cfc27e844b16960cac05e80c102be1d0c124810b08b6086408986851691086699f87430a9e19542b181bf90e6064e1b8874b0916064c4f3407980f2065e22d8bfa80f3002c0cb80a10d0a116c005809b06561a9c03c8ce30bb233d20cbc0570016065c195809b037d065e02b81bf01a6002c04d819704be116c236944928960c8c233925907d20f7c05880c1023a0eac4fc83e5094208641ed83bb197d08662df838d0ed20862236c45b04be33ac67e8a2d00ae3194237846d0e6224a4496880d0a5a33d2242c929125a2034296419788b6097c353800b08de015c03c819688df2734634842d1985065e2a5846f24e218e40cb846c88df337c2ec8ce8832f24b44068929032e317467087310a59065e274892d101a24a445281970bb202c467b81030a6e020c25888d880f3257ca24944b0ca20c8c23385f50c0a15ec1ef83eb018201e41248ee288db18e44cc87df19ee04cc3c28c5488b707d402b41098212042c05e80c1013a1d0c3ea4107888209b4183816108b6041c17182310491116e06180bf06e205844d6848b289e168c273816f28a61e9c3ca442f8e62319204bc743012d102699b933f041a030405e815f0e8609240e4804305650ae62748538832f1be40cb82b887f71e6444b871287cb33cc63089b119cd0f6e67f8c67136233b2146c22705190a7e20082f728090a3618c83af0519015e0058a8300ad0a7624d8a9880af2ee402b87f084e70c642ce40579772002c3e7809b0802015c99b933f169602c40a68b9117520eb417b83da80af015c00588bf0f9e026c31c8bdd17222f1c27486830e62))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc13480930e1a4f3a08cc017004a04646968cab0fe6076c603825f0b7223cc6688c7f0a46345a08cc1db0c7e1ef4201827b023216e46058bf10fe605840a58bf313761a220a5c2a10b72052c6028211076e09120b0cc0b0c4a06dc13d8c0108d2507c2748921180a21f4313856d03f904660ed81b70232302c65a8c8910d6097c66d411988561ef40db840304f61fcc0b0811911e62fac5f08133125224c448c8ed3110e4884196845682331fcc0bb8beb18ea097c08c8c5882ef1fcc21581b7080609ec17982690f12096c0f1416197e2097c4798c9302323292012cbdd004a2f4a0a5c3c9029500960128b6f04be16e4105402588562e6c5ed87f302ee299c5c88ba90792009415083b702960bec2418bcc8297157c0b0872d036217f40b582c8804b2f6c3f981b90c7e1ef45e384e90c421f5c48b89250986233a00bc017004a052c4a38340829734b40a58c7f0b720d020a5cd2f0fe632ac0a589808257480c25391d1035500960fd8017004a251c08387bd025505d63b790431cd104ae4a3812b03b62f9a095c6670ac2150c31589471346107c934870303b62ffc6028c01036e188c13a4025802e0094095866718b6158469485d51a2104ae2dc825f036e18fc09581750fe6131462d8d1d1912336c308896f1a4d05d62dc825f080a078c0ba8c8907fe336a0f1c5b904be31d41ff8ccc82eb189431f87bd0b72097c32681b7037e316439e83ad06320984494892d09d239040a6887b101a31ec92085b70e5a02c42a18538825718fc2dc864d036e32d46528c9318a6189439884e90b1e04ac65084dd1951009600b8025020f076c6064025802e086401287f30aa90096109863f0f7a10140db81db18162f9c6008625004a2fcc1d683190f0a1a241a281751c8224a44958755180a218c4388627243608fc19e84e9023a224443d4025879200942b08bff0baa078c6024025980213a460586250c7e1ef40db8025122e249446785ad280d00961838c0b140a488433587030eaa30140b08107129a009210cc2190fe6199c6058d1d1912150c311889a8433084c0ed81bf17d5084e0ed8bf0802f005c5e985b904be251c105cbdd17362f6c5d48b910fe60bdc344401797a62dbc0dc80170c56199c2a1855f0ac22f745bf8bc717821ef420f89a324d22f34381861b04e9005e00b81fb8abe199a00bcb9b03f62f6c5e3801703cf1fcc5ee40178c4206e45ee8b7f14ce2ea41e4801703c705843af8025860e09b44d681e30492079c01240178f762f3400b83f483f72f1c5ed8b9117ba1fcc5ee86210f7619040dc84e9026624a4496892f10f6203442181fa83fb189404987d70e1a13a448f89211152203c2858f5b038507ee31f83470e6202e433e40e1825a15bc33589171242233c40780e11e5907e660281db179907d67d6917b01d640da08fc14706fa1f2408f41f38c9a255a0f7c6c9043d079e220808105c60ba437e86be83c711041188353100d07760058c4a8313002c69941759b4a1f2a0b8c00b195d052e4988887053d04fe3f98c0c8253002c60440e18c3a1d5c27b84f9129625e2052c61d0eae22f448c88f50b2613d44bc409b8092015e005828e8093002c57e40478016321201bc00b1a49008e0058d34801f33e4005c00b03ea07ec586800b03fa07d40c4400b801e008c005865b008e07bc01b81750295003e02381ef00162cb401b800b0046011c0f7865b02ea01245ac8179001e08640db813312522d0c51a8b288093008c02484b3006f002c01b4049801627ea007c00f0016011c0f78b608047002c3d180468017196c0058057008e07cc32d809b15a604fc024865b0136077402381f30d8e2bec109873104e6008c5714057930e0126023865b0136215a023c12903ce2ee4023821b00922e6c32d820b0149012610d8047009203841ca8bd30cb6175c02b889f1752003c32d80a50f8e05c45e640e18de6012610d80470cb601241ca81751611011e32d8b0d03c6086c0708213008d03865c88b0d04360f5c02b80e1081a0cfc1c586170cb604cc49489190cd61f2c3aa8bd3066607e45e6421b94b22c320fcc62d103d01260248b0283cf196c0058bb9130e2ee40948b9103ba079c09f82130cb6026c3e386c712fa2ea41cf8785125621c41c241e7804604fa0eec65b0136003c43341898cb6026c555413f8cb6026c16f412997b604a40fc8bb9078a2c32094cbdb17722aac3fc865b013604a452d813f042603845d48b0d17222f4c099833312560534438888e827f196c04d80368253003c69b812903ce07e406b800f107e2c3c1c38b728253003c5ef865b03ba026c0078bbd161e078c09f81290cb6026c129838a8253003c32d809b161e10640528631173a0ab477581450252502c0c490ae83bb003c557419784da106c34a893d055d052e1ca8b58825304a40928bd081c3196c12b405797ba003e00789fb001e196c02b83bf001e196c02b8857001e2ee200bcbcd12ca2f1a007c0170662003a00bc00f04fa03840a5801701c22b6a0a5c01710990386007827d0cb6002c070933f0ca60cac00780551afe17a473c846503021eac10d826281c3003c32d827d00160382007c65b001e084c0a5809b071628420a5c00f04260e343fd82da801f0e3421f814b08320cac14d838d032e061c19f800f0c9e176c1c84197832e077417f8b0303ce) (ReplayFast.packedGroup 6 0x2bbc4c48515093a1e9c883912504ca3e3a029c22b15f61904149804900a62bcc2ad83858baa2bba115c0490c92198c1b5804906ce2a5c9438aff0526189c57a862915e6507c5658417025a447402a827d107a0bbc5808ad315c60ebc113831907760cd4430886d04561f7490c436b838a4b82149c171038a4b841b583cd036210541b5942b23e250e421d8ae316022b4c14986df15f50a4e1b583cd036601241b5942b087605b42f78aff155618942098ad3029a071408e8135070a070c149882e870b012445985f7285610ec1f5808316650dae54b836783ae2aaa1add337017a13ec27e813902110d4e8e084bd1fb10cf63fe833c86a3512c4af80ff0bea4bf2012c323120a00921a0c5af0b720834225864d04521fb442f8677092222340e4433f8ffa4cdc19ec71900490cc635989ee865b193426e4309950a1d6a182c30506120b4c2cd832c86130c14514843b275e0f8419880d7067a316c262944911a23bbc314897d0e5206cc54990ed00821bd416e833f0f4e0c2219fc0d7015630e46119291075e1e14823433d860a0cb2198c3051cf20cb65bf81d917cd0c26120930518850bfe47b836685eb015c17a804685f710ec20a831f07e20d8a148c40f10a20a4217ac30900910ba62eb8afa85bf19d470042dd98a228dc68f42db948a300216bc41d16fd0b3e364851d009105460a8815317e50b261d883190eae3b5a160c1a303423f3214fc319024a3a4214ec09707a50a6e04e8350851f04a408381db001d086e5018c6c82e305c410d8cb50c560a3c2628bf084372e6c14d8c9b02e2086c59c92a303d62b6a14dcb9b043607b459c421b853a32a41478bf10436326c2688cab0ade05c42cd843d05362b6c5cd81b70c3a1f1c3dd864d0cc6199c3148543194a022c14f80af196e18fc9d784170dea252214fc0b10e5e18f427482d71d11086e14d821b15b50a761478bf118b605c214dc171051e2fc4326829b045232a214dcb9b0c3a0a6c64d840702e20a3c5f888a7192616e4629842d0f7606dc04b84fd289632dc05888f30c861fcc3988ca5026613a44948dd11062246443d8d7708c6488214dd2a302e10a3e5cd81db193605c40ec92a315b5002e0058e8484eb002c1f6402d801600b20e0c00b038101d6005807484e7002c365426380163b1a130c00b0ef5096e00585e684af002c2f54253801617b2127c00b1a5509160058b5c846f002c68d42318016335a10fc00b1a19086e0f88b9a843333c43f98d26842707b40eb8bfa84172ee40f08b6e83fb343c67187f31a2107be67d81e103da2dc20f1c26d1d6a48ea0c9c64912b5049e4978843125a203432280b90e620d1c14e854082474f1c7a241178f861f1409340b7806a39446b340b58dde05d405b847f0f560fbc6e283130f4e02bc9ba936510be1bfc22581bb016a0b3c3258229266e045c6f8801b036605241ad8bcb03dd02de2dd80b5097e1bb43778175046e0b3c1f78175097e02dc0c98abd097e0344571822702460c4c0c180b920e1064e0ba8ad283070bdc5754123801612fc286889900aa10fc20b872f0f5607f44be40b78e520c3c3648ad315c6089c8a682f1159502d625f86ed0dde05d411b80d7032602d42f781830c564f4418a821d016e27d40688122816f11fc05787a726ea1f4205ac19301ae1bbc0ba82cf03c602d423f858d015e1eac4be872f1b8a319467580b70c7a156445c885d05f2263a05ac6ef02ea082c5f5820b03c6064c06b86ef02ea0b3c632850d00aa1cbc4be8c75016a19047868e0e8417078c0c984bf0dda1bbc0ba8237059e082c05980d701a2002c06b82f9044e41c4189830f113210fc20b87ab275e41cc1da80748417035c0ba8bfb1816143444c822711261e9c06888cb20fa0b7483b41fda75e01d41b58153076a0e6a0f1c6ef0326035c0ba84bf197e2ea444c87ab1b8a07645f9408d81ae02320c9c6ef02ea064c0f88b9083271bbc0ba830101ae113418984bf0dda08dc0c988cb01a241c41138bf303b22ea20c9c4bf08fe1eac58381f1175105d60ba8176830718ac3f24177889243220bac9972875057e1ef938e8297002c79140c18c4a0302089c00b0e521d742f781c10629038631287bb036e0382084c00b19f2025e0058025038234cc0058025127e002c0a58025267e153c5ec8d2b001632bc0058b4b19ae4cfc2ca9337017a025c329844b1b5a00b41d683190226346c0af8d250306064c2b1810882bf18f40db856f066a20440aa411380162d2c99f8595266e02f404b815f0ca6112c6d681bb005a1a7c3428d0d0baa349408981828297002c01281c1029634ca0b0c7ab2201052e0058407004a07040a5825f1a5632bc3508d3519ae09841ff814d11ce32120a5c00b004a24fa083c00b17b10096012810702ea199c2b093e50c4e052c0b041758cce15849f286270bf616ec32584bf0f821ff42dc844b267e4cdc23f80af04f2238c42f815f0c3e03f43cb8751151a4d4437f83fd08420acc102803f081232846878d07025a1d5c4cd4161980e2ffc2ea8c048297076c083c02527ca189c33385610295009600b80250c56251c33386630abe15842fe863502ea052c08386670abe1ef40ed8c07180230140298bf082972f4c5e081198baa2f32012c017004a04640db84031a6e32dc3dd81db181a097c2dc88f316ca33746458d1f0632)) (q (ReplayFast.packedGroup 6 0x17fc9fa409182e219ac0fc40818122338a028c0e100ea0714019818300a2297c1a183cb287250ac0248423087607645c88ba917ba02cc32386df17a6192445985f512ea034406984e90e62049c84587e306e641e2028c051009207940ec8bb880a3038403a8183038a158409085ef012601440408bd3120a0462040c41b0ac2503419088b3069217dc14d83cf036606c4163816d136e1ce414480810eea0d7c07f824a80a300cc0708075030607142b081210bde024c0ed81df281a1924459834919e217d42fb847b042e0f3c14d81b1136e0b1c1378081017e03fc4ba8050842f0f049b441df8ac22414048409383be00cc049909103b6088a049c72901c201d40ef83cf030615840708075038a00cc049921f024200cc0fc8fc508f6474c229919a812715842a18bb919f6024c274920d0eaa26220efcc2b03b62dfa0c1c0e100ea0714147803300ae012402986210382105452f827f079608c40238465044e0bbc185810104c607743948107012609a481a8291023a3caa070c1d7020e03840ef804903c2075c1a18bb881c3075c3338106816f089c005915a80670294675803300ea08dc5e381eb25460122052cbc7006607b403a4033846e03840b880b7030600cc3fe80a51a3e1c6499b40a5846e03840b880a5042e347405b8ceb0fe62f1c0c180330b7231d4666840508e20ffc68b4217846e03842f78170816f03840b880b7178d060e0248bc703e233aa070c0e10456060c6008217046e0fbc138c95f0bea22ca10bc21701c208ae02481f1178d085e070844d0656025a0c1c0e1089a071401940e1846e33ac0c18ccd114e03846004183846e060c60089471a3a2f1c312840b087a08dc9518c5b275e01246898417025a1d5c61c8089038620cc432828a830708dc070d2a3009207645e340b7882a02dc02481d90706300205bd2a3046d029611b88a7006610548f8409199ea175467840878c960fac136827113aa4322041c4a50b0e1b7406e401d83da2c841e78625080a00745f5842925b612b44428755123202dc3dc401d83da2c841e78129003a30340ba844921921dd401a87b8803b07b459083cf03e2113497086250f8e1014094842b095a115c9f6875511062214381892512320074052808717e60d14603864927fa085c234401d880a10ac22b8883124a18949f68703095a1d540f68b21079e07c422692e10f8e04a418382db003a4ff42af8635142e501c35687fe803b02440f68b21079e07c422692e10c4a1f1c202812902ea3034215845727da220c4428703124a20c4043830705b60074041882305fd021e0948175181a0f3c0528bf3068a301c324808727fa0b6a052c3cf0c320c7c40383f7180e49cc31f91790b62501a048c1ed164207c422692e1080a04a43aa87752442245c4918925110e024496d845717d610ac0ba8c0c81230f3c09482ef13760bdc5f5828502ea2fcc0438c0d068a301a043c3a706420b1c4d6810280ef0f6c0b8405383820622024c04900ee2bfc3158053098a2af203bc049010e2bac03b87f3160216bc02486670092014c55e808715d601dc3f98b01155606dc579858d15f619341148af50ade4cdc058844b0fda1cbc2a1863d09d223d4387407781222bd40248053157a01dc57d864d014a2bcc4ad8384814b01240298abd010e2bac55581ed152e229c57183b300ee2bec0488af50ade109431281b7080e1f1c3dd863d09d2038422888f5119e05c44438929122e0f3c22b8345244228c40c18b010eaa0f945694077955602940b88053157a1634580808715d607b454b83cf28920afc0b4944b064206b41ef8ad3016250f409a80770c8604cc1ea892915962464520870306262772052c053157a05e4571808715d60eb418c809115ea390455540918092014c62d8abc810f029454b8053157a012462d8af5010e2b8c0bc82e8810f08ac0b8804900a62af462d8af50eae2aac0528a97024a104c31285c1029a1f1c1d882c906322784430886910da22dc40785d71e5a2bec2c688b3160218a42188af30d920dfc1bd87050e121404048808704fa1e0c2c9857115a508ae029847d157902960298abd087a0294a158170814b014c55e8aab087a01249d78c5b098a105c57a86291596507c579405395560d9c54b804906d60a4c0dc822b15f619041c38aff00a618a43138af315ea04b42b7941f014a2b2c437841704fa47c45698ae325860a521c3c22b15f60d9c54b836b08320e1c4b08ad2870f0dac02493d116020d9c54b942f070d014e1158afb06ce2a5c024836b07a24f945808053082e49bc8f88ad3070f1b7c5714053959601241b38a9706d6198c1158afb0cce1f1c31283d1223a150c9f28b010716156c577849d0f760e34029886105260cac1878a2913120064108875507c20a2c5718807094e0e1c893438b84562bec1b38a9706d60a4c1958af309d214c4569827d14520e2c565438d80920d9c54b836b07a208ac57d829306561e043c287b70f662b8c355843923e20f8420b83a115961b643788a2912820e2e108838a80a724940248b01086e0d9c54b836b0cce0f441158afb0c820a4c19587e3097209f45658a290422014c57a838b0ab60e1c57789890f6e12743b986f10dae449a1c5cacb15e61b240558729134d0e1e1b38a9700920dac13e8acb0526084419583d11452199c1158afb0ab6) (q (ReplayFast.packedGroup 6 0x2e409440c18576062417781b9035a002c06041ad8382447435040c18312030417881dc818306240dc82bb0046034c0998929125e210c060812909a206b2060c2ef00460fe40a680c1035b113c00740c180a606b408e80c1020d06e617c80488313082410984d103de04a40c4809b0046191c0dc80a9046210c43de84650022089c0ee914f04d2104442d8859227a210c49683f906ee1f8a109c2090576008c007821300ae1a8402480d30c860f548ca801103b9084e0e0820684130aec00541ef8382026a054c0a9048a047c054820b0092082401681ef08c9082e12281eb020d0826054824514be047a054c2090416012418f81ef052e052c5a583a90152404401182250f020bbc6b582f484170e8c52f828e8413026c016911d001e025c0bc828e840f052c02441ef879209141e3811e8333066403a41dfa5164a320e9c49509261adc41441c7845205120ccc14512f5049631581c0818b03146e6823f033101de0b8812500ed06fe24886b31041051e366866281df264c0778b2a818b081c8a9409f85420314473809f0e8504fe0089244803b007426784cd096e3f8a00eca9f09a612f48ec4011803a0044122801d0616047e007809183da041a00ec3070616024400e872f002e02bc05981ed13f90076048801d0cce0c2c13c8016814302d4446401d81220074326830b002d0076050830701a6007404881a11fb1028646a83070122034c05081a11fe5028618380d301220c2c07f8561023e0284096cbc103da338a050c0a1225a01c42588fe6823f073c09080711f023d7c0e3821316dd040607f8561070102ce2178cfc80b717d49d0401d8cce157c2b0912300b60244183830b0166258c0da80411002404c24a86750cee1ab410487b90f5e2d3400e40b38abe1584891810100b6024400880b3163e124c24a86270d6e198ca0685fd02fe168444a871f083624e2059c0410d1a4cb44bd8397281a124493286b70f5d016e008864d0cce040407f855f0ac2249c0e781d322460fac02d8443056e2c7ca068180812729ec59d8b3081230044043c1fb00e9016e1ef8d44803b047c0f740178426082a008c01107de0c1c00b8011012600cc185801d19e2338c23d8bb918ca016c1a88a1d116a2fec65f8227010e05c41a48f9f00a2133c8b04087825a0ebc043809121663d9c93284d3216902460d3880121ae3e7c0e384cf20ea03fc8b04087836620048aa405b802e0c2c040801d8022005c1838087003a016c6838c7b1a422f3420281db180a229c1a08ccf07fe34a202dc01d002202cc3fe84a7114e02442028307002e024c019805b0692021c185833d266e04fc6378cc71a220ffc685413f81a611ec2ea86bd06a502ce048801d03b62ffc2ea8c06812300745e985d51781007602d80870022005c183830b05de11c432493fd00660d240fc801d17822e4423d83cf143a22d44e18ba8803b11c40ed8217181622d45f983b30039016e00880170616025c1a881f9060e0bbc18580170022021c04b835100b627a424d864927fa00cc0b882370852024409f93230fee18ac249880113ca06cc0b783ab0166120c2aa413f885205c42008543027e0eac22b8483110622bc0a38b6f1722191405c82b8828f076c5f58c0b037e16ec606413f836606c40888149007e2a4a048c30705de0c2c00b8011010e025c1a8818300b7025c32493fd046e0244932805a812305c411b84290392124c40084910d6627940d986b702de0eac9b280b30aaa05c42008457110a246404840b397b62e445d48e391799021e0088017060e0c2c0498087012e19241a888b30bea18ac09f816f02da250c0ef85c7040a08dc0e490df09221acc35b838f0e2602cc1be814703b61f245ed4237a7ee2ffa0efd295251a1a0433a877f0b8904fe0d585cb0b92474471d40878022199c07f8101060e005c04983490536021c32684c50afa0c0a043c307002e0044049830b042e199c0438051016704fc6054087810e0482008c30b038200b400886a1079e06cc1ad828e8023014c00b80370c3a0c2c0078307008e109c203802d05de0a3c05983a308e212b4118824f0eaa0ffc1e78c2f004600440d94183a52a44b400a8009036206ac1e78148810f192c0ef93e5071e021c0c185f5111a07241fd808284571adc3ec42178c5617bc459809683bf192c06e8a69010e08142c381830391028626384c91ff9024e2af80a111e60414543809283070adc24883df13ad049e99b80bd09f502ce14783b3074608c2012cc6517f6049c67a4017816604ec09b813d005a005c0d38119060e0c2c012809718ca060c67a41c597f600cc2748bb90c4633d46328cfd11aa14c20c1cbfb0c4e4f941e4812799fa1b7c65f41198c3e4902012c0b3027a50340164017816604f401681b1029a0c1c185827b0232150c2af8561004a189c9f28033024e503400b412799fa31945fd87310c8613a409340258c4e0092093c0b912660d1a08cc0b3027a199c01640b3816604043338118816702cc1838119065a15840d981ab264a04141e486648233288401640b3824e02cc08c81830abe0c420c1c30b024e02cc0068009023206cc0d58307004a0f24a068184804b229c34d92fd04f200cc0128c6519c633d467e8a7d197d049e3138118816702cc08ccf55005902ce33185fd0b42167c35b81fb0929024e31493fd19aa) (ReplayFast.packedGroup 6 0x209a08dc11708fa05fc4f88627264a136c4fb408d811a0f441e383cd0f5a045e0a28a8b0c4e207a046c941016a1bbc3d993cb039210ec93780ab022e193423e89470b36316c333846511f61ca411d82d9028a0c9c0dc90ed05ba1bd418280950422444c1d7808d20621f7481641179282072421d926f01561ecc3768111022e1c840d680cd009249bc39481bf02b1045e0c481cb259e25040e4926f087606240e581450bde1ca408d87b30c924f2c00480cd265a045c2c282fb122a18242fd860d11c1072e99284d91081045e37686ef022e0c9c46483a1139605142cb83f310161bf499d41898d1a06220e4c0b50222199c23284d901a60c3c20b883d08c210f40688147030a004c0e1c1c30091051e32481468387036c03c81c183b227f20d6c1ad223a4f2c21d926f0e424ebc394881307c608a43a485ff0e020b540dc90ed037f0b6c0ec82d683730b3c87641ad83e637120c4c11102fe091c0a0406d80da02920abc54d0149010e00586bb0086018c94084d50dca49cc95f9322829b18a400540f18dca018c324927281d307d407480f0827f0c0417c8c64824b107c4298125038204fc2af841f02ae19340b9814d0bde07a40cc4173836625ec03a412583824fac20f885302490536008803f029a0cba092c125038204fc2b0841f0abe06fc0ab8649014a17bc3d681c9094e480c09580a99c4a02a20abc1c1024a198a0a9c1ab0151053e22a80b2829b004404e8903150d052e3fb84e7014904fe33381c082672c7c1158494826318ac005412d893a029207bc4472516077c53792ab1b7903a607b80e9208101c603880a4803b139400e80a4825301849a441218392029208fc47b014904062b78936814b029410f92a302022d3c5e081eb0091042650587b6820304840058667223a10f432681012862117a083c2df131a1e92052c0a519c50386951800a818318a426240b7811e002a052c44d014a04b45a740a582420384005844d014a34442c6833e814b0484070800b0c9a4ff405289471a1e04c463787db018204cc49489190fae02da070cbc103e20122060c44d03f902de4538cc70ffa19340988c3118de004411a86b501a60bdc60e408589221acc0424089a5222f0c0448c328153258c03a409f876a323a04dc5ff0cc502465fb81d71769023e3b78e691052421437d8666810b1db49b24057a646002a029c6610015011e324800a806f017c6fa815d24fe5052016c6670015008e2dc800a80434cfc02c93368017002c12280210252075c0834021810a015c010804909660772010c023010a041c0db80a90462002c12280370762015c23f80490f02014c01085950f760e4c0234023806e0214083840b036e02a4118802300ae012402984b303ba0ca41928046804702a4118802308621ef401b8085020e102c0db843d06320cac0058245113e093c328808f008e04cc4948863100628d414f826703ba083c20b820b03a236b40248173049200b4157408f804600dc0058245015208c444f824f072a082c0244085801e002c0488244806f002c122811f00160914054823102e2015c02480e102520ed41e687610d3a034c0238967016d00860058245015208c40a6814f02a604a4199824e8017002c1e88207004202140168037035a1c4c042800b07a2042201bc00b0756014c0548231010a05c418c81071c8200dc1e8810906460a3a042c3cf0015008604d81c1001602a41e883cf001e0084350940105390086054823100160f3c0b8831907a2026c047800b075602a411880230042093c0428e648137034c04d800b07a20f3c3cc81088137011c23f81290136193c12780b9001602a411883cf051a05c204dc47f0fd610fc1474085815208c40a6815711ce04a2010c00b07a206e2005c08500ae012401080470016023e2ca828e8043021402b80490042004415d830c810b008402b8049005a1d840054021a23a052c024911d051e008488e800f001602a4118844b0b2a194c99f88f1160e011a010d11d001600842ca827480434474147400b8136008c060824f015208c40058021035a0bd4016847d011d008600580530382030412780a90462008c21887bd068a24a44188919010a011ca04926f02e2281c08381dd063219ac0db86251482488401b880304c614ac140812903860ce40104085801603041278023015208c404281dd027e10f4047c6df025102160548231004603041278345125a216449489191062002c029863f08621ef41348411020e06dc3128a412442200c51a870b0e0e1d5418b831d063605c420a8365023a04f40e18037010a0a1c047856f039623d416185330589002e02981c100460304127863f015208c43c284310f7a003c3508407280e24a4496893110b2221c04f80470312077413482f311be041c0db880300160dba0c4c09f03821a84007801101a6002c2279194813f027c3e7828e813f070435080230182093c31f80a904621e1400794071252246402981071482098c0ed812911ce027c901821f093a0ecc8d340c18182011c0c481b9857e0a3a0c4c0230182011c0c482bf0252191c05482310862502417a843b08ba49bc0d683e30372245c41d89250fc21cbc13582e5016250f41fc814d04b106e602981070c4a05c40e08a09244219ac1318755006e0a8410182a48313030402382bf052d030606080b12896)))) (q (q (ReplayFast.packedGroup 6 0x3c1808b4706020ed465f409f81262cec04f40e581e6039407c8f5881eb02ac136890881b740041038fde80f73f441038fe2805701ec01540ad807a146497d407383d207648e6405b9fda16c4806400f85de4474007404f86020bf4615402f9fd607647ee400f8602035c10f80f901da0394177804b001e111c1a788ed057e031c32681f303a226140178bb905fa18f4615826d032e106c10a803d01460ac401987030c4613a428488a3115e14f429c872f025a493445581cc805f012c0b88bb9001e229c65f83af063203b44a38cfb009e316c017404f9e5a496c19a404b83ca036c0f88b6e805f0c04678402b8a2213c2000cf89000243cc015826521f500ae00090f31f12013c866804b032a00ac880932704e60dd487b805b0426135c26c88c5119a43d4033834b103600bc126810f02b601cc87190a5021a03ac07180632042417c01c895280b73e2402790cd032a00ac880827321ee029460c90f4805700048798f89049a438c01581ef257a43da015cf89009e43340ca87a721fe092400590f509b6135c02d90f705c200ac2d98b5880033e2400081d721f6029487a8161183243da000c04f219a3e240b090f7032a06740b090f7009e4334000824b264d00067c48001214a058487b804f219a065410988c5069603d49a5400182c243dc7c4804f219a065405690fb03ae000426a90f5005e1a6412890e300c61b940d293270426231c933821109e62aec03a41a5815a43ec7c4804f219a06540b090f703ae000426a90f50492098a000c0ad02c243dc033824b1f1202b487d81d702c243dc02790cd032a4c9c10988c5119a0d2c40d800081eb0db415440019f1243ec0eb804b032a03d40398dc90002018c3c3884906da4c9c0ad40ad82c243dc7c4804f219a06543b38e2b034a0804052824500ce43d4356893b0082143c87f91ff0902438c2bf85990a2a440499387470d9e0de412d80ad0f1506960b090f71f12013c8668195033b135c87a8249033905867c4804f219a012c0ca81ef0b6609cc1099101118a4b5c10586c304cd013e7c48161034a013c87941619f1209bc87b802b048e43d405284df011201d2027cf8904de43dc027824721ea029413490fb2262438c36881610416227412b825282c309bc87b826921f616c40b0426f9f12091c87a80a504d243ec135c4d90059091e13490fb1f12091c0f7912d21ed091e13490fb1f12135c87b824721c6093487981611f120684139424784d243ec26b90f71f12095c0ae824684d33e243748dc904ca057412b90f32202243c13990f684af06847c441938326002a129d28f0425093e4ad800a84972ff46e4402b83de093c01585b3219a05748718dc9049a1eac879402b809e061c12b824f049643d4027818709b6019c134815d21c6093436890f30416094c45090a5103600ac07a807284d306c40d58253849e013c0c381a7219a16cc12982678f5643ea131c7a921fd095e87d82538d86084c9b6820a849f061c123424b830e091c24d847909c6061c3d390ff0493162c2e7925d041d091e1399100819f1584005405981a2033c02c85c0848b075c05290fb02ce43d2120d26d020905ee0bd8cf4847f2764a27423b88821c4211bc795116508d63138e9c84630e943d4936500521c9c34387a48457106c15a422783b61d4a04dc5f70135089680f85b3207107960f280da843f04fc0244217895e1baa109c4af04ad084625792d8841f12bc129420b895e127a052c4c90149082626580a4840f131c052406f80de0292101c5450149080626780a483fb177405241f58baa02920f7c4bd014907a625d80a483bf12dc05241dd896a02920ecc4b10149075e26980a48397133405241998c8a0662013c3ef004d07269e38330810701540414097889a025a0e1c1310e9d06fe09891e4837317bc00541ad813a0b1a0ccc4350555062633f867504360494393417b840234b20b3c6ad1535050600a8a8882372614775897c80ab002ca008a6900aa1e64a0688b30cce051c3ca8061252e1ebc9438a8c8143130405240558016193c3cc84bf0b1a01541ac80b50142197c02d83fb066d02863cc805506b202d408d856b0ac901562b5879900aa500417583e907be05641f58a690bde02840b387af0f6e1dd40a08893106e046c5614167816a1b4c378877514d5056618680110625028617583df07d2500425f864f01420da41b087ad0fce3722050c2eb07be0fa45348799028237a405087b682830d5c3d780b5200d046e53487991166051c1f7922b0f29045e2f180a4820f2614a16897c81b72ee40ec8bfa819b1abc53940898ab6002a028c26d082e10ec1fe4027804e0144044808d89c600742ad81b48113044495b80610f6e0f441e383cd02f6316c0a240518f720f441e383cd022d009e37680b51282023408d866709b61e9c842911d0cce009c3d5815d02b2014423e8dc50f1a134440e926f0f4a041c3a2804921da1bd418282410422022498290251e8223e481740518f4e1eac066942b22ae10ec77b80d10092034c06d805100f103363d5815d0f4e044440e8149007203340a0926f01a6070a0acd1f102ce297c20b881d02830124394824121da0b6c98281d9179d046e37787ab0f4e250405a811b0f420e6429781410d1a11f462d8198828310e40888141082a40441b18a77054649bc00180d30c1a) (q (ReplayFast.packedGroup 6 0x20c00541198232002a0e2c1c5001502d605a800a82eb05d400541e183e6002a06ec0dd0015077e4b5800a83bb4d9400541dba876002a0eac4c50015074e44c800a839b210400541cb9282002a0e1c8ed001506fe8f4800a837b170400541b59032002a0d4c59b0015069662d800a833b249c00541999166002a0cbc229001506561a1800a831f1cb4005418b8c4e002a0c4c64b001505ee326800a82df198c0054127805231b2085c1d7040e3eba014c029024a280a080c6d725024aac1734081873a002a010c02100160204a06810b0103002c1f780810016040413880868203002c1f781008217002c67a832d021607f4043410b80160cb467e863f0046319421a864d0e824ff43968cbf0066150c3c280b3025a13a45304101822e33c2010c06d19f60154010406d8b76002a010c0af00161eec67a933701620084397806d024e2ee40db862502de189c3148cf1006613a408085430406042ca27416fa7ca002a036c00b010e01b467a41278046049c069416b883604943c781be82cf002c30085f90cc5027e16b81eb0d91024e04f80928243138c090415b8346056a0b0c161095604820b0d27309c5056e0d085e482731b7402ed28d00220172063c139018e460a09cc0c7014a3ec205ec651017a187c23b8dd482170044085413383ae4622095c1e71771048e0eb81cb1f65012e0258048823f075c05291ce814308040ef80a11fa1042e01e810a822713a41788198821b09b44e282e2813f0ef404f40cd8da6002c3788b0b03fe0332082c4bf001503fe2af800a81f70f7c8b140f79ebe029484740f381e607bc05291c681e73fb40ec8fde81e303c47ed81d91fd103c60f780a5238503b60768fd303de46ea076c0a503b23f82070c4a90b0d033606e8177071d024604881e103da2daa064d2870015030ea06800a80db199c2b081fc8023004407b80f2806329940644011801607ec070800b00ea00c403680cd0022158407f8159116a025c06180ed01f24a0407840f982422c7c03940ed81c2056400580ed0b7603e4289807b024103e622080f10242125408f813281e3161c95792032415030e00484a7024201041e481728023033407083c902b211040088105017e030c3a580f88023002c00880fb24da03e400e81b102e60dc439685c301e2276a066c00b0cce002c070856101fe08140ac8441097e0f2458583d905da08cc37886ab131101b603a8031078206c40b9921f02de05ac066810d2266245409a81390022007408986d904ee070c036823f024504360b98011001615849018113037201b409140cd8782002c0d8816f243e038406685611f8a480c090820504760562066c3c102e604e490f80e1019a00740ac84411192280410240cd878206c40b58173027205bc90f8011019a513c0ad8498819b00440ca4085a38207bc7ec403182c2002c01892870062002c03a940d010a08140c18146810b002ca0680110e520214036813e810b004439484930922002433a928d00da01ce0cb81e903ae3f9202fc6490f0e250c170403180be01d40b08073001602144b680110e5203dc07083cf053a03b40478031024606d40664031835600c40e940cd92d21ebc41483a51535023e3d6816710524992042c01100161ca40708159079e0a74076813f040a49f40868177031e03340bd85b11fc901ce0b0800b00e601ee047808480e7002c008807500be058409585bb0c5608c40c48073031607a40eb807a8317062c13981d91fa9062e8de80a51fc506263d6818b0de206243e8407380e6478c7f58209238904ae1e7808f0255065e7fd81ef23c106562538847048105861f7800a82b719d4939887504810436008872901ee043480491e703ba474a09fc13f1fae081c7fd413f814a075c8e541239002043e0668fe503b23f5a066c0a503de46fa036c0f70022043202fc07500be002c943864901c205640d8817302da033418482d10f0e01b416689430d0219d441586d90f6a181c304835d0efd0336005817300224a1c39480f7021e033408690ec821f004439480f7021d017e005941d001601d407b81b1006203840ac8173022226b4082856100bd047e1f1924905d9017e00881731312253c0d880f70222061402f811f024604fc39490ed03b60b6a09fc72905ae43b2091c0110e5203b4876411f801603dc0dc83ef011e06c40de8172821f06a4086c0ed02130b6c0ed82d681f306c40b9814b0222278a07bc02301c20562079c0e1002d03b6070801101d330ac111803281cb4f1c08540d78be617d4084408780ea002c3148087098a2052043c087001503265b0800b0b5e01d2063c1ef03b23eba027c04f001e00b4005855b01474bfc03a406d82ba0962027c00f018e028c027807500da03b407c81f703d6048c7e98bb3023e2ec2063c00b0c4e028c06b80c726462612063c00f009e07f403a40a3869a013e005810f009e04fc136810d001e0bbc32680f3018e032407280a301d103ce2238dfd03a9039609f82ef009e043400780c701920394074c19707a603cc0768f4281cb04fc33980e505de013c223864d0c52144428d83e724610396027813f04da043400780d705de039408781bb018e111c06480f701d205840ad8055130a055c09691a082c3028c1e9841b10121cec0adc15b003903a6074819707a5056e58589b52499043e00792d2821b) (ReplayFast.packedGroup 6 0x448c489807111de372434b880101223e4a00bc025002e033c00880f308aa031a011c0230019009600680218056033c09c4017801a009404381950042005a012c02b019e0044081909f019a0282011c0cf0199006600c81ef026500667d881e91f69003607f80cf005e448c0128019032a004401480a1010e00f40068023004207b411c804d1721003600c80250052003201ec0cf01fe0024249818b0142021c05e816e805f00940148019024100a601580cf00b9003606780ff001a00f40434025819e0094940801901fe1b8c33a802909220482014c0cf250203fc00681cd02422a6c24a81530eb205ca012c0ff003200bc15d80250cea033c01486e70242124454d84950186054c0b98397030100a607f802b0022040c0588019005e0aec01280870cea065401980cf0a860b2c0618491012e00f408b820d004205e44748d2908aa0f72012c0ff005219d40ca802b019e004400682cb0946040c0128471150e035424a807d027e025c1158207013201b4074402f81fe00640ca802b019e0044017800d05960094238948101fe00ac0088103019e003416584a3004a02fc09a8085879e05ca017c087005e008c01ec195002d00be0ca8c6503da2e4200cc195005e00f407f80290daa1b5c33a80330056033c008808509222a6c0c5817302de17f400c4085828e043c0798085018e115467e8cf5025a1f748258501238900f636a80dc805f033c01786a301b900be01780110056033c37886a901321abc356810320ae468c01e4099832a03fc019854300422fec67e8c65022630aa01ec0c708aa0312017c02f0022033c080802b0de21ab435486ab019e03fc09381dd00460424087402f8022033c080819501fe00ac67e87bd177200bc09386f10d5a1aa4074810e805f065407f8033019e049406481b9016e30ac67a8171116233c2015c0ff019e004407e802b007a06240bd8047005e49f406380f308aa065467e8cf5025a071404c808505ce1f749148205224e09547f54099807a033c0c48b0b005f00f4023817b031200ac07e80cf0022025c090809b08aa4abc537819517f63194059802e807b05bc0c5802b01fe033c04c803d015203ca01ec195013a05bc04c818b01fe033c01e80a9a52a44b40c180a8807b02e404c818b026200ac0678011018e043c22a8cfb007a1f2407881f50f5a1e9c06b8cf4813b05bc04c802b01fa033c0088023266e073c0d480d3225a027205cc099026203fc067821a813b031c0a780848133062c098802b01fe033c090809b013200a439484a5251a027400a806102a6050c8e883cf0359026e08f80da8133033c015813f0022025c0c5813101fe11540ca80e9004233c404e8099002e07d403a8cf5136e026a047c1b102b6021a042c08f03b2021204dc1b1079e0092015c0cf0136075c06788db01fe4f1c9dd80b90142021c04d86770056024205ec19502f6005a048c195019e07a40fe819b1ab635747b7859902f6011c048409b819e03fc9dd801101724f1c46d86770056028404381a11fc6358c6b2819b03223dcc7bf8599022205ec023817f02fa026c808814081734f1c061896c814303fc067800c813704b40484097821646140528fb480f3499424884930cea032c00e406f814203b2003c011005a15940a68007017900663d681e6800f00b41e886d5028e025c0e980070db21b4c33f80110aca0064037926f08761c8451f406f802200b42b280c107a226240d993cb061e0344156897d012a16c404780490fba01bc4ae8f56803303040a681b30362004404d81070a52201400c827d0b6201e4047c085014a3f9a017c0b901ed001e0178007011e025e1e88096811f001c0178011012e023c072c14d017b07540254097931201ce39f81b2800f1b54039802f000e19d40088097028e021c0fe82c1033625f44128f78812f00448068159062a09b404b851715221244235804113e600c403b8f78812f073408d89a303fa00c2017c6d5000e00ba03cc0790382012200cc011061e006421d9238800f01cc36c86d5014a07bc8b291c5277601c4121824d224e46940038cbd0a3e0f3c1e6816b006247ba039c01100e61b548ee81ef1fed020e0a6819880f7232c024407382ae0122032c0330a92012201dc57303e500963998025018605a40b1800d00c20044032807325024a3433a80290442087401d810302be0434543406580220192039d28d0cea00a4248813f00e60654064820a80e7004453a4025804a003494686e1040100960b681ab23a200340d58011027a04dc09d8119018629bc04b911d01060092032c0e5029500f60fc8cf0801b003403d8120801b0484006817303622a6c39f867513be4c04184400d80e600f400881210392069406180f9001a00244f283c9030900f6008812100e607240cb81890bfa448c00e8703056603ec07e88db007a026435b924903f607fc2d281a700ca2d343d740738022082488e872900e6048405e820b821203a205ed44b017a05a44f24209879e1ca40398011012e44740744207844e2f820ffc37103f5017e35581ff0f65002e02f800a811f023c005407b80f6002a101c5570015080611b800a83f708d400541f3a682002a060c0c10015016602c800a82ef05dc0054027804e002a046c08d0015079e53c800a8137026c0054147828e002a0e3c1c7001507964a3800a8107))) (q (ReplayFast.packedGroup 6 0x10c00683d3037200cc009802d0012006401c801102410066112802b0836078a009c007020a00d402980b5001700dc6e44005800a014c05a800b0f5e08f400a81050086001c01a815900de04849e28dc8800b002c0828043000e00d40ac800100ea0014141801900250016082800700a602d400587b902b200041e9804300ea001401a87c100be02bc225885f031a1bfc03440138506013482d4001800e041401a8053016a00b4006818700023ed48c690d9004e16cc8c284d52311002e02980b5020a010c003800d0b5200d40ac800b0036000486c85b30b6a46248c7822f24ea004c014401b8016001c0ac8105006a008402980b5008601d40c693cb0049002e0038159020a00d402980b5008600540058075007e11fc04687a9033d002e00a800702b2041401a8053016a010c006800b231216c48c787a91175005600685a902524adc06e4009808600342d4867524e6002400a806f0286054a00cc151001b001c0118199029a003403a801902d2006c92c403f80aa04140bf4011802202b201cc01101e900d6027804680574a44023402981b2011a012c06b008d00160028046804700444c2402180ca1f9a009c0110025007e0458046803b07c4023400f80ca05ba001c011000e012c001801e801b4bfc0234003803a061c00180230019000e00e81b30362059412f8003001e010401f81210b4e0252007c0650022011c12781b3000e49644c281b1001e097c00181e102b2017402480210f0246044f6824d1f7900860088047007200ac2d880df20fd007602380650022001c029824f003e003c00e8021039e04bc97d815900b900760088047003e0f3c0078187000e05a44c28025003a00a40298003005a016c3ce84db0f5a00d48f68027238d00d613991d7004e4822014c0530756000c01a879c804b0eac0008025006a4642012c0030cf1007e0328053049e01b403a400380ca011c003802500a6093c00180190146006e0088065039e04bc00d802103560f3c0cb81488007000c00cc0070075000e032804700c20094029824f00a2001c0368075001e05a40d383cf025244cc93986810cea1bb41168019000605640009190800706ec014844703c24934001801f02ce0a6200fc047008a135424580670efe05c400f80ef01ce015a00cc011000e02ac18a800100310096012806d808e07ac0fb806c804b023c003802500770044025402580c24adc012807524b200ec93986ed0f6d0096032824f240605a4043400d80ca01d40069259031e01e40124029802201942a1802880db001c5dc405d808e3ef4073903e8033011c00c8fb48077019401d4059808e0534051405180ca077a024c805036500ee4239203039d00c603b8030804f092405240178c4a11d2003c0650022001c00b8053078e0f341278075004e01b40dd81a9037a10f40d281e51b5a059c0e388c103020e2402c80a700920144038402780ca00440038017079a009c0a28053049e01d401d805d03be09f4055807180e20044394809f20350176013804980ca001c00b83cd00a6093c03b8074807701940038017079a009c029824f00ea01dc0328007002e014c02a83cd004e05141278075034200440698f75009207ac4fe402780ca005c029818f004e4cc410187a909aa06fa013c0650ae6063c0c58017079a014c0038027112a00ec3d4805c809b004403d4017809a25ec0298027009a005c0d0804c80e300441e1804880df065c032c17b00ca01b600392c1008d0196008817b0095018e0958bda80bf0044068405786763dc2029c011005a010c2b2404d800e021a023c0110091010e0e5814d0332008c043801103fa045c08d8d2080573ec42d88fba8047001c015401d800e008c0ac401981ce40ea00bc1a30bc90006374801d029600440238019002e002c0248053009a010c12e800080a70944023404da292038c0759071131640ca00ec0470032002c26a804d003a09448a3401d8dd2002c00c804d008e061c1288261049242c400e9150809b1e1c03186e522662aec9b44047802e004402380651f65011e00c800b030e1ba426a8faf0d3209847b48047042e1b043628fbb1f361e1c3d09132808f23ac9478213041e16a42c591331f7200769e58dc88033005c00885650245005e00e80190246146400b81d70579005e00c801d0246002c94086e9008e354400b8dc9197a04549d1404783ae00660c986e9001600641e791331b750066374800b0032022405d814d0f6e015c01ed2b7035e49d200cc01d00161ba41e783c90f0e006200ec6e9021602240a54019997a3722005c03d092e011c374812100320f3c65e8dc9001617d40b740198dd2006400e808900bd00f6374801d024200f465e8a21036900f60088007130a1ba40008dc904ba3ec42d985b11ef605747dd402980ca0534029400787a200f4003804d0051017e45d87b8807b0f4401e400780da0f4488e805f036606c401380070de100e67dd80e701be40f4841803925f501b613586d7009a49548fd404d87a2013202ec4d50101013604181b10366004401680270ac900f60d98027036100be10c8d288057004407240298f6e1ee42c3807302410096037814b0362018447e402385a6070a010c1cf03a2111c6f8400d801a159200bc14d0a1e0382008c02d001b008c0068021019e03fc0158011020601fc00b80a1010e) (q (ReplayFast.packedGroup 3 0x10c003800d000604c4308818b0066018c01781b7003e00140048f2d02e233ec019801f000e005c02c811d0109002631e856f105e20e44b281550f7a33fa002c1310002000c003801d00c5000600685a900a602d4002817511ca076c39a80010d760a9c0048355001e062c8e881608013001402980b502ea000435d804302a600540904001800a000400381db08920b640ce803a8003000c00281db02ee05d402980b5020a001c01a80010f720ee435b876d0eea00240a28031012642e2004c00d0b5200f40904001800e041401a800502ee014c05a87a90012002c0004009800a001c082803503b611240ba8053016a) (ReplayFast.packedGroup 0 0xf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36634 : (runProg 6 (evenMask 217) (s36634,get4 s36634 0) p36634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h68 h78 h80 h84 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36634 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R (R Z6873 u68 68) u128 128),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4406 u56 56) u120 120),Z7846,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5281 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R Z6230 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z244,Z3613,Z7112,Z244⟩,⟨Z1105,(R (R Z4714 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6458,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z395,Z3847,Z7510,Z395⟩,⟨(R u20 Z1218 20),(R (R Z4900 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨Z2731,Z6610,Z2731,Z2731⟩⟩,⟨⟨Z562,Z4087,(R Z7642 u128 128),Z562⟩,⟨Z1384,(R Z5100 u78 78),Z1384,Z1384⟩,⟨(R u44 Z2138 44),Z6050,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2999,(R Z6775 u68 68),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z6947,(R u65 Z31 65)⟩,⟨(R Z933 u84 84),Z4515,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1552 u78 78),Z5448,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2337 45),Z6282,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z289,Z3651,Z7176,Z289⟩,⟨Z1133,(R Z4757 u78 78),Z1133,Z1133⟩,⟨Z1799,(R (R Z5613 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z6494,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z3878,(R Z7530 u128 128),Z465⟩,⟨(R u93 Z1286 93),(R (R Z4933 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,(R (R Z5839 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2780,Z6676,Z2780,Z2780⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4138 u78 78),Z7697,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1408,(R Z5129 u78 78),Z1408,Z1408⟩,⟨(R Z2185 u108 108),Z6090,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3035 124),(R Z6810 u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,Z6984,(R u65 Z70 65)⟩,⟨(R u20 Z991 20),Z4556,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1590 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z331,Z3713,Z7244,Z331⟩,⟨Z1158,Z4783,Z1158,Z1158⟩,⟨(R u44 Z1829 44),Z5661,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2577 49),(R Z6532 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3984,(R Z7563 u128 128),(R Z506 u78 78)⟩,⟨Z1330,Z4997,Z1330,Z1330⟩,⟨(R u39 Z2003 39),(R Z5962 u68 68),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6717 u68 68),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4174 u56 56) u78 78) u120 120),Z7737,(R u16 Z682 16)⟩,⟨Z1442,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1442,Z1442⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6830 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z7084,(R u65 Z129 65)⟩,⟨(R u20 Z1007 20),(R (R Z4657 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5535,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6426,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z359,Z3769,(R Z7391 u128 128),Z359⟩,⟨Z1193,Z4842,Z1193,Z1193⟩,⟨(R Z1867 u68 68),Z5711,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2615 113),Z6572,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,(R Z4051 u78 78),Z7589,Z541⟩,⟨Z1354,(R (R Z5053 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2074,(R Z6000 u68 68),Z2074,Z2074⟩,⟨(R Z2972 u60 60),(R (R Z6747 u68 68) u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4240 u56 56) u120 120),Z7782,(R u16 Z783 16)⟩,⟨(R u93 Z1485 93),Z5208,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2255 44),Z6184,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3235,(R Z6848 u68 68),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R (R Z6877 u68 68) u128 128),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4426,(R Z7852 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6248,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z261,Z3620,Z7122,Z261⟩,⟨Z1114,(R (R Z4719 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1751,(R (R Z5582 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6470,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3854,Z7514,(R (R Z404 u68 68) u80 80)⟩,⟨Z1235,(R Z4915 u78 78),Z1235,Z1235⟩,⟨Z1948,Z5772,Z1948,Z1948⟩,⟨Z2751,Z6624,Z2751,Z2751⟩⟩,⟨⟨Z567,Z4102,Z7654,Z567⟩,⟨Z1389,(R Z5105 u78 78),Z1389,Z1389⟩,⟨Z2146,Z6060,Z2146,Z2146⟩,⟨(R Z3022 u60 60),(R Z6794 u68 68),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,Z6951,(R u1 Z36 1)⟩,⟨(R u20 Z944 20),Z4528,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1556 29),Z5458,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z296,Z3675,Z7207,Z296⟩,⟨Z1138,(R Z4763 u78 78),Z1138,Z1138⟩,⟨(R Z1814 u103 103),(R (R Z5634 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6502,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3882,Z7540,Z475⟩,⟨Z1304,(R (R Z4962 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1975,(R (R Z5849 u56 56) u120 120),Z1975,Z1975⟩,⟨(R Z2784 u120 120),Z6684,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4147 u78 78),(R Z7711 u128 128),(R (R Z612 u68 68) u80 80)⟩,⟨Z1412,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1412,Z1412⟩,⟨Z2189,(R Z6098 u128 128),Z2189,Z2189⟩,⟨(R u124 Z3082 124),(R Z6815 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R Z6991 u128 128),(R u1 Z89 1)⟩,⟨(R u20 Z995 20),(R (R Z4576 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u93 Z1594 93),Z5498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),(R Z6398 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z343,Z3729,Z7285,Z343⟩,⟨Z1172,Z4806,Z1172,Z1172⟩,⟨(R u44 Z1833 44),Z5671,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2587 49),Z6540,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4016,Z7570,(R Z510 u78 78)⟩,⟨Z1335,Z5011,Z1335,Z1335⟩,⟨(R u39 Z2034 39),(R Z5974 u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2921 113),(R Z6726 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z741,(R Z4187 u78 78),Z7742,Z741⟩,⟨(R u124 Z1449 124),(R Z5164 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2237 u108 108),Z6150,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3169,(R Z6835 u68 68),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3569,Z7090,(R u20 Z153 20)⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6434,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z365,Z3795,Z7493,Z365⟩,⟨Z1198,Z4854,Z1198,Z1198⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5719,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,Z6584,Z2628,Z2628⟩⟩,⟨⟨Z545,Z4056,Z7618,Z545⟩,⟨Z1358,(R Z5066 u78 78),Z1358,Z1358⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6012 u68 68),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2978,(R Z6752 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z787 16),Z4333,Z7792,(R u16 Z787 16)⟩,⟨(R u93 Z1489 93),Z5224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6194,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3259 u128 128),(R Z6853 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z6890,(R u65 Z23 65)⟩,⟨(R u20 Z894 20),Z4462,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1509 29),Z5422,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩⟩,⟨⟨Z265,Z3637,Z7141,Z265⟩,⟨Z1119,Z4734,Z1119,Z1119⟩,⟨Z1759,Z5593,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6478,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7519,(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),Z4922,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1954,(R (R Z5785 u56 56) u120 120),Z1954,Z1954⟩,⟨(R Z2756 u56 56),Z6658,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4108 u56 56) u120 120),(R Z7677 u128 128),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1393,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1393,Z1393⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R Z6798 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z6957,(R u1 Z40 1)⟩,⟨Z979,Z4536,Z979,Z979⟩,⟨(R u29 Z1566 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6360,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z300,Z3682,Z7215,Z300⟩,⟨Z1143,Z4769,Z1143,Z1143⟩,⟨(R u44 Z1820 44),Z5645,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),Z6514,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z483,Z3886,Z7544,Z483⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨(R u39 Z1987 39),Z5862,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2807 39),Z6694,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4155 u78 78),Z7724,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1416,(R Z5139 u78 78),Z1416,Z1416⟩,⟨(R u44 Z2197 44),Z6114,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6820 u68 68),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R Z7015 u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z999 20),(R (R Z4605 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1624,(R (R Z5505 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u109 Z2421 109),Z6406,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z350 u103 103),Z3735,Z7312,(R Z350 u103 103)⟩,⟨Z1179,Z4819,Z1179,Z1179⟩,⟨Z1837,(R (R Z5694 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z4030,Z7575,Z519⟩,⟨Z1344,Z5022,Z1344,Z1344⟩,⟨Z2041,(R Z5984 u68 68),Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z6735 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4219,Z7761,(R Z773 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5177 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨(R Z3205 u128 128),(R Z6839 u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3575,Z7095,(R u20 Z161 20)⟩,⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5550,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z6442,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z369,Z3813,(R Z7500 u128 128),Z369⟩,⟨(R u20 Z1202 20),Z4869,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1920 u103 103),(R (R Z5734 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6592,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z550,Z4070,Z7625,Z550⟩,⟨Z1368,(R Z5071 u78 78),Z1368,Z1368⟩,⟨(R u45 Z2090 45),(R Z6020 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2985 124),(R Z6756 u68 68),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4345,Z7810,(R u16 Z791 16)⟩,⟨(R u93 Z1493 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3267,(R Z6858 u68 68),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3355,Z6909,(R u65 Z27 65)⟩,⟨Z928,Z4479,Z928,Z928⟩,⟨(R u93 Z1530 93),Z5437,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6272,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z276,Z3644,Z7160,Z276⟩,⟨Z1124,(R Z4751 u78 78),Z1124,Z1124⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6486,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7523,(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z4926,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z5806,Z1963,Z1963⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z576 16),(R Z4122 u78 78),Z7688,(R u16 Z576 16)⟩,⟨Z1402,(R Z5122 u78 78),Z1402,Z1402⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨(R u124 Z3031 124),(R (R Z6805 u68 68) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6973,(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4546,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6370,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3688,Z7227,(R u39 Z320 39)⟩,⟨Z1147,Z4778,Z1147,Z1147⟩,⟨Z1825,Z5654,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6524,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z499,Z3976,(R Z7556 u128 128),Z499⟩,⟨Z1323,(R (R Z4987 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z1999 39),(R Z5954 u68 68),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6706 u128 128),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4167 u78 78),(R Z7731 u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1425,Z1425⟩,⟨Z2205,Z6124,Z2205,Z2205⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6826 u68 68),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,Z7047,(R u65 Z125 65)⟩,⟨(R u20 Z1003 20),Z4615,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1637,(R (R Z5528 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6414,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z354,Z3756,Z7337,Z354⟩,⟨Z1184,Z4831,Z1184,Z1184⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6562,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z534,(R (R Z4036 u56 56) u120 120),Z7583,Z534⟩,⟨Z1349,(R (R Z5043 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2056 u56 56),(R Z5992 u68 68),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2967 u60 60),(R Z6740 u68 68),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z779 16),Z4234,Z7770,(R u16 Z779 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2247 44),Z6170,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3209,(R Z6844 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3593,Z7103,(R u65 Z226 65)⟩,⟨Z1091,(R (R Z4694 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6450,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3823,Z7504,(R u16 Z373 16)⟩,⟨(R u20 Z1207 20),Z4888,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1934,(R (R Z5743 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z6599 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z4079,Z7634,Z557⟩,⟨Z1380,(R Z5093 u78 78),Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R (R Z6028 u68 68) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,(R Z6762 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4356 u56 56) u120 120),Z7833,(R u16 Z795 16)⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6222,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3289 u56 56) u60 60),(R (R Z6862 u68 68) u128 128),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R Z6874 u68 68),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4407 u56 56) u120 120),(R Z7848 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5292,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6238,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,Z3614,Z7116,Z247⟩,⟨Z1107,(R (R Z4715 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6460,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3848,(R Z7511 u128 128),(R (R Z400 u68 68) u80 80)⟩,⟨(R Z1225 u56 56),(R Z4904 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1945,(R (R Z5757 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2734,Z6612,Z2734,Z2734⟩⟩,⟨⟨Z563,Z4095,Z7643,Z563⟩,⟨Z1385,(R Z5101 u78 78),Z1385,Z1385⟩,⟨(R u44 Z2139 44),Z6052,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3012,(R Z6776 u68 68),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z6948,(R u65 Z32 65)⟩,⟨Z934,Z4519,Z934,Z934⟩,⟨Z1553,(R (R Z5450 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6286,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z292,Z3671,Z7202,Z292⟩,⟨Z1134,(R Z4758 u78 78),Z1134,Z1134⟩,⟨Z1811,Z5620,Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6496,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3879,Z7531,Z466⟩,⟨(R u93 Z1287 93),Z4936,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z5842,Z1972,Z1972⟩,⟨(R Z2781 u120 120),Z6678,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4142 u78 78),Z7701,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1409,(R Z5131 u78 78),Z1409,Z1409⟩,⟨(R Z2186 u108 108),Z6092,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,(R Z6812 u68 68),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6987,(R u65 Z71 65)⟩,⟨(R u20 Z992 20),Z4563,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1591 93),Z5492,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6390,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z332,Z3718,(R Z7247 u128 128),Z332⟩,⟨Z1169,Z4799,Z1169,Z1169⟩,⟨Z1830,Z5662,Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6534,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4006,(R Z7565 u128 128),(R Z507 u78 78)⟩,⟨Z1331,(R (R Z4998 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2030,(R Z5964 u68 68),Z2030,Z2030⟩,⟨(R Z2839 u103 103),(R Z6720 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z696,(R (R (R Z4175 u56 56) u78 78) u120 120),Z7738,Z696⟩,⟨(R u124 Z1443 124),(R Z5158 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,Z6136,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6831 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,Z7086,(R u65 Z130 65)⟩,⟨(R u20 Z1008 20),(R (R Z4658 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5536,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6428,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z360,Z3773,Z7489,Z360⟩,⟨Z1195,(R (R Z4845 u56 56) u120 120),Z1195,Z1195⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5713 u56 56) u120 120),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2616 113),Z6578,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,(R Z4052 u78 78),Z7593,Z542⟩,⟨Z1355,(R Z5060 u78 78),Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6006 u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2973 124),(R Z6748 u68 68),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4246,Z7785,(R u16 Z784 16)⟩,⟨(R u93 Z1486 93),Z5211,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2257 44),Z6186,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3237,(R Z6850 u68 68),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R (R Z6880 u68 68) u128 128),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6250,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z262,Z3632,Z7124,Z262⟩,⟨Z1116,(R (R Z4720 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1753,(R (R Z5583 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2517 113),Z6472,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3855,Z7516,(R (R Z405 u68 68) u80 80)⟩,⟨Z1241,(R Z4916 u78 78),Z1241,Z1241⟩,⟨Z1949,(R (R Z5775 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2752,(R Z6628 u128 128),Z2752,Z2752⟩⟩,⟨⟨Z568,Z4104,(R Z7659 u128 128),Z568⟩,⟨Z1390,(R Z5106 u78 78),Z1390,Z1390⟩,⟨(R u44 Z2150 44),Z6062,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3023 u60 60),(R Z6795 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,Z6954,(R u1 Z37 1)⟩,⟨Z953,Z4530,Z953,Z953⟩,⟨(R u29 Z1557 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z6354,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3677,Z7209,(R Z297 u78 78)⟩,⟨Z1139,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1139,Z1139⟩,⟨Z1815,(R (R Z5639 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6504,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z476,Z3883,Z7541,Z476⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨Z1976,(R (R Z5853 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2785,(R Z6686 u128 128),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4148 u78 78),Z7718,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1413,(R Z5136 u78 78),Z1413,Z1413⟩,⟨(R u44 Z2191 44),(R Z6100 u128 128),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3087 124),(R (R Z6817 u68 68) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3527,Z7007,(R u1 Z90 1)⟩,⟨(R u20 Z996 20),Z4587,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1595 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),(R Z6400 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z347,Z3730,(R Z7286 u128 128),Z347⟩,⟨Z1173,(R (R Z4809 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6546,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4023,Z7572,(R Z511 u78 78)⟩,⟨Z1336,Z5014,Z1336,Z1336⟩,⟨(R u39 Z2035 39),(R Z5978 u68 68),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2927 113),(R Z6727 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,Z4210,Z7754,Z750⟩,⟨Z1451,(R Z5172 u78 78),Z1451,Z1451⟩,⟨(R Z2238 u108 108),Z6152,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3181,(R Z6836 u68 68),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3570,Z7091,(R u20 Z158 20)⟩,⟨(R u29 Z1050 29),(R (R Z4678 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3797,Z7495,Z366⟩,⟨Z1199,(R (R Z4855 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z1905 109),(R (R Z5721 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6586,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z546,Z4062,Z7620,Z546⟩,⟨Z1359,(R Z5067 u78 78),Z1359,Z1359⟩,⟨(R Z2082 u120 120),(R Z6014 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2979,(R Z6753 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z788 16),Z4334,(R Z7793 u128 128),(R u16 Z788 16)⟩,⟨(R u93 Z1490 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6198,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3260 u128 128),(R Z6854 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6895,(R u65 Z24 65)⟩,⟨Z908,Z4470,Z908,Z908⟩,⟨(R u29 Z1510 29),Z5425,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6258,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z267,Z3639,Z7142,Z267⟩,⟨Z1120,Z4740,Z1120,Z1120⟩,⟨Z1760,(R (R Z5594 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2522,Z6480,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7520,(R u65 Z440 65)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4923,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1956,(R (R Z5798 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2757 u56 56),Z6660,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z573,Z4114,Z7680,Z573⟩,⟨Z1394,(R Z5113 u78 78),Z1394,Z1394⟩,⟨Z2161,Z6070,Z2161,Z2161⟩,⟨(R u124 Z3028 124),(R Z6800 u68 68),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z6959,(R u1 Z42 1)⟩,⟨Z980,(R (R Z4538 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2381 u78 78),Z6362,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z308,Z3683,Z7217,Z308⟩,⟨Z1144,Z4770,Z1144,Z1144⟩,⟨Z1821,Z5646,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z485,Z3888,(R Z7545 u128 128),Z485⟩,⟨Z1317,Z4981,Z1317,Z1317⟩,⟨(R u39 Z1993 39),(R (R Z5864 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2809 u56 56),Z6696,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4162 u78 78),Z7725,(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u20 Z1418 20),(R Z5141 u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2198 44),Z6118,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6821 u68 68),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3534,Z7022,(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),(R (R Z4606 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u16 Z1625 16),(R (R Z5517 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2424 109),Z6408,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3738,Z7318,(R Z351 u103 103)⟩,⟨Z1180,(R (R Z4822 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u44 Z1838 44),Z5696,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2602 113),Z6554,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z522,Z4032,(R Z7577 u128 128),Z522⟩,⟨Z1345,(R (R Z5025 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2043,(R Z5986 u68 68),Z2043,Z2043⟩,⟨Z2942,(R Z6736 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4229,(R Z7762 u128 128),(R Z774 u80 80)⟩,⟨(R Z1460 u84 84),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2243 44),Z6160,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3206 u128 128),(R Z6840 u68 68),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z163,Z3577,Z7096,Z163⟩,⟨(R u93 Z1082 93),Z4689,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3814,Z7501,(R u16 Z370 16)⟩,⟨Z1203,(R (R Z4872 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨Z2681,Z6594,Z2681,Z2681⟩⟩,⟨⟨Z551,Z4074,(R Z7626 u128 128),Z551⟩,⟨Z1369,(R Z5072 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2110 109),(R Z6022 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R Z6758 u68 68),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4347,(R Z7811 u128 128),(R u16 Z792 16)⟩,⟨(R u93 Z1494 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3268,(R Z6859 u68 68),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,Z6912,(R u65 Z28 65)⟩,⟨(R Z930 u84 84),Z4494,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6274,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z277,Z3645,(R Z7162 u128 128),Z277⟩,⟨Z1125,(R Z4754 u78 78),Z1125,Z1125⟩,⟨Z1765,(R (R Z5604 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6488,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z455,Z3875,Z7526,Z455⟩,⟨(R u29 Z1266 29),Z4930,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1966,(R (R Z5807 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2777,Z6668,Z2777,Z2777⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z4124 u78 78),Z7692,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1405,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1405,Z1405⟩,⟨Z2182,Z6082,Z2182,Z2182⟩,⟨(R u124 Z3032 124),(R Z6806 u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z6976,(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z4550,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z5479,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z6372,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z321,Z3691,Z7235,Z321⟩,⟨Z1148,Z4779,Z1148,Z1148⟩,⟨(R u44 Z1826 44),Z5656,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2558 113),Z6526,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,(R Z3978 u78 78),Z7557,Z500⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨(R u39 Z2000 39),(R Z5956 u68 68),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2835 u120 120),(R Z6708 u128 128),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4168 u78 78),Z7733,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1427 20),(R Z5146 u78 78),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6827 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7056,(R u65 Z126 65)⟩,⟨(R u20 Z1004 20),Z4649,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1643,Z5531,Z1643,Z1643⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6416,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u16 Z355 16),Z3763,Z7349,(R u16 Z355 16)⟩,⟨Z1186,(R (R Z4834 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1856,(R (R Z5703 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6564,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z536,Z4046,Z7584,Z536⟩,⟨Z1350,Z5046,Z1350,Z1350⟩,⟨Z2067,(R Z5994 u68 68),Z2067,Z2067⟩,⟨(R Z2968 u60 60),(R Z6742 u68 68),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4236,Z7773,(R u16 Z780 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2249 44),Z6178,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3211,(R Z6845 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3594,Z7104,(R u65 Z227 65)⟩,⟨Z1095,(R (R Z4695 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1723,(R (R Z5568 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6452,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z382,Z3825,Z7506,Z382⟩,⟨(R u20 Z1212 20),(R (R Z4890 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1936,(R (R Z5748 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z6600 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,Z4080,Z7635,Z559⟩,⟨Z1381,(R Z5095 u78 78),Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z6030,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R Z6767 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z796 16),Z4378,Z7835,(R u16 Z796 16)⟩,⟨(R u93 Z1498 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R Z6869 u68 68),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R Z6875 u68 68),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4408 u56 56) u120 120),(R Z7850 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6242,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z255,Z3615,Z7119,Z255⟩,⟨Z1108,(R (R Z4716 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1749,(R (R Z5577 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6462,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3850,Z7512,(R (R Z401 u68 68) u80 80)⟩,⟨Z1229,(R Z4908 u78 78),Z1229,Z1229⟩,⟨Z1946,Z5768,Z1946,Z1946⟩,⟨Z2742,Z6616,Z2742,Z2742⟩⟩,⟨⟨Z564,Z4098,Z7646,Z564⟩,⟨Z1386,(R Z5103 u78 78),Z1386,Z1386⟩,⟨Z2144,Z6054,Z2144,Z2144⟩,⟨Z3018,(R (R Z6778 u68 68) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z6949,(R u65 Z34 65)⟩,⟨Z936,Z4526,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),(R Z6290 u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3672,Z7203,(R Z294 u78 78)⟩,⟨Z1135,(R Z4759 u78 78),Z1135,Z1135⟩,⟨(R Z1812 u103 103),(R (R Z5621 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6498,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z3880,Z7533,Z471⟩,⟨(R u93 Z1292 93),Z4957,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R (R Z5843 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2782 u120 120),Z6680,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4143 u78 78),Z7703,(R u44 Z585 44)⟩,⟨Z1410,(R Z5132 u78 78),Z1410,Z1410⟩,⟨Z2187,Z6094,Z2187,Z2187⟩,⟨Z3051,(R Z6813 u68 68),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3467,Z6988,(R Z87 u68 68)⟩,⟨(R u20 Z993 20),Z4567,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1592 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6392,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z334,Z3725,Z7253,Z334⟩,⟨Z1170,Z4802,Z1170,Z1170⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6536,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4012,Z7567,(R Z508 u78 78)⟩,⟨Z1332,Z5007,Z1332,Z1332⟩,⟨(R u39 Z2031 39),(R Z5966 u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2893,(R Z6723 u68 68),Z2893,Z2893⟩⟩,⟨⟨Z724,(R (R (R Z4176 u56 56) u78 78) u120 120),Z7739,Z724⟩,⟨Z1445,(R Z5159 u78 78),Z1445,Z1445⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6833 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3566,Z7087,(R Z139 u68 68)⟩,⟨(R u20 Z1009 20),(R (R Z4659 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5538 u56 56) u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6430,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z361 16),Z3793,Z7490,(R u16 Z361 16)⟩,⟨Z1196,Z4850,Z1196,Z1196⟩,⟨(R (R Z1869 u68 68) u108 108),Z5716,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2617 113),Z6580,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z543,Z4054,Z7603,Z543⟩,⟨Z1356,(R Z5061 u78 78),Z1356,Z1356⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6008 u68 68),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z6750 u68 68),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z785 16),Z4251,Z7789,(R u16 Z785 16)⟩,⟨(R u93 Z1487 93),Z5213,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2260 44),Z6190,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3255,(R Z6851 u68 68),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R (R Z6883 u68 68) u128 128),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4450,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6252,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z263,Z3633,(R Z7127 u128 128),Z263⟩,⟨Z1117,Z4731,Z1117,Z1117⟩,⟨Z1755,Z5586,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6474,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z406,Z3856,Z7517,Z406⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z4917 u56 56) u78 78) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1950,(R (R Z5779 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2754,Z6654,Z2754,Z2754⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4106 u56 56) u120 120),Z7675,(R u44 Z569 44)⟩,⟨Z1391,(R Z5109 u78 78),Z1391,Z1391⟩,⟨(R u44 Z2151 44),Z6064,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3024 u60 60),(R Z6796 u68 68),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,Z6955,(R u1 Z38 1)⟩,⟨Z954,Z4531,Z954,Z954⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6356,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3679,Z7212,(R Z298 u78 78)⟩,⟨Z1140,(R Z4766 u78 78),Z1140,Z1140⟩,⟨(R Z1817 u103 103),Z5641,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,Z3884,Z7542,Z478⟩,⟨Z1311,(R (R Z4975 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u39 Z1983 39),(R (R Z5858 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2786 u120 120),Z6690,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4150 u78 78),Z7719,(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,(R Z5137 u78 78),Z1414,Z1414⟩,⟨(R u44 Z2192 44),Z6102,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3093 124),(R Z6818 u68 68),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,Z7011,(R u1 Z91 1)⟩,⟨(R u20 Z997 20),Z4595,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨(R u109 Z2412 109),Z6402,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3732,Z7308,(R Z348 u103 103)⟩,⟨Z1175,Z4815,Z1175,Z1175⟩,⟨(R u44 Z1835 44),(R (R Z5676 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2589 49),Z6548,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z4024,Z7573,Z512⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨(R u39 Z2037 39),(R Z5980 u68 68),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2928 113),(R Z6728 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4211,Z7757,(R Z771 u80 80)⟩,⟨(R u124 Z1452 124),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2239 u108 108),Z6154,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3182,(R Z6837 u68 68),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z159,Z3572,Z7092,Z159⟩,⟨(R u93 Z1070 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6438,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3799,Z7496,(R u16 Z367 16)⟩,⟨Z1200,Z4858,Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z5723,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2662 124),Z6588,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z547,Z4066,(R Z7622 u128 128),Z547⟩,⟨Z1360,(R Z5068 u78 78),Z1360,Z1360⟩,⟨Z2083,(R Z6016 u68 68),Z2083,Z2083⟩,⟨(R u124 Z2983 124),(R Z6754 u68 68),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4336,(R Z7795 u128 128),(R u16 Z789 16)⟩,⟨(R u93 Z1491 93),Z5234,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6200,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3261 u128 128),(R (R Z6855 u68 68) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z6896,(R u65 Z25 65)⟩,⟨Z926,Z4471,Z926,Z926⟩,⟨(R u93 Z1527 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6264,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z270,Z3641,Z7149,Z270⟩,⟨Z1121,Z4746,Z1121,Z1121⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6482,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7521 u128 128),(R u65 Z441 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4924,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1957,Z5800,Z1957,Z1957⟩,⟨Z2768,Z6662,Z2768,Z2768⟩⟩,⟨⟨(R u44 Z574 44),Z4118,(R Z7684 u128 128),(R u44 Z574 44)⟩,⟨Z1395,(R Z5114 u78 78),Z1395,Z1395⟩,⟨Z2171,Z6072,Z2171,Z2171⟩,⟨(R u124 Z3029 124),(R Z6801 u68 68),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z6966,(R u1 Z44 1)⟩,⟨(R Z983 u84 84),(R (R Z4539 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z5475,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z6366,Z2382,Z2382⟩⟩,⟨⟨(R u39 Z309 39),Z3684,Z7221,(R u39 Z309 39)⟩,⟨Z1145,Z4771,Z1145,Z1145⟩,⟨Z1822,(R (R Z5648 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3974,Z7552,Z488⟩,⟨Z1321,Z4984,Z1321,Z1321⟩,⟨(R u39 Z1996 39),(R (R Z5865 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2828,Z6702,Z2828,Z2828⟩⟩,⟨⟨Z618,(R Z4165 u78 78),(R Z7726 u128 128),Z618⟩,⟨(R u20 Z1421 20),(R Z5142 u78 78),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2199 44),Z6120,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6823 u68 68),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,Z7027,(R u1 Z103 1)⟩,⟨(R u20 Z1001 20),(R (R Z4607 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u16 Z1626 16),Z5521,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2435,Z6410,Z2435,Z2435⟩⟩,⟨⟨(R Z352 u103 103),Z3739,Z7321,(R Z352 u103 103)⟩,⟨Z1181,Z4825,Z1181,Z1181⟩,⟨Z1845,Z5697,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,(R (R Z4034 u56 56) u120 120),Z7578,Z524⟩,⟨Z1347,Z5036,Z1347,Z1347⟩,⟨Z2045,(R Z5988 u68 68),Z2045,Z2045⟩,⟨Z2946,(R Z6737 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z776,Z4231,(R Z7765 u128 128),Z776⟩,⟨(R u29 Z1470 29),(R Z5181 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2244 44),Z6162,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3207 u128 128),(R Z6842 u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3589,Z7097,(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5555 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6446 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3816,Z7502,(R u16 Z371 16)⟩,⟨Z1204,(R (R Z4885 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1930,(R (R Z5739 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z4075,(R Z7629 u128 128),Z555⟩,⟨Z1370,(R Z5090 u78 78),Z1370,Z1370⟩,⟨(R u109 Z2115 109),(R Z6024 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z6760 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4350,(R Z7814 u128 128),(R u16 Z793 16)⟩,⟨(R u93 Z1495 93),Z5257,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6214,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3274,(R Z6860 u68 68),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3373,Z6914,(R u65 Z29 65)⟩,⟨(R Z931 u84 84),(R (R Z4498 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1533 93),Z5441,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z6276,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z285,Z3647,Z7163,Z285⟩,⟨Z1128,(R Z4755 u78 78),Z1128,Z1128⟩,⟨(R u39 Z1770 39),Z5606,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),(R Z6490 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z459,Z3876,Z7527,Z459⟩,⟨(R u29 Z1267 29),Z4931,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,(R (R Z5812 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2778,(R Z6672 u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u44 Z580 44),(R Z4130 u78 78),Z7694,(R u44 Z580 44)⟩,⟨Z1406,(R Z5126 u78 78),Z1406,Z1406⟩,⟨(R Z2183 u108 108),Z6084,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6807 u68 68),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z6980,(R u65 Z68 65)⟩,⟨Z988,Z4551,Z988,Z988⟩,⟨(R u93 Z1582 93),Z5480,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6378,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z328,Z3708,(R Z7237 u128 128),Z328⟩,⟨Z1154,(R (R Z4780 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u44 Z1827 44),Z5658,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2575,Z6528,Z2575,Z2575⟩⟩,⟨⟨Z501,(R Z3980 u78 78),Z7559,Z501⟩,⟨Z1328,Z4995,Z1328,Z1328⟩,⟨(R u39 Z2001 39),(R Z5958 u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6712 u128 128),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4170 u78 78),Z7735,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1430 20),(R Z5147 u78 78),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2215,Z6130,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6828 u68 68) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7082,(R u65 Z127 65)⟩,⟨(R u20 Z1005 20),Z4651,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1653 u80 80),Z5532,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2455 16),Z6418,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z356,Z3765,(R Z7352 u128 128),Z356⟩,⟨Z1190,Z4838,Z1190,Z1190⟩,⟨(R Z1865 u108 108),(R (R Z5704 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2613 113),(R Z6568 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z537,Z4047,Z7585,Z537⟩,⟨Z1352,(R (R Z5047 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2069,(R Z5996 u68 68),Z2069,Z2069⟩,⟨(R Z2969 u60 60),(R Z6743 u68 68),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4238 u56 56) u120 120),Z7774,(R u16 Z781 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2251 44),Z6180,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3216,(R Z6846 u68 68),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3595,(R Z7106 u128 128),(R u65 Z232 65)⟩,⟨Z1101,(R (R Z4696 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1733,Z5570,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6454,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z383,Z3830,Z7507,Z383⟩,⟨(R u20 Z1213 20),(R (R Z4894 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1937,(R (R Z5749 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6606,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z560,Z4083,Z7637,Z560⟩,⟨Z1382,(R Z5096 u78 78),Z1382,Z1382⟩,⟨Z2133,Z6034,Z2133,Z2133⟩,⟨Z2991,(R Z6768 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z797 16),Z4379,(R Z7836 u128 128),(R u16 Z797 16)⟩,⟨(R u93 Z1499 93),Z5271,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6226,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R Z6870 u68 68),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z6876 u68 68),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4419,(R Z7851 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6246,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z256,Z3619,Z7120,Z256⟩,⟨Z1111,(R (R Z4718 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1750,Z5579,Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6464,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z402 u68 68),Z3852,Z7513,(R Z402 u68 68)⟩,⟨Z1230,(R Z4910 u78 78),Z1230,Z1230⟩,⟨Z1947,(R (R Z5770 u56 56) u120 120),Z1947,Z1947⟩,⟨Z2743,Z6620,Z2743,Z2743⟩⟩,⟨⟨Z565,Z4099,Z7648,Z565⟩,⟨Z1388,(R Z5104 u78 78),Z1388,Z1388⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R Z3020 u60 60),(R Z6793 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z6950,Z35⟩,⟨(R u20 Z941 20),Z4527,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1555 29),Z5457,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R Z6292 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3674,Z7204,(R Z295 u78 78)⟩,⟨Z1137,(R Z4761 u78 78),Z1137,Z1137⟩,⟨(R Z1813 u103 103),Z5632,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6500,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z3881,Z7537,Z472⟩,⟨(R u93 Z1293 93),Z4960,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,(R (R Z5848 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2783 u120 120),Z6682,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,(R Z4146 u78 78),(R Z7704 u128 128),Z594⟩,⟨Z1411,(R Z5133 u78 78),Z1411,Z1411⟩,⟨(R Z2188 u108 108),Z6096,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),(R Z6814 u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z6990,Z88⟩,⟨(R u20 Z994 20),(R (R Z4575 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1593 93),Z5497,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z6394,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z340,Z3726,Z7280,Z340⟩,⟨Z1171,Z4804,Z1171,Z1171⟩,⟨(R u44 Z1832 44),(R (R Z5668 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2586 49),Z6538,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z509,Z4015,Z7568,Z509⟩,⟨Z1333,(R (R Z5008 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u39 Z2032 39),(R Z5968 u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),(R Z6725 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4182 u78 78),(R Z7740 u128 128),(R u16 Z729 16)⟩,⟨(R u124 Z1446 124),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2236 u108 108),Z6148,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3158,(R Z6834 u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3568,Z7089,(R u20 Z147 20)⟩,⟨Z1042,(R (R Z4660 u56 56) u120 120),Z1042,Z1042⟩,⟨(R (R Z1658 u80 80) u128 128),Z5540,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6432,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z364 16),Z3794,Z7491,(R u16 Z364 16)⟩,⟨Z1197,Z4852,Z1197,Z1197⟩,⟨(R (R Z1870 u68 68) u108 108),Z5718,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2626,Z6582,Z2626,Z2626⟩⟩,⟨⟨Z544,Z4055,(R Z7611 u128 128),Z544⟩,⟨Z1357,(R Z5062 u78 78),Z1357,Z1357⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6010 u68 68),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z6751 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z786 16),Z4318,(R Z7790 u128 128),(R u16 Z786 16)⟩,⟨(R u93 Z1488 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6192,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3258 u128 128),(R Z6852 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z6888,(R u65 Z22 65)⟩,⟨Z883,(R (R Z4454 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1508 29),Z5420,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6254,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z264,Z3635,Z7133,Z264⟩,⟨Z1118,(R Z4733 u78 78),Z1118,Z1118⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6476,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,Z7518,(R u1 Z408 1)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4920 u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1951,(R (R Z5784 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2755 u56 56),Z6656,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4107 u56 56) u120 120),Z7676,(R u16 Z570 16)⟩,⟨Z1392,(R Z5110 u78 78),Z1392,Z1392⟩,⟨(R u44 Z2152 44),Z6066,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3025,(R Z6797 u68 68),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z6956,(R u1 Z39 1)⟩,⟨Z962,Z4534,Z962,Z962⟩,⟨(R u29 Z1565 29),Z5464,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6358,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3680,(R Z7214 u128 128),(R Z299 u78 78)⟩,⟨Z1142,(R Z4767 u78 78),Z1142,Z1142⟩,⟨Z1818,(R (R Z5643 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6512,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z482,Z3885,Z7543,Z482⟩,⟨Z1315,Z4979,Z1315,Z1315⟩,⟨(R u39 Z1984 39),(R (R Z5859 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,Z6692,Z2787,Z2787⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4151 u78 78),(R Z7722 u128 128),(R (R Z615 u68 68) u108 108)⟩,⟨(R u20 Z1415 20),(R Z5138 u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2196 44),Z6106,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6819 u68 68),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,Z7013,(R u1 Z92 1)⟩,⟨(R u20 Z998 20),Z4599,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u16 Z1623 16),(R (R Z5504 u56 56) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2420 109),Z6404,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3733,Z7311,(R Z349 u103 103)⟩,⟨Z1177,Z4817,Z1177,Z1177⟩,⟨(R u44 Z1836 44),(R (R Z5689 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2590 49),Z6550,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z4028,Z7574,Z518⟩,⟨Z1343,(R (R Z5017 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u39 Z2039 39),(R Z5982 u68 68),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),(R Z6734 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4215,(R Z7758 u128 128),(R Z772 u80 80)⟩,⟨(R u124 Z1455 124),(R Z5176 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2240 u108 108),Z6156,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,(R (R Z6838 u68 68) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3574,(R Z7094 u128 128),(R u20 Z160 20)⟩,⟨(R u93 Z1076 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5547 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6440,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3810,Z7498,(R u16 Z368 16)⟩,⟨Z1201,(R (R Z4864 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 Z1917 109),Z5732,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2668 124),Z6590,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z548,Z4067,Z7623,Z548⟩,⟨Z1362,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1362,Z1362⟩,⟨(R u45 Z2084 45),(R Z6018 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),(R Z6755 u68 68),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4342,(R Z7796 u128 128),(R u16 Z790 16)⟩,⟨(R u93 Z1492 93),Z5242,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6204,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z6857 u68 68),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z6897,(R u65 Z26 65)⟩,⟨Z927,Z4475,Z927,Z927⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6270,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z273,Z3642,Z7158,Z273⟩,⟨Z1122,(R (R Z4747 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6484,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z7522,(R u65 Z446 65)⟩,⟨Z1254,Z4925,Z1254,Z1254⟩,⟨Z1962,(R (R Z5803 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R u44 Z575 44),Z4119,(R Z7687 u128 128),(R u44 Z575 44)⟩,⟨Z1396,(R Z5121 u78 78),Z1396,Z1396⟩,⟨Z2172,Z6078,Z2172,Z2172⟩,⟨(R u124 Z3030 124),(R Z6803 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z6971,(R u1 Z45 1)⟩,⟨(R Z984 u84 84),(R (R Z4540 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1569 29),Z5476,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6368,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3686,Z7224,(R u39 Z310 39)⟩,⟨Z1146,Z4773,Z1146,Z1146⟩,⟨(R u44 Z1823 44),(R (R Z5649 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2556 113),Z6520,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3975,Z7554,Z489⟩,⟨Z1322,Z4986,Z1322,Z1322⟩,⟨(R u39 Z1998 39),(R (R Z5871 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2831,Z6704,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4166 u78 78),(R Z7729 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1424 20),(R Z5143 u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2204,Z6122,Z2204,Z2204⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z6824 u68 68),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,Z7029,(R u1 Z104 1)⟩,⟨(R u20 Z1002 20),(R (R Z4608 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1628,Z5526,Z1628,Z1628⟩,⟨(R u44 Z2452 44),Z6412,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z353,Z3741,Z7322,Z353⟩,⟨Z1182,Z4827,Z1182,Z1182⟩,⟨Z1847,(R (R Z5698 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6558,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,(R (R Z4035 u56 56) u120 120),Z7582,Z531⟩,⟨Z1348,(R (R Z5038 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2048,(R Z5990 u68 68),Z2048,Z2048⟩,⟨Z2965,(R Z6739 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z778 16),Z4232,(R Z7768 u128 128),(R u16 Z778 16)⟩,⟨(R u29 Z1473 29),(R Z5182 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2246 44),(R Z6166 u128 128),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3208 u128 128),(R Z6843 u68 68),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3591,Z7102,(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),Z4692,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5557,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6448 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3817,Z7503,Z372⟩,⟨(R u20 Z1206 20),Z4887,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1931,Z5742,Z1931,Z1931⟩,⟨(R u113 Z2708 113),(R Z6598 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4078,Z7633,Z556⟩,⟨Z1376,(R Z5091 u78 78),Z1376,Z1376⟩,⟨(R u109 Z2116 109),(R (R Z6026 u68 68) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R Z6761 u68 68),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4354 u56 56) u120 120),(R Z7817 u128 128),(R u16 Z794 16)⟩,⟨(R u93 Z1496 93),Z5262,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3280,(R Z6861 u68 68),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3375,Z6920,(R u65 Z30 65)⟩,⟨(R Z932 u84 84),(R (R Z4500 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1535 93),Z5445,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6278,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3649,Z7165,Z286⟩,⟨Z1132,(R Z4756 u78 78),Z1132,Z1132⟩,⟨Z1789,Z5608,Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R Z6492 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z460,Z3877,Z7528,Z460⟩,⟨(R u93 Z1281 93),Z4932,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,(R (R Z5813 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2779,Z6674,Z2779,Z2779⟩⟩,⟨⟨(R u44 Z581 44),(R Z4134 u78 78),(R Z7696 u128 128),(R u44 Z581 44)⟩,⟨Z1407,(R Z5127 u78 78),Z1407,Z1407⟩,⟨(R Z2184 u108 108),Z6086,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3034 124),(R Z6808 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R Z6981 u128 128),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),Z4553,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1583 93),Z5488,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z6382,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z329,Z3710,Z7243,Z329⟩,⟨Z1155,Z4782,Z1155,Z1155⟩,⟨Z1828,(R (R Z5659 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z6530 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z505,Z3982,(R Z7560 u128 128),Z505⟩,⟨Z1329,Z4996,Z1329,Z1329⟩,⟨(R u39 Z2002 39),(R Z5960 u68 68),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6713 u68 68),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4172 u78 78),Z7736,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R Z5148 u78 78),Z1440,Z1440⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6829 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3551,Z7083,(R u65 Z128 65)⟩,⟨(R u20 Z1006 20),Z4652,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1654 u128 128),Z5533,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6420,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z358 16),Z3767,Z7390,(R u16 Z358 16)⟩,⟨Z1191,Z4840,Z1191,Z1191⟩,⟨(R (R Z1866 u68 68) u108 108),Z5708,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2614 113),Z6570,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,(R Z4050 u78 78),(R Z7587 u128 128),Z539⟩,⟨Z1353,(R (R Z5052 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2071,(R Z5998 u68 68),Z2071,Z2071⟩,⟨(R Z2970 u60 60),(R Z6744 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4239 u56 56) u120 120),(R Z7775 u128 128),(R u16 Z782 16)⟩,⟨(R u93 Z1484 93),(R Z5192 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2253 44),Z6182,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3234,(R (R Z6847 u68 68) u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3596,Z7109,(R u65 Z233 65)⟩,⟨Z1102,Z4702,Z1102,Z1102⟩,⟨Z1734,(R (R Z5573 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6456,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z389,Z3843,Z7509,Z389⟩,⟨Z1215,(R (R Z4899 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1940,Z5752,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6608,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,Z4086,Z7638,Z561⟩,⟨Z1383,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1383,Z1383⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨Z2997,(R Z6773 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,Z7844,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,(R (R Z5273 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6228,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,(R Z6871 u68 68),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36634 ok36634)
