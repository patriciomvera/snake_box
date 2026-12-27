import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 864774701002719248) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 14496235547) (lf 516139) (lf 516139)) (node (lf 53332287332377) (lf 16509747310) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7305658333200028598407) (lf 3539285) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 7895981166252251250712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 1044936277747367944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 972886382975057990) (lf 843877) (lf 843877))) (node (node (lf 112711552966797) (lf 79170474893328) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865973856010252) (lf 8264952079822667284510) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769480) (lf 11812323342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638241449)) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 7527172397661583638574) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 17181212708) (lf 15101206673) (lf 15101206673)) (lf 16577781975))) (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 10478020865789331144716) (lf 8264852992934283558928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499765) (lf 1044926383417786406) (lf 499765) (lf 499765)) (node (lf 778333) (lf 891809494249029668) (lf 778333) (lf 778333))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 7896107267041817853976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052551) (lf 9002947931467330224136) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 140753059119208) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 918823944382414872) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 7527046293573482151976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 101166882078734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906676941)) (node (node (lf 810733705035423890) (lf 918829992434565166) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702859460757) (lf 963875885588070454) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 14496956504) (lf 16309182611) (lf 16309182611)) (lf 1711431637323710524))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 7379508356586416799760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 828740405888663560) (lf 12953575599) (lf 12953575599)) (node (lf 794717) (lf 9002893903664964468772) (lf 794717) (lf 794717))) (node (node (lf 7379454317793767399556) (lf 3309935) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716705222821) (lf 864785696924467228) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166964745) (lf 108861046964236) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 9002983993249698086980) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 85767544659996) (lf 44531361898505) (lf 44531361898505)) (node (lf 855780697969082510) (lf 8265042157312772997160) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8707854109071898132676) (lf 8560262109091584475156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15638077617)) (node (node (lf 87421443301511) (lf 109964049014856) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 918844280784126024) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151174) (lf 2097336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1543626759) (lf 1543626759)) (node (lf 29140078370853) (lf 963849490866536464) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 792723703497785352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018385) (lf 1044936279760633894) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 918820091528314908) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 9002758782482003574796) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 9003056061838852423768) (lf 7986798631) (lf 7986798631))) (node (node (lf 7674638247921714299016) (lf 900806791725080606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686289) (lf 8265060173910305767468) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1098979474215436310) (lf 53331750395977) (lf 53331750395977)) (lf 7852679253)) (node (node (lf 7896026205551489900678) (lf 963880277192015939) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 747682759690207244) (lf 101717107974297) (lf 101717107974297)) (node (lf 972895731106496662) (lf 135253889826896) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3522845) (lf 548883) (lf 548883)) (node (lf 972861642219094152) (lf 6346382602065745772560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548467) (lf 1269870) (lf 1548467) (lf 1548467)) (node (lf 53332287234073) (lf 17181884534) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724199943) (lf 8264925054926368129048) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907571875973) (lf 7674728314962298044424) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 1098997068146311256) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582794) (lf 734172511369134104) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 900825489194156062) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 118756785979406) (lf 15772262603) (lf 15772262603)) (lf 7449976939)) (node (node (lf 83418980840616371656237074) (lf 105564659540012) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11363716799950764785684) (lf 8264961099116549947444) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912724066449) (lf 114360350015526) (lf 114912724066449) (lf 114912724066449)) (lf 7986913385))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 85837127663780156267462668) (lf 7379454313390888255504) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 936856485035114564) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 1098975077108449316) (lf 778323) (lf 778323))) (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241189) (lf 8265105198911463276568) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1153040260990173192) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 140753998643318) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745239183) (lf 1008913529116033048) (lf 11745239183) (lf 11745239183)) (node (lf 61026049810471) (lf 8264925063722461151272) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 11812372500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1067481769849749676)) (node (node (lf 1237015) (lf 105565196410932) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 7896125297933001785398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 16376004724) (lf 64327403610133) (lf 64327403610133)) (lf 17181884606))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 87421510402190) (lf 864791193677381648) (lf 87421510402190) (lf 87421510402190)) (node (lf 12819292319) (lf 11812274184) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 8560262117887677497380) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 6641611578635998052380) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 129751768203276) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8560226107782356140102) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250851336) (lf 1008913529384468508) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751783085) (lf 8264925065921484406828) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 12349259798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 129757943038128)) (node (node (lf 118207768879239) (lf 112163071557699) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 1008923970718318676) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 127556503011396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3375437) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 8264843990133075312664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 9002749773083725561864) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 9002947947960004640806) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787531) (lf 684626312694005776) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452171) (lf 7379454321087469649950) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 7969876222341210996748) (lf 119311039013061) (lf 119311039013061)) (lf 15638257831)) (node (node (lf 1204243) (lf 86867056287774) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 864790096179003438) (lf 12953460881) (lf 12953460881)) (node (lf 1513262256791060552) (lf 91270471270436) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7852433461)) (node (node (lf 48929945346069) (lf 112155823800387) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703145) (lf 1062934733606715404) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 14496415832) (lf 1777753) (lf 1777753)) (lf 3490065)))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 972878684850651272) (lf 7526974222785304559632) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 2097179) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 7305658340891777351716) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 864791194214252568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 1153029265873731592) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 936857586492899398) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 774708756306296856) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390243469) (lf 1008911880251244574) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 135249460641806) (lf 1679437) (lf 1679437)) (lf 7315742797)) (node (node (lf 99516071190675) (lf 94568939421740) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 963875885453852724) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 11140972582) (lf 15101206729) (lf 15101206729)) (lf 206716105818200))) (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 990878240020267148) (lf 7527046280379342618640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 1044943975603830854) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 1044936279626416164) (lf 1810635) (lf 1810635))) (node (node (lf 110511187435657) (lf 3228009) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 7526983236581629083676) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 81373255860236) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 9002902928456405270596) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 864791195287994408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 135249863294996) (lf 130305886871693) (lf 130305886871693)) (lf 201218077802542)) (node (node (lf 30238650343447) (lf 918833285130903604) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 963880284305670216) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 13289062470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105537))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 918839886764146704) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 114358336749576) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 1153049058962374692) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888523) (lf 3506553) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521160329) (lf 8264952078723155656732) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 17181016076) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 9002983994349209714758) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316511015049) (lf 783715955963707422) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702697) (lf 819749695819005996) (lf 11879702697) (lf 11879702697)) (node (lf 14027382927) (lf 134150485868566) (lf 14027382927) (lf 14027382927)) (lf 16577896691)) (node (node (lf 118209782145171) (lf 117660629778499) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 747682759421771784) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 114362497499206) (lf 135804250415303) (lf 135804250415303)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 8264852997332330070040) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 7969741112153366380552) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 114361558761552) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743109) (lf 774708755769425936) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 864785697058684958) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 9002947933666353479692) (lf 119310502109321) (lf 119310502109321)) (lf 1908841)) (node (node (lf 12013723795) (lf 783718705078321192) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 864791195690647598) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 108862657576996) (lf 14027432137) (lf 14027432137)) (lf 16443654324)) (node (node (lf 1261056275853262856) (lf 123151745450051) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864792845495992488) (lf 11007123492) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106603545) (lf 129757942218856) (lf 48934106603545) (lf 48934106603545)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 1044925283906158628) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123159866687640) (lf 9002758795676143108132) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059360903) (lf 105563317501976) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 9002902895471056437256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 140751448506448) (lf 1892515) (lf 1892515))) (node (node (lf 9961448981879765196806) (lf 105564056256536) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130303739076749) (lf 963857187447930910) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7969732108252646506510) (lf 44535388872717) (lf 44535388872717)) (lf 13429720636300764741676)) (node (node (lf 99516071190661) (lf 1008913530458210348) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1008905279020630068) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1507504) (lf 1728595) (lf 1728595)) (lf 208914994790492))) (node (node (node (lf 4630618117) (lf 3457327) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 7379481334988652527632) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 76974940848136) (lf 4228309039) (lf 4228309039)) (node (lf 120960373571738) (lf 140749837729828) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 7527028272577902870556) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933703852103) (lf 91268860657676) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 9002947964452679057476) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 819740898585133084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 1008911880922333224) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 8560027921910960783380) (lf 130306960629957) (lf 130306960629957)) (lf 17248919729)) (node (node (lf 84023517546404981246148614) (lf 1008905279020490804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 1008918479602712652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 15839199340) (lf 48934106488855) (lf 48934106488855)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 7527172381168909221904) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 9127706632) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510338135) (lf 1044931881714122790) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 918839887569453084) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 7305649320498383061004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 8707836094666878156880) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559501) (lf 105563720015902) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318390276241) (lf 105564659679276) (lf 97318390276241) (lf 97318390276241)) (node (lf 13960298638) (lf 792723704437309462) (lf 13960298638) (lf 13960298638)) (lf 16577880243)) (node (node (lf 6715326495144419672198) (lf 123158390112352) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 85221278859272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 17181491270) (lf 118211661586583) (lf 118211661586583)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 7379454317788934766616) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 972874285662797832) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 134152768061556) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112711552868493) (lf 105564056190992) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316684945203691532) (lf 864786796570329118) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906121) (lf 82472901722126) (lf 128107668906121) (lf 128107668906121)) (lf 13282128667113555558440)) (node (node (lf 15944596496403) (lf 900812289283219496) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 918839888777412654) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 129753378816036) (lf 15101206729) (lf 15101206729)) (lf 7986896951)) (node (node (lf 101715094462601) (lf 6346364587667236257808) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 13153894427) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 134156257230956) (lf 5973401673) (lf 5973401673)) (lf 3408153))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 155653) (lf 155653)) (node (lf 119309428007061) (lf 7895891089861657165840) (lf 119309428007061) (lf 119309428007061)) (node (lf 417835) (lf 14496784472) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 2097262) (lf 5973385289) (lf 5973385289))) (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8264916047727113371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1062950676256882696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 972891880533196880) (lf 827459) (lf 827459))) (node (node (lf 6346382602072256233604) (lf 963849490866397200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 864791194616905758) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443753096) (lf 12349194254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638012073)) (node (node (lf 46732801187861) (lf 810742495423397932) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 8265042160611307880494) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712273) (lf 11812519974) (lf 1712273) (lf 1712273)) (lf 16577781943))) (node (node (node (lf 1597579) (lf 3227943) (lf 1597579) (lf 1597579)) (node (lf 10478164980977407000588) (lf 6346436645261274316816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 1062940781927301158) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 972874287541846052) (lf 761939) (lf 761939))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 8265042148516679974936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 1153035862943596552) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1099008063799459948) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 83568521404440) (lf 9731956871) (lf 9731956871)) (node (lf 8707709974640019669132) (lf 8264916056523206393896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 936849887092932622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906676909)) (node (node (lf 810731505810817156) (lf 963865988708352046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 1008911881861857334) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771729391762) (lf 15570698344) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249001663))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 7527082309176361648144) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 82472499068936) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 9076680879959936892964) (lf 6510321693) (lf 6510321693))) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 97318121808009) (lf 7527046286976412385308) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 114358605185036) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1153040265016705092) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 107212853379100) (lf 44531361882121) (lf 44531361882121)) (node (lf 855780697969049742) (lf 918826688598081576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8117504253868195217548) (lf 9002983966861419020308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248690353)) (node (node (lf 100615985504407) (lf 109964048269379) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 963880277192114248) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 108864805060676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293443))) (node (node (node (lf 2617368583) (lf 3293511) (lf 2617368583) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 1008885487811330064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151792) (lf 828752500516749320) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332555800657) (lf 1062950678270148646) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745468587) (lf 8265060165114212745244) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 936849886958714892) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 1153055659521900632) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248256140) (lf 900827138461597726) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751733905) (lf 963864884029325356) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388905489) (lf 140749837615126) (lf 44535388905489) (lf 44535388905489)) (lf 958565)) (node (node (lf 7896026205551422750854) (lf 963880284506996808) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 882790748511567884) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108004270019068054) (lf 17181573200) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 6641530507245635469328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548459) (lf 16375513115) (lf 1548459) (lf 1548459)) (node (lf 6510288921) (lf 792724804888477732) (lf 6510288921) (lf 6510288921))) (node (node (lf 40134926016521) (lf 3359067) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540203047) (lf 864790094702608408) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649893058) (lf 7969876220142187741192) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 1099005864239333480) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980775231620) (lf 711652308504789016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 918839887703670814) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 127552879132686) (lf 13758980235) (lf 13758980235)) (lf 15906726059)) (node (node (lf 83418980840614172431630340) (lf 107215270019116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 900825490670551092) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 118758396592166) (lf 15101206733) (lf 15101206733)) (lf 7986913369))) (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 7527028265980833103888) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 972885282054144068) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 1107982276363206692) (lf 778315) (lf 778315))) (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 6198817663272125448220) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 1153049057083326472) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 7674737355146901635140) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 734173611149213724) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 864790095776350248) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 12349243412) (lf 114912724082885) (lf 114912724082885)) (lf 201218077835366)) (node (node (lf 17044108140563) (lf 107215270084660) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 8265105215404137693238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 16510222454) (lf 64327135043605) (lf 64327135043605)) (lf 2097342))) (node (node (node (lf 11074117765) (lf 3473723) (lf 11074117765) (lf 11074117765)) (node (lf 104464276209814) (lf 819734302656217104) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564855) (lf 12349145096) (lf 1564855) (lf 1564855)) (node (lf 761933) (lf 972867686848200740) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 101716705222793) (lf 864786796436111388) (lf 101716705222793) (lf 101716705222793)) (node (lf 57730333745221) (lf 9396142092) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 9002947965552190685254) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250834952) (lf 756694358199435294) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97318524526737) (lf 864790096044785708) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 108861718052886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753327751344)) (node (node (lf 118209782161559) (lf 112163273834572) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 698134917183275016) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 134153572876356) (lf 119311441748167) (lf 119311441748167)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 3391821) (lf 4765048839) (lf 4765048839)) (node (lf 99517413531813) (lf 6198817661073102192664) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 1153011673687425032) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 8560262118987189125158) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049483) (lf 702640711203520528) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772016811) (lf 7527028273677414498334) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 9002893890470824935436) (lf 128107132035269) (lf 128107132035269)) (lf 16577781959)) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 7084346957107568115856) (lf 7527082325669036064814) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1513254010118275088) (lf 11812503588) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 7852433461)) (node (node (lf 48929945346057) (lf 963882476215304259) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 85221547294732) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 134154915053656) (lf 53332287348821) (lf 53332287348821)) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 237595) (lf 702640712344371216) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 2097307) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 7969741127546529169444) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 79791760605869320014209030) (lf 3539291) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 8264961083723387158552) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 7674737322161552801800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 972891881070067792) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 783715955561054232) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304007577765) (lf 7896107270340352737310) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 17181032462) (lf 59928551710789) (lf 59928551710789)) (lf 7315742765)) (node (node (lf 99516339626131) (lf 94563637682220) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 1008911881727639604) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085524113) (lf 134151559610406) (lf 123709085524113) (lf 123709085524113)) (lf 1693418338862825560))) (node (node (node (lf 4630585349) (lf 3506477) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651873428) (lf 774698306382430224) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 1098987168514752539) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 1062950678135930916) (lf 1810587) (lf 1810587))) (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 711654508668895260) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 6051198665889813790732) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1153030369411907652) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480967) (lf 783715955829489692) (lf 10671480967) (lf 10671480967)) (node (lf 97318524510375) (lf 918839888374759464) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 792723704303091732) (lf 121510062301381) (lf 121510062301381)) (lf 17248919785)) (node (node (lf 47830836387863) (lf 98966985932852) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 1008916280579457096) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 13960151120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248821441))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 105562780631056) (lf 352291) (lf 352291)) (node (lf 106115691389105) (lf 118756383326216) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 101166882275366) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 6789194545579406164104) (lf 864791194482688028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933703852041) (lf 6125057699778824273932) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1153040265150922822) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559503) (lf 810734798842003486) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783057) (lf 8264961094718503436332) (lf 106114751783057) (lf 106114751783057)) (node (lf 13624729743) (lf 135249997512726) (lf 13624729743) (lf 13624729743)) (lf 16443662547)) (node (node (lf 100615985488007) (lf 123158187999267) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 882790748243132424) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 118760544075846) (lf 119311441649815) (lf 119311441649815)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 6641584554839210524696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 1153012773199069192) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 118759605272664) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112709673787525) (lf 783715955024183312) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964965) (lf 7527046288075924013086) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 8707836057283482812428) (lf 128106595131529) (lf 128106595131529)) (lf 7047274537)) (node (node (lf 14161207443) (lf 810740302842593320) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 7527091332868290822190) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 114360215797796) (lf 15101206733) (lf 15101206733)) (lf 134706416615604)) (node (node (lf 84122774184073) (lf 123158389325908) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 11141341222) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348809) (lf 134155988795496) (lf 53332287348809) (lf 53332287348809)) (lf 3162391)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 1269907) (lf 864777999537651728) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1062939682415673380) (lf 1548349) (lf 1548349)) (node (lf 119311374549144) (lf 9076545771971115532324) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 6715398561535624495238) (lf 963875883574804504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 1153030365385375752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 1098997068683182168) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 105563317362712) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 1008893184392724510) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 9002749776382260445198) (lf 59928820162573) (lf 59928820162573)) (lf 15906726093)) (node (node (lf 99516339626117) (lf 819750800632234030) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025317) (lf 900825490804768822) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 13154779204) (lf 5839167571) (lf 5839167571)) (lf 208914994790460))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 7527055287578597376016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 6051162634893771505672) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 7305793448880598712356) (lf 1810525) (lf 1810525))) (node (node (lf 7379454313395251101828) (lf 3211631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 756690504942682140) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874311) (lf 11812306956) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1153035866970128452) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 105564056289308) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 7527172394363048755240) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 972874286468104212) (lf 121509793800333) (lf 121509793800333)) (lf 15906513073)) (node (node (lf 87421443301523) (lf 1008913530995081268) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 117660629778516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426915254295) (lf 1507438) (lf 65426915254295) (lf 65426915254295)) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 900799095949033488) (lf 1400995) (lf 1400995)) (node (lf 141300197695665) (lf 134149546344456) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338079) (lf 1098975077242667046) (lf 6510338079) (lf 6510338079))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 105563585937436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 7969732107153134878732) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 972891876104011856) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559497) (lf 107215269904414) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686313) (lf 963875884916981804) (lf 11879686313) (lf 11879686313)) (node (lf 13960265870) (lf 7231862349700968775702) (lf 13960265870) (lf 13960265870)) (lf 1108019665060905138)) (node (node (lf 7895918115861830975622) (lf 918844288233209928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 698140415009931276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 118761215164496) (lf 135804116164759) (lf 135804116164759)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 6641602578041397330052) (lf 7895963151853741735960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 1044931879700856840) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652184) (lf 17181376688) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293049477) (lf 105562780491792) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856059428) (lf 7527055295275178770462) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769540) (lf 6051207674188580175886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257865)) (node (node (lf 15944596496389) (lf 918826693899681832) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308953267) (lf 105564793897006) (lf 16308953267) (lf 16308953267)) (node (lf 1712329) (lf 11006754852) (lf 1712329) (lf 1712329)) (lf 7986667575)) (node (node (lf 119307280507017) (lf 6420151563962208682000) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 13154607172) (lf 499755) (lf 499755)) (node (lf 5973401625) (lf 135255768875116) (lf 5973401625) (lf 5973401625)) (lf 3424537))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 286725) (lf 286725)) (node (lf 119309428007049) (lf 5829873768000938803216) (lf 119309428007049) (lf 119309428007049)) (node (lf 11584834534455200006170) (lf 15570526312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973385241) (lf 135256305746036) (lf 5973385241) (lf 5973385241))) (node (node (lf 13745036271621) (lf 3408215) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 864786796167675928) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 140749837500424) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 114361021349968) (lf 876647) (lf 876647))) (node (node (lf 7526974222789667537028) (lf 1008885487811190800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 7527091324072197799966) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 108861181181966) (lf 1663051) (lf 1663051)) (lf 1049465172316979368)) (node (node (lf 83417800140907063963435012) (lf 819749701120606252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 1008901980485746734) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 12349390886) (lf 123709085556937) (lf 123709085556937)) (lf 16577650871))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 10478164998020038606868) (lf 6420223621556246741008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499757) (lf 118759604551707) (lf 499757) (lf 499757)) (node (lf 761931) (lf 1044931881579905060) (lf 761931) (lf 761931))) (node (node (lf 92918464454789) (lf 3195235) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 963853888913047576) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 8560262102494514708488) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 140753327554668) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 963853888912908312) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 864786797241417768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 1044936278150021134) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906480301)) (node (node (lf 810733704834072708) (lf 1008901984982138926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 8265042165009354391606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 15839133804) (lf 64327403610181) (lf 64327403610181)) (lf 2097398))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 105014031999119) (lf 810727103401459728) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581247) (lf 90169080578056) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 7969885242734605287460) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 774704903452196892) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 118756651761676) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 1153049061109858372) (lf 16443613413) (lf 16443613413))) (node (node (lf 1224988445433233416) (lf 963856087936163868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855780147877691534) (lf 6641611587432091074604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 90170020102166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140753327947984)) (node (node (lf 118208171548823) (lf 109964250579016) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 1008916274136907848) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 114362363281476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 3342663) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 864776900562878488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 7969732104954111623176) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 101166210727974) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 1008892084881096732) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 1044936278015803404) (lf 119310502125705) (lf 119310502125705)) (lf 16577798375)) (node (node (lf 936845489248256136) (lf 918823944785068062) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460905) (lf 1008900880974118956) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 1153035863883120662) (lf 53331750395921) (lf 53331750395921)) (lf 958549)) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 936833944040112140) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108004270018969750) (lf 127557845188696) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3408145)))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 864776900026007568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548443) (lf 16509747227) (lf 1548443) (lf 1548443)) (node (lf 5973286937) (lf 828753601907441700) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 810731501447970840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 8560172030501967134728) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 972885284000301124) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582788) (lf 756694357796782104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 105563720155166) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 129751902421006) (lf 1925323) (lf 1925323)) (lf 129758144315562)) (node (node (lf 83418980840616371656237060) (lf 918828892922937388) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 918839889180065844) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 127554489745446) (lf 123709085556881) (lf 123709085556881)) (lf 7986815065))) (node (node (node (lf 872488965) (lf 3375405) (lf 872488965) (lf 872488965)) (node (lf 121506572181645) (lf 756683907872915472) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 1044942876092203076) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287955020955674) (lf 891813892295540772) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 6346391615862070296604) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 78074720927756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 7969885260326791331908) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480971) (lf 711654507528044572) (lf 10671480971) (lf 10671480971)) (node (lf 11142112669538808283150) (lf 7527082322370501181480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 107762072190996) (lf 130305886871749) (lf 130305886871749)) (lf 1648378493627318318)) (node (node (lf 30238247673875) (lf 900818892459933748) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 918844288031883336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 2097328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2015422))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 104464276209806) (lf 8264961079325340647440) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 8707908128071660404772) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521225897) (lf 8264925057125391384604) (lf 128105521225897) (lf 128105521225897)) (node (lf 48933166948361) (lf 134149814779916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1153035867104346182) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724190736521) (lf 774708756708950046) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 8264952087519248678956) (lf 11879702701) (lf 11879702701)) (node (lf 14027415751) (lf 114359276273686) (lf 14027415751) (lf 14027415751)) (lf 140753059315888)) (node (node (lf 100615985488019) (lf 12886237268) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 10402988040) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 135253084520516) (lf 135804250415315) (lf 135804250415315)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552453) (lf 6346391613663047041048) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 792724803009429512) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 1153049059096592422) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479093899) (lf 711647910458277904) (lf 112710479093899) (lf 112710479093899)) (node (lf 15771984011) (lf 756691604454309918) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 9002902897670079692812) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927)) (node (node (lf 10134659219) (lf 1008893184392585246) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 810743596075876398) (lf 1466419) (lf 1466419)) (node (lf 1513262256791027728) (lf 12349374500) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 16443654372)) (node (node (lf 48929945329673) (lf 1008918473160097859) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973658265) (lf 10403037198) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603593) (lf 135254426697816) (lf 48934106603593) (lf 48934106603593)) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 253979) (lf 6198817656675055681552) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 747687708499165220) (lf 1466539) (lf 1466539)) (node (lf 123709622395033) (lf 8560036937906308562980) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 900825488791502872) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 7969885227341442498568) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1044949475108126800) (lf 1990887) (lf 1990887))) (node (node (lf 9961376916589078724614) (lf 810737553325326360) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915728511117) (lf 918821191039942686) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 792723703900438542) (lf 42336231399437) (lf 42336231399437)) (lf 7315693613)) (node (node (lf 86321931657349) (lf 963864884029186092) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 7896107282434980642868) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027399313) (lf 135251071254566) (lf 14027399313) (lf 14027399313)) (lf 206716105719896))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 990895282651873420) (lf 6641611572038928285712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864795044384964764) (lf 1044953871208480856) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728715) (lf 1098979475154960420) (lf 1728715) (lf 1728715))) (node (node (lf 110512261243017) (lf 3342697) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 6641584557038233780252) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 9002686724887965515788) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 7969930296323065118788) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 810733699330375708) (lf 11745222791) (lf 11745222791)) (node (lf 97318524510351) (lf 105564391243816) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 7231862348601457147924) (lf 130306155323589) (lf 130306155323589)) (lf 15906709681)) (node (node (lf 47832447000599) (lf 98961684193332) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 112163071623244) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 14497022040) (lf 1761367) (lf 1761367)) (lf 17248821441))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 963875883037933584) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 127552476479496) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832738461) (lf 936845490657034278) (lf 14832738461) (lf 14832738461))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560118009301034123428) (lf 819740899725983772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 828752500785184780) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1153049061244076102) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316510998665) (lf 819744752982736926) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460911) (lf 900825490133680172) (lf 12953460911) (lf 12953460911)) (node (lf 13960298694) (lf 17181098006) (lf 13960298694) (lf 13960298694)) (lf 16443662515)) (node (node (lf 118208171532423) (lf 123158188548192) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 1044920334828765192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 127556637229126) (lf 135804250415255) (lf 135804250415255)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 6715371531134182948888) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 101166882029576) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 127555698294888) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95118293082253) (lf 810737552788455440) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723173) (lf 774706002963824670) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013001) (lf 9003074034455920082956) (lf 119311039013001) (lf 119311039013001)) (lf 7047258153)) (node (node (lf 7748434236364146507923) (lf 819747502097350696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 1712333) (lf 118758262374436) (lf 1712333) (lf 1712333)) (lf 16443539636)) (node (node (lf 101715094462613) (lf 1008923970718318659) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 1441947) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288983) (lf 135255500439656) (lf 6510288983) (lf 6510288983)) (lf 3211543)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 1269899) (lf 7526983229984559317008) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 90170356252708) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 1153012775078117412) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322024707362447522) (lf 1008911879848591384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 7969930263337716285448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1062977067757174888) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 900803493190197272) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 8265105202209998159902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 9076536752677232869390) (lf 59928551661581) (lf 59928551661581)) (lf 15906726061)) (node (node (lf 6641530511650192507012) (lf 105564794544174) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 918839889314283574) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 13288996934) (lf 16309215443) (lf 16309215443)) (lf 208914994659388))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 8264925050528321617936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 828739306377019400) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 7969876235535350530084) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793297612932) (lf 3244399) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 8264898035527627112476) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 12349177868) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 8560262135479863541828) (lf 15906709733) (lf 15906709733))) (node (node (lf 9346855575561) (lf 105563585798172) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780697969082534) (lf 900812290088566824) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 130305886822541) (lf 936849887495585812) (lf 130305886822541) (lf 130305886822541)) (lf 17248886993)) (node (node (lf 100615582834835) (lf 105565331415094) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 123158187999316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426781003799) (lf 16376070260) (lf 65426781003799) (lf 65426781003799)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 7896107262643771342864) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 135249057988616) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 891813892429758502) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118009301034107016) (lf 963875883843239964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 8560027917512914272268) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 9002983999846767853648) (lf 7449927751) (lf 7449927751))) (node (node (lf 792713258540826760) (lf 900806791724818462) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766673) (lf 1008911881190768684) (lf 106114751766673) (lf 106114751766673)) (node (lf 13557612686) (lf 140749300744214) (lf 13557612686) (lf 13557612686)) (lf 2007157)) (node (node (lf 7896026205551489900690) (lf 109962102210632) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 10403020812) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 127557308317776) (lf 135804116066455) (lf 135804116066455)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3424597) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 8264898033328603856920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 1098975075229401096) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652176) (lf 972885283463430212) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112710479093893) (lf 107215269789712) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532857727317475340) (lf 8264925058224903012382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7969930299079227113608) (lf 90169483231246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257833)) (node (node (lf 29139004497941) (lf 1008913530189774888) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 963875885051199534) (lf 16308920467) (lf 16308920467)) (node (lf 14027399313) (lf 134151425392676) (lf 14027399313) (lf 14027399313)) (lf 16577880279)) (node (node (lf 119309428007063) (lf 6641512492847125954576) (lf 119309428007063) (lf 119309428007063)) (node (lf 499739) (lf 13288128539) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 17181802604) (lf 53332287332425) (lf 53332287332425)) (lf 3522841))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 828746454143238280) (lf 6198808649475800924176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 15838961772) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 17181868148) (lf 6510288969) (lf 6510288969))) (node (node (lf 22541666230281) (lf 3424599) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 783709903683698712) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 7305793433487435923464) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1044953872617767000) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046280383705464964) (lf 1008913528579162128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 8264961087021922041886) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679563) (lf 114358739402766) (lf 1679563) (lf 1679563)) (lf 1925227)) (node (node (lf 83418980732527781374738436) (lf 105564660326444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 864791196093300788) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 108862791794726) (lf 14027432137) (lf 14027432137)) (lf 1112522164304265398))) (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 10478164998020038606860) (lf 864783497095872528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499741) (lf 891820488761327684) (lf 499741) (lf 499741)) (node (lf 761883) (lf 96768029999140) (lf 761883) (lf 761883))) (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 1008889885857841176) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 9002983960264349253640) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 140753864425588) (lf 1876069) (lf 1876069))) (node (node (lf 10671497359) (lf 1008889885857701912) (lf 10671497359) (lf 10671497359)) (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 90169885884436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130307497500845)) (node (node (lf 810733705035423876) (lf 105565197197364) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424759972) (lf 918834385179476022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1441902) (lf 48933972254741) (lf 48933972254741)) (lf 17181884606))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 855771350710796430) (lf 8264952072126085890064) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 91268592222216) (lf 12819292335) (lf 12819292335)) (node (lf 761941) (lf 8560181053094384680996) (lf 761941) (lf 761941))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 8264916049926136627228) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 127552744914956) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7969930297422576746566) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851340) (lf 1008892084880957468) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318524526761) (lf 864786797509853228) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132620) (lf 11812388886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140753327947952)) (node (node (lf 100615582834823) (lf 112163072270412) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 8265105225299742343240) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 118760409858116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326211))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 7895909108658213191704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620096901296) (lf 8707601867903835865096) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12986944728738600517712) (lf 140749837746214) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 864783498035396638) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 140749837533196) (lf 128106595147913) (lf 128106595147913)) (lf 15638257863)) (node (node (lf 936845489248239752) (lf 918821190502998046) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879653521) (lf 6715425586424339398702) (lf 11879653521) (lf 11879653521)) (node (lf 53331750363153) (lf 9002983967960930648086) (lf 53331750363153) (lf 53331750363153)) (lf 958517)) (node (node (lf 13745439023113) (lf 112161125466188) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 1044920335097200652) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108003719927611542) (lf 129756868477016) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1138821) (lf 1138821)) (node (lf 972878684850667656) (lf 7379400270195359711248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564851) (lf 16510050422) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 7231871364596804927524) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9002893888271801679880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1098986073566904388) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 878294296514854936) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 963875883977457694) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 9530359822) (lf 1663115) (lf 1663115)) (lf 1941613)) (node (node (lf 86321931657363) (lf 918841537910636588) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025331) (lf 105565196550196) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 129753513033766) (lf 14027432081) (lf 14027432081)) (lf 7852597337))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 846763051944411276) (lf 864785696119160848) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 972886381565771846) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 972878685588357156) (lf 1810643) (lf 1810643))) (node (node (lf 92919001391241) (lf 3211625) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333122667058085896) (lf 864778000342958108) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1646665) (lf 828740406157099020) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 8560181070686570725444) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 810740297540993064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 134150351650836) (lf 112713566560397) (lf 112713566560397)) (lf 201218077835310)) (node (node (lf 47830433718291) (lf 918833290969448500) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857885867424645268) (lf 109964048367688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 13154844740) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2105569))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 900825488254631952) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 108860778528776) (lf 1564847) (lf 1564847)) (node (lf 761885) (lf 9003056033251550101540) (lf 761885) (lf 761885))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 128104984289417) (lf 864790094971043868) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 135249326424076) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 8560262136579375169606) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 774706001822973982) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 864791195556429868) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027415695) (lf 118757322850326) (lf 14027415695) (lf 14027415695)) (lf 1990771)) (node (node (lf 118208171532435) (lf 12885590083) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 738675560167014408) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 17181474884) (lf 119311441748119) (lf 119311441748119)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 864778000074522648) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 828753600028393480) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 107764488994884) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 86321394720901) (lf 756694357259911184) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 8264898036627138740254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 7969930265536739541004) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959)) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8264952088618760306734) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 107763145932836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 134706416615604)) (node (node (lf 1261056275853262868) (lf 117653516222531) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288604825) (lf 10403086356) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973401685) (lf 17181638744) (lf 5973401685) (lf 5973401685)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 1286299) (lf 6420178585559972954128) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 882795697320525860) (lf 1400987) (lf 1400987)) (node (lf 123159866687688) (lf 8707610890496253411364) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 918839887301017624) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504451858498) (lf 8560181037701221892104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 1098992670636671056) (lf 1892547) (lf 1892547))) (node (node (lf 9961448974183116652550) (lf 819738699561877528) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304007577741) (lf 7896125284738862252062) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 828752500919402510) (lf 59928820162629) (lf 59928820162629)) (lf 7315497005)) (node (node (lf 99516339658901) (lf 1008900880973979692) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859493557) (lf 8265060178308352278580) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206673) (lf 17181229094) (lf 15101206673) (lf 15101206673)) (lf 206715971502168))) (node (node (node (lf 2483134469) (lf 3408175) (lf 2483134469) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 864786795630805008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1062977065811017832) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1107986674409717796) (lf 1663131) (lf 1663131))) (node (node (lf 6198790635083801870468) (lf 3244397) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 864783497901178908) (lf 101716705222823) (lf 101716705222823)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8560226106682844512324) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 819744752848519196) (lf 11745353871) (lf 11745353871)) (node (lf 105015240155303) (lf 963875884648546344) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 7969732111551181389844) (lf 114912724033677) (lf 114912724033677)) (lf 17248919761)) (node (node (lf 47832447049751) (lf 963869282075697204) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 963882483328925772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426915254343) (lf 15570763880) (lf 65426915254343) (lf 65426915254343)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 1008911879311720464) (lf 1351843) (lf 1351843)) (node (lf 106115557171377) (lf 129751499767816) (lf 106115557171377) (lf 106115557171377)) (node (lf 123160135041180) (lf 972874287676063782) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 24740152582149) (lf 3219847) (lf 24740152582149) (lf 24740152582149)) (node (lf 8560081976655523119240) (lf 900825489059938332) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745161) (lf 7231862344203410636812) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 8560262142076933308496) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697043081) (lf 105564056305694) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702673) (lf 918839888643194924) (lf 11879702673) (lf 11879702673)) (node (lf 114362766901390) (lf 6125057705276382412822) (lf 114362766901390) (lf 114362766901390)) (lf 16577880275)) (node (node (lf 118209782210711) (lf 123158187999299) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1062934733338279944) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 135253218738246) (lf 135804116164807) (lf 135804116164807)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 864783497632743448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 891809492369981448) (lf 1728707) (lf 1728707)) (node (lf 1153045214430691536) (lf 129754721550444) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112710479126669) (lf 819744752043212816) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403915789) (lf 6641611579735509680158) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 1098955282677874700) (lf 128107132035209) (lf 128107132035209)) (lf 7047028777)) (node (node (lf 1220629) (lf 105564391890984) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 900825490267897902) (lf 16308936883) (lf 16308936883)) (node (lf 14027432081) (lf 127554355527716) (lf 14027432081) (lf 14027432081)) (lf 2023543)) (node (node (lf 119307280507029) (lf 5829855753602429288464) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845361676440) (lf 1507483) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287348761) (lf 17181769832) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 1286173) (lf 711647911599128592) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 140748495478820) (lf 4094074909) (lf 4094074909)) (node (lf 123159866572952) (lf 882802294994272292) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 7527172385566955733016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 8560226073697495678984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 1099005864776204392) (lf 1925283) (lf 1925283))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 864785697729773608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 9076545759876487626766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029)) (node (node (lf 702645114753925252) (lf 107215270035502) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103915996881045) (lf 105565330767926) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 13960085584) (lf 14430134419) (lf 14430134419)) (lf 208914457788476))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 864790094165737488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 78074452492296) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 8560172045895129923620) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399558) (lf 3285391) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 6715389547731715719196) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 107761535320076) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 8707836088069808390212) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898509) (lf 918823944650850332) (lf 44531361898509) (lf 44531361898509)) (node (lf 792729753094504590) (lf 7896107275837910876200) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130306960629901) (lf 1098979474081218580) (lf 130306960629901) (lf 130306960629901)) (lf 17248886961)) (node (node (lf 118207768879251) (lf 107215270101046) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 1008923977160851542) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 16510287990) (lf 65426780905495) (lf 65426780905495)) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 8265042144118633463824) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 17180983304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 936849888703545382) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 1008911880117026844) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 738667312084975628) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 9003056057440805912656) (lf 7449927719) (lf 7449927719))) (node (node (lf 936828446616682632) (lf 900809546275553310) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460909) (lf 918828887621337132) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 936849887629803542) (lf 1712209) (lf 1712209)) (lf 958579)) (node (node (lf 7896026202252887867526) (lf 109964249694280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 738675560435449868) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270019068102) (lf 134154378182736) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 864785696656031768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 936849886690279432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589619408) (lf 1098986073030033476) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 112711552835717) (lf 900827137522073616) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856059404) (lf 864790095105261598) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 91268994875406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638241481)) (node (node (lf 46731190542357) (lf 783720904101576748) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 1008911881324986414) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843409) (lf 135250937036836) (lf 1843409) (lf 1843409)) (lf 16577880247)) (node (node (lf 101715094446217) (lf 6715299469142098378768) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 13959913552) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 16375513198) (lf 6510288981) (lf 6510288981)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p31279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa4406502b80a240aa816c2510dc60a3a6a6c6e91a9940ae2778490a053218c412828ca04f21344328fc6a04b081416580bea04711442944315862a0c1420c50219ea2217280fc00d00320e740d14825912a20923dcc7b910a1407618b853d020d173e2e78638a0373e744565019862a08ac7f450178d361db27d5c47309c23eaa80ac7510d961a92809c5a70901404630f84a10c31403e3658fac9e0f11c478347d7912a1f5a806c1fb00de02f2805c6eb00e612b2804c041029a3f623fbc2510fed401e0ef81dd0022049c05c482390461f8e46387e2a00b174c2565003802200340ec48bf801a076a3fbc6d900ce0a3a27cc8bf0fed0ebe16884f9017d0eae1d784090755177e25085de9e9f01fc7a750018afe19f27ffc44f0f553ff62128b4a9ff7010405b8017020d078669581ed1b6907760f0801903b93fe66258db7055a35b27fbc257009609ea7fac5070aad1dd66da8d2b03d235223b8c7750d1a1dc2076c01f01da3c427f9c64b01ba189438b8ff185fe3fbe4708831918a20c27f6c55b0aaa032c09c4feb8d9e0a0a7f4c0c702053f9e3a8876e9fcb1b2c3b74fe3825a00a20b8c1cd02e20eb41f94fe1888e0f527efc16d03b52b8e06e8ae2916b213445a4e939d263a52132c24f006e0bdc1324e939d261e3c74b4fdd82da068a7edc0c702713f6606381069e8310147a088d89e47086479186389faf0964151c6ed05453f5632886789fa718c42aa4841919e21027e8c4710d96124a7e7c31d064a0b94082424d889a093211ac21704693f3606381049f97096c17280289f6b017c7da485b824605923dcc7b910b6126a7e4c01b0d493f1e371849b88d6126a245c47109153f16235806b09393f0e1b984189f830eb4101819e9f7f01b47c94fbd8ece1d945224fbb84ae1a9240cc81911ae1f527dccf03115921de44a88769f6f3e744384fb588d6126c0478fb390b623543e94fb18b5a3ebe46f887d919e21f27d6c47109e23eae02384909f531a943ab86389f4f093c01b86af04d13e963aa876c9f47002c40b88d50f6d3d06473884491b7093c7a082688f97193c7d188db0f9622643344fa38c9e1e627d0c8df119b1e443e6c7cd11993e7e320879888ff11a423f449788d6125a7cec8d510b53e6e6b58da30552360a7ccc24f04c9280e50189ff036e27da3eec4690d5a131c23f40e381c61f7440d4f978a0e150a7cac7530c713e4e17180c902713e460b6819e821b11443d541098212003c0864f0988923c227c7c215087606c411f4625884a1c5c3cf45298432092a291c5230c4a14a22fec63d0bfa19927c6c7b31f1711143d54f898cba08540d9823d1f0f17147c2c887101d119e10986690b5208920d3c50d0f56104438641a1834200440d3446584ae0114366839b058a0a02060c467080e119205fc0c1001a02fa7c1c06f017d1ef6028848c8f77002c3de87ba9e630d2479847fb919e1fea7c0c44f0f59361e360848a9a9b09641e482bf0541341602d805d00be016402b8d4d1a0a352c6ce8d87067209646d882b707920a6a7b9c6af04c935360a1805b00b23dcc6a6855119f13dce0a1805d00ae3dcc6cf8d890dde3e046d94f738286017402f805900ae3d6c7b986ef1f0215446814f8184b20adc1e482a08fe3112c3d347c58f8a1fc27bfc5d109590aee12c86e905760a7a7bec3d3103d3dee064833b02713de63758751079a1e1a7bbc05103453dd60b681de9ee7154467f4f7188e2095c02980289edf1b1c29c84928fdb235c3f648b991aa22e27b6c6cf00a6123a42bc89510ad3d1e46b8818903f1d443c347c98f92207a066c21d01990cde19b83330831202e7a3880a902b194428385730a851f4640a866b0fa2228a7afcf5f10153dae15186ed0f593da637682a09ecf09641514f6582e207627b1c16d03b13bbe3298eee9ec30b8c1a383409ebf239c44b4f5d85c60d027adcd9f1a0215446ce424d843204dc1264f45842e3d127acc2590dde0a8a7abc42d08c51f7646387dc9e573cac45c4f558f5e1ec45dc4f43842e3d0a3f7c8bf0fdd22de46388b69ea71d443b64f5191ae214a7a7c6ef0541220e47388829e9b1fa444c482f91ba20ba7a5cefb11313d264418f4791ce2362443c7cd110d222644488a110853d1632a8f43885a08d27a0c857112a2072778c6551de13cfe42988d7115d3cf63b384210f393cee171833c9e7336dc3c78db49e6f201c4714f35810e3122799cefb10013cc6215845c9003107c4004ef587d63bd2797c0fd04693cb612d825d08313cae46a88509e531e2c3c48de49e4f08241c6820e9003193c3b3879c8fd3237440047cf8f9e1fa2792c26b085e0c6a791c17304953c8623a84770c713c7e2f7859b0b613c762cd85c49e370dcc78cc2e3085e106278bc2130c9e089278ac4311e27065c1194f11846a08c421881a29e1f0a1c6c14f0d86de0ee2785c64f0f393c2610c81c304953c1e36584909e0b205c781c8d5104120e64628838906b239c41a4f0182da00a277fc21904993bf613882d89df7237446d4ef991ce202a409c8a110253bde06783209deb10a422e4ef3885e0c72778c21702023bbe2198234900f1f3c4034eed828e1f9640088dd0fc93bae34d86930432092c0e281c30f0d08ce10b82329dd302d4108466f8a121502336c66f0c4219b2773c70d082e18e2772c50d0aa9) (ReplayFast.packedGroup 6 0x1efe3f187bea04300e436b9029204212723dcc03920521b5c3dc50af90ea2152852cf730ab5427e03182511a4e32dc6a2816b006a03143dd4ff3808e01cc8524f7380e63ce271fc6c111ad38de28c847e8d031a0423f4a5d9c7e3dcc0378e371e72427c0208a5d1ae53dce0378e371e72427c02380111ae63fcc0fd8f729e5f1edc4284e379c6e38fe037909f00223dca71bce371ae6427c0088047008238fc52ec1fb0146297452fccfd027e32da52eca5d1e5e297c52d85eb1ae938de84f801100de3dcc83181f903f638da71fc06f1c7e3dcc856c1f903f638ba855cf3f214d38fe26884c51c7d42a685386ad007a22bc7a884809eeb0ec47ba4aa18bea182c55050a78d5a1be2852c4ad0d12235a84fd09f1ad515b67db856ca13f01bc84880bd03f235b2848c2cb1ad941666bb8d750f1a35fa823cd7709a235d271bce2f1c6e1e347184825904a402a814c5190fb940663ad86a48aaf18d42ab50159aea12e46b8501381ca00a2803c6530461208e08b882305193fce7f98e45096238f27f9c4c5097238ea3f7c4511dfd002e3f7800a9ee7076c0ef84491dfd3dae37784ac9e731b9c2564f2fa11619e2788c1e9208d05c60b6817088cf190c23341739e4205ca150c2b70541239e031905891bb01d480348d5842e3c42467c6dd2051231e2128ff2918b09647b548ab9e7236f2454c041213d22860369090913f053c80c489588e24052449c24f1ee5089610982248477085411d4241842a0902448c6551e5d09a6127826884c7093c1314267849e099a113c213044d08a610982288443084c11042238426088a23ec46908f9120e234848284870854121423f842a08fa11ec21504790a461288290893b11ac24e428d84a20a3224fc46b093d213e26590129013213c40447fd909e1ff23f5c84f0fd5212e450884a90df228444f484d914221ba3e3c84d0f8d1f6642687d88f8722543e14863912a218a436c8c510d9219e46288668fcf23143f3483b919e20ea424c8dd10911f0646e87c090d72374435488b91ce222a41ec8e7107921d646388748f6f23543db468791561a1a447c8a90d0d18b6449862c911b223c316488b911618b2425c8910c592126446862c880b21242024847909610123e0c8470809002e3e0800a8f7f1efc00547b78f6e002a3e1c7c300151f1e3e3800a87a301941e8501f8406407a816c6530cf10ebe10283aea01701ac8164feb88e6402a7e3c2571fd5099635a82649e6301ac7e347bd88e21ef2220c4411e613dbe2388f6e9b0f11c46c34f7b80ee3dea777c2171ddd05d610d817485df096c177429f84b20a7a14ec259053908be10b822e8463085c1184237842e08da141c25705050a0612b828084fb095c13e427f84ae09fa14dc25905351236238848c892711c424944ad88e612b21bfc25d06fd168e23b85a284f7095c13d424984320922123c219048d3c2e2138f0a891f11c42474f6980f63da2831c6eb20c5353603d8d4ca07f01dc81f4f5980fe3d627b6c4711ed9428e20a841107ad3e0e15c81511f0542860dd8028a13f0b2c84ec155016d426e08d8028a13307e41658f8290430af441050978bba3de2192c07104b20ae419c829e863f0c7c2058324a12b18c42ac50938d963eaa848c2cb02a202da847c1512049404e01e9012a11b139423985d12015422e3188556a07b1b1c81e4f1b888e3c6a844c3810345421e03882bd2065209e4268826a10b031408a43bf877e1062841c13906d63f6c0648739064542062838546a0ff3ee437c500d808e13c48064f6984b20f4c7b4501ba0361be283ec7bb10b941ee31a85e6a0f309641e586ed053941de283855485430964150829f077e0cda076c65501d940ce12c903290f7237443d501388d21ab48095075856e2082833c46b20cd05ce7ca863902e6168a7a7c16f0c710e5e12c807f0dde0adc7a7829f077e0cdc1cb8770890311a4240428f84a20a3a839c2b707920fd2814c25107a20cac8145071827a023a151c07b04b20f4c151506f8d8a3d4a836c6d70935208612c8820a0d700bc0f68090a0d304bc01450678b721272410c3c91e9d1fde46a88210fed40ce3769032916b1f6445a86f8a0cb194483041b982d607a40dc505b83fe416a802c07d2009418e239807d0bba12b282cc2510dbe0cac3849059051d41862838638a0bf08e40ed47df91aa1f7a453c687114e1cac45ec8c711794176100905b808602f282cc72d104e2134461502b8d8240aa248c471009a124282bc7af0cf9211647388450809415622290538f62118a828c25107620f041ee8291064e0daa429c85307a11a06340849a89331f64426886508d61262827c201008602e2813c06b204e40b2826c2591e9d412e0f980bca093010c05b5027a04e209a46bc4710921214e08b87e310bd025642988d700d60252823c03d0b4e05ac24081b910a21fce46a87f2a07b11c4026903ca08b0c9c39650438a0e15621e3c7090e310f061e083c70629092e1258fdaa08305ac0dc50058dce11cc2719004a07f0ce415d4825904a218a81ec53d091d40ee29d852f0c713dfe23986e509c63dfa1e8c6dd09350f3e1e783d10831229646b88a50d0d40e612c82a0a06f1b9c26f86c10e0940d6384872a812b21747e340938126000404a503387960a82818c469006612027bac1f51ee940ae238902aa05f)) (q (ReplayFast.packedGroup 6 0x37c0c18228a1a7049477f43ef87de0d8c06050d1824a0d02867c6e9053943363e688de909b213447150cb8d9a09f2864c8df0f9a1e5a292c8e110da1492863c0f504694316361827ca18709f413d8689001a0a7a860c653046942fe21f83e508c142f602e84c10dc602447d9849c9ee71b0c022827e9e03139c7b94d0580ea3c02423c6af00621f543e98f471e06224c1338cb3083a0b8441c40938122341404948398db20174659828f06de10e41978839108d06be2d581aea17304ec7da50b58702099a856c07d0942077a855c04b04fd429622a8418903320641334731809e1cc266bc6bb19ad35e636780531af1427e02786cd07460a0284ec8850b81426e026848ca123137424650898d9e014c249508585de106283ec033012141c6016805920e1419e160839b0501417e01686d50286416645a808ea0a31b3c02988d6a05314ac299901f8b9618e266dc04d19b5406e184841892c31b544b0501580a23c1a7fdc4df11ad3df62a986388e630b1c361872f87320a02342c72f0d0a1cc27bcc6bb08fd38de35d8e369eeb1b7401681431f693cfe284870c9e5f0dcc1ec4e4792ba1f4a721c07f0541390637384e30e0938ee71782a10d120a0413f838b06060cdc20c83c3053538be187839304f538ae377829e9c4f0c0c20c4e2180b20f447d9808c8fb701c405e40e18fb6038270fc47f1e7e1be270dc6cd050138560df81749c2301bc0fc80bc9c1f1b0c13f4d7b8d823eaa42cc8590f931f2413344818b4e12026bcd039053e0a0478d827e9ae31b3c1404d5b88220c826acc6cf04fd355e023848c9a8b0c4413f4d3980de07e405b4d3788d641f442f4d35808a09ea699c071057202da68ecf4704cd346e03984e70175346602384f3017533ee0cb843119bf19541194cdb8a6e123266cc03f0d5e1be44578f511e8e11fc7cc851105e2402266bc03f2112099a659c6d905560a3241fc7d50fa63d1c78182671f320a34147841d07060b8421c87c1107e0ee22a5c05d055641aa2a2c5450c62152a589c6ef02520a7a530c7250e91297e0b6909b1fbd278601481cd027121ce85586b690e316843ac817490bf01a483347f78dda3df23f1c3e508b915ae01c85190ad51a063348849113115ae2b5887310e23d447ce86808fbf1bb414f47dd85d61a923c6c6350ab105a60ba8028822b346c08a4117837a00a208ac11702d204542ad811709ce35da08ac1151ada1e348438d7e8f7317d453d429188863bfa08acd6b022a33f208cc5f50bfe298208ac11713c21fdc66c811502321ee46b48d751aee045c27884af1ae63cc442e8f511ade1adc1488155196d0a4608b84af1ae63cc442e8f5100ca219441384f11ade1adc371846b1ada1f7402180b7203e2fc465b8d7d0f1235fc6c0845b05211f766b98f51213e349c01e87dd0a22145c65947c78a2e1f723dcd0b51ae905a60b48d748233045c08c816989ca35c208cccd91ae9045666c87f7022e12bc6b9806f215a297452f87c700ca045408c8e150f72334a08cc11708f201946b9846b00de297452f84af04a21b8c798885d10be21943f188271a3205a43ef81190656337a08ac1151c2613c4707411580ca11ac0378a5d095e09443718f3110ba217c43287e3104e346408a84f119ae05a48424115822a38ba3e3c7c71c22139470947c7962642b4037825100c6336c27287c71c8d336e03182511c921f7c66d4b1399f613945894cfb9c8a138471e4cd98fee336468e8d771ae6045c2f4847909f601cc52e8a5f095e33ec65b4d1d9ad235dc36c8d6d03fe349c6bd884f0656214445c87309a3712542ad4cd99ade045c270855a996735e418b8ffa85230fd482883f68473112c20c41699ea2018c128823903b607747ef816907620a4408987bb19b2335c01e8cb299b31adc01a8d348f8f1f7c66c411580de07e44548cdb018a045411c81db1fbe05a43e38d369a3301bc52e8cdd018a045411c81db1fbe05a469c87c7806a1f1a68ac6c7092533ee35b851910eb215443a856a8fbf11a406286b700721f7c4284a5d808242723efc7df0f6e04540b4905e8fef045c3fb89e189ce156a3fbcd772122345408b909113c21fdc7058117054a2972589c4f11c75297603084af14b91fde25784e509c2382c71182a50f1a1e3c36c8e1f1c5638a485386eb103e22b41d887f693c3424468a811721220b544f08e0b095e0a940318a5d9c42233c71349e181420a9425784e509c229744f08cfb1a321e343c78d1d1ef2346a52ecd571c261e343c78e1b1ef238624f0ce230db2018c3c6878f13c21ab437c88af115a3d44781884f051e34cc7ba8d5893c3356c7218f791c81258680d849a92bb3e74798491d8eae1e1a3f0cf311f3a22b48534117822e01c47b5855a8d6f00e481441af8d6e120208bd0a5022d06ae0da849c822f33f42ad901520b229746b98073217202fc05e813b0056011c020804304923514030811703562c4c4b081af12ba031465b41ab80c235dc6b481ab036632dc6b7825113c20314797411780c224746b48cb71af6427c062832b0fc2045a85dca79167e06cc57450b99ada0b2c6b550b7880e0f6a3dfc7bf022d405682c861b2029411e3728704a02b35cc80a80731e72411a82cc55b20b242d61028d6ca1670dd40ba505980e63ce47f59058a16319541184f2f9e5e40a24aec11512ba) (ReplayFast.packedGroup 6 0x1b1c2454be3843a086419c813897bf1b2418c827e97b705445fa4bd982a215625ebc21b043a47aa5e9c31322d52f2e3669066964324cc06c897e95731b2c8ee4a23896e126a4c7c157008202ea461c637042e18cc10e8109020601342a048bd854e023a458c6df098e0aa4439482387920a6a06bc32b0dbe208a06acbf517fe035439f8c1281ab3dd419c8357069a0c9c31b86331c56151c3a291d708e601e45f18a23116230145f98c07042e146c45e851b0436085c10e86d90552035449f8ac30052035c46140d58a36036406a898f11872f645e987090f8e3cac39648bd9642036455c48b197962fa45f58be117ce30a438486df0d522f7c39682a9118622f441388b1051a1be403384af21322f6a511c6370c6638ac2a38a2317962fa45f08be718522f7c1548a2b11de478c5f24a23842e288c6598bd7184630dc61482a9183532ce28d8a5097c738ac659814317c532ce5f48beb17c2471c5f386df00ba32cc7dc91ec97c72f8c71582171446473c28d8f70a39f308c1558c369eeb2fd47ba821d0432475c03c813902760d840a88bff1c56301c8e7851b17b9473e7158bcd17c618dc31985471ee3473c10d821d17ba2fcc5fd91ef1ee22fc2857d0af08fd47be17b82a7164147b635482ab0df13dd631b8c2f0aa938ae5fa8739182530d61548d729863193c213879e985f01fc7154c2d89aa1abc156905e831712f47ba400b8016062a28ac515111530ae0f585b92179309e6138c31096a132c6174c27984e30b425f8c2a986330d461851eb8d1e47a63488028986b12cc61a51e788e61552614c045185147962738704a3c7086c10e8471008e00a2511ca071456037c51151db882e104c10e8219067a04e25f1c21b043a476c7b88be2a3c30fb416951df88261eb28eec4e909152f8e016803317c5476e018802d17bd474e27491d2a3b322cc85351d78c6e155224ec05f093947562be8166891f1b1c24751d38a6a122a8e8c2750635123e29a848e982f1a4c3944b5f982e099246dc4af16be236c23f51cf8d66132460ec87508fd305e40e87d701252d7e10b8ac303062d7a5eccbd9008a30725e9cbd300a6011c5e74bd397a6011460b51cd90c623028e5c65b07f541062da83b100b6079c82051c988e61572614c21b043a09fc12b868f0051263e10d821d131a263c0144be597ca146c28b8be297cb2f9428e8c28a38f1d0c39f8be509aa2f9a8e2c1b3047935e6377807f1af1470e1cd827ca383037c11351bf85260f9c16d51bd8e361c8435251bb88ee11cc2f051b98c86439a0eac587090e140a0e7c1cf03aa00a28dbc2e9068146d623884750a81075e22481d70a5146ce22481c3048d46c60e28528a35f11240e98246a35b190c8cf51ab8c86467c7a68668a353190c8cf8f4d0cd5228e33681470fd71fac45151a78116052a8d2c6cb202a235c8d1c0fd046d0fee12083019ebe19a217ec30107f60bf28cdc351233541ee83d855ca34315d4821519f88460364113519d9d6e327c25b8ec8a3370a4c19f5199824612ac2ad51978d121a4c726c7290e91385e0cb83aa98cf319c72682ab1c2d46562c19193815e0d9c0b343438aee3e5a19fc34308220cfa8b6c43122d946460948357068143be03c84ac8c4b18fc8778624a31f1ebc7ff51718f0a45c2851c29321460cf28c6cefb21b5462e3298f14a31303dc11851878f5e40023dac7b522714616376829ca307033c11751818c823cf28bfc2e1118d45f62cf8174a2f715cc33c51798c5e178a8bbc42907d611828bac077053545ce826855aa283450446f517183960f628b7c50f019945b60cb822ea2d71b2413f50f782ee43da86ac42321aa1dac40488e5229945a61e4807b1ec5459e7d08f0aa2cb1ecc33e5163908a20b417d51618ca643ca8afc6c904f94576143832ca2b7194c800458b8b16194482b51598aee058a419c833100e08a28abd0630ab5455631e85ff0cc9454e07b8f44a2a318143c8514f85c20bfa8a6c7170c961e828a5c64b0c4945262838540907720ec46f90dca28f160c0b251458b0604a42ac51438bde1d943c8514190fa16c2894c50f225144fe14c8fe08f871f0c447513d8efe1e0c89dc7230e3a1a9289cc57f0cfd1f8e21f87e2a26f239486d513587c61172468c86f11a144ce1358375074944161af9054a18f10cc07a822f031e06548638631012e02bc0148fcb220a0544066513188961eaa7eac58d1fa944ae078912aa25f0b8c1a58129225b113c1a0512b81ce00a2894c11f0199449e3b88e9aa24b1b1c46b51239096238a890c76b2205447e3238791219a1e7288ec765175d446e3d790f4a2330a141db51038842440a88bc43b0cba06dc3bd824307724456420880ea2273d642ad5111889e0cf403b8340a21f229442e510d8afe19e2883c433220d39661538e58a217202444051099df61e72883c653218d441607a822f06420c6c0ca86c90501440e1c4883b11be1e72880c4270c9e1c3c3cf50ff832e0ea287ec26b074d43ee2c18166a1f312a435250f78eba0ea287ac5810cfd43ce2c0867ca1e3184433d50ef91c621bc33250ed8c8e3cf2875cfef05f5434e22690d2a1d317d433650e782fa0892872cefb1e79438e31485aca1c30eb486fc4150639118e22287b308c5437632387650f39436e3b28f0aa1b321f42d650d786de211286ac41d0c8a))) (q (q (ReplayFast.packedGroup 6 0x354841800d00da12942aa84ff0a02141c934861307c2124c936c68d24d71a243c3526987ea1e1430c40d586b60c4406a9262a12f498c3d6873f085e14a477f83cd00ea04b41fa81f503fa06ec0fc85030a0200a484b804d1f4f48bc1d64d0f85e2343c6858d071a1a2fb438486a924c633f415681450a363e9c38c9267916e206a80cd265081e10443d1831d0642095c1cd91d30c6a143480c52658f5a41e42578da71b3e36946c187090dbe1cac460886310ee3cc42b48d9d0a2e137c6cd51e788ea479a76fc277063d0ef6217844f069a0b8c79d9111063a0ef43d64e6991721caa61ace69186a3b7a931c42f0716389a930c04d0925497e00f81dea4bb1d5c352525b80da092292cc76d1c0d495e6248d8324ab01c414d5253886247d2928c0c905dd493e13a831ea49b0e2c20c524b88a21eb2924c42f0caa040411b8399063d491e1c58322a48b1dfc3525243852602d416d522d8e2e48b2920c2e71e7d48fe1e685289e0b099c782828ea47b1c0c1a88748a47719741205239886604041905237822206c411d4d458096351291ac1b70cba08fa8cfc64f233d48ce6ac827f008a140a918c4850da148be20a83228ec31d84452522d81ba0bfa913c35b244d48ae2188232a45315ec3a65227816a09ac16e5225885e0d3413b82e30639488e2bd8744a18f4844863505f89aa417a2b5c4b10ad538ee1598e3a9e5712ec79541af8d7206ba06bc06301ad47b636c91ec96bf00dc5af4e438dde390a429c06510a5258625d896090e7131c439502189764082076c00f01d9469636591a4a41f0d3490751ff8cb247fa7bac6b91ee9288e02f8a22a2e3112c8b851c58cba471287fc43121fd439e20f90e6812700b404950fd885e43f22a5c4d70a952c4e03f8b129c6f00dc71b4481807a120280ec04d20392a863038aa0a3f3108c32650f1884e43c28e1c65123f13de601f8f78a2d31b348e1514d83ea45a284cc42522991fde2ea87f69c5f0b04717489f8092227a448c217112141fe36490989ee71b2c83f4d5980a63562164c2c91ee53dae03f8f6a9f8f014c7e352218b3a1a928e0c4432361193632691c0a43f190c20f860b0cd23d348dc50f7884e193c3f48efb044a43dc785521d8c8e05fc2138224a4370a4c7f051a5891619548d251e38c9a478a90cc44d026e091a90bc5550c721bac2eb84aca42b01b419f5213a41e1a941bb8f18a42303d48b6520f852e3cea7c5c7b11f15483622881270f5a455c124520b8cb2190c3344f879f0e08fa904c57f240f156431886768017031401a800aa40b19740d9823ea407049c0af5201824e3bfa8ffc5eb1e3947de22887a8a3e3070c22483d4a39f1054204826b0639437e21790df074d43c63278226996b11148e78bb3089e2ddc2288b09149e044421b91f121e22ec432e824110221f9c65a91f70cfa157c0a351f7888a473c3d78bb2996b111452791f1196a473c5d98407019e47e48fb8baca3f3141c2b98546a1e311148e78bb30f5e47c422291cf1766113c5bb84511612293c088844b173610dc20390f1152a06c411d880f0ff619ec2f48baf03de05dc0bf823315ad47c622291cf1766293c31d86530ca22ebc56b8bad01b6109c1138809223b239486e4cb5888a473c5d98a4f0e1e47c45d68cb50c76194c56b80db084e089c40488e5223a1e8265ac445239e2ecc8fc8cb5152a47ee308910c996b32d422291f1175a113c5bb84511612293c088844b173610dc20381b123f608ea65ad1f9088a47c45d691cf1766293c2258b9b08a22c244e289c1089e157c3d787a50cee17442ea877d0f0218447f6855b1dca1a945d78a95001a1c8c36281b116aa3f643b280dd196947e622291f1175a473c5d991f920ad47f603b8fd6a3f311442228b09086e113c5bb8a4f02222ec432e824110221f9c203855f23f147ee40887e723f3051c06791f781b608d456b51f1888a473c5d9844f08a2141c328857323e244947cb91d3a3a615628f8c5730a0e113c228800f001a04e42ac51db80a244928e7c445149e1144203865f23b647c48e78565175a47d632a8234a3b711442228b09086e113c5bb8a4f0222196c120880d0fd22b5c8d68b55088a293c2288411080e47c42af856523b62eb4392832323e741442a251f18cbe11145d991f10c7a2eba8f8c44508a2293c5d98b090cb610dc2278b77022247be3e88240a3d715d484051e381b6089a8e7c445161210dc2278b77149e04445d9865b048220443f391db239d47762ff8baea3b71114527844f0abe15945d691d7a342141c8e9cfdb00f215528e7c0cf088a051c52751c780e20ae405d516b808a0b0c5e9509980960c6414145398a0e18e4299855887ff14b429c8638877b0acc81943bb877a0ffc1dd4cd79e8e335a83fc0510925419e037816d03e6077a7fac60d0c162f1e2fd8bc697d7086c10e8bea9f932f7409e8bec9f7301340854f75870e099a7b8c6c723a53cae035896099670b041d44c37a0fe0a32614c5711fe9308e3be86a4984301d40f148cf80ea04e242cc06b119d06be0d7838710b1306e01f86bb1f31306603c91da982b00747e44beb84ae012c0144be98d8e013429e849297c71ab423f448f89b6123a5efc04b17bd2f567158c0697a301dc5f14bcf97a22f3c5ea4bd197a230841538c1897a30aac1568c14979f2f441548bce97cf) (ReplayFast.packedGroup 6 0x1ec14f52ad843a18dc2aa8559094a04e2955c9e1237a121c2a280490082012c1d586190eda4aa637f8502a09315ec3c2878308960dcc2178f2d0832229c17392450dfe09dc3a483a5160e18641ad88950a06412427d52a78eda0ea2952c193033600a2951c2170a0e1954950d2810aa949ae1a692a090ef08642188cfb032e45b477f91b110ee3f6402583a507560ddc9358fa490ef0d3443b52a185c63cec376909725371c0c91348779e763c6437683770f0d1a1643b86848a173e043c287830af6479c1b9844f042e10c42858f2d0d161bfc30c88ab112a1b3436284fb0a060e9491e9049894a412294bccbd1fd2340a921c70306a2490a949c6ff0e914a4637f9244a5130dcc227834d17ea3c62942c2a3118a497603b8248814309ac16a82dd01422312918c8c500ee3bfa90cc44b0f59475e2d19060a39306d40f7513d819e43c27b0c2871ca5343e12c86a4882f105420584170fb92eae55481b714e12c1e20a840b074d04ae0958028952709cc05a82dc8f930644014479b88ea472238ac5291e46077a389d097082a102c298468795262eac0d98b068a630e9c1d4804f04fd1426227924b08030b8c09b92191ec23da41a2438f8a1a1c321c6c37500510cbe5c980d516ba10941c68b7f22fe2ee42c384010a620dac39c873f054a0f7c1f682cb17462a7421c832f162248dc4068efb25350cbe5bf8ba30872230c5ae82e1084a27544ec89d713a61144925913d071e142456f8213233e036494f8eff0ffe201438a8713021e20d442287e710620cbc1968371028a0be436f868700621f22284c4310caa106428485410c724a14242925c8a630e345ae8b7f22fe2ee42c385310e1e1c6c390929f17ea2b7c218865519f6475c54e8b5d084a1144925877725221e045df85fb1a1e1e6a298c38d16ba2dfc8bf8bb90b0e1d2437f86fb0a62141c8e985550cdf137c2a2453196ba1144925921511861954948866f09be3b92200cb5d16fe45fc5dc8587021a2c4421e840124620dac39a83df07da0b2c5d18a9d246e14c4406929315bd48c6390871b16fe043458881110b0e27544ec874d0e061e9492288d288031d143a5870306d50ece19683b304750e361c6928906a22ce45ae82fd1772161c7ff873f0802485656f8d91a33e202447290db177919363bd9142880348c467d83f485fb113c38b80dd180e452c94f88c711b2238456f82df0802100c41e87e7106210c420c82fd06e62e8c7c08777076e3644153810f02890e362278b5d13b219343878bf5252e161c7ff8733253e2b7c218865519f614c4119838d00e2485294fc4250c9e467c79b879ea53b3bec3d05297889e2d745dc914b11b2237c41e87cd049a3e045888777252e0f845d1843b118e0b7c201911906794a5e54e8bbd22a31d948a8464d96ba10943268bb90b0e48f43a486ff252e2b7c8cf880911ca4a6e86e8bbca52f276467d9296a533236477c8240a52f0fd42858f808c9b113c212864b0e2e301c3cf88e3100e193456f84310af648f43a486fb118e0b7c7e190968a63085c2188655046a14c429e84ff0a06407c30c51d7a3ae08d294ac655046d4a4e3f4919ea52310c432a8f2d1e421a941bb87570832142431c528f89421e1a946c75d07591e6e7d0879aa48b1e0c922438d88623cb41c6819b032610641748028a517064c01452898e723ffa943c6350aa9425e19e8d8f0681142e218821706e6425a284c5090a160bba1c7c4151e7e0e3a89ec6eb0f0244f2942c6930d361eb477387870b9a175c28052838dd61e1a940cf810c721bac3ab85d70f0d230e31986371186151a918c21706e610c432a91b504660e741cc923124e7425c7c0513d8c32140284bc44f0f061dfc3ee50199bba35cc1548d889a3f08cc68f82348fbb3cb43ee84189b230db420a83b7050a0d121c7c38f07160ddc91886a49b1f01dc81c4d1f8092041a1dec235046601247ec40d593b2275406a872517720ef418b8739069a0d6c5bf8b39114e1e945d19079050e0fd43bcccb922da036c56f43bd8e4a2ee432587230e3a1c3c4ea89d917ea0ef4588877916fe10f408888a71746234c1f68a9d246e203477d87991a1f1d945de48d38ffa3402453c44b227a1eb23fecb3916fe2e8c8ba8f0e8ef3113c7ae8f81242649ca1dec3bd0e6611443d6824d16fe1ddc4ea89d9085e14a477f81a900ea0f34151812d17463c3c59c83ed04d62a7416b8083015a073c0148bbf02e217ec3ae81f10f221ff446943bd8af63ffc3d5874d16fe112c38186fb17460a747878b3881ab10bc1de8b7f20320d6c59c857b212e2c4421e811124fa1cfc06a85590ab618dc2508e43177e197412088110fce343c22587a317460a1c3bd8d1e81ab1cfc1ad8b39077a2dfc4eb89d301aa112c3d18ba3050e45d46c88d8d1b2a363c38486d50dea1de4453527f9b1a36543c48d92a4fb10f42bd89d513b2069c3d287ab0e8a1ddc22586ff0df62e8c35282870efa2efc32e81b7048244541dd50978af60d6c4ea89d90432114484b810ca4cb0a1c67f5019877a2764217857b0e961d2437f87030df640642289264a4f733f468582ad055230fc92a8cfea4f332ec6cf813f1a0149de03b82d6a4eb3e4c7ed8f24a4e73cec09a9032a4e3050c65d4f5d889e3d72937c377083121de2b48877118149a60db823a81ab1eb42bd835b085e)) (q (ReplayFast.packedGroup 6 0x2c4408890cf00da491c7ed87250ef22ee2977c2bb16724b7622d87aaa59309dc35f83a6a55701b440880b6a26f109c78b8809226d3f8e03680bb1023003c09c47e5a1e21f940a242bb86be0aea17ece6506ea106215dc35b085e0e0409d8b7f16720aec588811105fa204496483731fc62f4409d80a11766022c9554fe386e62764038829f0dda0f640de8bd11fc54b265bf8111258f2ce492a917502763104460c08b01422eca408c35b05760bf45bf8b11022210f459c92c717460dcc1ea81a9038e06f411d880d10221f9c460837313b20e0409d80a11766022c5e68fe291830dcc2178083028a033c8b688c0a58f0d6c9648b3885fb2dfc5888111167210bc09d8a9d010e0bf41428bd1250a0dcc97c92aba5de30fa17ec42f05fa0dcc1ea92ab187e2f3420c807505ca04e2955c42f00de4b7405b42fd96722dfc5d182fd24c90aee1ad82bb25560dcc713c1c31c4e47c2955d23106b62dfc5d192c716713fd629492ab1dfd0aee1ad8b3902763fd491883730576389e1ec86ed053e01dc12342bb86e64be410c842f03a60aec7138ff8a5f310bc69992dd84ea4b727fac35b04322dfc59c8a9d010e27544ec842f070204ec0508bb3017e4be45d1837307ae43fc20c8785248a0c0c58386191fea1bdc35f8ca4a5f30a1c6374bd197a22fb297bc07700f633e297ac08917654bce03781dea5e3111423052ef9ef610627f1c42f08323f8c0cc8fcaa5db00440ef503980e240e2959d2b319094bae912871d242548963919224a5d30fd46cc4f1d8be23c72973c1a90a514b9622592d2a5c7192c28d879ea0f701ec83d52e18caa42022abc5570bc14b7e8c28f59053601ec2f24cab810e02245a04c6b98d60aa4655528d9e2e3c2c0bb928ca5bb010c1d252db810e022c55152d986ea05b41d252d7882a0eb296ac35b04d610548e78f250e4a1ccc7e6804105ad4b4e3c287aca5a31124967c529079a1eb2966c10f04753cfe38d8f3ea45f10bc91783a4a58309ac1ad831ea567495473352ab83763992951c725063d4a6e2cd81b71f0d4a5e175838ea34f158c8d35287a50e178294ac7770f594a3e13883a4a51309c41d5527d889e0cf4376924aa4f7114491850cfa4f6433c67f52738eee1e92935d0370a8949760cc83a495df2ca40888aeea4a71bdc3ca5247885e3f6c7c99247083148f60fe8528831b043c0c4c4a10ab5000e0c68003031148ee2ba92a2a42f097c1d5521586a236628d1c1372341447e12e838ca2333cdc878511797ea3c6a87fc2e708310ece10a8ef9106a0ecc42250a183824282834c06d017541267328efe8203040494a4fe3885e10641d282751f953e260258106959b2d248cf8acc9ccb04cc7f14e63881e1eb272ec26b05a934868d085070266485a201c64f0f3d0ede2018329076d2a4e21e824093a733ec5dc48c1a1ee2b7a37ac13520d11a1610d83751e31142e3278427258a0892098c613041d04ae098812a852f09d40cc83aa81430cbc5c984af052e02845ae86f51182274c193857b0a161a124e9cb1108962a745bf81110f5a1ddc3c28bbf177a17ec2cd8f88918309342258b5d13aa27645bf917f1772161c8d0924b026604b43c187850efe4aac29446f597260cbc14b80a116ba109454e86f511823e043bb8877177923065d18b1108762a745bf917f246e2ee440685870fd2141c8cf91d324a62b7a37ac24d0de921de3b28605223d21c6218837503260ea4438876c90c7066c8d146f596ba2a745bf917f1772161c283855509422efc2fd86191b690dc669091751ca502864ec80a108964a241b8857b255a41243d6437193b20864824924a81432a745d180a1089e0d3417191110a122c440d88bf71a923d9478c40a196fe028458881111a060bf4381835b04d649d416a807105b90bf65bf8ba3167245d496340a197462dfc0508b39050e15ec9658d8481431144381835b01410a5e4ec832f17260dc45ae829706e645c45df88631e122c4432e86f515be0bf48cf810f101223948d0914b17711bd61b982170862065c87f83a50d9a49ca17ecb1116ba2b7c06c919f0ffe201477c87e7047a05140d48083040e066494b429786e22d741978b93095e15ec4318f810dea0bf459c870306a202d491e8a9305b61c3c14b929f15be4a8c394869b251e3b9217ecba3162210ec7ff8f810eee113c193868525462ee417e914b118e1ce446c82df08060cf441e91188d0b2b7c94f8dbb1b661c5c342486396ba2dfc8bf8bb919f6485237ac44f249621dc90a4371865e2e4c217929b06e20dcc225928922e24acc5bf8bbf15be1eb43c190f7101a10045888497822210f491d4401a3e2070c92e829e86e30cbc5c9849725362ce41b884011621125e227926b1f010dc65d1929b167215ec5bf8111050e4b2c72983710e7e1cd493e4371a5362ce4732857b1cc21b5437a83710e12398c39c87a50f56103c960437193ae274c257872b11762304452886306e2445c5df849709423972965d17522254a1668191751b0910065d184512496100494292c996fe4b1e1438d84a58b3cdc78552c390622012960c42f0e9a1d1418987231ea60e9a95fc10f04914af67ed800d1fb14aee89d92930d494ae63b683a6a56f0c8c39c831aa56b10bc391827706454ace217844b06e6065c958d0ff074a09ac13b876d0d2a1dfc1eb83d9255f) (ReplayFast.packedGroup 6 0x2d963fd81ee81db10c410b865519f622440769216828b495c6e087b1070204ec050928d05c2231c0a284510a5249947aa41459b8205143d8928d05c2231c5b28bb8a4af37043d88b7ea42f4a2c91550f98ab2156c28690f8a1573cd485583a4a10b3bec86e4f87801e449279ac3a50d9a0ea25b2c655086208d409d8b238a0e15d48e94acd8af6187a541c43103360eac025822e93a701f40ef48059fde274a3e1c3a70d9214c23d3c65523d50a2e96182fe828b3e1c0a28ade8443066494441458426495c06a838125fe0a2c5bf8b5d084e0364170919f04424bf45668407028a043c3d34145900a1f9c09d814501424b52145d2ff15050a2614582890f85088621187ff105a088490b82f8959b108c1d383a904be05dc5914a83959a10a492b842715060364170919f100a20c417c825f074e103c79a4a838852495c5418373075205dc06a8b6495072b3421487b108be0d945414b538a5204b40e74b23a10a0882541c0d515062c8c5a98087050e4aca90bc177242d2b3606a8b49159a109440488e521ba2e1297fc0d525ea36466c88b5ca5fb0db41b9884508722e8a5b2d13716c94bd622292eb8f6245da92bcf8715be3e1c92b52d5a5ea2a72963cfdb001a3fa2946c0d516b94a1622892758a52499628385752496418c2aa525b821e04443f78b10a4af1d7406a90cf16b948de28b8f78a22f05fc89b50fd88863cd27f7c42521323fbc91645c58ef6166c2f781b70b89433e962919e88bf11143d8845ea10b4b0c17c4371850e0dc257ec80915f9414e065850d21093f8e36286bf0e893e1e2228f869f7f36dc94282ab18953e1e21487b108c13cd63d887aa9e1f050c62047a79dfe1e9a72cc77b1c4b166c705c65d1f0d0d1e171834706392f463248bd091a73f6c0068fcc8ffb2e8c59c8b7f0ffa234c787811105362c4463dc1c104911f963f28e251cb231ea3f2c7e505560ab47054f1789421782636c24d162131867958db097a305fc112482b855236123fcc1c7227d0e4620a839106391f9663082a918d91f3e2499089009a0c6a1f4c13d19790cc6143928481ab03542278330876f109c8f1433181aa10dc1c0813b088a11442258b7f16222e8c3f2832f17660cc41f68a9d246e06c47df433181aa111459c80d5088a2dfc2258ba3050e0e041f4813b0fca0cbc5d984511622044421b8411085e1bdc1578829105620d441e87cf06620cb40a28149076e033c2af85630eee2ee43d287250a8a414495b47e581aa11145bf8451162204442258ba3081e10bc1c087f9258e09ac87e83a50eba1f9454e81b125ee3d8c6a447f981aa11145bf8451162204442258ba3081e10bc09d8f1704d643f41d2875d0fca2a740d8835b04d610bc16987f9219e33e23f2c17701aa11145bf84511622044421b8411085e0e0409d80a1032e2f445d98bbd15be1ffc40188090c8e109c77c887d11ca09043d086290e1e16cc2d88323099a033c3f24f1781aa11145bf844b17462ce4143838107d211445888111027602846238fe319fd2f460bb819715be2bbe2138f169513128c2ad48c1a2760e3c35247f980da49d2220c2871b2d0d26088926481ab110406a91170882035417183490ff227544ec8a8914e11fe606a8f3b08830d3406a43e9827623021a4c0d5069211041ee83e90ff20b8c5384a8985c610bc135831d17ea4baa538cf810dda425a407c4b519251fe606a83491e760352220c44101a90aee1b983d481ab0e0409d82bb17a203545388b7f15122c4421e880f0ff12a265e880d515120f7c93d4a89a0f2492a538c28507d60fa41ee9255053645d403d92311512495c6808aef0222021c53840d597a20e0409d905316fe0354588843d1e6a203e1f683df153a2e8c0d89237101e0cbc3fd8bb3011218340f84fbf901e022430687fb03e13cd606a905317a20aec3fccb7f16722c44088842f0276234c5fa8d0106e60f8420c8a9d1f7e3cd206ad05305762f445bf87f9070204ec06a8bb301160a9409d8f0f0a5231245d181c3017d1fe68298b39021a4bec3fc4c438ea20eb2594c06f24b51fe68298bd107da2a7409d838101aa2ecc306808917662a742948eff035207c43fc87e91df62ca477892f9177212345de80b908f63132594c26b085e2b7c96a842725192bf647287a095132ca45ba8a8915fa021c0d88c42a5f714a403a8efea5f310bc0cd80fb045d406e80d822ea5df360c680832b1b4d414e15d842f20a5091e10c824b048d202e4058798a5933ebc3cc5247885e4b22867d2d900de07627bdc6e50f5931ce7c98fdb064131ae250855497a30aec6cc481b8222340a3d3c111162116fe02080b8860f1db41d642bb85760c1c15b8c2f20f210bc1c0813b0f4e2dfc59c881b06e60f841e48a9d010e2f4462e8c4f179a310c2df8419177e075c5888f7b022230fa5e8c13b248d206e15b8b3916fe0a1409d829b22ea01ec1238b1102222f4493190ce8f4f0adc83c845b0f4d1de66358c72860f0aec3bc83df07ba2ce41f08a9d010e0dcc21782f107024bbc6238bcd062a498c20c8c39188a0c1c01b82a918ae315435a874104d2314462c881b0a361c2445b8718a5df0aec3bc83dd07be04ec1f08381248f028405f477986b64bbc15d835f16fe2e8c1438bf324c635a43bc8c47055a363439f8d968ef30fd45bf8ba3050e2fcc09d81f90a52)))) (q (q (q (ReplayFast.packedGroup 6 0x6409c46338a0e15c42a085450c660c5260acc15004604e2620cd171a4a0ab462043e99a060fa4625532b87da09c405482d2a22b10ec88a532984c22ce2990c655032a4c8290dc1bd24354c9e2198100a64b110c2944ae582fa2b92991c51b0f414c8607e8230810312ac0404c7b9cca31ec0144fa98dd63ea298fc59b08f616b298ec2e1083a1f0291cc72524710e1621087a085f720bc3e0838505f5224610b8f2d0caa22442838f2320914c6e13782d4a633008400d8138a62f490492253158ee236a2989c70f063d435e21c90d6a39317ec8e453118eca2e62987d2450f590dee1bd83d6a61b16843ad51b784ae2fac014841906fa46da881c76b0c8e06048815135887e44d2985d1d323d54c26250850095cb06045725307a38e3cdc876530584da02a416e530384ae096416a5301808204126c8c64f1b214bf63c28f80a5db1ec47ff4b6596ca200a96ec36f1745486e1bc921aa5a70c6c36492d2a5b70c7402592d58d860a02969c04505014976361831ea46b1c3c2a2423b887a08ea90ac80911ca20026c8cd911001471e20f864903060892890c64f03064482538c2e314e1469e21d9234a27f1d9c8674a7194e23cea6b8c0531ae144560db865d0772445411f4e1b819e15126c8c8e3100e439a691c011003202da57ec64f084e2bf48784ce386420c740258e1a996700840098104905720ac6db4cab828231225e3cce318fe04f46914bc599660eb2551ca7d25da041a53ec017001a041a426c27124b9183602091c6828b15ec37d84a309fd02860a2824d01410cbe218860c85d71db454140d5a4b601141d240a1a5aa051406a8447070204ec05083e107be0cbc65580bf1892317c3a1873f25a6314462a861d18a613445e38aa281434b540a280d5088e0dcc1c0813b109a028453e829324360d441eb833d251a44fc3c2840b05d6076c7ef80271e6a4912306c197215645b206acd9125aa48540a28381027603541fa8351065e187c6d091a70c1a18145e251a7954e180c5515003a00602e206ad2d5242a03541c0813b07da33ec8b68b5d16722ef45dc80cf0eca426447087e7234e0cbc5d94d919b224b56214814506aa415290ac84d25aa05141c0813b0142485453e4d919b222b7a53ec13b017e29f4625484da5aa0e0409d80a1176603545ae8d9115be33ec8b68bbd1772033c38b856308f6148e291884d2295364606a8d90a5ab0514227842906aa1172962c6c30d7e0eaa2abc4a10aad4b0e0c9917c963b06d40d88b1ca2e745cc19f52b38d361a4c3c346ed8dda1e1a8b7c2e922dd4a3612d8259067944fe14c913f00ea0cfa62cc6f518b1496e1d28f3504fd46de94b86a49eb7308c7f441d383a607340144c59867e46dc14c80289847012402583aa95c74b1487842478f12368a0a2c0d5028a04ec12383dd07be0dac1f0838125b51ff630f8da0848f3e2c3fe8247028a03541c0813b15c610c4117839d0732308c1b582b7059a0b2c1528c591f162b8c2188247046a195494680dd1771316665c8cc7187232dc6658ccd0dbe1abc01882671e8e22bc37c878f2565308e0a28ae30862091c117823503360e641ce86551f161ff41c09301197636a46b582a50d7200dc5bf8267102e3d1c7ce88af1b4e308c624813d0286367c7ad857b0dba288c3de8d9a98470a9409d82bd05a2360c9778da30dbe01b437c84af01712b8e7c5824718b2308c2288529027603541b582a5028a0b0416582cd056e0e0408687430e724bfc571832f24c9308e0a2813b01aa3e2c62c836b054a0b0416582cd056e2dfc92d87fd048e0e0496e8c230e861ce497f8ae3065e141c2a2855500f2187c09c800f11ae1b2c96a8c5518a61e3c62d4c23828a04ec06a8f8b18b20dac16682470f5610443d280d516fe496c96e8145070204ec19792c30aea141c79f91e70e8a155439080790dd604e4256802118454b7665691a115c5316606a8f8b16fe496c3fe8247028a0e0409d8cbb1a022b8c1979285027615d428385551b3e01e40a181391892003c05c4c4798aa311c1548c4493a732e46638c3905564bfa123c0d502764b743fe930513a6085c2188c590e864bf422887ef24964bec8f38f2d048e031c07681071a3e00449818fd2a5fb10c406a813b1a172c8c8e98cff8c62143c68f4c59821a4b740a2813b01aa4c141b58b7f05960adc59192bd18b24b74983814498b330fc623832b18b1274e09d92dd01aa4c141b582a5028a0b0416582cd056e1ff41c0810916fe496c98487430e7233fc7f48011001a2c8c28384512496155412385dd13a533fe67f8d0b187e33f468392fd1a194c2608680d502762c8c0845305828a4c1462492dd260f1ff41c0813b065e4b52982c14507024b743fe9301057a4c149778b7ea60b01040a2838125ba1ff409d806d065e02e2981c5dd03bd4c0609d92db9956312419780be995704ec1978a7da5b632ac53e52dd828a111496e842920a94bfe65c8cc7187232dc6618cc925fb00c4357826709aa3d1c45791eca5872b8c66852b3895e187c6624ae395c62b1c06d8b608ffb051406a813b07da0dac3fe528f8c0a2f22571c0d915c542b6124855b02e242b2594cb290171218e32a843110c53486690924aa5171c0c9145289953a17ec5df52578b3e18e290bc43103364a3a824cf21209108ee77c883504760cb40d4828507a9) (ReplayFast.packedGroup 6 0x21ca5c0c60b20352b3621e91ca921f10e48e588e794362c2c386d17f15e11c2e2b3856517010fee30391dc878315ec63592830aa90e762b280dd11450cee26481ae85470a8c32d833b0876090477c88970cd617d452a8565176d0cee2fa8ba0854717d4587422d96622cdc573865d08760fea080c44b042e10c41b984190202468419d822d0e861564318850d05460c5411a42a385de0d5c68f422d82020cec3cd92e50cbe112c3d6890f0c320a8c3c1877f0862085c7968373083208b40c9802918b20f041779245227609dc1ce92470e9215ec773439da3424b941ce870b0af61cf43de86d08e17197c30c855b094a3b9a1e0c10106760a8c218821708963cb43cd822d032600a43d692e50cbe243c30c837308320ec4286870b0aba156403f84a500fa1cf41ea8399078108b619d879b25ca197c22587ad121e18643c1877f0862085c796837308320ec40e983df07960cfc11690ff2276491413b83ad0d7e1d242bd83c19f362a846848de91b16239c6f3433b802e143c386410188961eb448782a30efe10c410b8f2d06e6106406481010e860cd48f3833b032600a403a807900ee3b942aa83d524a218c41e088d486770dcc218821703a60f7c11683c1045d08b6177868b2159040610b843108960dcc20c80c90f5a243c15187830efe3cb497281710202064c2d18acd06763c6c87f90bb182a09dc11650bb8b0603d40b3422d8cbe186410b8c150e460c7c11686390a9e1d2437f8ee795423682566c06d0052479c2c1857b0171040610b843108960dcc20c80c925ca197c3d6890f0c321e0c3bf8f2d03a642ec1e683df07963c6c87f8101159a3e4c60a822f245601e413b8631075a474c7e886bf0af6455a566c58301ea048c8f38237005218bc0ba490f86e610c40cb83e103a50cee151844b0f5a1dfc21882171e5a0dcc20c92e502e2197c30c90bb03263b9c62c8135067611c423991e703b615ec39e8fe107be0e647cd8acd0c16243a773c44b0f5a1dfc972865f02e2085c218837308323cb415190bb0326168c30c80c905de414c34e868b0e163b9c014865500ea01e403b849307aa3b941ef83990af61cf48abcaa1159942ee1b9843103a60f341ef90ad0d1e1a2c9288c5902ea18bc91550ad84fe0c1a151c00d03360a8c386863124551c3622587ad0f064b942ae85590af612b2151c19b002a112c3d687830efe10c410b8f2d06e610640b8870d054644ec13a80fb063d0a8e2188171042e112c1b9841903361c3443182a3201208ba386c00d001e0cd409c80ef045d0a8e972865f0862112c3d683730336074c1f08619002a1e0c3bf821702e21c34550857b05461f7424492a88547003400782a30271406e2ff8a98950317d4540470da5ca197c218844b0f5a0dcc0cd81d307c218641e583df079a1dfc00a8783042e05c438687dd04f208bc1d6804d20de1afc3a4857b0aa22b366a78dc71bca3e6c6e984b521751c36006800f0272160c151c0ef02cd05c60b887ee83a70ea43a88aa282e30a8c9a181d302e211449258431042e3cb4961865f02661c345668e6503be1a8434791e70baa4d32566c431042e0dd40c9901b25b11c3638692a710e3479c56691ba8e1b49b443893451cc905c6228924b0862085c79692c308a21424918924b266e10c43d883f504d60d6c0b882490e1a0b5c594857b215a41bc3a4470d8e7a1c0c8ab417186b609ac218821708a23cb492587b125a20b5c39e8f7b0e661c348f391cf0eae39940c9875102e205d2968c431042e1144796924b266e2ca4168857b23ce1d24732906f06ea4d020e9d343054610c410b84511e5a492c32f92e506e63c243bf81d3083204cc30c92d11546064c7e5868f23ce4d363b6873d11552a962ff8aa4a69721bc3365343a5f20a8a0e9d24b0f36074a9a0c19307594cf63058794a5874d1c29452a79cca0dd4961470d8862085c2288f2d0e7a479c73281930e19497e1ba8e648e1b1c0439986a50eda143496b870c967f17d43038b3e83a709240e9850f0aba15642bd906295473cd4953499f96b6452c5db498b8cb21702468c79111a219b247ec425168d0bae00b925e85474d04218821708a23cb492593370f621fbc126852925f6224409688fd054627841b9877f079a066c79a82eb261d0a8e47e84311a3e4cf41518aa30bba17547e987430e7a4d0c0e748fd933e262c4e5917f11f94d0e218819b045e402402582d707ea07860f08c4aa683492c3bb933708a210c410b87b11e1209348d88cfb1e2645b477587ef0a5247f499d926d20123f640259251035249bc20c87870eda0db47bd86eb15063f4c1f6874326863e6c9a09349884a2c7a9a3c1c51fea4d1635086970f0d193659a864d166d4d0e46c88df107a1f341dc843916f619345be53418fca4cfe86e8b34a67b29fc5428a0122fe2a5a551c43103be2a8c0c9822ea6772dc45248b9d22fe2d3a175c69d0d160bac4f05339a38e40bc8d35337824e1fba902c43d24094cd66ac915f26273fdc2a24403884e1fa477d90f10806033c9894b1d888648022a4c0cf0a911a1e58e8686a6670284988c7711c0e4bc63b39310984310b49784c15a6323054352481180da204405c4bab9a2e308258ecb1d17554cc607d932f832a08ba7e6c7e5063601047e6532d83f214a2979cd2325e53c5e02280b69a4b184c78b4d17803e)) (q (ReplayFast.packedGroup 6 0x5c629485d502e21c0c9744a3980061f0c09b924b0432197c32b92b324da1ca43a486fb0f0e1d5c7be924b256649b439487490df61e1c3a8874f095e114491886b19b4a360c6d48da71b3a11ac36e8f3104a21c24358910e8f87197c001865723ce4b9422587ad0efe1e0c51c87c318b2234c98c8a3b22761d2418f92c10d86411a62cc2e3244a4a3446047c39472197c22587ad0f064b948f387c30c2e3b9c09a928d095a3b949228f1920de1b2462c4f19a51a197c30b87490d861afc62ccda115420f841d5819103323162773cf191dce0f847314f19895a3fb2773c07500ee0aea731c65f0c2e3b9a3e1c7b1000628e422587ad0f061dfc972865f0cae479c51d8135025e33fc837865f0f8618641f08d989cbf196c3b287ca8f874a341b98da117020f8492187c308160cf41e98e17841e082c05587c899ff112c94687ad23ce1d2494b92909477345c95685a30c723df42868fed182a01b437f87490d8e13fa51cc44b0f5a14a41e68d988f3728e42b08a3a82e31d2427d86c70e5104063b28afc8007040421887b10cbe000c3cd81710e8615642ad86310a1e33fc1b083671e2a40441fa81931cbe385a67fc00302e21d0c2ac91a10862398c1ad8cfe9cc7000c0b887430ab218c42ad879b02021ec478a8e629e271eb493792829cc7143c31884310cbe40441fa922b0326397e95287fd1b6939762188217071b3cb41c684189c2f10c411b90ab01de103c1ba83770f5a00a437591990f0d2dde578901b15f105c6001810108621ec40b881971e2618c42ae85590af61cf457d8f591c2e39749778da3164a1bdc5bb4e5d87da397270bc4310202000c0b88f130c62156439b91a10f62385a57dc33f15f60fb48264e1788623c4c318855d1c2e0fb46cc4e17a09a0cfc9778da5168e1c5c5bc4afb889e3e048f08340937f0464250890f8bfe181c52d47978292243a3cac7970f2a1d743bb8e63075905c63d88b8102e121c634a86890ed91ff625284ab1541064e12b825d200905c632f800302e215ec3fe41718cbe4af42ad400380063bc4001810102e21ec40c9874306c20d341ad887106e32e041b84871886245b4789863123a50dc60878641029245d41fa8a1b16162be45818ae70aca0a1c72f41938006064c320810f020205c421887b106e22e0415183fb1e2615ec408c4a11fa50dc6001819325f2190408781010f620dc48e5843b029210dc4de89bf0d0a1bd20c9d2f90862160c07a8123023e479c1178193254a3f2c12b831a86e31904001810102e210c410b87b106e245b478986311022113c5388f19244a09ac70b4811821e3f6c8e9806d00ee157c2bd8d0b01150dc600192f9020205c421882170cbe0dc42278f8114e23c6434282e3251a04d490786f524de3d94438878686e31904001810f020205c421887b106e2157c2bd87370e7a20440458c7304d649da1b8c10f0cbe4ae41fa8afb1b3e15941b852b984d63684808861f1fda1c0c03692769c2f3e941f68e16a55309ac9608f250e66104446282d6a3c310540e9408b8cda22743f3808b0293285c8e5408b94362b9c584808b0291342e13591e0942f10f421d8b7086e3285c50c83711429228e2b288a295f72bec582837115d5000e080817108621ec4685840f086e113c3d192a90b06048c08f91e72572000c961c0f723e94ae6218814f06ce45b411783f5254a095c802c6a30d224ae2326c64d16611b6e12b86a30d220c1a001c6410b06479c08f81230276043c218821f07024b0c0f2819722da3c4c80480ef0c5e18c42aa8f590db6367c6948d83189200bc269805d011a1f543f685ff00051b6e32f91cb0db5257e1f6821105b6401410346db9b3e36ac6d38d291b06368462486db005e476424686171b36174c264817512be00a28ecc05d095e138c26e808d1b46366c3eb82ab23b14b0e2c1811f0246043c5c0864123ce197c8e58957254a48ac3188555257b40446d052a99a16113c0b88d17255233ec431865516462352954cd0b089e10dc087810102e21ec432092bd22da2e048ab51bb8e060b5c8448502a2af472c4874d1f9df6452a487d33b121e2be2685c10102e210c410b87b11e5a1eb48dd8d1f0e721cfc3a192a91a1649bc19a9156a553141c91d86552615342e2188cff07821554375807920c612b42e892a919fe155403c86eb095a174483183fb1bce37946a786a91a154aa60cb916d20120822685cd0b06a2491e1fa8db49a1737a46ed836b23fa342c40882a51b163314629806720bd46ee21885830252048c08f91e722ae4a94915822f0c5e18c407783c10aaa00a483190b29a3f46ec3d68431042e3cb408092a7248e1a54937877d22ae032491d813519fe347c2568554a54f1ec42bd83faa48f04040b88431248e48ec32a8d0b0469491e8dd85e90f5a04042188cff078215548319247032e45b410480c70082041a923d1bb0f622e028ddc101237648ec320810f02e21ec41ce4e819d0e31e42618e809f1317446d04d1f8862347c318857b0782479c1bb8751254a0eb47c4822ea3771eb408081710862197c8ab91bb254e15d495e9246a54f10c432f8d0b248f45b43fe51dd8a3228ea8ddc57b0782342c3188234a2af10c410b869b24a249ba1ced157239610ec5248b4f073a2e728abcaf114360e7458550ff95d6159450a501b943645fc5854f1b8dbe) (ReplayFast.packedGroup 6 0x112c0078a711ede3e541234d3b9bda3ca46f54a719eb229c46cc471397ea141c2aa84a318d6197c8f387a320de3ea4351875714720ffc29f87131b3231d61f682bd0c32140a389c71314e3197c1f6861914e2140a60ccde91162362a389c2db09ca22aa337c003035e05c4283855500f2479c33787130e921c6c3908c43209a31647c08b2302723e1c60c4c5980f21e8c3758fa90efa12b2621d2e5089612b43c187ac8e27141c2aa80790e663ce43738705206e4b9436186bf0a8a4b1c7f4844f212e012420a840b075919be3d88003035e05c4283855500f231ac25187530cde1ccc38d87131f021eb45918d17053e112c60c81e31b06367c6d38cbb1b46351c2708d5900ce31246168d6a8e272fd42838555094601e48f387a320de3ea435183770eae1dfc51c83ff1b1e14fc60c90970e26102c1fa81e51cc60eb4919827f211a00ac6c18d9f1b4e32ec62486df0286476260cc139001e09fc3e7466f8a0e15542518c6b0cde4b1c7f4844f1f0233fc84b804b00921e1c20a840b188506be0b885070aaa114492581af0bba14a2467c7330e02235c2a241af82e2141c2aa924b0dd6114410c807923ce1ec42568753035e10bc53087251e5a1c0c337931701fe1e1c7898e6506ee1d4418490df0d630eb40c883f4835f05c4283855500f2492c37584ad0ea604dc228821923ce000c3d8865f0d6248c495987870d461d5c3a88a39035e1ccc1ff853f119e306430c908d247a0b6a60cc503115629c616287ce919f1bac3c3875100f212b432f88cf0c32423491e8a3b144e367c9388c489477394c63a82ab1ce9233e28192330a52419c97981f907551f3e6c18d9f1b363e6c65d8da30db221ca0d7c4af0e9219bc38184e3206e3c047f480490056012c0d787c38bea17fc5dd41af9cae3a2463c8e7d1a76388c15381ae8d631d4c92586eb08a21dfc91f86b08ea71c8494946b186e61db47ad866f0e3646f480d8025002609648f8819e8cdf19bc3a44171a3ce000c32f86570f8605c4740842f0d621d4c2aa8ee50c6a18dc28787cf14763e0446785e6947710bc3d187810efa3cb489d8fa918b209dc469831e8f9f1ac43d890aa8ea701e43a984a9208e3e0498c8f5918e630642ce913a8ea701e42568f6b0dd630647c08d1723c11ac6740842f02e2479c00187530aaa3b9431b850f0f9e1e8c3588f2d0f021df489d92931f511f3e2178f810f5a234c09c8411256a01b43e783210e6613fa358c7530aaa18dc7728e81085e05c43e191e70f4649b479686b1242629c2358d26d0aaa143c25791fd02720034036849309fe051439987870e9e1d4435847539d0210bc00181710cbe1f0c32b80790942128c7c990870826113c3d18f7d18e628ec3998753048f36ac1238da8a10f12842178bf51e253a063d8800302e2197c3e1865702123a047c087ad0826443c90785551fda18d403a85e7210d483e68b865f0cae154c03c8f7d23c2407c7b251e1895a1a542d1510f9f02443c2aa8fed0c6a01d42f391e10d1a1a2451d51e19f023fb4036800d0f5a10dc320810f092613f42f49156a21f12842518a3b0d1a1a6c394874909c63c046d08d9f19763124801c14302313a0600187b102e2197c3e1865723ce1e8c74090471dca42ac3c0877d1f521a4480191fd1b1e1c04139874920de3d9430f83ed1cc60eaa801d1e702e21e8c3d88003021e1f0c740865f0cae411c77290ab0f021df47d485550c6a1904907874920de1b248f08075221e0b5c16a83ed2005483e8f381710f461ec4001810f0f863a0432f8657208e3b9485587810efa3ea42aa86350c821c0436186bf221e47862f085e90739443e03a8fed067a10542058b07075a07d41fa50ab8cbe421e30b8f64a08f01e43758bf50bae12b2740c7a3000605c432f87c30cae479c74084a10f021df47728fa90d4e1bfc3a486c90d8e13fc82390871b31411e7cd904694db2ab457a911714d9411e6c18d9f1b4e36747958da29f531a949468c149d0312bc959926d0e521d2438186fb1b1e1e1c3a787570ea230643584e638322066437a4c1998323df20b8c65f0006195c8f3821908a2492c731842f1e5a05c43c0877d0bae44ec77287490d4a1b0c46ec6bf1f9e0c7c18e804925ad05c622882191cc610bc79681710f8604dc918924b0cbe000c32b91e7256649b451c88dd1fea09d40cc932b1f5249b4245932d208e01543a4830d1d0140161ba87149f9b1d948b34e818cbe185c7408fcd167d3a068028e811f9a28a2802c31b019e043c7408fcd11462cea46ec42f026604b409b924b08a21ec429488dd03be00441ba816d020a074c95483f49cc705c422887c3026e04cc09691e70f62398c8d89004a0371a943b682570755175e2eb8f7ca00b197c7edc61f1ecb0fec6d04e6388a248c492592b324da1ca43a48f7b0e0a1e1c35183770eae398c995802921421c560c8817482e3492c22882190f86479c001865f02e210bc796871509421e043be8ee525751c562288219085e3cb4925865723ce1ec4959926d0e2a28e47b2923d1fea3ea67a982969ecb114410c842f1e5a479c7fa82750156140427e8733009a0c7a78cd089075928e62a98fa88e2b49b409986570c3214a438a81df0aa600441ba816d0926074c27d84fd05a20fd20b8d24b08a21f0c3d88a39094231ac772863502e23b9e0e286130bc1))) (q (q (ReplayFast.packedGroup 6 0x1df4352827917ae3fa494085450cad04ce828825700f2154c8f38d1723a604e41b58545043a032413b8657071e3df48f084a92441046603c85530f62000c02a865f02e21cfc39c810f23ce0e046358119026607d47c0834d06724a5c0b983c10d460ddc3a88e63075a106c20692810c76195c176820d09c202ac7f4854485db17a4176865b239610ec5a78a4923562b4a176cb0f161a1d94176433b8cb219a2106c5030a76274c07f87c30d6105ce7c0812f089e128c03c837307c21dfc1ea81bd02e602ac0f980290d22406a0b9c5531ff208342f481f7074a0eac20d840d0eba05cc31d82a385da2cda106cff90702140c10880511cc63fa44b788ef125e03644e941f5a10610bc1b541338232128c2a98c6b00f21ec400180550cbe05c439f8739021e479c12b8133085e0d347c9831104ee4ab41c786a524de112c3d18bab03ea139427085450c82195c7ca82a31a7507d609b85e909ba151432081d582922c2c50d8aaf01b6228a09bc2090732083a099c55318d601e408791e706d635642278f81025e0ce494b811724da09fc919804b0bd21514320839c822f095c1b983e1248a0f5413c81168233154c63580790f62000c02a865f02e21cfc39c9011023207741fa8133085e0d3468b908323a609d478b819f0eea07746a48db3189632f40a18a0282670fd41b58f8107821d44455411980f20e041b9844b023210bc1a68f93255a106208cc44b0f5a1dfc32f90110aa631ac03c91e706d60ce494b80ad0232297427080b71a461514009802b0086168c32b92451efa1a9c6038bdd17f62fc45f782f717ca236a08cc503023207542428fe9248a274c07f86b10c16243208cc10913a603fc5c086b081ff311c80c9003112902b66ac8f170a0501560b8873f0e72479c00187b10702197c228924b026e04cc07f85550c6a141c0568055054a0d6c084811903ea48c410683ed05b202a419d81f30a510cee09683ab0ea21db43488e65214242ca106c109054a083416580b9008e36dc6d98dbb1b5e32f478d8d84841b197c30f82a525fe0fec35841f58aaa141c772924b08a2479c32f92e506e648fc3c189e10c2e0bf40e191f104b20c940fa820c85fb197c30b8aa11ba637a436e87128233141c08482a50c6a04b409b84510432479c32f825705620b0c1388e6506ea414c1cf81750376073c30f8aa10fed015632f80ad0aaa141c09b845123ce0dac17e8055091a122c365866e80ab479c228813706d60bf410c842f1e5a197c0568ee50266492c08c92cb0c6601540fa83ab03a63e948d8926c862b0c5419d82a9055a31ba19dcc630556383218ace311cc20a9c64041f5833206447324055a3ce04dc1b582fd043210bc79685550a0e3b94996923d0a523fd48d881f524da0dac2178f2d070200ac02a831506ee3e9435286d307f6225419d8a810d5e099c40b8f47117222bc37c8a2b1db640d476c4a2b8ace15845154a819ae6392c71e8e131c8a1ab4795433b9dae39246528d411d7a0cec7704895912a2a0415482ad18e12a0663282ab1c2522567248ca5054e39aa319c21908a23cb4925865f0c3e0fd405f85291ff24b640ef87810efa1a9435384011ba637946ed8de91e56362a200c60b0c0e29e217ec219085e3cb4181827505f9046610c845106d610bc796924b23ce197c9728373247e1e0c08c9245062a100414f8277154206be6ba8cc51b8e379460c8dda815b15542838ee5026604b409b924b08a2479c0d7889513c248c405684930d222d4c93640ad815a140477e83ed0c65278684484510efe48fc3c189e114e30eac365901a93c304cc096813700a2124c34889e10a51225627d84ff016a18ce30c85d50a5106be2aa85070c6a3b94925836b085e06bc8448633112a1d44365876c912b4224217866f020a124c191926d160e3b9c1fa466f885e01340288fa68c6708642288f2d06e648fc3c18895074d06be10c8451085e3cb42aa850723ce13ec27f9301023206bc7fa80b6835f09d402180ab07ea48ba08cd24b08a24b941b9923f0f06100430c40ffa49611440b8873f0e72000c0d780ff24ea0d6c228924b035e1bac2a98c6b0c66138424284dd090e3d4c1ad8fe918d60a949258133025a04dc228821923ce0e0433783c124624acc928926f14e20b641f689d30d6204643058a67950217d406c8a6694e338bc45547f7998a1ac66f28ddb1bd2362c6f38c530d52017482f466f88a21dfc91f866f160e0b6479f8d0e8cdf095c15889e1057518ce92584510cbe15147f4804b015a075430c923d18460b643fb852885db1964123c6692212226207fc13708a21ec41b59275043211442178f2d0aa6492c39c91e70f6231ac07f8485090e4c5c73283c11e260dd43a883030d620e9a07fc219085e3cb42a2863301fe497a0d7c5530432197c32b8f7d0bae1d5c79185a282e3479c0b885070aaa01e40d78247085e29843928f930dce31cc190831d089e489409780ff236d091e0d781710a0e155403c91e70cde0a941238c4305da1d2438d872118b23e0459181391eb2003c46b86e19b56360c6cf8d9b1976368c37088728e2737946e38cc510e6376a176c5070aaa01e48f387330e020bb462c8f81164604e400788ce85db3cfc94b82ed0271091e33781af02e2141c2aa807918d6128c3a987030e921c6c5fa87131f021eb45918139182a) (ReplayFast.packedGroup 6 0x479c1b58311060609dc13a80ff202204642f485590c6e10bc09a87b10fde143c31a855b23ce2a2425084a509ca2304789802906ee10dc0c88175035207f40b883e914350a567af823e841b341c6568143187d03fe06487b106d60c4402a91a121121cfc39c80ff07f607d66f38d091bb633146e38de50a3604fc2638a5881ff01542ac863701921ec41b5842f060604d413a82770ab6468484482570e7e143c8f38a890942129428188c11e2600a41bb87a3261a11943e18db4819301542ac850d000646842ad80c901fe3e047ae833f23360a540849279137e07d43a487291f1249b20facf7f1b4103fe06480ff000601548d085590a1e156c8f381f50e920a641068cb32602229c7ac82d6841b1d24217855b23ce197c93c831b137e096c4538f5904190a663a485590a1a156c8d0865f02121ca493c86c7137e08347ac8299056b4b947b542998ab6128463a82dd09ca3682106c2d51b420fb480841f5819203fc00180550cbe46842ac850d0ab6479c39986e70e061c040fa8299085e4b048e78fcf063a32cc024820c8533042493c89bf1b4107d6808861707da4b9425585d11eb21eb4169840f080e413c1d240c981fe000c02a91a10fde156c2ac850f03ea30bc0648299056a10bc39986e711ba1c1214cc00300aa46842ad87ef01fe07d40648c2f0ab2143c28691e715120a6415ac7491f361c3c15a9279260234046558d9e856b26fc50a8a2d1cbe281a14cc42f0e661bfc7e7831f063a004c0248415041b104435283ad0ea21eb20fac55b089e3e0419f917305320d041e58c43160e41bc67f40c9821249e461780c925de40dc7cd8a2481ff000c02a865f2342156428686350ab6479c12b80ff04d609cc084872924f21d244df86e70e060ad41648da10d4a187c30b895f06ee17441d1875a81ff095c02a85590a1a156c8f380ff1f020cfc8b98299188649143648cfe81ff01548d0908904ae000c32f85590a1e18d42ad91e7185e032413b8275020a49e44df8da1202203fc08cc617095643e42e9802906ee1c5207fc0032342156c61780c904ee15642878275020a03fc3a4830b04ae479c453850d1512129427290870d4a00a420787a3261a0e6c08c41718cb60c0411f411994761b8207fc6e70e0a138c6d040c9821249e465d92ef1b3e47746cd405580061ec41c0810f02e21ce439f805501fe0a941ad8351258e046406485551fda141c03680770c824bfc16c833507be0fb428085e9029229b417e80dd01b22ac2064c35b06a2046468b9319258e01e409c800f043a03241c7820d18863d640fa854511ae1b2c19a82cb0756413c4554335854a197c16c83ed0c3e0fec3fb41f59eb201e409c821d001e154c08c8d17258e197c32b848d03ea407c0d7420d8aa6479c32f8c6b03ea195c2a284e109ba121410682d91eb2112c987420d854a0e041f682b725fe1fdc3058a67137d07d62a98f7d0b460ddc7ca87570f5a101c5e283a707da067a08cd2c7054a197c15882c1058609cc08c85551dca3fb431a850700ea422427f81f50c2e179c3c0877d182907d63fb820f0bc22a8208cc2731a2e4b1c32f807902720874064838f023241442a286571efa4784254859d1829046603c813901920e3c10e855304e209cc68b92c7054a31ac08c854509ba1fdc0fa81371dd22eac1cf813483eb076c0cf8775026717d4552411980f204e410e9319021e479c32f86410cae422451c85030f5a17a421b844b22ad03fe3d8800300aa197c0b8873f0e72043c08c85550a0e190409981f501fe0d3419c8109066a41a4023820d035f0fec0d743358aaa141c08486410cbe043c1c089d304f208362f4820d0c2d0bf650e80df140909e61fd81d5912a1ac207fc1330aaa141c320850f0c6a197c08783810272234c006807500da01dc24689d304f203fc2f4861703aa4b947fc808b029243fa0eac5e907c2075207fc5e101fe2cfc35842798cbe187c2f080ff05f907d63d8800302e21ce439f8055023204cc2aa85070c6e197c8f3825720a207d42278f81069a0cd419c823904f2398c1b8804520d10dc610882070baa185a13cc1090cbe187c13c85b507f6374c6f28ddb1b16371c662806b204109e632f861f154236d211cc393249907d62aa85070c82143c31b8635021e197c09c836b00ea01b42178303026a0dc409b85e90c2e022c0a485e721fe1e8c9318fbe826b0dcc11c41338aaa141c2878ee5021e479c09981f5089e3e041a68135067209e41ce80ab0c6613ec10281fb0c26080415d83ab24da3d4a319c5070c6a124c34886cb1cc61bd41d5837503f205d21cec64109fe14042f482ed073a128e3c1877f057607dc53842ed8c820f841ce42798aaa141c320865f05da02dc023827909f50bb62aa85070c82197c28082798bd21864106d2e5073907d668b813906d6234c006806d085e0c8c27f8501082a124c3658fc1160d04ce2aa85070a1e18d48f38257211213ec27f806d1e2e02ac0fd8fed1cc642cc01441198f62000c02a865f02e21cfc39c91e70aa601e408c8c43209a04cc0fa844f1f020d3419a86eb20c612b42e8820d04f241a402380410a8a195c95083fb180509e61078f2704120e54731819908321a447f48c0711862f3c2458be512f5083605f83f51ff205ce2008db4826701e4621855323ce095c82881331f020d3494b86eb095a)) (q (ReplayFast.packedGroup 6 0x4a4093810f0c82160c00187b10702075477284ff0a0242242f4839d0f5a10dc22591cb2596274c1bd861302090e762f48055024604a4093810f0b06479c00187b107021e8c3ef89d306f6184c1ce814902090e761f084a286f717a432f861925ca0fd40a48a6d06e335b417b8db883ab01540568151029e1cfc39c8129024e043c32f80030cae19042c187b10aa630bc25083451efa075404587ad086e112c3e191cb02090756250805502a2053c39f87390b061ec41c0865f202207521a2cc0718122ffc6028bf3179a2f74354805d0556417a0eac5032112274c3e181d48617154c185433597ea10bc19a816701e20c341c6433581460d12199cc4305d907ee21790e0820b2c3c581877b02032c347e68aae815b01542c191e700061ec432f80ad0e92041419985551dca18d408083350c3e185c10281fb0402179c837877d0f020eac364901a868b1eb4796838d20de0c1496b4101820a01542c180ad0e921c3c0948127021e190400187b10cbe059c0678bdf066a17a430b92e5259605247cd8aed02022aaa19ac7b1020a3d92199cbf50cbe195c2a98f650617407c30b42ed9efa1bac2eb891c85bf0fd40b942d988963cb445342b585562ba2082c0550b0602b43a4812902761ec408280b1029a029c16c8d150cbe13ec30c92e525960fd46d98d85197a36c415a8dae85b3128427282c982663682082c65f0006015405685830e922fd409486570c82059c5ef822d09fe140c6178f7d1f360412116c6c724c104162508055025230bc2a98127021e1ec432f85e92022022c3d6844b045902b602a811f024604a42c191e70276000c3d88733020a361c16f85550c6a0b24056814d05b21a5434c86891ef61db4182840f080e0eb216cc65f053e1c143488305258a0bb416c82050c3d0c1602187c9017902b62c18d8705be0c1437480ac860b160c0918d8705be04a414f80ad9b3e02b46cd84c918910b2636187051ef61b942038411060a053419082c8860b095c32f8167009600a47b2861f0c2e0c0e0df85e685db367c6ce84b901590b7e2c18d870246197c32b91e70aa603243738f390e0a1a4436186bf05da0b7c7bf91df203d0bb608f812317b6411c7be87ad0b3e103c203802900860eb216fcda11b4a367c6c18d6b1b3631242628517054e2cea082c73300aa048c09484af0df60a7c08280ad9b4a369c6ce8d830e121b7c0568f3085b3376c6e38d8b1ba6331415ac06b0ad50836225877f06f5041602a812902461bec14f84af0e66047c32f80030cae160c8f3813b070240dc27184e702ce0414046cda51b42360c6cd8c491ad6182c359803f00ba02341538818820b1bfc37d825717d6012c0148f7d1c1e168418488c081171e8c3ab83c10b460f840de82ba80ab000c32f80550aea15ec3a187370e7a195c045820d0c2e16d40828da51b4634046d38d9d0daa1c2403280ad093d04162a68bf5203d032615a904c8117197c00180550aea195c39b87430af61ec4087854f020a022c16c92a71b42185c97280c90aea19043cb42d9885e4b04135834711a5022e3d880030cbe01542ba86570a9e041408786410e8615ec2af820d0bd2185c972808b01933e040648bf50c71083602a8743254e3682082c21908a2492c29486391e461d5c2ed85a28193173430b40ada39a1caa02ac055000646842ad80c90fde02b41ad810906a2041407f82cb0233340c6d9813f197904163d889bf16ee28bc5298a0d14a2196c3b287170f9503fe10681f501fe330a056c7b10006015432f91a10ab6032439f87ef0e72156431b80ad05b210bc1a68c2f020a17a48088119060a04d416a87ad086e0bb425082df14a232d451382fd8ac2406216fc641196a0b7c2b381490222406459242ed8c820bb450d8a55149206dc0b842ed85be0524088817116fa06dc5b842df96162b9c2b2901885ab04d43d185d11e25046621787b107024adc20887ad0dd6174484682df02323fe4513410580aa156c06487b100061ce439f80ad05b20d3461791a10ab2143c16a81052602013428183fb1a12376c6f48d8b112a0cac5158b2685ab01542ad80c90f62000c39c873f015a0b641a68c2f05a90b6632f91a10ab61564286863723ce0dac084844f1f021bac16c90110ba2423430b84a509ba0bb412c8333209a3da48198135248a081c1d086d085db0d1420a840b05be2c1c0e9875103ee3f843c342df8816105410183e1103e0eb216ccf810ab2143c2ad91e705b209648268f6900fe40cc9728c431c2e36d4099c60b02650b662ad82d581ae0fec25087c28233274c106813f01ff04f462840d79a12376c6f48cc51aea37946c5813f018a0aa406b40ad8f62000c02a865f2342156c064873f0e721564287850d0c6e479c07f844f1f020d343758109015a17a480885d1211a185c2528119066641347b49033026a0e7c10341198eee113c3f78641068a045c16f8415081649b43c387510a620bb408c8a1b0cb619a444d87cd0f221d9452941198c82046432d866911361f340fa8ddd1b123144155864c83eb04fc0a08c3882332c2c4638af0815b468484485590a1e143431a855b23ce02b40fa9063137e046414cc073008a02ea08cc1370ffa310c1fa83e8815b095c25084a50a0648cc05680ab24da00a41b9811707a61c5207fc2570cbe1ec402a855b0192156428786350c82) (q (ReplayFast.packedGroup 6 0xd9c15280032342048c28391450b061554045822d23ce1ec432f81672326029430f88cf0e921c6c3909125014e4c0c0648aa109521a943be86e08193379438986d51bd1029e32f861f058a06ba046c0550006468409185830a0e15540458c43228a08b4093810f0f62023439f83fb0c8205245738b0916062be414386f71b19023602a80032342048c2c185070aaa022c6219145045a047c8f387b1014e053404687330e4a1c847d585430c5e032405182790f9d032632f861f05be02f40228f9a814f015400191a10246160c28385550116310c8a2822d0c82047c093810f23ce1ec432f816701e603e406487490a7e2fd4199830b1efa1eb42078407073a167c05381fb0051032639986e7206e1c1479c85410d2218bc01492e9015b0dd41388e14814f05247438e571d0631e426a82b4811b49ac3a4408b80aa000c8d0811f0246160c2838555228a479c32f808b06ce02cc38181670e9203cc29e850320220fb416d93031eb209c401481bd040d022e02a85830006141c2aa84a123421ec4589808b0e721cfc1b0814f02a215146ac84dd0f8622543fb408b8006468402a85830a0e15542508b130c82048c093810f228a1ec405680b10116023406485e909c6029a064c211041e06440f1408d811601542c180030ea604ec28385552342128458980ad0162059c07c80f304fe047c09191e707020234399853f0a7a2fd417685031efa1eb4101840f080e1b6c85685a100510236257874909c640dc046408b80aa160c00187530276141c2aa91a1095e128458980ad0162059c07c80f304fe0e041b9844b0f5a3d4c1f0808b057614c41d5840d03ee3df429f853b011902b632f90110591029e0a48a3b15cd000e02a80030f62197c05680a701920d9c7ed83670b061564287855b23ce02bc0b0813704b201fc1388c43045a113c8c8840b15f5032602a8583014e02b42ac850f0c6a156c8f387b10192041439f8361022e05540398c4307f601cc32f8169048e028c13c80d70c2e174410087ad081e101c06a427980e6095c13f830500521a241ba8e150959091e30f8db482d30fd410280a301ae0e4c1c58168822f01542c180ad0ab2143c08283610e7e029c2ad80c9241a000c3d8811702be042c025819907f6190432f82790cb619a444c889b1df61f3415188950c2e17443d6840f080e0eb43ca875d0dee091a151d349267d09e65738b0b05fa2c22123cf0b15ad07ee30385ff13b905ce30385f50bfe2f0a08bc5830ab603242ac850f0cbe187c0af810b001a012c62183f5062a05ca082c0550b06029c05685590a1e18d42ad91e700061ec40828073188607ec3a482470146045c217816317be0cd4207816903260c141d2416983f2416c36d8168848f02f4020816283f701cc39986e70e0a1a4436186bf060a0eac0fd83f5022f028c0858162820b02b48a38054814f01542c180ad014e0d9c0598164814f01542c180ad0ab6128425284950ab2141432080030f62029c05881171f021eb49258345086e112c16c87390e7e0d8413c85e909ba0a8c16e8247020a1d740b8878924fe37746f88dc9076a145c5ce42a387fa041432d81710cd2225c77c888311160a8c2128b5a854716f41514247820a196c12342798a0642243e1889505ba2cdc3bd8b30822f015405380b10b0602b42ad84a1094a12542ac850f0a1a18dc32091e700061ec43bb87a305b21cfc1ab8361068a0bbc13c85e905aa106c08b8eff05bb1904082865b0cd2225c44c8ef911063bec4cf82a38b82469c2cd8b9e822f17a41f082bb022e0c540fb83ab0eba0a8a13cc4a5068a1ddc05884a123ce140c844827924da124c16e804d24050b763e18895020a2c9459b8b351662196c21e929a84f30f8415d8279037a47a424942d980aa029c0588583015a0592053c0550b0602b42ad84a10cbe000c3d89011014e1cfc1ab836102660b643d6844b248d0b662ac850d0a1e0bbc2ad84a5068a404431b87a305b2055406b923304721b3445542d98a063ee40af42798026122492240a78cbe01542c180ad0ab6404425084a500061ec40b284e70e92029c7c087ad068a112c1fa81631b6a2f7c3058f9b0f71029e2c1855b23ce156431b850f094205942738749014e1e8c0b1810b085e0b641868f1284e301243e4422d98863d6209bd32b1a16042a056c137015a015408f81230cbe000c32b858323ce09c43d6840f080e104c116861f0c2e0c2c1f6884d0aaa064c31a8303005109c609b8055015a0d9c09181290b06479c32f87a3045a187c30b80af07da4b942e887810efa231477282db05a61c047dd422d826e015405683670f623d920eac25905a504de02a80ad06ce047c09485830006197c05987030e9204dc0ea83ed05ba489c138810b02cd07568088167045a13fa09bc7032376140c2808f5921120f7c16e41019d8e3b5c2618c9c815b01542c1812902460d140ea80ad02a2053c1b0873f0e72049c087865f0006195c32087b1026e155431a82790bd2187c30b92e5029204042f381fd1f7e36e46d98cbd0a362baa080c64102921ddc0804345a5961f7c90c427987f6379462987f70556362a09bc10f0702197c0648c43068a0bb47be830b0f5a103c203837b073a176409b827913a50e7625691e10d2a1a24008816f21590dee1fa8fbf05bd075602a80ad02a2053c1b0873f0e72) (ReplayFast.packedGroup 6 0x370a25ac2c50966132c26284730f763752241c2c508e611c46ec84b31b9d0b46239847105a23abc2688eaa85a312fc25c8eb6858b120c16284b505a20b3c73944b59bca1a5c25a84711b8d1a5e2398dd2890711cc6e984af0d2e1a3c38284828c6710ac882448388e2379425a8dc6858b11c423982c509060aec39e863285770aec26084d7099a3aba162c4830fee1cf43e782c48fef11c423986328f9f11cc23887cf0f2f12cc25f8c8c8907120c3cb42c588e611c416247cf990e1f2e2658c968f93371c6e984b718a51e5e23984710f2e322c64a84b119391e5e23984710f2e12f42648eac8f2f11cc2388eb5096e3b1a14ac65b08760a522a9c44d1dfd0cce05c868f0d421ebc8c386530666496223bc47508ee19cc31c40b98aa612bc23984710f2e1eec3e48dc31b8a372426184bf189a371c05c82051b5d02e6238801d002a02e40ad8d9a8f93154c3cb87bb095e1f2425b84b3096a37746f28c551b6e007400a82050172056c6d147c98aa61e5c3dd84af08e6007400a8dd11baa133c2658c4f1ba636c410280b902b636723ddc7bb1bc61f063a08dac8f771cf439f8d9e8f2f154c3dd879708e61cfc3e084b11b391f062388d9a8f7711cc23887bb1b8612ec6e447bb8962131c6ea479788e611c46e784b11bb1120e241847308e21e5a3dcc4cf101d1e5e3cb8c87097232223cbc4c50966324a241c4cd09050c2e18591f88ceb094c12a87c08aa7154c338c47308ea15ec2aa45bd920e02844dd45ab8abe479a2d3c4270fd23bec97190f08ae7146428b87b88aa7154c34786a108e2277c3b68765226e169c6f5450b8eba05dc28545538bd211cc23a85550aa6276c2b989e50cea304c33845738abe109c33688990fd2478c2c188fe8aa7154c2d5855f0ae6258c10c867113ca196433689e311321fa457789df02fe27148e0891e8ae7196c2b989e48b5711cc83b45538aa6157c3cb85bd0ce216ac4f246718ce23c822dec55f0b56279433a8c128b57193c33485bd11321fa457785ab13bd1e5e3cb85538c9e11c43dd865113ca154c33447978f92279433a87968f93157c2de876513bd1eee23a8471236a150c38780cf0f734464618479788e2373a241c47308e2134c2608eaa878716ac24143bf87860efa3cac18102fa2aea3bacb2f156a05fc539475b80e2416a02cc0590282135404741ab9e063e740d5828e8ea71abc37c4737818a04f442946b3808e3c1a23fc6b308fd16ee39b8de51bb612ec6e945b78b6e352c2dd8dd68b6f16e42db8d528b4b169c69685a51a5d169e2d485a71b951d460b58fa28e6f1cdc6ee84bf1ba11cde26884b91ba902562588095246d1cbe155805d0d8d15ae8228c2e80cb019409f856a8e330194836447f807211fa027c04f0e5d1c560ad80be8e2700cc3e344998932024237dc6ad099e40c20d6c1ad0f751bd6723906a8dd320942ed46e180960c4436fc14f1fb100b60168143011d11fe28e847e8dbb12bc82846db899e41f22b7c5170d6642bc2b746d390120eda24dc42d045d000625885170d66126c000847e8d9b1c2417b87188d8f1b6461b46c3988e0ab41558d688d6305fc5b28bd08cdf19448004169815e05a2326c4671e1518de27a898e80df01bc021904a8c6718cc64d8eb3099a3b4a319c633195212dc761463389661304648460d806222f22edc6e31f8917666b68d85054e312a2e6c2f718ad17160d8843b02e116f632786651e963c2a2a9c8990fd23bec8788c31019e48d22a7c5790cf1144e2ff87650c96166c32c9155112e226443d8efb0b5a1e743cc83fd0a26222a2a0d33504c235ca29fc6590bea19a229ed0ed0ed64502298c65d0b89139e1f39242894b10ec93444a387ce486a24fc1550c1908861f68220882700ec7ba440d883e46e2097c12f22dd0fa601d883e87a70aac41c43c18556211a1dac0691a6d0eae03a8a5e874311a4788439f8ac219b21cec36121f50e461b0914686f7322c2638ca4868b10943ce4335a2962b02082c19102090cce3b28942861b0444566430b9e6e452a181d0f721e2105477b4301a29628ba17ec11115250a5614a866a85db1354514423d847a123216fc6a505ce230216ec2bb058b322c1628ca485b31a2425642d588460892169c51d1b350b266248da30556360a14bc4cf1d6909d6952823283f710bc13a829703f60e9215dc2bb1d7a12dc76742c5896a325215dc4c3099e3ab2082c59f02090ad67b6848b0f7a1b2c1d542a38d8a405c39442798aca159c5e08601153d09c60fb848c848f091c54c85f71775091e30085eb153508f6029866e845b17d42ff8b1883f710bc1c841f78862066c026822e83ab145c3598c1c835f10c488f83a9074e095c952416986ce05920a6c1a902e10526228805580aa14a209bc98d01b224fa08bc25703a90156228924b23623c2402a934681e703cc014410586ea385206bc689182d032632d8301047902b603b8344814f20ac6b640a5801e003409c408d8aca2eb2045d24b08a2418c29440558d461a643c340038f62197c02a858323ce000c28391a1228a1554091811f011608b40468367014a03cc0a680ad0c3e029c3a482d70a7e095c5f58da11efa00a42cf8aa0814f1ccc3808f3911ae150431780a6815b0fb44af82d304ae09c2053c65f014e0b4c12b8029015a3f6a053c65f07da3f6a052c055011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19548eb43e39256161c4b24263826e25bc13183e3130d098e09d877312fe098c224894d2632206a131c2591b0a095c6b6813712de1a4412e83b107ae0f5413188171e8e3c0c457900b1b62418c2578703123e36da131c03704c63e641c086b911873f9c6de4773826e25bc223825904b60d4419e45cd9b4a169617b8d6a8b0f004c012865511a903fe39d80fe89ef2fd47964435819e25f48fa897a83e7096412e8655216208d40f9840707a90ebe3b289b286ff10fc2168f2c826f04ec1d883af026e096412b837f1ada029c17b87351b710dfe06e82a5019e04ec12c82570b9a0f841f2836b088e10d427b814306fe1d0439d86c31be20bdc6bb437f84b2095c1bf8d88886b0a9409d801304b6006c12e80bb03fe08142d28587086a106471588c28b4b1a4400986a304ae26bc130877313ce124c2d28d74886b42c421a45cd81ba0a9409d8013003602dc5528981087e115c2e68087179a3cb22e6c0cf12123d1449044f784b2095c6238c450e6a173209bc2a50276004c00d84f7026e1aec05b8911010e2f345558aa513012aae21f899188ae3cb24c0c2a507ed1aee1f28986826f0a94067813b0d220964009801b0d46095c2ec8137016e45b44c0877313221dac6de44f782760ec41d7cd9900cf09646c182571ad609647cd82a50026006c1538c491a720ebc05d80b71a3634646a38da1095e07fc6ce8d9b00ce16e469486bb074104de152813b04b2004c00d8257014e176468d8d19017636bc27b8db30a3241dc09b4aa595560a9409d8013003602dc5528c5e9557033c12c82570106021c2ec83e112122444218823501ba19544904aa584b2095c624873f188d25f64b780d9125d242648480d912211fc64be87f0953f1e043d24a899abe34f40f38c7e95031e5c6434a73894230a2538c1b70ef610ec7864a6d8bde3962533c6471091297e2bb908094bb06cc2fb817094b3049c12446bf8d7e3d4a51cc5ff13b928b631f860b145719a4513cd1f113128962fb8668852310b432990c1052208ca50ec65913b928563c0877d0d490e162fb920a85234c944f9829085f70bec1c242fd8cb60bf23d4c7b3088a1ea200aceff002a14a205cc649030602e2503c3c924a9281637287590d49027e055809f005115a625d85691f6e41b24f9c0c7009200524f2ceff080e08d24f1c03b0df242a445781811a3927860f388dc93bf3784688814118b9277631e866880172bbc00590f093b711447914487890e03f42a149d98b3619642e149d38ca2163433e49cb837a071c07449c58d5a1b5428e8e1e826b04d43c34015802a341213ac01504e906be00a81ae85bf005416f49bf802a447a1c6c015071926ee00a8e5c860b005418249ab802a31ea4cfc0152141266600a930e81db0054076498f802a3992095c01502551f7600a87dc882f005420b497d802a4912453c015114d258e00a913a839f00540e7495f802a46f24adc0152255252600a90c6875700541d54943802a3f2a352c0150d4900a600a80288dbf0c5c36f492980ba0f04306491f8db21d4a19fc357067d15b625d856d0e3124760a08fb4921b0ac46bc45cf83fa13a455c861b0a6614ac2e744b3921a313c2598c4c921b13342608dc2920f01c415c905c8a7b191c29e48ff8fbe0f6414d48dd8062016c04848db82da07cc0218cd68c1b0174306482387be1dba363c3391045018e19580630d8d233e0aa9024918f0b2c38a48c5849217742ad422382fe088a460c54723b63e5a079c41508160e92074c01501d203ca3cac01501de404a3bac7950ee90b4e1698cba917f091c94448bd802222fa455c8ab117a33bc28b8ce8917b146c28e8eb491573b6467985191d7d228e17188a2824b04948d94341824a1134171834b0681228e22690d0907f10fc41f48959b2a38041958d1090a703d418d484788462f4241fc3dd1e5d20e63bc82a7055a39b2241c4831b0120ae3a18da8904b0364668433382520cfa00ec5f523950056199801d00291ff625d84d5190d1f3e323859b030214f208ac15102291e262b28de28d431dec8ff468f9d4e3a843c48ea88ce3043c067816088c70d7421584628b5702c40b2455d8362044467c447589863222239c0030f550b16320853e804718646f7401d803a160c8f3401d8b5611cc00e8475004615748f386711f1615d44e289cb058a18fc2f4868f0272256c7ff865b000619944d5869da1ca2262347cf8b0ce2271416285e923ce15d44e5863f0b56043400189ab1e7a16f69a588e286ff0a9c6b942838c921da478f40b9a38e442c2d84015802a2762013c76f0ece36a200ac0b9129210b42de87cf20aa26ec05c8949085a085c34e868f004e007400a86a100460da41aa835f08b6114c1b2890705de2664141897d04c210641bf90bf125202dc0438c448f9f16f43fe89ba8b7b02e44a4842d07021f3c2de481f8aee059a11bc65501ee08da3ddc4290f75206622891b0901f19548c447fd87021a3c350876f0ece36f23fbc36f0ef644523e7c36920a9030621483eb07de45dc060840f06ba496a3ddc37307ba0ea234bc37307ba10fc1ea44b5875a080c1d3448398be0a9c6cb447791323bec87644718ca245ea168c36901810b161628697097212d423887bb05a111c6241847308e21f3c61384768f9f1cf4241447788ee0b14303860313e51a5e23884b508e6) (ReplayFast.packedGroup 6 0x1b6435786f9115a25745768dd6849724a46678dab029e031c80e8dfb009a0aa436c86af021e3034607805d006213548f6872f1b7e22bc45688b3064e3d1c78187d71126099c147809105e20bd4179836f08723f6420283d30a5e14ec4208f2b1e1a375c0d481eb036a01e41258ded08a6137480f8bb09253043c6068afb18ba017426a8143185a24a257dc2a90d5e2bec6eb806b12c2380257dc0471b5605440368aed89c22bae55d80ba911f15446eb47619ee237ea2b5c2c31b5511f6152847d1c0a45a46df447d8daa1ab4234875f111e09442b58d94800b0e646df40018a2e1c2436a84c70d5a11a457580010f8e3de423e885d000a00f46bf87611a62427c7024aeb8e1239a44284ae980e2011471d43979bda303c3c78e091b7e38142328d7f055236541cb86f10e8613ea566c7431c112aee1658dbe956b07b40f58d3113e6354a291c7170a452aae32087671f423cf2366c011001a077a35ac51b0d6a099493386cc954b10347a68384940b35c42a249b3843226ca4ecc5eb13b1121e32a84868f8310ec3e042238c92088a141c18305050f0e01e83c28f2f13043cb47b9898e1ee2489c36112251d6e12e8a04857b0af43ad471989761c6220bc411082d29b638f92408513094414443b388720eca1e0c05d0781279e10c9048936715d469041fb833207ea11ecbe7047909d621882749333112c4cc49af884a48b2426c3ed109926b628385770ab1268e1719238922703e4951429591e626844cd8913134a254432585650529157612d825d088a10620ecc8f91232267400d80250896161c4de81d9263215744ab419387da064a429c43310a5054e12c8d9704ae36041958dad1a260d841b38151029e054c62f8cd11bc60a9c02e8c2d12de37dc17b87351bf924c64cd8951003600940f189a3036e3552489c9311225263622784189243096412d8920930b1d0c086498184b2095c65b8cb9195a331c665832b055225c24bec003014124de49b80d9130925ee20f91e2926325440d8899a81ff24c407f497388a6340a4b2c25904b609745f990a51b2d2486227833c8a1724842858429130d24fe1f581928be717cc905493181b2036c4c64921885e142a48fc15b0cfd142e12e8257074e142c1d249158f5e0432488c59720ad230e12c825706e1208e7a5853e9037183c33f45cd8b9a33242d2c5a519751f761b791028f931a4435188228f2317ec3bd87908b0f08642c347c1836e29b23b9c65b0c161b0e32086688d77181435846b9865639522ecc60113b9161e2288f2c89ef0b847a044b3888a1a4435184f708521dbc21ac1371b510f8e7148e5b054e31f21d7c4c71c3d0e1e3b388f486ff12cc3e443718d86311c6c682a71aed06be12c82571b02365c15487c11bed045e057811681ff24c406e893e812b24ec8e389cc810b021407f8cbd0276021404a875d0026006c0108103035e04da1a7c767135907ce00980210206337c0834095812a1a44351876c812b36f4042c095054a03fc09d869104b2004c351802107620f7c1f38085020e07cc3b78d931b520b341658df318b61b6402e828f1e0622b415282591b261b6412b8d7d0d5e15d437c84d51bbd08ae2258f2c83e702541ef81378ece0eba042c6910d461dbc66681f3045604dc0428cbb059630e2115c257196e004c0128387034632c20f9c767122904de12c8cb904ae32dc1528cbb059a0b2c6638c390d5e1b6402e8f04812b03fc09d82590026006c12b8021012a25bc09b81f3020632dc65c82a718721aec05b41f3827603fc04a813712de004c12d801b00420ec40f9806706d6111c35d89bb130104de4b782590026006c12b8021197a040c0838655014e17646cc8741069d025607f8095197a04dc04a813b0d321a4412c801304b6006c351825d04ae008408182171ada36640f9836b088e1f741eb89bb045625cc6958387118504de04a81371b310d3e68c8735229104de12c8257014e1cfc6e0409581fe04ec12c80130036095c1d88137196e32e41a7806705520a9c6638c391a3634643a08735198232fc661809519910d3e1a783dd12ed0d3e07f813712e61a44351876f0ece333209bc13b0026008408181f312ee04ec0098021020604dc218822b0d22006c35182570762019c1a78d2706e2311445482051aea1dbc6be85a90ece26ca1b8c25704b235a41558d770e7e36021a7c13b0026008408181f3026e10c4131c261134d04de09d80130042040c0f982170d321a44351825d076204dc033826306d504de10b81370d321a44351825d12e2098e22387dc83e7085c1bf413781fe04ec009825b04ba008419381370206085c0f9843f085a10620f9c13b064e0ec41b5806712ed04de5ee8cbb15560daa07fc13704c6037407f897d086a10b44bb40ff869e098c06c80dd019e0094351825d0ee603fc4d089330caa141c2c3863907ce45c42d140ff819e0d3c13180d901ba04ec12b83710fde07cc1f380ff02220f8a07fc0cf0d72340416580fe83e71fbc22580cf04b2006c012825d07ae0f546818785027a04440ed8c4b125607cc4b243718896095c40d83711b32242639c87aa9037112c00d8021259e04e23b9c13b04324c645fa8bf71f920b2c5e646b999fa0bdc686434f888e098c06e813704b2096c7ff92fd067a1ae41a7845908691ae606c80dd004a1a8c49d89c7042e)) (q (ReplayFast.packedGroup 6 0x24e049802d202a38143b28b3c81a300b480a8e0501a2080c0d640d1805a405470280d1035b1e3c6f640d181a2015c62e802d00a2303c3de88d70d1206b426184d51bae378481484ac835b00b43de8057181e06160c2813d035714ac2998f4e830b317402e86d90062024c01690151c0a1aac6f0824b03d1034602b8c5d012600b4028801901a2375c03c8f77027a1ef40cf83951bc2277c96182ec827b01447bb87bd033e0e5429b85330469034600c805d0db200c4049802d202a381435584c314f2034468880751aa606ac40b90b51eed034642c8e0081871b6401883c480af093c049802d00a20af4708905b03fe36546a9805700da01cc05f8d111bae36ac235871502aa378466784bb0e32031401b8a7910ba06b48134093805a0a946df80931afe0ab41548c5d057a3652049c6cf009d00b60168dbe80a741446bf403b859a06e46fa402d859a37d40dc80c31b560b346fa8d31181e00b46ca82b7030a317401d802f1afe014c367890d1c7635146eb807700f6333c2618d111aa604f40f382f28077030c0168d951b560adc0c28c5d059a37d435782ad0126333c70080d1007613742748dd71bc2017c4b040d1859a37d40618dab056e061462e82ad1a62034426a87f51bc23d1c29b84131572381201dcdab005a365415b80c3030a317470082cd1bea0ab40498ccf207a37ec38486af1a6200ec12789790ea622bc7a388a50826099c3a78e0507023f920c2c04709e208143ed40939b5600b46ca82b7018634c40498e05201e31740c2828d13c241c46a98d1125ee1b1a0c2cdab059a37d469880d109aa1fd46f08f47051d024e6d5802d1b2a0adc06182cd1bea34c420988170fe6024c0688c5d008e0612068c4af056e130c6eb9075209a3dac8208d52812734c4209881d0fae093c0168d951b560ed462e89e1012638246a981e508b641ca016c2cd1bea34c412880d11afe0aa40f683b518ba01740ef804d199e0f047028413102e20743eb802d20e23784688895d111d0f060ef804d199e09440688d7f059a37d415481ed076a317402e80c31a62303c146802d13c237842e78d52851b0b346fa86af1169077e12880d11afe0b346fa82a903da0ed462e805d1a6200ec0618c0d07d2333c0ef8e050d96235c26e84e91bae37840c583d3078200b20efc05d059a37d41548d310186104c40b881d0fae00b46f084e9051a077a1f4c25101a235fc1668df5055207b41da8c5d0d5e34c41f48e0508263d1c45786f887d30b346fa82a91a6200ec06186cb0926235c29b84dd1bc2375c1e2c24b07a634421dacd310076030c6d5804709e2403c165908f040a403405e88cf12f238146888d5300ae333c20980c50ea107b60688d7f018636ac1668df503da317402382cb030907b625782cd1bea0aa4142805d098613546eb8de1051a013466781ed051f030c1328760851b123c6fd828d05ee336c667428d859a37d41548d3100760a1444981ed902e3c0c14685511129034636e80d0830b12bc10280bd0e2a01cc6f084bb1bad034636780c3059a37d406882ab1f5a3172068cdab00a61b3c160827f181e0a0493184531a8a333c5e58e0501860b346fa8d3101a2317427883612049034635580d1116a024a068c1e503ce0fd41e28d52818736ac1668df51bda36fc0c282cd1bea36ac6df81b91bda030c62e8d31005e303435782ad01a2365402e854b07d21f543e981a91e8e3c0c1048267051e0e041d883f308b63822068c2cd1bea030c62e82ad0d5e36ac0688dd71b7e06e46988ded03da135c0179075056e354c1048a79185e016c26d833903d3277c82c41b98daa3802068cdbf059a37d46988ded018631746d580d1030b35fc0298bcb0809034602f86d7092a07b426b802f181a1abc15680910faa1f4c7048f471f3a116c133849d10be0e042db83e91b2a0adc1e483f0818737b46d582cd1bea34c402384df1afe1abc27784911bae1b5c6df8e09059614ec22d885d10c221943f68f4709f2209c2ed80c31aa607e483983f51b2a0ec4154900a818700ec127816b00d207a42dc81b9076a0ec406183f507e202c41c08269030a0bc4068821f0206333a2edcded059a37d43c786b31c0914ee1668df50dae011c6d5885f1aa6384469c84ed02a214be6f087191a2112466f682cd092237d2277c0471b560b346fa84af097e13446eb8de100e6056c57544df859a37d46f68dbf08ca1012248d093080b1e3c7024245848a333a1e9c4bd12390bd66bd855a85e7388470042cd9b561cfc704424597d237ea0a1c6e31b560b3c62e82a7028612f485c41439b56092c6fa8143059a36fa0efc95d1bad050e6d5824b1bea0b3c62e82a70062017436082f30286137c2778dd71bda30ac6a982f51a6201440b681df0b6a1ba42ed90bd076221940f28f630fb209140168ccf113e124c448819e83bf36ac1258df5059e317415380310286137c6eb84ef1bda30ac6a982f305ea34c40b6805d181e0f4c3e9802d0122333c0f28ab5113e3f7c0ef84491e590f4e6d5824b1bea0b3c62e814309be375c179895c85eb36ac1258df5059e31741538ded00ba1bd20a1c24b1bea36ac1678c5d054e0bcc3608a290286124466742f38d8212f42698dd71c8237b2167c06d02a20b3c68c424b9b5624a4667804d029e092c62e806d05e612bc57542f380da36ac0a7804d0552) (ReplayFast.packedGroup 6 0x34c439686c503fe236c38386a50eaa0f62000c0011bf6003c0228c5c801f005c6ca82a5059a37d460782ad1b5636fc0078d7e808b00046fd80171b2a00e415282cd1bea00b46e68071008a35fc6d58dbf072e139427a82051bae37844548ccf1c6e01944288d111f3a0ce48368a0700d2354a022c00100f5005e1668df505560aa462e806d1afd00066d582a5007200b46e682cd1bea1ab40008d9505560aa462e8d7f1b7e0e5c0228465040a139427a88a11c0a375c6f08d110a2e1c64032885d199e3d441888ff707860e646984001854a00e40168dcd059a37d400b8d7f055a31741cb84e509ea38046eb80011bc1005e6df802d1b9a0b346fa86ad181e005c70086d50e122ba471d8c5d0096333c23f851d10a2215442b8f9d117222dc1e382f108fa024a00bc2a5005a37346078017001a01dc03f8d111bae36fc0298311199e014423f40539c5e09ec13f838b0d121a2c19b829d05de0efa007c6c906262f4c13e800f001a0e4c1c582a1066e1a4c17783bf053501260168dcd059a37d4356805b0dc21b7c36d8d7f0092278c698403980722b346d54039807231740168dcd059a37d401980571ea22f8c6f08519199e1f1c6fd805d0a221bec3568e010daa1be445987d700b234440298d7f0dc236aa029cf47005a37341668df50d5a099c3b480531c0901761668df5054a0ab45ef8d7e80af00e462e82cd1bea00b46e6885d117636ac02b82a505560ab43798dbf1b2a35fc0498c0f185e390c193830f072638048af872d0e1237ea02dc05d00b6365483a8d528127288c6eb4057915e00b46e682cd1bea1ab40dc86f8807300e46d540539ea23d1c7bc8c1b0a220bc41514039805a37341668df500a636547008057093e333c01c89c51bf61ce4704405780ae375c0298d95005a37341528dab1b7e127c66780c31bda081484787150125030e0298d95059a37d46df82bd1a6236ac70080571bae1b5c0168dcd109e21447ce885f07a2354c68881f91f05024e68880651bc1015e6d580531b2a3dac2da86ef00e209640168dcd059a37d435682b9093e0c948268c2f1a220ec409780571bda01bc6988dbf1042354c03083a081230de48be406f808601bc014816f0bc5015e15c8c2f064e1bbc1928d111ed6241c2e98d311aa605ac0308dbf093e333c062802d1b9a00e42348c0f15d240946bf813b049e1efa029c2cd1bea014c6bf804500ae0a946df84651c0a02446eb8073017a08140d64091805a37340298d7f059a37d402b8dab22d637ec0488ccf08fe21447ce82a5008a36fc7088d530db2217c6f69025211e056c297409180a635fc1668df51b7e11947028dab119e06b202bc0531afe015c03dcdfb00db45ac6d5405780a635fc1668df50db200b46e686ad0df222bc7a8847f199e015c6eb856b053205546d54057805a37341668df50db21f82029c2cd1bea1b640168dcd0552014c45790a680a70b346fa82a9005a373401f8f4711263d445f180530e2e37ea029cdab059a37d415486d9005a3734356873b1c0237844588063199e3364688405190a23e741e88e00809f145c43a9236805b00b40288df5009e3174279807b1b560b3c17a80910e2901460278c5d00a613b402b855b009e31746d5807b005a01440368151016e02460ff8dbe80f7013c62e8abb1b55015e0278c5d1af613840298df4809f00b40278df500ae35fc3988dbe80af00b40278df50d82014402b8ffb1bad015e018802d009e37d48158ded0106130402b82a71b5636546df903f1a9a34443a08d5313be07ac1794057805a013c6fa902b1bda130402f84950062015c6a985b703d6126202bc0571b2a013c6fa8d4d1b7d015e016804f1bea1b0402880571bc213ac46b4057806200b40278df5205637b461586e31aa60f4c68880750285013e0168053009e3dcc702805709d206b202bc04f1bc2015c8448d7e809f013c6ca8053005a121403d8de100ae35fc09e8dbe80af013c6ca80571bae1b5c156803107a6344403b809280f7014c257802d09d214dc29a8ded199e37ec03d8d7f055a2d7c0f281eb0356354a03dc5330a6e014c2748485009e3654041802d00a2024c09e801900f6083c46a819e809f014c06184851b7e00b4048804f1afd024604887d711660aac36c8053095e1d4a061c2ab00a600b47b98e050f1e37b426e84e92112375c6f080c31afd024602e82ab00a612bc041802d030a35fc018860d012207940c584e91bda07ac6a980d1035705b402885370a6623547c8418b9bc2092c4ef41859b7e00b4367804f809e0b046d54093812636aa09ec2b3009d024e0168051181e024c1568dbf1c7635fa049ce0100ae375c36b808300a612bc378802d00a2303c0498ded0a0236fc15b8e3b1afe04f466781851aa607ac42f8fb311b9061612c802d00a205b48a683c905360c9c09587371a2104f60498ded005a14dc068cf730809024e02f805309d237844b0818b0d52091202bc053095e303c26d8de11c021b546d5890d1afe0ab4018875311661f5c02c8d11067230bc15b8dbe80a7014c6df80570126365415b8daa812736fc01690151c0a06b402b8dab0596024c0168c0f040606143de409380ae00b46078dab0596317426b84d51bda3784101813d03561ef202bc02d181e015c62e80d11b2a024c26b84c309aa37b46eb8de11ed6172c2a885390f79))) (q (q (ReplayFast.packedGroup 6 0x1fc12b807b007a024c429869f0d2200dc39492c30b1e006c20387330f5500de01e807b00fe01a401c825b04ae024c4298259006e261c0128095014d00de01e807f0072367c02980391b4a095c6b5807f007a024c09d821f1976009401b82650a36038a029c0690072096c12b809310a6033c07b892100a5029e0ab82d6812b1cf403640258072095c2e6401b80724c0c12d82570126214c034869f0d22006c1f984312586393200dc09304ae00e412c82d701664c0c0348699003609741ef844b0f9200941ed87850c3a12b44ea85bb15420d3c6f540258036009497281da8127017410b803904b2024c2198ef10456248414a931925dd024e034803912424c6412c88f9010a46849778294807b1a4403d807f0d4600f43b780390869023e2c4816680ff00e4259807f123224ec88b89cc80ff24ec03d842700fe033c878880911ca43744e6407f8072095c01383ed0a16045c2d2929f11f1009e01c86910d46009c4d3407b80d225da038c003021901b601c8dac80d300e425940658e7e0432031c4312585016e1e683f080af339c74c851b1d49014607b8655024e2792024c5ff239500fe2bb80f725c100ee7338e39054e321201cc03b04b2095c0288057007205542414039807200ec2c1815f00ae00fc02480390076160c1b386990d22156c8f28744809300ec1b0869f0d221ca201fc04900a200e401d85830d22141c07b865523d6150c01f8fab0ab5012601c91a1004200ec1b080130216018c1ab805b009224ca031c05719a1016e01d836106ae01244bf80df1341012602b80490075015e02880390076160c1b4836106ce0d5c39c873f212a015c0aa8a5f1302016c4c3893b01be271a02dc013004a08c446a825904ae07fc05340578e7e230c0284053933a261c4e382e1084a1c5c7f8914a80a300ec1b3836912ed01260a98e02807300ec1b48367007225da022c42522961c5c875403f84b2095c39c873510721de470e82ab1ca100e601d815104b2095c01c403b807600fc22c8455008a085c7964045807600fc22a8459008a08647964045809200ec1af80130042040c01f874308b60d5434f86990d221a8c60a8118807f00ec1af835500921a7c34c869104b2004c351802100a63054022808500a2040c01f8057126e0d24590405797ba015c2298cbc807f021412c894d12a224ac01f895480a3012401d835f010a014c35186910d3e0d5434c8c15008a0d9412c842d00a2456c02d81110882255202dc6a30d221a7c34c8c1504b2004c00d825713362694498848300c629cc05d405192e60142022c35f06ca0d544b8894b12de0b842128111010a25d41d987ff233e01144974053a1fa00ea01fc0d9050e32e201dc05b0076012412c80130036095c6cb8d81007e25dc24181af0552378c6fb85650e6a346c68c89c71fa6452201fc03b0092004c12d801b00420d441ad899d130e02144de805300ca269c218803f03b226ea032c439084a0b84608836f108a236487689cc80a7261c009802100a624ea031c2591b2e0a1c0d787891341016e02d89d48077016c4ea87430e7e012401d835b12ee190434882590d46095c001876f134e1d9c79e8c3511c6159440389c71de2025201dc6410e861ce402486910d46095c4c380030ede269c3b38f3d11b2238c77c8807235a24ec01d899d00c635f201dd17f05fa271c4ab85070caa00ec2a340638026096c00d802106a2113c4bb89bb04c5016e02d805d8afe194c82b405b80ba016c024806500c624ec48c869100260094351876f134e06740be8d2e80cb24ec0678ae280c724ec12d825700c6036406d8987138e10bc392832280c71a44351876d1999016e02486990d22004c00d86a304ba095c010805b231624ec02e857f00c61854308876d11ae270425684b5085e040c4c380d919d633c42588cec80c7016c8c5805d1276109c78588e3100e11c449d804923c6271a02ec7651399016e09b86910d461dbc3d78e0680b33a3c74f84c71d2d015e4c88cbc80a7040c412405197da3cb2024c8f906ca0d7c47788f10092014447a82610d221a8c12b876f070e38d2028c04911f20d9447782590026006c12b842900a21cfc49f80b70629014647c842900920d94477835511e6118421f88f7050e2592024c8f906be004c0108049020623c41b288ef06aa23cc12c845308ae116c028826111ea0f7447b82871e5a2f5417b8be080a3095c60f8f2c809323e4022c42d042e157201fc431032e07cc8b6403d8862064a01dc5752292141c10c80250d4626cc81d8c6b0b4500e61b8873f090500b61378346802f46143d2400f8c1e19e2002c16b00c21eda000cdbf059a37d40168dcd0002133c62e84c71bc2132c6f684af040a231c6d540019b7e0b3401c802d000a003c27f8de11b56373462e8033000237d401d805b002e22bc4598f510fae2f8c38986b7011e14446fd8ccf0092277a00bc2cd005a00ec6e68001214e37d2007c57b007100166d58001005a37341668df50d5a003c6fd8acd1bc2145c01d83af10e600f401f8ccf1a6235fc18882c3000a34d2007ce01005a37348b58d7f007e000401c82cd1bea1ab436a8e1f0df2144445788ad1ea23d1c7ce88b918360bc45668de110e6333c020815519b229f40838d1100420f440318dd71b2a139437782b9207234cc6f6829f088e1e3c24083271c0a) (ReplayFast.packedGroup 6 0x91632381ea82a711a4237846d0c8e1dac0a941438286022c49382450c7a248a122c08b124e11ac23782450eee262c443889b067509162da9219122e091492581dc848b022c493865908de11ac12585c3036e0912125c46f08da22144248215048b408c4854239824246ba0f3c46f08da0854340414383ce06cc0d48143204625a2118c64110463cf2115c7170a4d079e0f3846b08de19642e1888711361b0a0f3c143011627c20c5c177101d050e0a1808b03ce062c4b6422986d23d5a0f3c6470b6a022c237846d03d618640f38c010cb21a020f3c08b1372022c05093371209062e32c818b13b906be04589d68317079c44c416f850e0eea07fc61b0cfd022e7c5818b123608a407f846b02de084c10a893d12b2462c04589a90ed61dc4619416f82de24544ac416f845206bc4e880ff138617b40b7418b835e2744115893d045203fc4e185ed031508ae1188229035e274407f89c30bda11a4237846b0456256422890230352191c2d7887911064a542e342318ca608a40bb8181245626a2115c229035e050c4e842299f1a273a0f4c46f08d607a20f3c87b030b11a42378184835f3e3411586110bd203fc234846f1386273c48d81e70c8e1d942d6887d11be06bc47d85630316272449e8ef1068a26220d7c22b139e191c2f4846f08d21d942d6887d11be220440481e70c22246c0d789c921322624883893d02fe109c9918228835f08ac4e786470bd211bc23487650b5a21f446f8231035e24f2118d2c3083643720f3c7af0456184448d89cf0bd203fc4e1846908de191c3b285ad10fe2204433880903ce487447d9161127908ae3da910d01fe270c329893d139e180c0d741cf88de11ac0e741f399f6248a0a4d321029107b63d787a50afe481c33b8fd30dd643ba0f5c46908de43b43b58fb083d304ac84e41e788d211ac04484d883bf1ebc3d281db9fc63d4a0ecc48d0916003416c40158ca610cc77780eb046603ec228801483571da405c419d8f5e1eaa0bec37307c245c207fc19d02fa03fc0ec81ab120206bc2f786051206470447441d982fa2c740ce41cf825622142e141c593d642644ca417d835605f4327819d01fe23b4234846f12d21d9486d81af11be17a4302887d121616cc0588177030608441f5895283733ec43d041ab82fa067407f846908da06ac476892d0ca6441c7a19153129e033c4b3864b035b452c38b88e110da149a0d5c19d01fe0344221920111d5067607f846908de23ec2c989cf033a24f481691070bd2262432384250eca3ec486e419d81fe23ec0be8959139e1924234846f0356246c30a80b10eca436c46f887d0b6605dc2d682090bde06b207fc57901fe06720c5c64f08d211bc0c540ff8af206e407f893d08d211bc2f48615139e246c324818a81ff05f42bc81b912b2194c816800f0bd218543f7902313a2273c48d87cf135210c491580ff218106e60be846908de11ac3d987a90eee06e48b2867f0c76194c4a085e90c1e24b44a293250352171c441876510f216b20dcc7a90eee1ecc0be91650cfe19442f4860f038a06a4811896912ce06e43698880838b11bc23581c5037227a44f785c7110a1fa41db41c588de11ac43c8881110620242e383b713d506e6327846908de1d942d6418b8eca062c90e41af8c9e11a423790db0eca3ec20d6c1c513a1050e32e821508de11b42f88a67028506ae88b89ce828722140a1417d82fa067e2c8819d8f5e19fa0c9c7850bc9062e86c880282fb08542f4860f0c2a05f4492892302df1974323816e82fb183c0be887b031619740c9863b033e273c325819d13d1067e10a846f08da299a0cec58522c9064e32e82150255062e2f4846908de27bc0c2c7650c8e16b20bec60f0bd222140be86210286191c4f7417d9196183c0be865d13de27443d4877722a105f644285e9042a050c4f7816f88d211bc236876502a74364446414388de11ac0d985c2827b0c2411c4137826e3b1425b8ed4826f133c2618eb2825f3d344bd412b88da11bc4244119888e428a08bc60121da14f4471862910de1762085c0791e71041e0c780c4808f011c2798e3e82070e043b387711b7901be0a890688027004c03740ff802627ca076c0130fe1027e009809e81d3004c4e540e38026285200ac013002903460098290818b004c3ca40c3802603a205dc01304e902de00982de814f004c1824095802626aa049c013133d0216009899880ff004c076407b8026279a036c013131d01a6009812a80cf004c45340538026258a027c013039d00e6009895e8053004c4ad402780262522012c0130755008600986a4803700a4009c0390036008400983b100ce00e403d806d00360a9434c873304ae1a4438284af0e7a04ec6b580531b3e3694279804f1b35004e01080690026006c15283f4804300e46cc401380da006c152807b0e7a1a64399807f004e095c01c825b1de6004c010808502061a44382805309e615146d28cbb004a0b4c07f8a30810b006c34c8691054a01ec38280b100a501fe01386910d46097412b8431032e0c1a03dc0390036096412b8f9a804f01a40134053803600e412c82571ad6360c1538c48807b08bc20385288037006c99b801b00fe01a401c86910d46014c01e858708621dbc6d48387010a0fcc6cc40538866161a00dc07f007a024c00d80378ca6244200dc03904b6)) (q (ReplayFast.packedGroup 6 0x3e2c06841478fd20c0a068c0a9177e2df40688b0f0cb60bf477c889714722eea068c147002a02a413e8b5b02922b7406890ce84fb3bc456e8bbf08a211cc5c89307177509d61ad931a84e30d6c16d4269a05e46b20a3c0151f16051a131c4250309051e0548bbf16fa2edc3208565028e0974587414781522efc5be814715ba0edc40488e510022e444be810c828f45fc5ad85650c821f0c3368899113a3bec3f38f3d172245b497c80cf01d6051c04992be84bb196c3e882fc84b7065c105400782ea006a002c0070009002e003800a84af001c1444015802a3e2c54d40159f160052124c2e1135d005600a8add222e2eea03dceed21e1005600a8f8d038d00560e3918f038e01ec00a8653042e141c3d787a5234218e43ab8d170b4503f6225819c80f7071c8c781c7002a2edc2bf80a916fa45fc03d8b5a81a31d945dd407b961e1ebc3d5844b03ba2e840d88d651ac6158c1fa8bb106b64a2a00ac24d038e03445be80a901a2194c00a8b5b22fe2edc28389db08a201ec07e8863200e3ddc40a41c784923e2c0e38a9a84a30d344d1424f85c60d3422682191f0249f420c8f3b0eb20f3c3c341c7838e3e2c22887ad08e6182c3bb8aab1721092e21281f284932aa40548bc90c3218143b280a1048b1dc46f5422b8c162aaa09ad26f0269071e7c58bbf01523e2c0e38b0f153608ac5ad865b089e09142b28bb708e63bc45c8921f15b909161a682e3225a043c32d86410cd6225c77c824107f208a2115c4250453196c0f9c185177507ae08791a0838f2c3c0548a9b0c82071c5be41e983a620fa0f3c60b0b89071e088843d0c16472a0e2c6410d3a1dca0d7c6050eca432486d40698aa614a40dd8068832b4be48b680c70125061e3bb8876830b43747a58a388257042c3a240a99f162952004c0c5265d001e00381af038a02a2003c1af0152001c22880088153001c2288f8b035e1eb43bb8473155626a2003c1c7035e196c0038643042611bc23684270c5a212c095880911c6226478584671f16273a004d1b10011022e225877f0f59001e04580070151050e25085070ae21552054cf8b13ad027632a8589042e141c53984870c72047c091859f003501b610b85710a0e29cc31c84870b3e01b201ec0a90946027400d4007800e00f42ff8940827b0c5451d83611ab1001e01e80070013182c0a140078c8200f4234846d030a14440f481eb22da033c00388e103e621b410a8bf90a4225a413888190329001e0f4803d03d6065c21881e722da061428881e5042e001c84483ad081e11ca003c381007a11a400480070d0634b46e581870f8a20743c58dcf229600046d7899304d21e8c09e8d6e83cf00f40f481eb22da033c0cb8381030a14440f284690012001c341875d03ce2fe469681870f8a20740f99099139e264c13484451ade0c4477a41f38c8211a4237846d11b22384445886d0cc214820f5c7710c8211bc23689b5038a3cf43b3881911c6302c4b4865b109507a62ff803c83cf01347e84185838a20640c2865b0bfe25a20c2c81903ca1904237846d0bfe27a40f989b512d2061479e41958abe15940ca80b114b2480c0e081bb018907162fa85ff13dd065648185eb1201061610a912282a7065c082916d018a072404b8208828717fc491407f8d3a19a201ec153007a022c0a189f50c822744222819512d64bec4f781850eca07ac43e89b711be01fc31981c4828706bc0ca8142839f11143d88228828706bc0a181c79f1625620a1c1c7048a050c3d889ce828711ac0a141c788d6071c0a1c1432045071e3d880031351054e045894702a624b40cac65b04a1054e49e803d128a11ac81187b1028747dc2ea85dd1da500f6045846f08d6050c01e89470cb2054c49e81c7125a110c81181a90b86065444283fd1df61e743b392eb1269071e01e893d088a08540a9808b128e19640a1846f08da06540d481b712720f940f4888b0eee23647978f3d1269065601e81530116251c32c81ce82a700f404589470c7a250201ec143049e00f40ca8f8b035e23ec32c815308d211b44e485650cca189444c898910d610cc8c18520835f3e2c0d741ad869a1d220cac1970116092c0ca815308d211bc235846d0cb21a046008bf921222ff20a9c08b0c82192c4f640e5837a071c062403d8286093c0f3803d0c76188431386411e2a054a01ec03d031e06540bb846908de03942d788791106065c04581ad048a26e20d6c197031e06540bb846b13b206a412b8259049103964b482590fdd00f6045846f08d603944f8896913d219640d6822f007a10cc0d489930b863d248a540e58116096c4f6896d04ba03bc072822b13ad0976045846908de45b411789b908661dac4cb85ad1f5e426212dc65908de11ac0d6916d045e10cc12d88850b8606a401e824512a5096e234846f10f63bec2d6876b1362452c4c141ad819e03bc07280f5035a024c52c41ad88d211b44a781ad12cd08ae049932483cf093c0a1865d042a022c234846f08da096c78a916d242218ec067888b10d2079c4cb822b13d9096e32e821504a2054e04589f102a626e212cc1210236006a12bc46f12d214f44a9424f849e050a128c21504a1093e127825912d24c8412b89ce84b3093c67d9321048a26a44a9825788860152127c24f042a1964128c46d08de1904340424f811633ec125c9b913e2) (q (ReplayFast.packedGroup 6 0x3bec3e6914b15e20d8477d82d3085e051c55780f5161a45443b287771f3e1eb43878d5a828f10bc201828d028d0c962be818886472abc8738afe851b09ac1fa426788a2049c133427384fa452c38b862b0a49099e2c188c50f59099654b827d14fd008699b92e50041069e2178146833709f451740bba3022b3a03ad199017500c6218819b045d00860d6802d0f4a2a7c3be80750702378c2bd8e031b5a0a341b58741034e37f41528df700421c2436a86a904e61cac6c088bb1e8e09941338cd1006229f42df8c5e819b3bfc20880cd13c90c4650b82de85eb10f45b841ad80060fcc0d68d98856310847fe4279975e045c5c541ad800600b41b582a50e7e1d0c39c83f305ea06b408482791b6e36e46dd8cbd0d521ad418882b11ad906b6016874305ea3f4c77283f3035a0dac152873f077a101c3d691fd01c61a9c188cdb71b6636ec6308d8485eb12843a1873f0cbe404417a877107e6023474941ad80061d0c2ad8f5903120fcc0d68d851b6636ec195870b0f35051e77d8146861f109c0c2402d8c6600b2137c26f185e41e41e485e6828f44040a3430990e21a3a182c74d0e96156c35e84a109521c12179c2891a49064e617819325bd0b6635e925c859b10540ba8942857b10ac22f40f381e63c920e8c4a1211502460e8809085374b6c1904295901a3be43f48efb112e1932137cf5922ea0a6c8c2907a843344947cb41a39a2e02940d141ad87e6340a027c4d709963222016c04f14a617fc0168a0d035a286c32d89dd231a2262027c26f1ffe09bc0278295035a141c2ba8725059e474c10c42958c8206b415e8565176a2de414a8b0a857b00b40d6826f1bc615ec1fd866d112e3be415e82fd159606945bd42bd955e069458642998bb23d3490e42778f4a09d62e880b884df000c027423d89161b2c11e421b8c5228e210cc0030aea02e42a290370e8906b6038804e834b436c2ff85bc8273190c31e8ada817f414418f40b98a0e15d42aa406f869a3d72027c04f028602fc027802d0aea1c9428392e52342155425484ab1f2604e48e980a51a2e15140d2905104ee0c7c203835b00de1eb41f885d10bba081c05c413994da3e04227834d01c6425c3808a60817f013c0a19285009d01d61f98dc0809f1dc40278e071f7a00b403a80be825b184c14c4075821a013e027812d057a17a403a890e825b00b402780bfa5ca1dc405f80750c260fcc1618dbc80eb15ec635850f0c6a1284772855b0bbe4a1c3be878101c601d402986ff035a04e205fc7710c8202fc16183fb011a19b444c82d91df63c2c56540bfa5ca0b8c7c0844f069a1df43c09097016e014c1378701060902e63b881a107e60bcc6958dbd0c1616a43b38a8c809f197c01686570c8208643f78451249604b43be8781016e175c02780bf121e086c166866d0cd2294c2b086291f7a284405c8a42809f15ec37f85290baa013c24484fa817f492c3c0877d016e4b94284927b1032197c30f83f305e602fc13a43078aca0972182c31f21361b42181caff161a045c53742cd91321fa45298a0d238e28fa10dca0f14b64c1c52041cb8436495a0c9c1cb032509de8289125064503ae171898c805b0b3440c80eb086600b418182bd032e000c23987a5153e103c3bb877d016e09dc1d6875d1fc6157c46842bd8c82286c32d82bd0cd10c0e2f48299121d0af644c8efb05790bde381835b0e910b3607592e5059a0bd63b883f31f7a36f2036c65500d90bce1f98db485db15ec7e942df8cb647ba13cc3f31b6509d613c8db281d710cc07585e904ea206401683fb053315ec250829884eb2e0407540bf8af61d0c39e8275080202fc51d42db8bfe2dea16cc89711323be477d82fd05a73cf457f42cf86b61e9454f877d00a602dc380874681d703ac3b882c3029736f497283f106b636a209bd2e507e503ae1668105032e10cc00184730f4a2a7c20784110efa02dc13b92b5075a033c07586bf1fc61b2c255855f0af6052c09b8cb4859b000c23992e50f4a370454f84110efa0fd4029826b06b63bca161c7670eca2e3a160c765153103ee07d80be857b294c8768a3e85731c9c38f8020856f1d942d842b3a33a1ee423a8eaa85433df42f041178302045a0a5c66d0fd6052a046c5670119033631880cc84db3df42f340fb81f609b418f428983920a82075c0eb05110ab62ff8b0c854f15842fe402d869a0b8c2278f8125ca1df43c0909700a600b405b42a1837e006a14ec4a709f90a667f681c9250d0a5621e8111009104ce099928f15510a4600c84ac851f04cc011428d9bc61cec6d6428981f6006a114c5ff16c5089e0c081ee83bf1ebc2bf90010e9a42547e987030215036e1b7912081a30f3c3ac86ec80d31134114806880f7107c113401581a23e34068918f01a2162c1448add084e02a400a80d116fa1ebc5db83b701b61ffc2bf819d122a1e942258b0f174204441d9807b0ac62ec430a92091776077c46991fd0eca33dc1948ce085130174068403d8e020d4401e91be80ab114402a822988664cc2068c0d125da08a2128c355085a4152114c0d101522efc1288b5b084a08a414491a3176d094605480d1177e0a245db825115ba109c8d1822984522c3a144c56505122d6c13e865b049a2c3a144c5650c821424587865b0cd6226477d8f3d172209fe227847284fb1904513866a81a3) (ReplayFast.packedGroup 6 0x2a017c217086603aa012c02304ca091c32f8021004a071c7c5807102f50096123826500460084017806b176e05ec22880252046434c97d82eb0d9a26ec0bc82ee80d7073c017c13b0046008408e8bb7035a06d4320808b11361f343fd8897110620f42fb865903de07c401787910ef6172499e83bb0ec601aa0d6c02304ca04745ce417b8bee06b208ecb1d0c8200840118265023a022c44d87cd0ff6226477d87e9112e220c41e85f70cb204ec0ee825904e61714558842715de1e743bd817b0ec60eec2e4933d03e201ae371806b09860aac82c427384b21904582804116e60d4c3d88d5c823b2ea430585c5023909c63bd8aaa84b306d40d98b04835b06b4585403180620962132c34f048f008c0108f8b176e08c45c6414788761dec705411d963a2c5a07dc7ff11063c72069c8bd1fb902ee5aa91f915ad02de0da81b3160502a61308cb681171964512408980ce022c3d687490f060b6405b4025886603d401240238112008c054813b00423e2c00a860b0aca19b444c8efb0cb201c48c0833681133e2c0548023004218fc09d818d0bee159432c866711361f343fd88991df6114405d8433049e01c43d68777011249ec1f9813b031a17dc99e86f123022e1c0da827303e22cac0418270811301c409d818d0bee197c03382c30c321dc476e89850af609e40448ca701f62ca205dc0710c7e04ec0c685f70aca196433388991df61fa41db80ba8047008c0548f8b0c7e04ec06985f70aca196433388991df6051c225847304620cda011c0a91f16008409d802301a501be2b285131619008e32f863f0bee159432c866711323bec44b8ef900de008c00182d280df29748e28437021e11cc037834681a7008400a40a981a600847c580a91f1609940698021023a17dc31f86590cd2226477d834f028f18fc0a34227836a06cc50c42238cbe0a3a054c0a90c7e19642fb866911323bec99b830081534cdc05441478656452c2e28af0823b2c3c5ad865b1459034e31f802106ca034c3198147023a005452486590bee19a444b8883036a1dec78e8a52823b10bc01080f5023a009681187ef0d9a0094117411d8042091c31f8227023a1964188835f0cd206d444b88830d41051e1b280d30c6618fc0108147002a283432c85f7070a225c44c87e910f6088a191c4931155051e0388021225e051a08ec34b089e1a14171842f225a444408e8bf5005247441c641478c7e0d8411386590bee0d5433481471131095e1fa8d48844f18fc5d081e7161d05e6959924a81a70d9431f80211f16034c0bc86590bee19a444d87fb04ae292451f81b5044e294a12bc257225e0d22188cb7100822c0a0bcc0d3015205e412bc0f50866408c366831082f32e8431f865f161e22fc2e240d38c7e095c19c80d30cb217dc1a5866911321fa40bc85c511460c8a12bc015141a2a9451f40d381a60ce20bccb87081a2b4a069c63f0cb217dc334889b0f9a1fec44c8efb0fd2225c41e80bb06762e1c5b481b523921e443bd8c3121e21d7c0f8802f02f21d8c1dd871101a6095a1b2c34f04c9088e1118a5286bf2c340208b7a86ab2b2c0208aae869f112c239426580423e2c13285f70cbe0b0c30c8244869318fc1a3c6590bee19a444c8efb05a601041188b6884cb02a45c88265266e2c3a132c60b0c7e01fe32d807e8447084c2cd822302fe099219fcefb05863c2a19dc40d01750ce656e8d9117210c161748304866f18945a54273836a021a132c5150b5d026e091809a808310f452e402180820cdc54b8021049a0cdc020860b16160cec0d6c6410b8a2e72043c08703e10106010824d04e6010419b8a6e8167165405981668137026c0b240418042196c13992ed008200b40d682648653159413e4273808200b41948339066e15941398af086730ca4020802125da286a194c041005a0ce42b2833700424bf4194433980820084976863f25fa079c5244305888e3f0a15fc35702520c12020c04100420d5c6cc404180820cdc01083f306ae000c15f404180420d5c094858302ca058c19c919b2332010405e433ba5fa0082182c58322e50afe0948583060a0cfc15f874c860b04a42c18304867304a41924337a5da0082145d1f901be0a2a139c0dd0c7e09ca188cfdd045d00867c58020851b182c14643038afa155a17ac7231dbd026604c8164851b17fc54340098022002212dc3eb04b5099e2179132833717ac50e418d805a00520c4c4e11fe501d60f28774804301d40cd802116162a5c5d686090c8217149728b9c8043066c01080750c8215845848561152a182c2e292e51735032e3b28ada80eb066c0c684a10042157c972828d05da062463580cb1702043c32080210abe099c5858565143601d4181428d83361904010855f150a29bc21e8189021e2e048e541ad952e1594500418d831a1904010819b0abe4b940c4810f170206b4133c5c505ea472a0d6caaf222e2c320cdd2e504ce06b4086418d80422a5c532856514022a142af85a7101a099c537865b087a06341204021804219040cd8a8515f2196c33588971df23e3c9728b7083371904010828d005a239c32d825d03362942146d2e50c820a34188810f0652160c1b08e8522261ae2194c65b0c8219ac44b8ef90652226477d82651f1e0cae8a58b4e86532a5c7c78b9c851b19040108a6f1616182c33688991136))))) (q (q (q (ReplayFast.packedGroup 6 0x1241118247155e2c2c58682ad0497436c46f887d0eca109c31f81a5030a15cc871424782a648448b68613161a2bc40678b090ac211ec2914223805a1c3450d41f3884e0a520aec1f302ba012421e8bbb0f8618f40f591ca84330b848ae403f8caa00fc07b821883e701240ae843d2342050c087864107f6472a0aec07102b9023e2c780f906c2023c0e1415d82ba2c3a0edc0030f4a09dc0ed8ee282bb057455784270c822c341568765034a436c0c2855f11be238c314887d100e16b400187a5153e43c423c877d0072386a0aeccfb14de182c111403b886200ea08ac0f9063d038656e842703e503360128a9a812b092c5ad408781f20c0a024c07100c22bdc32d80491592109c08a404980c219040388af7012a091c0668087085603845b3843b06ba03d4013815d16da043c024424780c22da2066c061048e2d1204ac061146a09d45a2818d019a2b24321853f11323bec04a40cd80c23bc45b680cd16d509d6030824780e22bdc32d84250229023e058808e81cb0dcc218819722da039406a40ed8f620b42030cf8b05b601c40438af90cb6190433488991df6091c0cb80ed16f64844993818d146e03345bc400b80c2002c11240879f162da47c58086848f2b2c86d8b7a81db2be432d80ec810f0a34043822380061e9411182751bdd03b65bd88fd0309025686d8b6c810f2a140118b7880e33e2c043807116d1021e99b80950c6601c404a808700aa063456786430a7e0cfc44c4095812a01c47c58a3e812b01c404a8f8b16962b3c16190ce812b021c0388f8b169645fc0a48b8c810f01c404a80ed010e27f4505818d0cb20a64522408780e20b047c5809500e203b40c685f7004a2b3c1c29023113606a43fd80871656408c392857505ee4992076c2c11de2091a04ac071058203b403884511f162d2c567860b012a2e3a160cf8b151503b60388f8b1ffa03b400a8659056f06145c7425f8fde11449288eeb249508e686d8b9e838317fc56d412786562e72066c5650a25025621192e70d610026093920114b2101c0dd81c1018a00240668094838703e439291f31225057e224837323660f840e18e2704720b0208ac18516d903b601081430caa26ca056c5f5002902762c780f90e4a281448940658b1e4cd2003c0a303fe001a015c3690055017e2108efb05f5016e2bb9129051e057a01dc655013900ae5c9836716720d5c015858f06ce0d8401d8b5d16fe2c4413082e1042a10f402d82ef00ca1cfc198876725ca045402f844b0f5a0f2c3b8825e80cb44c415b405b883a1c3c39c87210e36458c07692dc8077163c1b38361204602b4925803b00ca3da4177805b06290cc639f83570056163c1b383f1066205448d042b78056163c1b3836105de0fc471c425f98d2393c1558e1880bf0d9c1ab8315185e04ec71c8e3118c635cc1998e2d0e72310402f814f19aa0adc2b44057809e015a03bc0770ab5056620490b6821b004400681e2815b05443f7403b8e720432015c369005605540ac836106ce0d5c7fb825f16720cc439f80ad00750cc6056831484bf0d9c1f8844b06720d9c1f8844b06c20d5c59c802b1fee05541b890790f59013e12f804f0115097e26284d109a6323202ccc9f020212fc649405786f63272015c33106c20d9c12f802b0e821cfc8628b39172638e402b826116c100ae2c1825f06ce0d84198813b16722e4c19d8fc7219609ec01592f11d463a5c02c856f1d1d0cee5dc833b16b902b661780ad0ab50cce1998d728677098415b8cd484bf0cdc225825f06731cfc3d5425f8b060cdc225835706ce0d8419887ad07960fdc59c8b9306760ce412f8bb916ba2dfc1708044867702c404b81511886156a19ccbb9067209845ae43399ae6319c28d8cd319ba0aac61d433786ce0fc2198c36706620fc42258908866738c42b68e2c86631ce43b892f11d4d0cbe078924e862323fc1ea42d383ca0b4a14ec0970b2a184c14e420b8416081c0588616860702c48ea40e186ba1f8a002c00501c1035610380af01a90c061ab833285df3f1c98941159a6a0452145c2e108460a2a175c10f059d0b961b19134813b027411b42d983621aea169c5fb026509ce09489ac813b03dc2838577013a2302135c273014609aa167c5311f0a1292098c0b102610b0608d80af03e2081a15bcd730a3638ca124c3e104910a3e091801a850704a413cc57d0b5509ce9008a59082206ec0e08093005244a2135ca59024e06ec0e0802902b909963bd81b70a6222240b7425985ce0e3a12ac87d05062ef2129c097003509261b9832e813715f404d41f18322066400d40f386b209ac1f680f283df0b9489441df8c260c0a0e3cb5d01be2b7a0dac25304aa2112007c579001d06b62cd82b682f71e9484a8fd30e9a048c7bf40b386ce02ca007c811001d0266091809881d73e2c075417982161562075c0eb231e03ac0bc81c7035a1ebc0da835b02f506d60ce844b152228045428111036a29da0d6c1ad038f245453741b587ea0cc20d6c7af06c2165c0ce87a50e96112c391871d1522038c54c87c1153505ee16781de82f303ac8c780eb02f22a5c54287af14fe280421282e1049220b4086819d14de112c08883b3152105e60758a97006e05ae53f8a650e2e037c1608afc823b098453b40eb9f162a72045ceb71dae133464f406b85ba0aec540400b82d6) (ReplayFast.packedGroup 6 0x225c4418ef900b6023432a8217002a196404f9061234202e42cc810f092a090421b87ad0eee1f0c2e0409f8012038202dc08d007f4b0c205880f031e4c8407b85772252016c04f803e811b02a40048095011a036432d80950562190c13a82c32212226433490cf044d0236054808d02e2196c0948643021e0254158810905864c1c5bd879d087a4a62084c65b171e01240f98a9281b32bfc9838b0c815701248e38b7a8153002404a8acf15822abc32d80a9141a0ca456c80ab0ace2b5c0a181c08157023400480a9155e196c5068ac106522b6405c80790aea04e4087809505be066c12e843b15962b4c2738c4281530024557865b011a043c0948acb087a090477c889714722b6a046c009012a058c0898643234202345788a2f16ae2d2c32d8565024d02360048163022646840848095034a196c0e980d9235232b4046856503ea2e3405a80ab166609ec05441d3861629420d2c30b1615044e0048163141a2b04557865b23420ca456c4005822600120b1c163034a2b6c5ac81d306162ed20e9c5f51776074c5398bae83a712bc1fd41a58bfe058e0b8865b0272025433488990fd2069456d8b59135a058a0d2c1710cb604e433488991df61fa404a91a1034a0cd456c4171801202540b841a582c606920cdcac103362b3a0d2d1c71695058e8fc8163176a060c5c6419b8a822ada0b8caaf15fe04be0d58b0c824f04bc33540ada34601c2004c1a510323c240a4819b0012005432c812702e23e2c8c088e310de190405686650aca294a0b8c171174d066e81181a908a2206400480150f5a1ddc8ff88871136066a004c009034b025499b81a5049a01c40e981db23822b6c5ac92152359076e99b824d038201c20e9ca4514a647040e0c231002906960d2824d00e206ae8e387e9113217fc10d81aa834b06948e08451012a2b3c0e0876921da1eb446f8777119906961268071266e005423b819a82e317d4138414d86de13da093c24d00e103067a4853081773e841a24095870209fc011865900e2025413192f5018902561c0827f004619042fa814d012a0e0413f8061087a03040118659018a472c3348171021e22640db8efb024e196405d4127832e203c072812681770cd48d080ba829b0e0413f80230b6a1904056838104fe018401180950cb20c3413a4095870209fc01185f5012a0e04062864104fe018421e80c1004619642da865f239619a40b8810f113206a40db887b03d205dc0cb814d0cbe0e0401185b507d610a441f869705ca1f7c6178097041e185c2be855a829b06b456a40958702190413f8023012a16d40564095870203141f5827f00c210f406080230cb216d432f91cb061a05c408780950352065c78a8cfb0936096c53e814d0c2e02d42728637211503061c0827f0046196403881db04c60e0413f80230b6a01c40ed822d241622643f486431df6082c16a8177034a031432f842907d607a40608373087e1eec17281d310e24abc1eb40c18cbe0e04062827f004616d40d2807103b608b490588990fd2190c77d820b05aa05dc0f4810d0f620302105d0db15e9076e1c0827f004617d40ed838104fe018421e81a50c86008c2da80c50cbe482c0b88899035206dc3f48efb05aa05dc0f4834f0471076e1c0827f00c210f4321821f004616d40ed827702e222640db8efb069e09ba0f4c3eb0415069610f838104fe008c32c85b500e207a411681a5084646ac0c28a1e834b0e0413f80230b6a01c411681a483d3190c1c0827f004619642da8061018a10f4125837307c20a5413480ad241605c444c81a90fd20b540bb8275085207a2134c269092d0a56321821f0b6a076c13b830d11324634519424b887a190c2da824b015a482c0b88899036e3bec86d8a4a851b17d4005424b8c8608a62fa830c843b0fb42188373094608743fc92170035053610882070bd20532072c3e101c9076e2fa82288017196c3348899042a109c0c286750015069657a8aad084e06140d28765049619642af8af303b6005213bd20b03362b12137cb5121b62afa131cb0d04c62bc2129cb0d21b62aba10ec21d0609091e2ff8bb4844f17fc5ac42259cb631f41558e8a818b0e0413f80c48447089c501406b85ba01ac15d87970f95077e25e8ece82c7108c321822482bb06dc53a40c59f1603120a3d1a7036e3be444b90e90a7e188c3318146818b0124062807114de008c21e86410bea05c40db834f15210316011804900e2031401280e1161a196414c8ef1155d038657884250cb2061458640c58c820102011cf8b0045030e0b28163012e030a04ac095142502ee561826315c102561318a088073141c2ba80b923a612a401c91ea8103028c1294023800602040388b0f02ba008c32d80e1002a484404a402380462a6a040c00302ba2eda005c4270cb6472c0b886691e9a002a001c15d0092088c04086410cb600840628003017617fc56d830b16b102ee32d830704ea10f48e581710cd2043c0d4889903be1fa477d80bb2296158456081a516b103165da830f15b1000e001818c810319040108247060e0204908818c8103065c21e865b020a09d478a815322da18bc2f480c52396025c0e4810f040e0fb4137808084eb28bc1318a52848f190432d8bb50bfe0614186842514a248445ab400386c2160c00187a5153e1d2c3be8052844701c40ae8b0b0042)) (q (ReplayFast.packedGroup 6 0xcb40d48285000a195411981590eee02ea005c5ef0c8e166c1708767084220bc43d805f263a299c78f85ad0e1e0e0c28284790a920be2004c003177a000c2198ef117720014119822f0c62000c2f7864723a643b42bd88df176621f404f400582ee166c2f7853c8007002c0048095018a10bc001802d000a093c0384005801209fc00480231f16025406280031de204e40058049031a14fc44b88991df23bec00282fd04a5001600480951f16031400180231de214441788a1b000a2832011c6410046002c0248009012a3e2c0628003031a17d4012830d00de2c2a012ca1b028e2922011c34f0013002c7c5800900e200940118a8a804b002c004803500e1002600480390006002c7c58aff15162e44320860b00163e2c2e292e5170d0026020800900163e2c57f8a8b0c8200945c892fd03ce2e1a012c025036617dc0f580c88083002c024800900163e2c57f8a8b00a2196c77c88970bb22e3a017c21708660104017400980c200241a68f5d021e063432c800b1f16190457f85f523960fe415b406180160124004818d00163e2c51f864104522bfa028c00b1f1628fc17e8afe806b14240044023a3460092005c00b04561ddc925800b038a045c010cf8b1619002e005803500423bc40114035806a3e2c532930715310106227806101a23e0201ac00300430234005d18111b208c40058021004610840048f8b14fe2a6c13980231f1600d40288a6e806b0854972808480434604004800b0462005401088d9006a10841c08f8b0cbe29fc8d1806d25ca02145c0861f07e6309201ac0091f1629bc32d84211f16061454c400b80123e2c532800b1f1601040048093227e2802005c00b266e002c00483811f1607040eb83f30205002e0048f8b00163e2c0048a65070200d41f9808900ca024a042ca85010a2a42032c06506ce3662032c38100ca04746b640898012084c044913f012500d67c58009015600d49728a9a81574b940e04093801229fa046c02d038102264fb89fb13f227fc2109181087a0532042c2e121ad01fe1f28c2080c30d3479d405b86ae160c18081290ab609e47b5404184e6008a01cc0390462016c2fb86590c8219a444c8efb0212008c2c7806114ba01041fc80490f3a1e7c1ab870f0e961ec416140619f162bfa02dc023046202b201ccf8b006b000c06282311515008e7c58003004a031454582310199002e0b58a96800b109c32d8213112e226477c87e901562bbc878843d006a06d411f80050481000e004800300160d2c141401d803e05a2005c00301620074004800b009200e421e802306ba09e4087805a8047002c0248039087a007432181e500c20a3401140618072002c32d801d084e0ada02dc65b0c86090416f880d0abe1fa489e816680730024319800b0012038400e864315fe008c29f88991df60182005c00b0006016c21e800906c2000c2be801d0cb602c43218039100101ee03382590e921bfc042405b8afa002400e80b10c86016c1ae8167019e485403d405b803a06ac5bd403991b2238c77c8807048219c403d400b801218cc99b812f0039000e004912f001218cc01c801d00b6079403f800b0b6a000c5c5407f803a016c004863300fd002e024843d0c86002c2fa8023172901fe0d58bae80730024319805b161220640b9803880b7002489780090c66016a030c0090702038400e821f04a5016e303801d0c8600240f283610072022402d838100460184046801d0be6226c3e688990c0e00240d383ed16062b9c3bd925280b70224303801d0c86079403f805b00922e1c21c800a80b7190c32d805a80ff181c01c801d00122bfc40088e3013a21bc1cf807e8113112c23986070072007406c8607003a190c0f2865b0cd222643f48089011a0122044c44b00120d8400e864300f6033c2c18088807300241b0801d01c21fbc8118121023606ec04980290146059c2af80390cd900760048361003a023e01390ba803b00241b0808f0b2a02c40b386410c6603c4073813d0286058c1358279021e2abc5658add087a0072047c0090c66023c56c8ad70012160c1b085611b3d05a61f681f104cd058e2c1836105c604a48c88169088e45ca0afc107051d050e2cf82f2827b0c0c04d8028819b008406641278c8e06b2092c439043102762c781c2809f17a40274065813a0192072d21101c9044e092815e821b01245b7410983ca0312011c381004501861c08060820f039c0f7402583ca0092009d05d0025034620a80d081df0a9409e40e1868201c2004cf8b0011031e0868206815302c4309859504f2059c06380ef05120824083829d094e124c37f8500811b10f4005405b8cd200e679988988013025401c8b4b16b20024578865b0842061201cc08d0072002402d82ad0cb6091c2ff832914a5023602d85e9001202543e183fb055a02a4058865b0ee20b0c703871704fa37e42af8733261101fe3208b0b00fe2e3202dc009012a19040548771058637ac046861300b6196c515405b80b62c22046c0a90c8200240468a2a815300e4004809516162e345da865b083a061202dd14b11c221b4471886f0e2e016c2b086250cb62c3204fc769263d023632c865b161d016e2b0863f08f60a9c315851e8073016c0468655042e002401c809f00b60b1400a409f80b6023432a82170012027c01cd06125ca167491d8038813f) (ReplayFast.packedGroup 6 0xcc6244027816202bc04b810700a6009c005805f014e10bc00980a3137e0ea479a85830c2e21c425687050b76013a005c013020e0154098805d01020414015800a80bb041c0098055040e0d842c18165024607c4028405586c2041c14480a301e243ea029c01306ba0af2009cf8b02c60d84047801300be0f8413583ed0112014c03880ab019202b421c81b70cba1dec0b788431026090c087827880a7014c0b1858306c2023c009805f07da0f84965803f00aa03c402e815f0592042c2aa8635200a07f411e837f009d0176029839080ab0e74029c1630b060d84047801300be0fb41f092cb020e02c404b80a30102416c0fc89bf02ea18d42aa8f01095a3fac438808924fe00be03882870191004e00981c903f206fc014839c80270d84009803f0b06059c0b280f101ea04a4091802f17ea04142cf80550bd2080c8be80910ee2038432b81cb04da14347eb805d0e92014c16392d480bb1ddc07a872306321d6c1f182d722ce01d202ac0130b060594091802f17ea059c07a803f0412167c10186570541014e2cf917d059a102418e4013820e02c404b80a3015e020482d8205020a167c8be82cd0bc200ac204837d09520154029829b0e91002e083808101460a242cf80af012e004c8be82cd08120df400580868027041c01f80270cae017404b80af002601ac3a486bf010f03846de406b8e4601aa02ec1070102167c051828900aa08042f0854d039501560ab859f0146025c8be82cd08120154190403f820e021c02e8097014602bc04080f90d1a1a6c1be803f051245f40718012807f041c02e808101f216841b080f3012e0df4003803f057a017a07cc08706c2044402e80a3010e03e4344811511ae0d0a08ac05d014602bc07986890502025c1b080f9007e15dc28381070c5e045402f842b06361054208845d000f07e400341158952155202ec36100b904462bb82b901f204442a2408786c2021a079c36101f215dc0b3857720ee041c07c836122b2048c0588081020a12b434a8577022a03cc05189bf085e141c0c485430c5e40147088aa2822b041c0cc81910102057c0b04111a0a20452086c5830e95000e0018ae48057000c01540eb800603aa084c003038d040e001868681cf000c99940e180064bc206ec0031ea903660018a5681a3000c5e440cd80062e92064c003174503160018b1a816b000c55340ad80062efa055c003162102860018a9c813f000c5dc409580062a3a049c003155102360018a688117000c5ae408980062ce2042c003158d01fe0018ade80ef000c568407580062af2039c003168101c60018b7e80df000c5c1406d80ea34aa035c71d01c501a62038d5a80cb01cc256406186b610bc1f6930503f6213437e837700a5017e0018adf177e000c5c9880104aa237a02ec0f9103d0156057815725a500be1b0802902cd0026017805500121cfc02b400980a20024002801525ca0fc4165805780064bc498a400980064c44004804f00064bc43b88c5b1be636a426a87431bbd002600192f10ee2381c0288005002a002430981f903fe02d41f892fd0f0a064c8bc8159046500260018051000a0054978861300ae1dc41f882a5001201747c085dd0af6140202ec005002a20640964009800a0054309800903ca12bc6a88c5b1be601747e38d7d0d5e23743eb88b30df21b546ff405d9056140a02bc00325e21dc4002801500a200241f392fd06d636a202ac00326210146001877125e236f2027c0031765012e02b804f0096022c2648ebc8097135414b404980062d749948b92807b3d6403b8f66806b1d943b38b2e801318cc004802f8ca600148fd801480171dbc3918ce28013001400a80030ee24bc40a54005800a0934001800b23160284005918b005e0014004821d049100261c080090069002e002918f0016001412880248017002c12880048017000c002803d1746002c5ae804924762ee2024c0030ece426446c883d14e231b2005c069001500f6001876714ae00140178b5d007a2ce413080490ee235f2024c00316ba457c8658ff700921e9c5dc40498e2e037467a403d889e0d4414983e70232083419e878305d200f420b402f800a16d4017400b80062e8c3fb8b10800b002c7c68005001601248c58b688093002c7c6800b122a012c00580050092462c57f8b8702220b3c5c7404b81fa002a024c00b2316001451f40398bde3ebc093400b80060014005810d008228f2005cf8b0006002c784927b08a21fbc81185b5042e00e42188cfb22da06548048fd904be1eb40fb804b026a21c437286eb1506088491e836b028a01ac3f28b408073000c0058005148e01545a6917f02922e5a005c003000a002c01c92f5173100e600180388083000c0504039804a028401ac00314c500b60018bbc804b000c5c9402380062e62005c0050012002c00280230f6201fa011c00316ba295c5c982e10eca2012005c0050012000c225800b0c662e4a005c433032e0dcc1f092b08013002400180a114421f04526400980062e243e08b00800b001448a800300122e14323876b000a3c245ba80550ef617bc05d8b488013000c0028f0920463e2c5d181a908720dbc3bd83b9107a232400191431779001602e8f8b00062c440048bbd0006295c3b38b7f16ba0b847f78bb90caa10f4088865d042a191c2f782cf1746002c40688370486))) (q (q (ReplayFast.packedGroup 6 0x166c03b8765037101ae3278369166e2eec3b28111017d008601586110c2a17a499b802100d60fb499b836906c22c3c5578ae71606015432781110ef61d943c990cd0f4101ae99b802106d20d845578b0b15e2435457f4061805601141b48061066d016688d802a809702f43de804a808b03ac035804502b605442ad802b01623fac07d4045a66e03ac015806b00b218540638597008a01cc3d780c4818f12343de80c6818b00ac2cb83610cfa1d1484a80d721dd011601580eb00b21854035873f018a042c02240c580561cfc051407d80fa3ac40908c8e80fb04b4062405980d600ac0759337041e02f40b681e300fa165c87a873f00b101ae075802b0c22165c87a873f00d602f4025800f0f7901ae015861100d62f6206ac12318a1030e0278c508107373c6f181191bb1015e84d8d5702cd011e6ab80470ce6020c02b4097886246943de8f18810300b403b809e803f007c06d8080803f007c040d2e500bd007e00f808102fa016a00fc0810056025c005801e812f020404f800b01ce022a040c07f0142445c016407f9f1601fa00fc577012e020400f811f018502060f880d5037a03a4040816681ab0f841b9820701aa02bc203831080071dc400181a11a850346651811b1d99033e2288f8b033a0282036c1a100d9018e5da8b3300c62b62002c0050029013e6ee804f1b89031664c81191941015e6e480571bc900fe06f803e80c704440d740458b0242548794033a556156c2729206806300c40628463161900c657a80c5006e2acc17880f10b162c52015c02b019e018c079836106d20d9c1ab809f01160224038864701661c5c8a582e111b223840228835110620c406880e5006203ac055843d0eca1814019811105521654196810f064a156c05684950b3606cc08940cf824e04ac170832706d2018c015836106ce109404f80c901121c5c8a588d911c220d4418812501a20bfc0878431019e160c84a823482570da41ab8070822719742e1406381e60da408980a102562024031921d00fd04ae079836106d202cc88e411386d20d5c0898070807300e486e411380560d841b480f3024e04ac064811307c202ac1b982e10166437446c91a10896043c11d412b824e0d841b480b30b1e0d9c079808921ba236441a8125021e410a093c36106d2022a05fc0bf04110456139807080c7018c01540f386d200b2073c0b322961c5c470883101a301c4066914e80ab109c2128054807f05fc01f4031889214a477f81cd029e00c2065c5b50c36032c3d7807e819701fc06885e90c222b6c56e80770c8a166c065870f200215fc7e9812b2129032e56d80cb259216b2068d13900fd020e04181290262376a041cdc7022a371202bc0f31bb9011e6f78dcf026237da020c54f0af20742003c00707ca022400392e5005e001c1f0820502221dc40708ee11e02011c7688ec10232160c76e402f825e049c06840079f16010406c800b0082036415f804101b202c409a81f9010603240458071005e02cc1708111055e20a441a8125204602ac0878439042a21141b685830f1a15642878006808301041f5805708b6039a020c04107e104d67c58088809f133c02741318996013a097c603009d04b6264804e8253131c02741278bf2013a091c4c3009d048625e804e823b12ec027411b896e013a08cc4b1009d045e26a804e822b134402741118dee013a047c367011d01ee2bd807a80bb426c02e40179ffe005a084c13b0011041e1b088528203160c0bd40fb8f5e1e92021c653200e010c46a40f3898a013a046cbc7011a3c3c65740bd8422078407540198022006405e404b8096140c0274097812e216a078c30b15e902360a0813f187901662808059009d01ce27f8073009d01de23d804f9f1601dc02780f11529013e7c5808d149e03cc5d8804f0c22446a079cf8b009e03f4079408d9f1604ec04640f381e63e2c07d8b090f822eba07dcf8b122a013a07cc0fb17a102561b0832e811b0254027407780ee023404accb50339023601b80779f16013a011c1b12599000e001808d012a060c05a40038006008c03b40f39f162e6a078cad7222e2eba06dc04101b33e2c06c40cd8212027a059c425011502a6055802500fe4ce4016408f816603dc05440878bd2054a042c0410135001e04b800680b301640438085011e325205fc5e90065029e3739196814715fc7e99000804705fc01140999f16026204dc02500fe032406d802c81334cdc06c81d7019220640508041004a1f7401640919d3a3a5428d8ce4811f021c25d8ca4802f44c400b408780b2021426884b9192d021626a84d303bd016602c810109ae1304764407380e60acc3dc87fc80eb407c8f04073856601cc26484b1192d01ce64684bd1d5d01be318867c80d718c433c4061a316018c075405d97ce02fa02ac0851f1a2b02029c615033d00fe211883305fd00ce8648798805317bc05a40278c320b4c00ec0e10489004e21882368017014c0058361011e017c1b080270026160c0308165013200740af40138b0600cc2178361004e002c0298013007e041c0b281670252048c078802903e226fc10383a5037a3db49658055011239c451d8e6f09623ce42648c7680ab01bc0398f61019900ce2178361004e004c01f8107027612bc2be809b027a0c0c0f8801106ea0ea41d28fd1063239c47378e7703aa) (ReplayFast.packedGroup 6 0x26002803f0216001400f80088027001400f820500420094009908d00ca3c041844013804200a40258082800f007c00340118086048408b8dd4801b006c00983ff224a0144008800d00e901566e880d51bb9014e2838179017101462968be680134254004404d862e1d12021cc55023a313a009c0130086013446b868d0d120a442d1404f81d600940ec404b89e2355a024c025000a011e00f801c8007014c00140338066000a022c0fb0005010e83280028083028c001403d9036000a01dc06f000500e607e8002806f03fc001403183da000a017c915000500b68c780028057244400140298cde000a013c58b0005009630880028047183c00140218c2a000a00fc7af0005007633f8002803719440014013a386000a007c00f0005002e3b881dd1f7a088c6b040098cfa000a003c061005500162bf857b000d000e0138009000600547c5800b000a007c06d80a90191002e00480030026186400540078012185c00380030017036c00e4007801200ba001cf8b001202b401680270156002c05985830006006c00380a10042032422581870f59008600480ad005a009c3e080aa80373e2c03f801f21b60304064400781ca3c5406482eb2129000e00c80030036001c3b880e11cf1006e0058003039e02cc004802701c21dc430c8013003602ac01680ad004a06cc0c08d6701a6350a00dc093016a03ac0c580388007002400d80210f620fbc0014021803e026a001c0e10c32004c001401b8012006c076805e80373e2c00f83f0800f006c070800b00121dc400385830032059c07b802107ce1c0c00c816700b61d2406b907f007a0b5a00dc00b001200640e7805b0061001e05880af000d002e319800a80270b4c01481328017002c0048619004e004c0ee8103117e353a009c00b0012186422580190b063e2c00f807b1de2019c3d588bf01ea017445580dc801300dc0048f8b003601fc06d80190862009c055802d0c8e1d9402080a1007603d417a80130c3e008c405870f064201a417380e30f59004e00480db003200ec00d807f01ea0bd47c5802d006e010405086050eca191c01380ab008615ec011880b0e1e025418f8045002649241d18e9a808b0c8c04f40438032002400d807f01ea0bd47c5802d0eca027402e80811d823a341cd8f53020e10443d6403b9f1600b4004801b00fe00dc03880410142181401380ab087a1d9410a80db0166022c17080450086011c46c884506da00ec04b809f01021c5c76082a31d7d011e86e802c808702cc02180da808b3e2c0598009003601fc01b8041014200b401380ab01b6187c021c023210a2032011c071087a4b9419280230191010606d801902a645b467d86130102426c6cd403780123e2c00d807f01b644bc7c080b30eee00b404586470eca21dc05d80870141006e7c58027043e109c00f80370156006c16c80c8803700dc7c580090142006c10f801f0191006e10f80db0b06466400581050032007c04590db11b2238c41a880721e2033413991a101720454087811f1eb2049400d932b011100de7c5802c80133e2c9728025084200dc050805107e2026c004808f00321dc4070802d01920dbc020838902ee203c0409195213639fa020c421107500de070877103ca04dc6de40278082075c99b80db006e009c06740419f164cdc01b80cf01b602641f9861905a603848934037a66e036c06c8f8b0212007c0424031811200940248d6b218a432c69a90c3044a1dac016402b81a23aea010c01902ca015c02a8079014e12b200cc037006200641b48add00620d8400c836916b62eec01088471012239421190dc803300ac00c8fd50082011400c802b0b2e4c24250873f05da010a020c045003200ac0a88040808b00640158597008a013c33c873f008d011600c802b0b2e19fc1b3802b0b2e006401081e506d21cfc02c804a8087006433d802a803300ac2c08045003100fe061803f189a04a462a403f822e00fa00cc02103ca00641b4836700b10066015860f004200646c38d57056a1ef4246848b17ce426c00686890d96010c048806318fe2a24091806a80c7045c61e851b1905010e010836706ae0a7c0778b43165a06043b48d3e803300ac307802106d201cc1b380430032018a021c02b0c1e010a039c02b0c1e01cc021cc4b008636ca039c1551b6636bc28c8cbc80d7174c7484043825a36ba00cc02103ca00ac0aa80190085016697283f4809f247c015403f9b9204b40274037806e00aa018c059008a17a4018835700420da41b0802b006e06cc32e806b087a481440687e90f5e1e943bb8e25007d01ae5658b4716f6108c07c87af24e500fe56d8b5923f22ed2018d33706d20d84578835715f20b8401585970f5e00dc557802b266e0da41b08af1004219f44e9863b161600c438b803e80430084022c5070056163433787392386053c2ac4021808a0082030c061023204846484061993604b4759405580fa3b2c650811b1d71011607e802a80430184075804500b200ac3088021266e0da41b0836706ae015438b8bb716162e745da8b3304ca2de202acb5b16b22d3c5788b1f04ca2d1a010c203040a00ac30881fd0c2a17a41b4802100aa2b740658ad880ab0d8402a836706d2193c0358073173a2ed42988765253a2212039c3690c9e0d8403b807316b101de1b4864f00e60a2c1ab8b7a80e7)) (q (ReplayFast.packedGroup 3 0x7743b8806d006a00446b04007805e001a004d26d0035001e0098039000e008c02292b30012007c006801925160d6c00dc0270e5100660038023008a002400f87ab080e103c01c8f8b001a00b42bd800307ea00ec02085591ea6138c05283a717a61d32009c01f000e0064080802a802329ec0ae8a6a801b007c006801902190036017801f001a44c4001800f03ba1c0c0088f8b04ad004600f857b007a3e2c00a801f2262000c05b802701d5003600f9222800f15ec0234003800601240038030801300e493640078026009401081e5000a002400380b91b0e004402a4009800a0024027800d17fe2f3408b80531809) (q (ReplayFast.packedGroup 2 0x7c003801d006e00042e88040800f000c0038f8b0af6007c01e800900720fca004c00d001e011400f913100160d6c9598008801f002c381801f2451002e00180071f16004c017800d003e00b42bd87ab2262005c20380190e6a0dac189804d001e00540058033062a023400881a3045d006600f8e7a8023) (ReplayFast.packedGroup 0 0x7c93980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31279 : (runProg 6 (evenMask 217) (s31279,get4 s31279 0) p31279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h28 h32 h60 h62 h64 h80 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,(R Z4740 u32 32),Z606,Z606⟩,⟨(R u29 Z1474 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2255,(R (R (R Z7484 u16 16) u80 80) u119 119),Z2255,Z2255⟩⟩,⟨⟨Z139,Z3715,Z139,Z139⟩,⟨Z933,Z4960,Z933,Z933⟩,⟨Z1736,(R Z6833 u28 28),Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R Z7653 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z293,(R Z4023 u106 106),Z293,Z293⟩,⟨(R Z1121 u24 24),Z5242,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1869,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1869,Z1869⟩,(R u120 Z2667 120)⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨Z1307,Z5542,Z1307,Z1307⟩,⟨(R u103 Z2065 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z692 u16 16),Z4779,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6426,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2297 45),(R Z7503 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z986,Z5015,Z986,Z986⟩,⟨(R u103 Z1796 103),Z6860,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),(R (R Z7722 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z4086,Z331,Z331⟩,⟨Z1145,Z5318,Z1145,Z1145⟩,⟨Z1946,(R (R Z7107 u24 24) u28 28),Z1946,Z1946⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z508 u106 106),Z4386,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1352,(R Z5657 u32 32),Z1352,Z1352⟩,⟨(R u109 Z2128 109),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4828,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z6737 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7528,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z193,Z3824,Z193,Z193⟩,⟨Z1026,(R Z5091 u32 32),Z1026,Z1026⟩,⟨Z1827,(R (R Z6937 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z7751,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,(R Z4163 u106 106),Z360,Z360⟩,⟨(R Z1198 u119 119),Z5377,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1971,Z7272,Z1971,Z1971⟩,(R u120 Z2885 120)⟩,⟨⟨Z543,(R Z4514 u32 32),Z543,Z543⟩,⟨Z1390,(R Z5754 u106 106),Z1390,Z1390⟩,⟨Z2210,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z2210,Z2210⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z894,(R Z4883 u106 106),Z894,Z894⟩,⟨(R Z1655 u80 80),(R Z6794 u24 24),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2440,(R Z7582 u28 28),Z2440,Z2440⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨(R u29 Z1044 29),(R Z5158 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6968,Z1848,Z1848⟩,⟨(R u49 Z2590 49),Z7820,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z402,Z4215,Z402,Z402⟩,⟨(R u120 Z1243 120),Z5476,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2041,(R Z7350 u28 28),Z2041,Z2041⟩,(R u62 Z2952 62)⟩,⟨⟨Z563,Z4567,Z563,Z563⟩,⟨Z1442,Z6050,Z1442,Z1442⟩,⟨(R Z2237 u111 111),(R (R Z7466 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z613 u80 80),Z4753,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z6334 u16 16) u80 80) u119 119),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2260,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z159,Z3722,Z159,Z159⟩,⟨Z953,Z4974,Z953,Z953⟩,⟨Z1754,Z6840,Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7670 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z297,Z4050,Z297,Z297⟩,⟨Z1127,(R Z5258 u32 32),Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R (R Z7075 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z482,(R Z4327 u32 32),Z482,Z482⟩,⟨(R Z1330 u28 28),Z5593,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2069,(R (R Z7415 u16 16) u80 80),Z2069,Z2069⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z696,Z4789,Z696,Z696⟩,⟨(R u93 Z1527 93),Z6538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),(R Z7509 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z181,Z3773,Z181,Z181⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨(R u103 Z1808 103),(R Z6868 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),(R (R Z7732 u28 28) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4104,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1161,Z5335,Z1161,Z1161⟩,⟨Z1950,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1950,Z1950⟩,(R Z2785 u126 126)⟩,⟨⟨Z512,(R Z4427 u32 32),Z512,Z512⟩,⟨Z1356,Z5674,Z1356,Z1356⟩,⟨Z2152,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2152,Z2152⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4838 u32 32),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1591 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z7546,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,Z5102,Z1031,Z1031⟩,⟨Z1831,(R (R Z6941 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z7770,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4172,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1229,Z5426,Z1229,Z1229⟩,⟨Z1975,(R (R (R Z7296 u16 16) u28 28) u80 80),Z1975,Z1975⟩,(R u120 (R Z2889 u119 119) 120)⟩,⟨⟨Z547,(R Z4519 u32 32),Z547,Z547⟩,⟨Z1394,(R Z5838 u106 106),Z1394,Z1394⟩,⟨Z2214,(R (R Z7447 u16 16) u80 80),Z2214,Z2214⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z908,Z4916,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6803,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7609,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z277,Z3975,Z277,Z277⟩,⟨(R u93 Z1082 93),Z5198,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,Z6994,Z1855,Z1855⟩,(R u113 Z2605 113)⟩,⟨⟨Z406,(R Z4227 u106 106),Z406,Z406⟩,⟨(R u120 Z1247 120),(R Z5510 u32 32),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7398 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u60 Z2962 60)⟩,⟨⟨Z569,(R Z4595 u106 106),Z569,Z569⟩,⟨Z1450,Z6082,Z1450,Z1450⟩,⟨Z2242,(R (R (R Z7470 u16 16) u80 80) u119 119),Z2242,Z2242⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4759,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z7492,Z2275,Z2275⟩⟩,⟨⟨Z165,Z3739,Z165,Z165⟩,⟨Z962,(R Z4991 u32 32),Z962,Z962⟩,⟨(R Z1762 u106 106),(R Z6847 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2510 113),(R Z7697 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z4062,Z308,Z308⟩,⟨Z1133,(R Z5263 u32 32),Z1133,Z1133⟩,⟨Z1924,(R (R Z7080 u16 16) u80 80),Z1924,Z1924⟩,(R u62 Z2742 62)⟩,⟨⟨Z488,(R Z4342 u106 106),Z488,Z488⟩,⟨Z1342,(R Z5602 u32 32),Z1342,Z1342⟩,⟨(R u120 Z2073 120),(R (R (R Z7419 u16 16) u80 80) u119 119),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),Z4804,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z6578,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),(R Z7516 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z185,Z3795,Z185,Z185⟩,⟨Z1016,Z5064,Z1016,Z1016⟩,⟨Z1819,(R (R Z6902 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z7738,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,⟨(R Z1173 u24 24),(R Z5352 u32 32),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1960,(R (R Z7200 u16 16) u80 80),Z1960,Z1960⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z518,Z4435,Z518,Z518⟩,⟨Z1360,(R Z5711 u32 32),Z1360,Z1360⟩,⟨Z2159,(R (R (R Z7435 u16 16) u28 28) u80 80),Z2159,Z2159⟩,(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4850 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6785 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2357 109),(R Z7556 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z255,Z3863,Z255,Z255⟩,⟨Z1035,Z5122,Z1035,Z1035⟩,⟨Z1835,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1835,Z1835⟩,⟨Z2574,Z7779,Z2574,Z2574⟩⟩,⟨⟨Z385,Z4198,Z385,Z385⟩,⟨(R u120 Z1234 120),(R Z5447 u106 106),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u103 Z2010 103),(R (R Z7304 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z554,(R Z4531 u32 32),Z554,Z554⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨Z2223,(R (R Z7453 u16 16) u80 80),Z2223,Z2223⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,Z4932,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6811,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,(R (R Z7635 u24 24) u28 28),Z2472,Z2472⟩⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,⟨Z1095,(R Z5211 u32 32),Z1095,Z1095⟩,⟨Z1859,Z7013,Z1859,Z1859⟩,Z2628⟩,⟨⟨(R u65 Z446 65),Z4258,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),(R Z5521 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2057 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4655 u106 106),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1461 u124 124),(R (R Z6294 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2246,(R (R Z7474 u16 16) u80 80),Z2246,Z2246⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4772,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6378,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7498,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z173,Z3759,Z173,Z173⟩,⟨Z979,(R (R Z5005 u32 32) u106 106),Z979,Z979⟩,⟨(R Z1787 u39 39),Z6853,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),(R (R Z7711 u28 28) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4078 u32 32),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1140,(R Z5292 u106 106),Z1140,Z1140⟩,⟨Z1937,Z7088,Z1937,Z1937⟩,(R Z2757 u56 56)⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨Z1347,(R Z5633 u106 106),Z1347,Z1347⟩,⟨Z2083,(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),Z2083,Z2083⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z4816,Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7521 u28 28) u64 64),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z189,Z3818,Z189,Z189⟩,⟨Z1021,Z5079,Z1021,Z1021⟩,⟨Z1823,(R (R Z6933 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z7745,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z4143,Z347,Z347⟩,⟨Z1180,(R Z5368 u32 32),Z1180,Z1180⟩,⟨Z1967,Z7209,Z1967,Z1967⟩,(R u120 Z2881 120)⟩,⟨⟨Z536,Z4451,Z536,Z536⟩,⟨(R Z1383 u28 28),(R Z5720 u32 32),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2198,(R (R (R Z7439 u16 16) u28 28) u80 80),Z2198,Z2198⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4859,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1647,(R (R (R Z6789 u16 16) u80 80) u119 119),Z1647,Z1647⟩,⟨(R u45 Z2383 45),(R Z7572 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨Z1039,(R Z5139 u32 32),Z1039,Z1039⟩,⟨Z1840,Z6950,Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z7798,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z395,(R Z4211 u32 32),Z395,Z395⟩,⟨Z1239,(R (R Z5457 u32 32) u106 106),Z1239,Z1239⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z7308 u24 24),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,(R u113 Z2934 113)⟩,⟨⟨Z559,(R Z4536 u32 32),Z559,Z559⟩,⟨Z1409,(R Z6014 u119 119),Z1409,Z1409⟩,⟨Z2230,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,Z4942,Z929,Z929⟩,⟨Z1712,(R Z6822 u24 24),Z1712,Z1712⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7640 u24 24) u28 28),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z289,(R Z4006 u32 32),Z289,Z289⟩,⟨(R Z1116 u24 24),(R Z5224 u32 32),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1864,(R (R Z7053 u16 16) u80 80),Z1864,Z1864⟩,(R Z2651 u56 56)⟩,⟨⟨Z460,Z4275,Z460,Z460⟩,⟨(R u93 Z1292 93),(R Z5533 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2061 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u60 Z3003 60)⟩,⟨⟨Z599,Z4736,Z599,Z599⟩,⟨(R u29 Z1468 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),(R (R Z7480 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z607,Z4745,Z607,Z607⟩,⟨(R u29 Z1477 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2256 60),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z934,Z4961,Z934,Z934⟩,⟨Z1737,(R Z6834 u28 28),Z1737,Z1737⟩,⟨(R u49 Z2493 49),(R Z7660 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z294,Z4027,Z294,Z294⟩,⟨Z1122,(R Z5247 u32 32),Z1122,Z1122⟩,⟨Z1870,(R (R (R Z7071 u16 16) u28 28) u80 80),Z1870,Z1870⟩,(R u120 Z2673 120)⟩,⟨⟨Z478,Z4319,Z478,Z478⟩,⟨Z1315,Z5546,Z1315,Z1315⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z693 u16 16),Z4784,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z6430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R Z7505 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z988,Z5016,Z988,Z988⟩,⟨(R u103 Z1797 103),(R Z6862 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),(R Z7724 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4095 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1146,Z5322,Z1146,Z1146⟩,⟨Z1947,(R Z7120 u28 28),Z1947,Z1947⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z509 u106 106),Z4398,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1353,(R Z5658 u32 32),Z1353,Z1353⟩,⟨(R Z2133 u106 106),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z750,Z4829,Z750,Z750⟩,⟨(R u93 Z1582 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z7529,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1027,Z5093,Z1027,Z1027⟩,⟨Z1828,(R (R Z6938 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R Z7753 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,(R Z4164 u106 106),Z366,Z366⟩,⟨(R Z1199 u119 119),(R Z5383 u106 106),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1972,Z7275,Z1972,Z1972⟩,(R u120 Z2886 120)⟩,⟨⟨Z544,(R Z4515 u32 32),Z544,Z544⟩,⟨Z1391,(R Z5768 u106 106),Z1391,Z1391⟩,⟨Z2211,(R (R Z7444 u16 16) u80 80),Z2211,Z2211⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z904,(R Z4884 u106 106),Z904,Z904⟩,⟨(R Z1656 u80 80),(R Z6795 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2446,(R Z7583 u28 28),Z2446,Z2446⟩⟩,⟨⟨Z273,Z3878,Z273,Z273⟩,⟨(R u93 Z1070 93),Z5160,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R Z6984 u28 28),Z1852,Z1852⟩,⟨(R u49 Z2591 49),(R Z7831 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4216,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1244,(R Z5488 u106 106),Z1244,Z1244⟩,⟨Z2043,(R (R Z7352 u28 28) u64 64),Z2043,Z2043⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z564,Z4568,Z564,Z564⟩,⟨Z1444,Z6062,Z1444,Z1444⟩,⟨(R Z2238 u111 111),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4755,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z6337 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2261 60),(R Z7489 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z160,Z3733,Z160,Z160⟩,⟨Z954,(R Z4980 u32 32),Z954,Z954⟩,⟨(R Z1759 u106 106),Z6841,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2507 113),(R Z7675 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z298,Z4055,Z298,Z298⟩,⟨Z1128,(R Z5259 u32 32),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R (R Z7076 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z483,(R Z4328 u32 32),Z483,Z483⟩,⟨Z1335,(R Z5598 u32 32),Z1335,Z1335⟩,⟨(R u120 Z2070 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z714,Z4790,Z714,Z714⟩,⟨(R u93 Z1528 93),Z6542,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),(R Z7510 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z182,Z3774,Z182,Z182⟩,⟨Z999,Z5057,Z999,Z999⟩,⟨(R u103 Z1809 103),(R Z6873 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z7733,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z4122,Z340,Z340⟩,⟨Z1167,(R Z5341 u32 32),Z1167,Z1167⟩,⟨Z1951,(R (R (R Z7191 u16 16) u28 28) u80 80),Z1951,Z1951⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z513,(R Z4428 u32 32),Z513,Z513⟩,⟨Z1357,Z5693,Z1357,Z1357⟩,⟨Z2156,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2156,Z2156⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4842 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7548 u119 119),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1032,(R Z5104 u32 32),Z1032,Z1032⟩,⟨Z1832,(R (R (R Z6942 u16 16) u80 80) u119 119),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z7773,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4190,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1230,(R Z5432 u32 32),Z1230,Z1230⟩,⟨Z1976,(R (R Z7298 u16 16) u80 80),Z1976,Z1976⟩,(R u120 (R Z2890 u119 119) 120)⟩,⟨⟨Z548,(R Z4520 u32 32),Z548,Z548⟩,⟨Z1395,Z5954,Z1395,Z1395⟩,⟨Z2217,(R (R Z7450 u16 16) u80 80),Z2217,Z2217⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z920,Z4921,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7612,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z281,Z3979,Z281,Z281⟩,⟨(R u93 Z1083 93),Z5199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z6998,Z1856,Z1856⟩,(R u113 Z2615 113)⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1248,Z5512,Z1248,Z1248⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u62 Z2965 62)⟩,⟨⟨Z574,Z4599,Z574,Z574⟩,⟨Z1451,(R Z6086 u119 119),Z1451,Z1451⟩,⟨Z2243,(R (R Z7471 u16 16) u80 80),Z2243,Z2243⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4761 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z7494,Z2277,Z2277⟩⟩,⟨⟨Z166,Z3741,Z166,Z166⟩,⟨Z967,Z4997,Z967,Z967⟩,⟨(R Z1763 u106 106),Z6848,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2511 113),(R Z7705 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z4066,Z314,Z314⟩,⟨Z1134,Z5271,Z1134,Z1134⟩,⟨Z1930,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1930,Z1930⟩,(R u62 Z2743 62)⟩,⟨⟨Z491,(R Z4343 u106 106),Z491,Z491⟩,⟨Z1344,(R Z5603 u32 32),Z1344,Z1344⟩,⟨Z2074,(R (R Z7420 u16 16) u80 80),Z2074,Z2074⟩,(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),(R Z4806 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z6589,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),(R Z7517 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z186,Z3799,Z186,Z186⟩,⟨Z1017,(R Z5066 u106 106),Z1017,Z1017⟩,⟨Z1820,Z6903,Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R Z7740 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4134,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1175,(R Z5364 u32 32),Z1175,Z1175⟩,⟨Z1961,(R Z7203 u24 24),Z1961,Z1961⟩,(R u120 Z2877 120)⟩,⟨⟨Z519,(R Z4442 u106 106),Z519,Z519⟩,⟨Z1374,(R Z5712 u32 32),Z1374,Z1374⟩,⟨Z2161,(R (R (R Z7436 u16 16) u28 28) u80 80),Z2161,Z2161⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4852 u32 32) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1637,(R (R Z6786 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u109 Z2359 109),(R (R Z7567 u24 24) u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z256,Z3864,Z256,Z256⟩,⟨Z1036,(R Z5127 u32 32),Z1036,Z1036⟩,⟨Z1836,Z6946,Z1836,Z1836⟩,⟨Z2575,(R Z7781 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z389,Z4203,Z389,Z389⟩,⟨Z1235,Z5449,Z1235,Z1235⟩,⟨(R u103 Z2016 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z555,(R Z4533 u32 32),Z555,Z555⟩,⟨Z1406,Z5990,Z1406,Z1406⟩,⟨Z2224,(R (R Z7454 u16 16) u80 80),Z2224,Z2224⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,Z4939,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R (R Z7636 u24 24) u28 28),Z2475,Z2475⟩⟩,⟨⟨Z286,Z3994,Z286,Z286⟩,⟨Z1102,Z5213,Z1102,Z1102⟩,⟨Z1860,Z7017,Z1860,Z1860⟩,(R u60 Z2637 60)⟩,⟨⟨(R u65 Z447 65),Z4262,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5523,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2058 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z593,(R Z4656 u106 106),Z593,Z593⟩,⟨(R Z1462 u124 124),(R (R Z6298 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2247,(R (R Z7476 u16 16) u80 80),Z2247,Z2247⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4773 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z6382,Z1500,Z1500⟩,⟨(R (R Z2292 u106 106) u124 124),Z7499,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z174,Z3760,Z174,Z174⟩,⟨Z983,(R Z5006 u32 32),Z983,Z983⟩,⟨(R Z1788 u39 39),(R Z6855 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),(R Z7715 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,(R Z4079 u32 32),Z328,Z328⟩,⟨Z1142,(R Z5293 u106 106),Z1142,Z1142⟩,⟨Z1940,Z7092,Z1940,Z1940⟩,(R u120 Z2763 120)⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨Z1348,(R Z5653 u32 32),Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),Z4817,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),Z6717,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z7522,Z2329,Z2329⟩⟩,⟨⟨Z190,Z3820,Z190,Z190⟩,⟨Z1022,(R Z5081 u106 106),Z1022,Z1022⟩,⟨Z1824,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R Z7747 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z353,(R Z4146 u32 32),Z353,Z353⟩,⟨Z1186,Z5373,Z1186,Z1186⟩,⟨Z1968,(R Z7231 u24 24),Z1968,Z1968⟩,(R u120 Z2882 120)⟩,⟨⟨Z539,Z4452,Z539,Z539⟩,⟨(R Z1384 u28 28),(R (R Z5732 u32 32) u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2199,(R (R (R (R Z7440 u16 16) u28 28) u80 80) u119 119),Z2199,Z2199⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4861 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1650,(R (R Z6790 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u45 Z2386 45),(R Z7575 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨Z1040,(R (R Z5141 u32 32) u106 106),Z1040,Z1040⟩,⟨Z1845,Z6952,Z1845,Z1845⟩,⟨(R u49 Z2586 49),(R Z7799 u119 119),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z398,(R Z4212 u32 32),Z398,Z398⟩,⟨(R u120 Z1240 120),(R Z5458 u32 32),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z7310,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,(R Z2942 u125 125)⟩,⟨⟨Z560,Z4556,Z560,Z560⟩,⟨Z1412,Z6038,Z1412,Z1412⟩,⟨Z2231,(R (R Z7461 u16 16) u80 80),Z2231,Z2231⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z930,Z4946,Z930,Z930⟩,⟨Z1723,(R Z6823 u24 24),Z1723,Z1723⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R Z7642 u24 24) u28 28) u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z290,(R Z4007 u32 32),Z290,Z290⟩,⟨(R Z1117 u24 24),Z5226,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1865,Z7054,Z1865,Z1865⟩,(R u120 Z2660 120)⟩,⟨⟨Z470,Z4278,Z470,Z470⟩,⟨(R u93 Z1293 93),(R (R Z5535 u32 32) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R (R Z7407 u16 16) u80 80) u119 119),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u60 Z3009 60)⟩,⟨⟨Z600,Z4737,Z600,Z600⟩,⟨(R u29 Z1470 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2252 60),(R (R Z7481 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z611,Z4751,Z611,Z611⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6326 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2258 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z152,Z3718,Z152,Z152⟩,⟨Z936,(R Z4968 u32 32),Z936,Z936⟩,⟨Z1750,(R (R Z6838 u28 28) u64 64),Z1750,Z1750⟩,⟨(R u49 Z2495 49),(R (R Z7663 u24 24) u119 119),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z295,Z4031,Z295,Z295⟩,⟨Z1124,Z5249,Z1124,Z1124⟩,⟨Z1871,(R (R Z7073 u16 16) u80 80),Z1871,Z1871⟩,(R Z2678 u124 124)⟩,⟨⟨Z480,Z4322,Z480,Z480⟩,⟨Z1316,(R Z5567 u106 106),Z1316,Z1316⟩,⟨Z2067,(R (R (R Z7412 u16 16) u28 28) u80 80),Z2067,Z2067⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z694 u16 16),Z4785,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6505 u28 28),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2299 45),(R Z7506 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z179,Z3767,Z179,Z179⟩,⟨Z989,(R Z5036 u106 106),Z989,Z989⟩,⟨(R u103 Z1798 103),Z6863,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),(R (R Z7726 u28 28) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,⟨Z1147,(R Z5329 u32 32),Z1147,Z1147⟩,⟨Z1948,(R Z7122 u28 28),Z1948,Z1948⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z510 u106 106),Z4402,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1354,Z5667,Z1354,Z1354⟩,⟨Z2150,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2150,Z2150⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z767,(R Z4831 u106 106),Z767,Z767⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6779 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2334 45),Z7532,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,(R Z5095 u106 106),Z1029,Z1029⟩,⟨Z1829,(R (R Z6939 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z7758 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4167,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1200 u119 119),Z5418,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1973,(R (R Z7293 u16 16) u80 80),Z1973,Z1973⟩,(R u120 (R Z2887 u119 119) 120)⟩,⟨⟨Z545,(R Z4516 u32 32),Z545,Z545⟩,⟨Z1392,(R Z5769 u106 106),Z1392,Z1392⟩,⟨Z2212,(R (R Z7445 u16 16) u80 80),Z2212,Z2212⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z906,(R Z4910 u32 32),Z906,Z906⟩,⟨(R Z1657 u80 80),Z6799,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2456 u64 64),(R (R Z7584 u28 28) u119 119),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨(R u93 Z1076 93),(R Z5173 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,(R Z6986 u28 28),Z1853,Z1853⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z404 u80 80),Z4218,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1245 120),(R Z5489 u106 106),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2045,(R Z7376 u64 64),Z2045,Z2045⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1445,Z6070,Z1445,Z1445⟩,⟨(R Z2240 u111 111),(R (R Z7468 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z615,(R Z4757 u32 32),Z615,Z615⟩,⟨(R u93 Z1487 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2262 60),(R Z7490 u28 28),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z163,Z3735,Z163,Z163⟩,⟨Z959,(R Z4984 u106 106),Z959,Z959⟩,⟨(R Z1760 u106 106),Z6842,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2508 113),(R Z7690 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z299,Z4058,Z299,Z299⟩,⟨Z1131,(R (R Z5261 u32 32) u106 106),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2731 u119 119) u125 125)⟩,⟨⟨Z485,Z4334,Z485,Z485⟩,⟨Z1336,(R Z5599 u32 32),Z1336,Z1336⟩,⟨Z2071,(R (R Z7417 u16 16) u80 80),Z2071,Z2071⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z715,(R Z4792 u106 106),Z715,Z715⟩,⟨(R u93 Z1529 93),Z6546,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7513 u28 28),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z183,Z3793,Z183,Z183⟩,⟨Z1005,Z5058,Z1005,Z1005⟩,⟨Z1815,(R (R Z6886 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z7734,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4123,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1169 u24 24),Z5343,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R (R Z7192 u16 16) u80 80),Z1956,Z1956⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z515,Z4430,Z515,Z515⟩,⟨Z1358,(R Z5708 u32 32),Z1358,Z1358⟩,⟨Z2157,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2157,Z2157⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4844,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1593 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),Z7552,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1033,Z5110,Z1033,Z1033⟩,⟨Z1833,(R (R Z6943 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z7775 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z380,Z4194,Z380,Z380⟩,⟨(R u120 Z1231 120),Z5438,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2004 103),(R (R Z7299 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 (R Z2891 u119 119) 120)⟩,⟨⟨Z550,(R (R Z4526 u32 32) u106 106),Z550,Z550⟩,⟨Z1396,(R (R Z5970 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2218,(R (R Z7451 u16 16) u80 80),Z2218,Z2218⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z921,Z4922,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6806 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7622 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3983,Z282,Z282⟩,⟨(R u93 Z1088 93),(R Z5201 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z7006,Z1857,Z1857⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z434 65),Z4235,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z5514 u106 106),Z1254,Z1254⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R (R Z7400 u16 16) u28 28) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z580,Z4603,Z580,Z580⟩,⟨Z1453,(R (R Z6110 u16 16) u80 80),Z1453,Z1453⟩,⟨Z2244,(R (R Z7472 u16 16) u80 80),Z2244,Z2244⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4768,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z6350,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2286,Z7495,Z2286,Z2286⟩⟩,⟨⟨Z167,Z3756,Z167,Z167⟩,⟨Z968,(R Z5002 u32 32),Z968,Z968⟩,⟨Z1765,Z6849,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z7706 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4070,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1135,(R Z5278 u106 106),Z1135,Z1135⟩,⟨Z1931,(R Z7083 u24 24),Z1931,Z1931⟩,(R u62 Z2752 62)⟩,⟨⟨Z496,Z4347,Z496,Z496⟩,⟨Z1345,Z5611,Z1345,Z1345⟩,⟨(R u120 Z2075 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),Z4813,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1552 u126 126),Z6630,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2322 109),(R Z7519 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z187,Z3800,Z187,Z187⟩,⟨Z1019,Z5075,Z1019,Z1019⟩,⟨Z1821,Z6929,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z7741,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4139,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1177,(R (R Z5366 u32 32) u106 106),Z1177,Z1177⟩,⟨Z1962,Z7205,Z1962,Z1962⟩,(R u120 Z2879 120)⟩,⟨⟨Z522,(R Z4443 u106 106),Z522,Z522⟩,⟨Z1380,(R (R Z5718 u32 32) u106 106),Z1380,Z1380⟩,⟨Z2189,(R (R (R Z7437 u16 16) u28 28) u80 80),Z2189,Z2189⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4853 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1641,(R (R Z6787 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u109 Z2364 109),(R Z7570 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1037,(R Z5131 u106 106),Z1037,Z1037⟩,⟨Z1837,(R Z6948 u28 28),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z7786 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z391,Z4206,Z391,Z391⟩,⟨(R u120 Z1236 120),(R Z5454 u32 32),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,(R u113 Z2928 113)⟩,⟨⟨Z556,(R Z4534 u32 32),Z556,Z556⟩,⟨Z1407,Z6006,Z1407,Z1407⟩,⟨Z2225,(R (R Z7455 u16 16) u80 80),Z2225,Z2225⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,Z4940,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6818 u24 24) u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,(R (R Z7637 u24 24) u28 28),Z2478,Z2478⟩⟩,⟨⟨Z287,Z3998,Z287,Z287⟩,⟨Z1113,(R Z5215 u106 106),Z1113,Z1113⟩,⟨Z1862,Z7028,Z1862,Z1862⟩,(R u60 Z2643 60)⟩,⟨⟨Z455,Z4266,Z455,Z455⟩,⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z7404 u16 16) u80 80),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z594,Z4675,Z594,Z594⟩,⟨(R Z1464 u124 124),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2248 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4775,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z6386 u119 119),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2293 u124 124),(R Z7500 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z984,(R Z5007 u32 32),Z984,Z984⟩,⟨Z1789,Z6856,Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z7718 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z4083,Z329,Z329⟩,⟨Z1143,Z5298,Z1143,Z1143⟩,⟨Z1943,Z7093,Z1943,Z1943⟩,(R u120 Z2764 120)⟩,⟨⟨Z506,(R Z4378 u32 32),Z506,Z506⟩,⟨Z1349,(R Z5654 u32 32),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4821,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R Z6720 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),Z7524,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z191,Z3821,Z191,Z191⟩,⟨Z1023,Z5083,Z1023,Z1023⟩,⟨Z1825,(R (R (R Z6935 u16 16) u28 28) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z7748,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z354,(R Z4147 u32 32),Z354,Z354⟩,⟨(R Z1196 u119 119),(R Z5375 u106 106),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1969,(R Z7240 u28 28),Z1969,Z1969⟩,(R u120 Z2883 120)⟩,⟨⟨Z541,(R Z4470 u32 32),Z541,Z541⟩,⟨(R Z1385 u28 28),(R (R Z5733 u32 32) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2205,(R (R (R Z7441 u16 16) u28 28) u80 80),Z2205,Z2205⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4862,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1653 u80 80),(R (R Z6791 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2395 45),(R Z7579 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨Z1041,(R Z5142 u32 32),Z1041,Z1041⟩,⟨Z1846,Z6953,Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z7800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4213,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1241,(R Z5459 u32 32),Z1241,Z1241⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R Z7342 u24 24) u64 64),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,Z2946⟩,⟨⟨Z561,(R Z4562 u106 106),Z561,Z561⟩,⟨Z1440,(R (R Z6042 u16 16) u80 80),Z1440,Z1440⟩,⟨Z2235,(R (R Z7462 u16 16) u80 80),Z2235,Z2235⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z931,Z4947,Z931,Z931⟩,⟨Z1733,(R Z6826 u24 24),Z1733,Z1733⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7645 u24 24),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z291,(R Z4008 u32 32),Z291,Z291⟩,⟨(R Z1118 u24 24),Z5230,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1866,(R (R Z7068 u16 16) u80 80),Z1866,Z1866⟩,(R u120 Z2661 120)⟩,⟨⟨Z471,Z4296,Z471,Z471⟩,⟨(R u93 Z1299 93),(R Z5536 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2063 103),(R (R Z7408 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u127 Z3037 127)⟩,⟨⟨Z601,Z4738,Z601,Z601⟩,⟨(R u29 Z1471 29),(R (R Z6313 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2253,Z2253⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z612 u80 80),Z4752,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2259 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z158,Z3719,Z158,Z158⟩,⟨Z941,(R Z4972 u106 106),Z941,Z941⟩,⟨Z1751,Z6839,Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R Z7667 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z296,Z4032,Z296,Z296⟩,⟨Z1125,Z5253,Z1125,Z1125⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2681⟩,⟨⟨Z481,(R Z4326 u32 32),Z481,Z481⟩,⟨Z1327,(R Z5587 u32 32),Z1327,Z1327⟩,⟨(R u120 Z2068 120),(R (R Z7414 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z695 u16 16),(R Z4788 u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6534,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2301 45),(R (R Z7508 u24 24) u119 119),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z180,Z3769,Z180,Z180⟩,⟨Z992,(R Z5037 u106 106),Z992,Z992⟩,⟨Z1800,Z6866,Z1800,Z1800⟩,⟨Z2522,(R (R Z7731 u28 28) u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z335 103),Z4103,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1148,Z5330,Z1148,Z1148⟩,⟨Z1949,(R (R Z7188 u16 16) u80 80),Z1949,Z1949⟩,Z2779⟩,⟨⟨(R Z511 u106 106),(R Z4426 u32 32),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1355,(R Z5673 u106 106),Z1355,Z1355⟩,⟨Z2151,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u119 119),Z2151,Z2151⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),Z4833,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7533,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,Z5097,Z1030,Z1030⟩,⟨Z1830,(R (R Z6940 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z7769,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4171,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1228,(R Z5420 u32 32),Z1228,Z1228⟩,⟨Z1974,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1974,Z1974⟩,(R u120 (R Z2888 u119 119) 120)⟩,⟨⟨Z546,(R Z4518 u32 32),Z546,Z546⟩,⟨Z1393,Z5774,Z1393,Z1393⟩,⟨Z2213,(R (R Z7446 u16 16) u80 80),Z2213,Z2213⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z907,Z4915,Z907,Z907⟩,⟨(R Z1658 u80 80),Z6801,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2457 u16 16),(R (R Z7587 u28 28) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R u93 Z1077 93),(R Z5197 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R (R Z6991 u28 28) u64 64),Z1854,Z1854⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z405 u80 80),Z4219,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u120 Z1246 120),Z5509,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2048,Z7380,Z2048,Z2048⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z567,(R Z4594 u106 106),Z567,Z567⟩,⟨Z1447,Z6078,Z1447,Z1447⟩,⟨(R Z2241 u111 111),(R (R Z7469 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4758,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z7491,Z2273,Z2273⟩⟩,⟨⟨Z164,Z3737,Z164,Z164⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨Z1761,Z6845,Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R Z7694 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨Z1132,(R Z5262 u32 32),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7078 u16 16) u80 80) u119 119),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2734⟩,⟨⟨Z486,Z4336,Z486,Z486⟩,⟨Z1337,(R (R Z5601 u32 32) u106 106),Z1337,Z1337⟩,⟨(R u120 Z2072 120),(R (R Z7418 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R Z4802 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),Z6574,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),(R Z7515 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z184,Z3794,Z184,Z184⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z5062 u32 32),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1818,(R Z6890 u28 28),Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z7735,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4126,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1172 u24 24),(R Z5345 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,(R (R Z7199 u16 16) u80 80),Z1957,Z1957⟩,(R (R (R Z2811 u39 39) u56 56) u63 63)⟩,⟨⟨Z516,Z4434,Z516,Z516⟩,⟨Z1359,(R (R Z5710 u32 32) u106 106),Z1359,Z1359⟩,⟨Z2158,(R (R (R Z7434 u16 16) u28 28) u80 80),Z2158,Z2158⟩,(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4849 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6784 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7554,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1034,(R Z5116 u32 32),Z1034,Z1034⟩,⟨Z1834,(R (R Z6944 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z7776,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z4195,Z382,Z382⟩,⟨Z1232,(R Z5443 u32 32),Z1232,Z1232⟩,⟨(R u103 Z2007 103),(R (R Z7300 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2893⟩,⟨⟨Z551,(R (R Z4527 u32 32) u106 106),Z551,Z551⟩,⟨Z1401,Z5974,Z1401,Z1401⟩,⟨Z2219,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2219,Z2219⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,(R Z4926 u32 32),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6807 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7633 u24 24) u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z284,Z3986,Z284,Z284⟩,⟨Z1091,Z5203,Z1091,Z1091⟩,⟨Z1858,Z7009,Z1858,Z1858⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2056 u56 56),(R (R Z7401 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4651 u106 106),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1456,(R (R Z6174 u16 16) u80 80),Z1456,Z1456⟩,⟨(R u60 Z2245 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4770,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z6362,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7496,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z172,Z3758,Z172,Z172⟩,⟨Z969,(R Z5003 u32 32),Z969,Z969⟩,⟨(R Z1786 u39 39),Z6850,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),(R Z7709 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4075,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1137,Z5279,Z1137,Z1137⟩,⟨Z1936,(R Z7084 u28 28),Z1936,Z1936⟩,(R u62 Z2754 62)⟩,⟨⟨Z497,Z4351,Z497,Z497⟩,⟨Z1346,Z5620,Z1346,Z1346⟩,⟨(R u120 Z2076 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z722,(R Z4815 u32 32),Z722,Z722⟩,⟨Z1553,Z6654,Z1553,Z1553⟩,⟨(R u109 Z2326 109),(R Z7520 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z188,Z3813,Z188,Z188⟩,⟨Z1020,(R Z5077 u32 32),Z1020,Z1020⟩,⟨Z1822,(R (R Z6932 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7742,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4142,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1179,(R Z5367 u32 32),Z1179,Z1179⟩,⟨Z1963,Z7208,Z1963,Z1963⟩,(R u120 Z2880 120)⟩,⟨⟨Z531,Z4447,Z531,Z531⟩,⟨(R Z1382 u28 28),(R Z5719 u32 32),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2197,(R (R (R Z7438 u16 16) u28 28) u80 80),Z2197,Z2197⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4854 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1643,(R (R Z6788 u16 16) u80 80),Z1643,Z1643⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z7571 u24 24),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z259,Z3868,Z259,Z259⟩,⟨Z1038,(R Z5138 u32 32),Z1038,Z1038⟩,⟨Z1838,Z6949,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z7797,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z392,(R Z4210 u32 32),Z392,Z392⟩,⟨(R u120 Z1237 120),(R Z5455 u32 32),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R u103 Z2025 103) u111 111),Z7307,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u113 Z2933 113)⟩,⟨⟨Z557,(R Z4535 u32 32),Z557,Z557⟩,⟨Z1408,Z6010,Z1408,Z1408⟩,⟨Z2229,(R (R Z7459 u16 16) u80 80),Z2229,Z2229⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R Z4941 u32 32),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6820 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u111 111),(R (R Z7638 u24 24) u28 28),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z288,Z4002,Z288,Z288⟩,⟨Z1114,Z5222,Z1114,Z1114⟩,⟨Z1863,(R Z7031 u119 119),Z1863,Z1863⟩,(R u60 Z2648 60)⟩,⟨⟨Z459,(R Z4270 u32 32),Z459,Z459⟩,⟨(R u93 Z1287 93),(R Z5532 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2060 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2999⟩,⟨⟨Z595,Z4734,Z595,Z595⟩,⟨(R Z1465 u124 124),(R (R (R Z6306 u16 16) u28 28) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2249,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2249,Z2249⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z671,(R Z4777 u106 106),Z671,Z671⟩,⟨(R u29 Z1506 29),(R Z6398 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7502 u24 24),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z985,Z5012,Z985,Z985⟩,⟨(R Z1791 u39 39),Z6857,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),(R Z7720 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4084,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1144,(R Z5316 u32 32),Z1144,Z1144⟩,⟨Z1945,Z7105,Z1945,Z1945⟩,Z2770⟩,⟨⟨(R Z507 u106 106),(R Z4380 u32 32),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1350,(R (R Z5656 u32 32) u106 106),Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R Z4827 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z7525,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z192,Z3823,Z192,Z192⟩,⟨Z1024,Z5090,Z1024,Z1024⟩,⟨Z1826,(R (R Z6936 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z7749,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z357,Z4154,Z357,Z357⟩,⟨(R Z1197 u119 119),Z5376,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1970,(R Z7245 u28 28),Z1970,Z1970⟩,(R u120 Z2884 120)⟩,⟨⟨Z542,(R Z4472 u32 32),Z542,Z542⟩,⟨Z1388,(R Z5738 u32 32),Z1388,Z1388⟩,⟨Z2209,(R (R (R Z7442 u16 16) u28 28) u80 80),Z2209,Z2209⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4863,Z883,Z883⟩,⟨Z1654,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1654,Z1654⟩,⟨Z2435,(R Z7580 u28 28),Z2435,Z2435⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z1042,(R Z5143 u32 32),Z1042,Z1042⟩,⟨Z1847,(R Z6955 u119 119),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z7805,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4214,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1242 120),(R Z5474 u106 106),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2030,(R Z7345 u28 28),Z2030,Z2030⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z562,(R Z4564 u106 106),Z562,Z562⟩,⟨Z1441,Z6046,Z1441,Z1441⟩,⟨(R Z2236 u111 111),(R (R Z7465 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,(R Z4955 u32 32),Z932,Z932⟩,⟨Z1735,(R Z6831 u28 28),Z1735,Z1735⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7649 u24 24),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z292,Z4012,Z292,Z292⟩,⟨(R Z1119 u24 24),(R Z5236 u32 32),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,(R (R Z7069 u16 16) u80 80),Z1867,Z1867⟩,(R u120 Z2666 120)⟩,⟨⟨Z472,Z4314,Z472,Z472⟩,⟨Z1304,(R Z5537 u32 32),Z1304,Z1304⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u127 Z3038 127)⟩,⟨⟨Z605,Z4739,Z605,Z605⟩,⟨(R u29 Z1473 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2254 60),(R (R (R Z7483 u16 16) u80 80) u119 119),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31279 ok31279)
