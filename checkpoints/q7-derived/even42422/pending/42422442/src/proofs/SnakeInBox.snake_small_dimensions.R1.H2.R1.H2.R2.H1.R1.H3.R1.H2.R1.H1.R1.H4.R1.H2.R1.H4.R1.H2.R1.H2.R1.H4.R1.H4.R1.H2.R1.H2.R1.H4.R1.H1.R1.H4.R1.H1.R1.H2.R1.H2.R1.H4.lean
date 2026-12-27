import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s31629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 11611234445) (lf 7895990176750040891422) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874296242312) (lf 1130494775062216712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792429613) (lf 8781388847497343172622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 73735) (lf 918821190502998046) (lf 73735) (lf 73735)) (node (lf 134702322458773) (lf 9371810775139363586092) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564237461) (lf 1130512369261789222) (lf 14564237461) (lf 14564237461)) (node (lf 17248952553) (lf 7305649325995941199894) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 1144009973803499566) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 9297978767246163886132) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 630578719991365640) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 1153030367264423972) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1351717) (lf 1144024269602144328) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1107960283043332104) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 9003056050843736145988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 11142328842320922066958) (lf 105563719991326) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 1130504670935449612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 8560262105793049591822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005387) (lf 1135014319085289502) (lf 3020005387) (lf 3020005387)) (node (lf 65424633159703) (lf 9298167914032467279916) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 1130538758749208632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1675407238955417652) (lf 9076689879462610255894) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 963857191810515078) (lf 864791194952532022) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 7969660047360073564168) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 828753596270444582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30239724199943) (lf 1144026468625399884) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736542807803314182) (lf 8855446071655795523656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1153055654153191432) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 1153049061244076102) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 16174669997) (lf 8855446048566051340318) (lf 16174669997) (lf 16174669997)) (node (lf 16040845455) (lf 1130534358286712852) (lf 16040845455) (lf 16040845455)) (node (lf 13503584176538450182190) (lf 8560027921910960783380) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96217938911371) (lf 963864889196724268) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 7527136368864564609070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1130531063107223622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 747687703466000420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056277933637652) (lf 918839888039215168) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 1153011673687425032) (lf 942147) (lf 942147)) (node (lf 1157564758318907584) (lf 8560181064089500958776) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1908903) (lf 15033720928) (lf 1908903) (lf 1908903)) (node (lf 40136939708425) (lf 9298167931624653324364) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 738667310071709708) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506497) (lf 140753326932048) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 7084360466799689891884) (lf 12282388627) (lf 12282388627)) (node (lf 7584096337) (lf 140747554906134) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 8560181044298291658772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 864786790463569966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499755) (lf 9371909855430677545006) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1130538760896692312) (lf 778323) (lf 778323)) (node (lf 2056315) (lf 7305793448880598712356) (lf 2056315) (lf 2056315))) (node (node (lf 12819095695) (lf 1144019866924638272) (lf 12819095695) (lf 12819095695)) (node (lf 12953575609) (lf 9372026953419035902006) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 8560172030501967134728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 891820483728162884) (lf 3375377) (lf 3375377))) (node (node (lf 7181033515) (lf 16913031292) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 9372026976508780085344) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 1107962482066587660) (lf 15906726091) (lf 15906726091)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 9297942726354516951070) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 137997836746760) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 7305739393590442262542) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 963877533244899358) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 109962706092076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761350267028) (lf 1130533259983028262) (lf 118761350267028) (lf 118761350267028)) (node (lf 7852679219) (lf 8781388851895389683734) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838725143) (lf 864790095440904244) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 9076428662987640897544) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227967) (lf 1071946878650286116) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10773348927598900822020) (lf 1008918479804039244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 138551351017536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 8781623031379431981064) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 972886377069412422) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 16040452267) (lf 109961766567966) (lf 16040452267) (lf 16040452267)) (node (lf 130305886822541) (lf 1130504671069667342) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1153052356020912142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 783720904101576748) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730988573316399126) (lf 138550008840236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 138001863278660) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1062931982679932950) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 1008906383028650038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 9298167918430513791028) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 6124994647185017716744) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 1071947978161913894) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10847144912192639614982) (lf 14362001443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 9298239987019668127816) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 9076437672385918910476) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 1044953867785797712) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 1581229) (lf 131951999451166) (lf 1581229) (lf 1581229)) (node (lf 130856783528078) (lf 1130493676490096662) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114734831) (lf 7969822183543728963604) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480967) (lf 1080958479508570156) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 9371810776238875213870) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 1130538759688732742) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 9002758795676143108132) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220749) (lf 1008911880586788928) (lf 1220749) (lf 1220749)) (node (lf 17114325175) (lf 8265060179407863906358) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 8781397851398063046664) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1044936275599687736) (lf 3293443) (lf 3293443))) (node (node (lf 1351817) (lf 1144037461594194016) (lf 1351817) (lf 1351817)) (node (lf 57730333745223) (lf 139651667968076) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175145191) (lf 9076536751577721241612) (lf 16175145191) (lf 16175145191)) (node (lf 3195205) (lf 9076843038133824847960) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 783715955963707422) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 98967589650476) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 1130511269615927332) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171728) (lf 1044916484390387732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161207443) (lf 918841538044854318) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 9371954891426951331886) (lf 516123) (lf 516123)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 8707745998485074772004) (lf 2072827) (lf 2072827))) (node (node (lf 1581215) (lf 963880277192015939) (lf 1581215) (lf 1581215)) (node (lf 1581241) (lf 109964048269376) (lf 1581241) (lf 1581241)) (node (lf 7047258181) (lf 891787498379329544) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 1153030369411907652) (lf 3490065) (lf 3490065))) (node (node (lf 11745452171) (lf 1144052854756982908) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 138554572243056) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 6051198666989325418510) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 98966650126366) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1153022669206519822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 80396297311661228071944203) (lf 1080953531370700830) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772796967) (lf 112161729380396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 747680006884605974) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 963869282075697204) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 109963242962996) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 7969633025762309292040) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 8560262117887677497380) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12148056197) (lf 13691543628) (lf 12148056197) (lf 12148056197)) (node (lf 13490495621) (lf 8855355999663247949896) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 8707908112678497615880) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 1107994367903793222) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 12819226767) (lf 112160789856286) (lf 12819226767) (lf 12819226767)) (node (lf 1062962225558880396) (lf 1130493676355878932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 8559964871516177481748) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 819749701120606252) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 98967723868206) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1130533261996294212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 1153049058022850582) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825393673) (lf 12214362166) (lf 3825393673) (lf 3825393673)) (node (lf 8523358271) (lf 138550545711156) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 7969669054559328321544) (lf 17248821471) (lf 17248821471)) (node (lf 141304224686305) (lf 7305793459875714990136) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12282290311) (lf 1135024766928781398) (lf 12282290311) (lf 12282290311)) (node (lf 15503909063) (lf 9372081006510169096264) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 6789077436038792790028) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 140751984590928) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131954281660588) (lf 139648580960286) (lf 131954281660588) (lf 131954281660588)) (node (lf 62127843418185) (lf 1130512368188047382) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 882786896194338836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1006739465) (lf 13087637548) (lf 1006739465) (lf 1006739465)) (node (lf 4362543157) (lf 7896125293534955274286) (lf 4362543157) (lf 4362543157)) (node (lf 14564384969) (lf 138004279394384) (lf 14564384969) (lf 14564384969)) (node (lf 140204310192311) (lf 828752496758816804) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 12885426211) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 8855401025763917086774) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 828737103596027912) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 140749837041720) (lf 3449251) (lf 3449251))) (node (node (lf 1908873) (lf 1135039058432458864) (lf 1908873) (lf 1908873)) (node (lf 57729796874309) (lf 9371954913417183887446) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 7305739392490930634764) (lf 15638241481) (lf 15638241481)) (node (lf 3211591) (lf 9003074085033454960744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 819741998096760862) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 7527091331768779194412) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1130531060825522212) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 8560262109091584475156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3556941843) (lf 1080959579020197934) (lf 3556941843) (lf 3556941843)) (node (lf 1564861) (lf 138550143057966) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1153029267752779812) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1080973872671359048) (lf 303139) (lf 303139)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9002902895471056437256) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 1098986069003206724) (lf 3178773) (lf 3178773))) (node (node (lf 59926403964965) (lf 7527046288075924013086) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 137997836312584) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478765) (lf 1153003977508569102) (lf 68726792478765) (lf 68726792478765)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 8264961087021922041886) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 140754333794312) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 972855590743834638) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 10603749406) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 117659287601196) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1130531062167699512) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 9076680872263355498518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 13087703092) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581245) (lf 112162266251316) (lf 1581245) (lf 1581245)) (node (lf 14967038111) (lf 5534689829625983565832) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388927) (lf 9076843009546522525732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125906229502117) (lf 1135019264605519939) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8265105225299742343240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 9076861008551869251592) (lf 7449927751) (lf 7449927751)) (node (lf 3375405) (lf 9002983994349209714758) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3162487) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 8855401012569777553438) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1130512368053829652) (lf 16040681615) (lf 16040681615)) (node (lf 69826438291503) (lf 7231862348601457147924) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080497671) (lf 900827139401121836) (lf 2080497671) (lf 2080497671)) (node (lf 135801968418967) (lf 8855256906177794457646) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 140750642700356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260759) (lf 1153056754604359702) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972860937) (lf 1144014371850010678) (lf 5972860937) (lf 5972860937)) (node (lf 4228243487) (lf 8265006136212335362102) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 738665111048454152) (lf 876645) (lf 876645)) (node (lf 1157564759124345056) (lf 9076680890955053170744) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8486322024707295297670) (lf 1080987066810892384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9298122895628379537484) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6125057699778824273932) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 140753058463824) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 7717953587) (lf 8855220876281263800364) (lf 7717953587) (lf 7717953587)) (node (lf 7583965261) (lf 1130533258909286422) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 9076680871163843870740) (lf 16040911023) (lf 16040911023))) (node (node (lf 149534520999944) (lf 1144021519279570988) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953526453) (lf 8265105211006091182126) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 1130531064315183192) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 8781478931584518651940) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10551960982613777399822) (lf 1135012670153392192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 123157516910646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1153022668803866632) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 1153051259327840312) (lf 3383707) (lf 3383707))) (node (node (lf 3154485291) (lf 1144046255204073539) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 7969885229540465754124) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 1153056760375722092) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 900809546275553310) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025331) (lf 9371765739143089799212) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443400389) (lf 1130538757407031332) (lf 16443400389) (lf 16443400389)) (node (lf 17248952559) (lf 9076861015148939018260) (lf 17248952559) (lf 17248952559))) (node (node (lf 12147925139) (lf 13087653934) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 7527091336166825705524) (lf 1564851) (lf 1564851)) (node (lf 137453853360330) (lf 140754334629998) (lf 137453853360330) (lf 137453853360330)) (node (lf 114852565098911132447113276) (lf 8707755005684329529380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1044909887320621064) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 8707836088069808390212) (lf 3440927) (lf 3440927))) (node (node (lf 11068532857727317475340) (lf 94568603549726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296258756) (lf 1130481580922486792) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 7305649321597894688782) (lf 68727060930637) (lf 68727060930637)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 8264925058224903012382) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 1130504670667014152) (lf 1663051) (lf 1663051)) (node (lf 59930162339885) (lf 9002749776382260445198) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 73733) (lf 918841536971112478) (lf 73733) (lf 73733)) (node (lf 6936804533563976614036) (lf 7527172396562072010796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449493) (lf 137999850012710) (lf 16443449493) (lf 16443449493)) (node (lf 1153054011731837160) (lf 738672807629848598) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080563219) (lf 1144021519413788718) (lf 2080563219) (lf 2080563219)) (node (lf 2056363) (lf 9371765743541136310324) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 7969624018563054534664) (lf 6510338135) (lf 6510338135)) (node (lf 1153060609606910140) (lf 972867685371740196) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 29140078338053) (lf 963882476215304227) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953832472922519257092) (lf 123158187999296) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676901) (lf 140746615816200) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1153049061109858372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852366) (lf 9298023791147809767454) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114897932) (lf 1130531059214909452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 8707908115977032499214) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3020005381) (lf 1144003926154002462) (lf 3020005381) (lf 3020005381)) (node (lf 93694038668630720082395158) (lf 9371954890327439704108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 140749836845083) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675403390463279156) (lf 1153030366324899862) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 963870386419851410) (lf 864791188510081078) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548461) (lf 9371909858729212428340) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 8559955857719852957704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 8707691956389057855526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628540203047) (lf 1008923975214694486) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1153056753664835592) (lf 16040927463) (lf 16040927463)) (node (lf 3408175) (lf 9076861042636729712710) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1581231) (lf 123155906297886) (lf 1581231) (lf 1581231)) (node (lf 130856783528134) (lf 1130537656821645332) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194347) (lf 8781388850795878055956) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480971) (lf 1008900885470511148) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 7896071250339426730030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130533262130511942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390102) (lf 7969741127546529169444) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 253979) (lf 918839882200670272) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 109963377180726) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 7305658325498614562824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 9076689898154307928120) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12416508041) (lf 15033172035) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 131955086458956) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621357445551800392) (lf 7969732107153134878732) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3522881) (lf 140753998102608) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 774708756708950046) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 7896017206044386557996) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 140754333909014) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 9076689878363098628116) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 878307492130979886) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 8855446057362144362542) (lf 499739) (lf 499739)) (node (lf 778315) (lf 140754334449752) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 882795692287361060) (lf 1024123) (lf 1024123))) (node (node (lf 14966579343) (lf 1144021520621748288) (lf 14966579343) (lf 14966579343)) (node (lf 1581247) (lf 138550679928886) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 7969885260326791331908) (lf 3408145) (lf 3408145))) (node (node (lf 11745468587) (lf 17046986878) (lf 11745468587) (lf 11745468587)) (node (lf 99135164195684672269221896) (lf 138553498501216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 8560262104693537964044) (lf 15906726059) (lf 15906726059)) (lf 3539277)))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 9371729702649489375262) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 1130522262853320712) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 828740402130911246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 109960357789828) (lf 1008895937332641822) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 9371846803936382615596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154915823764) (lf 1130534359494672422) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986896947) (lf 9076536757075279380502) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691175943) (lf 900818886352986164) (lf 3691175943) (lf 3691175943)) (node (lf 4362575917) (lf 9298023803242437673012) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1152998479547695112) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 1098968476817162276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044026257412) (lf 1080976071694614604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758963909) (lf 139650862661696) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041038983332) (lf 9002983960264349253640) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 1044943972181082182) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 7896125284738862252062) (lf 12819226791) (lf 12819226791)) (node (lf 129756131049668) (lf 1130522263255973902) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298240007368015970476) (lf 6789077440436839301140) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758472331) (lf 878297596391964716) (lf 13758472331) (lf 13758472331)) (node (lf 101717107957927) (lf 139649520484396) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 972885277557686299) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 1107967979624726550) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675913) (lf 1080963977066709046) (lf 1543675913) (lf 1543675913)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 6789077433839769534472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904033) (lf 140748629082150) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 9372026963314640552008) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 6051198665889813790732) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 1062968266563715152) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 1974445) (lf 9298239963929923944478) (lf 1974445) (lf 1974445)) (node (lf 130856783495310) (lf 1130494776001740822) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735727) (lf 8560117993903508357140) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 1080971124496269356) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 7896107279136445759534) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 140754334302278) (lf 5973401673) (lf 5973401673)) (node (lf 135805995245751) (lf 1153012775078117412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1548437) (lf 1008913531800387648) (lf 1548437) (lf 1548437)) (node (lf 12819226783) (lf 8855355989767643299894) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1062950674377605176) (lf 3326211) (lf 3326211))) (node (node (lf 1908901) (lf 16107462768) (lf 1908901) (lf 1908901)) (node (lf 48933166964745) (lf 8855446079352376918102) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 1153011673955860492) (lf 15638257865) (lf 15638257865)) (node (lf 3293509) (lf 1153049062452035672) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 878297595452440606) (lf 10134560903) (lf 10134560903)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1130512369127571492) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138960) (lf 1062930883168305172) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161436819) (lf 963865988708352046) (lf 14161436819) (lf 14161436819)) (node (lf 1007679) (lf 131953073193006) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 1130538761970434152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 8781532974780047196196) (lf 2089211) (lf 2089211))) (node (node (lf 1843359) (lf 963880284506996808) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 9371846814931498893376) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 7969885227341442498568) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 972885277557784644) (lf 3522833) (lf 3522833))) (node (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 139654083887216) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 6051207674188580175886) (lf 1941613) (lf 1941613)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 9371756724247253647390) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 1130537656016338952) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 891790796914212878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 1080950779504255006) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 9298077842039919706156) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1130512370469748792) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 828744800177422358) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 1008905283517022260) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 9371846808334429126708) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 8707502788712033533960) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 8707836070477622345764) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15369412773) (lf 13690830915) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 112163608428616) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 9003056017858387312648) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 140750776565830) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 9298077834343338311710) (lf 16040583343) (lf 16040583343)) (node (lf 129756131000460) (lf 1130494775867523092) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129856929839) (lf 1153003977911222292) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828891447050372) (lf 864785697394393132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 7084369475098456277038) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1130534361507938372) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547829) (lf 9076861016248450646038) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877321) (lf 13087719478) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 139650057355316) (lf 4228309039) (lf 4228309039)) (node (lf 17248821465) (lf 8559964864919107715080) (lf 17248821465) (lf 17248821465)) (node (lf 141304224686273) (lf 882806687403638840) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503646887) (lf 1144031964036055126) (lf 15503646887) (lf 15503646887)) (node (lf 14430036103) (lf 8265105227498765598796) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 675616915288408076) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1062977062656868432) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 7084333445201925619756) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 137998776270870) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 7969876226739257507860) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435940877) (lf 1135001675037114412) (lf 5435940877) (lf 5435940877)) (node (lf 106115288719541) (lf 8265060175009817395246) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 138004547862608) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 7969822192339821985828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551816850382935736334) (lf 12886237248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 7969822176946659196936) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 1153040264211398712) (lf 3482023) (lf 3482023))) (node (node (lf 15637880969) (lf 1135039055815114819) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 131955757547606) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145161) (lf 828739302619283468) (lf 16175145161) (lf 16175145161)) (node (lf 3260743) (lf 9076861061328427384936) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 7896026213243641315372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352197) (lf 1130533259848810532) (lf 14564352197) (lf 14564352197)) (node (lf 16175194349) (lf 8707908119275567382548) (lf 16175194349) (lf 16175194349))) (node (node (lf 1243022085866012676) (lf 1080959575597277230) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548467) (lf 139649654702126) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 140754334613612) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 891802891542118436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9076689871766028861448) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1107993268392165444) (lf 3424537) (lf 3424537))) (node (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 137998775836694) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564993069) (lf 6125057700878335901710) (lf 59930564993069) (lf 59930564993069)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1130494775330652172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 1044913185855504398) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 13087522846) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 9371909854331165917228) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 1130533261190987832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 1153029266813255702) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 9298077846437966217268) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 6789068426640514777096) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 8781713118765142343716) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436549) (lf 1135019269370642508) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8855401035659521736776) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1153051256106614792) (lf 7449927719) (lf 7449927719)) (node (lf 3391789) (lf 9076770970644182138950) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3211639) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845511) (lf 1130522263658627092) (lf 16040845511) (lf 16040845511)) (node (lf 13503584177088541573222) (lf 7305649324896429572116) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3154239495) (lf 918828892922937388) (lf 3154239495) (lf 3154239495)) (node (lf 135801968320663) (lf 100067235512366) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 140754334285892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 6789149506826970382372) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5973155861) (lf 900825489529700416) (lf 5973155861) (lf 5973155861)) (node (lf 8523341871) (lf 8855301946572114755638) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 7969732104954111623176) (lf 942181) (lf 942181)) (node (lf 1157564759124345024) (lf 1153029269094957112) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1368229) (lf 1080987063388209219) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 9371909871923351961676) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 6789140486433576091660) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408193) (lf 1071986461069115472) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 95669054717996) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 1130534358420930582) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 1153029266679037972) (lf 17114718383) (lf 17114718383))) (node (node (lf 149538950201356) (lf 810743601377476654) (lf 149538950201356) (lf 149538950201356)) (node (lf 105565532897460) (lf 8855401021365870575662) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 1130533263338471512) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 9002839860469435924516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10671546511) (lf 1135012667535679552) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028284) (lf 9298167919530025418806) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 7305793433487435923464) (lf 1925283) (lf 1925283)) (node (lf 3490059) (lf 1153052358839484472) (lf 3490059) (lf 3490059))) (node (node (lf 3020251147) (lf 1144046259834699888) (lf 3020251147) (lf 3020251147)) (node (lf 57730333810761) (lf 139652339056726) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960491) (lf 1153030365653811212) (lf 7449960491) (lf 7449960491)) (lf 3457353))) (node (node (node (lf 13356032135) (lf 900806791725080606) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 7896071249239915102252) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 140754334023716) (lf 14161584277) (lf 14161584277)) (node (lf 141303419347177) (lf 6125057705276382412822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147925125) (lf 1135002774548742190) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 8264961099116549947444) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 140754334679156) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 8781541981979301953572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 1135017065582231619) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1062924286098538504) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 9002983993249698086980) (lf 3473695) (lf 3473695))) (node (node (lf 11068532865973856059404) (lf 9297933719155262193694) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 972888033719779464) (lf 1130484879457419272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 738668409583337486) (lf 68727060930605) (lf 68727060930605)) (lf 3440993))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 8855220868584682405918) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 1130511267736879112) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 9076536752677232869390) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 598025) (lf 963859941058854942) (lf 598025) (lf 598025)) (node (lf 9002857885867424759972) (lf 7896107278036934131756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 1130522264866586662) (lf 16443285653) (lf 16443285653)) (node (lf 1990771) (lf 8560027923010472411158) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 819754099167117364) (lf 5838659603) (lf 5838659603)) (node (lf 1126004373065187498) (lf 8265006135112823734324) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523620447) (lf 8559919828922833928200) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703804) (lf 1044925280483409956) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773348927599370608674) (lf 963882476215304259) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 9298167925027583557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 8560262102494514708488) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 9076861041537218084932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 7896107270340352737310) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 1130537656284774412) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 9076861011850404134926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 1144001175226966046) (lf 5167751181) (lf 5167751181)) (node (lf 93696104730989123407855654) (lf 131952938975276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 140754334187576) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407238955302964) (lf 972859988790345750) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 963870385950048390) (lf 918834390481076278) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 8855446060660679245876) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 8781316786604770230280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002353) (lf 1153022670817132582) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10847144912193109418018) (lf 1080981569252753494) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504384708614) (lf 9298167929425630068808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 1153051260267364422) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 9298167906335885885470) (lf 1974447) (lf 1974447)) (node (lf 122059348295822) (lf 1130538756333289492) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735783) (lf 8560036929110215540756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222795) (lf 1008900880973979692) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 105564793733166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130534361642156102) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 8560036937906308562980) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 221203) (lf 918841539252813888) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7969741112153366380552) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1153030368606601272) (lf 3162371) (lf 3162371))) (node (node (lf 15637733513) (lf 15033983072) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 9298239989218691383372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551784008) (lf 8560027917512914272268) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3547567) (lf 8707908156658962727000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 774706001822973982) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 8264952087519248678956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 1130494776941264932) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913489) (lf 1153030366190682132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 900815593925050414) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 123156980039726) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 1130533264412213352) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 7969876235535350530084) (lf 1040507) (lf 1040507))) (node (node (lf 14966841503) (lf 918844280247222339) (lf 14966841503) (lf 14966841503)) (node (lf 17248559295) (lf 139650191573046) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 9076680864566774104072) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 8560181070686570725444) (lf 3440913) (lf 3440913))) (node (node (lf 11611234443) (lf 17046683715) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 139653010145376) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 8707836057283482812428) (lf 16040943819) (lf 16040943819)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 12684992653) (lf 7896017198347805163550) (lf 12684992653) (lf 12684992653)) (node (lf 1925323) (lf 1130531058946473992) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 8707691943194918322190) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 1008893184392585246) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 7896125292435443646508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154513055892) (lf 1130537658029604902) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896691) (lf 1153011674626949142) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 918833285130903604) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 7896107282434980642868) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 5460875831733246869512) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 1107975676206120996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12148121765) (lf 1080976068271767619) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 9372081002112122585152) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 9076770936559321677832) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1062958370958999622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 8265060166213724373022) (lf 11745419407) (lf 11745419407)) (node (lf 112713499443340) (lf 1130531059349127182) (lf 112713499443340) (lf 112713499443340)) (node (lf 9298226494919463764140) (lf 675621313334919188) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 810742501865848876) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957911) (lf 9372080991117006307372) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1130522266879852612) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 140747555340310) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393685) (lf 1080963973643788342) (lf 3825393685) (lf 3825393685)) (node (lf 4362592303) (lf 9298239976024551850036) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 7305586267904576503816) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358904001) (lf 8707908129171172032550) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12282355879) (lf 14362894422) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497927) (lf 138551887888456) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8559955859918876213260) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 1098997064119550032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 16174817453) (lf 9372026940224896368670) (lf 16174817453) (lf 16174817453)) (node (lf 1071978770662473870) (lf 1130504671606538262) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 1153022669609173012) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745353871) (lf 11544059948) (lf 11745353871) (lf 11745353871)) (node (lf 3825655861) (lf 109962840309806) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 138003205521488) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323415) (lf 7231952429390097743908) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1548429) (lf 1080969474624847936) (lf 1548429) (lf 1548429)) (node (lf 17114325167) (lf 112162400469046) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1071957873766563896) (lf 3350935) (lf 3350935))) (node (node (lf 1515657) (lf 16107044931) (lf 1515657) (lf 1515657)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 6789149493632830849036) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 9076861052532334362712) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 810737553727979550) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 9371756731943835041836) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 137999715794980) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921232) (lf 1107966880113098772) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 945853788350218387) (lf 1008901984982138926) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 417835) (lf 9298239972726016966702) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 140754334580840) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 9002893903664964468772) (lf 2056435) (lf 2056435))) (node (node (lf 1843393) (lf 1008916278633300040) (lf 1843393) (lf 1843393)) (node (lf 17248559289) (lf 7896125303430559924288) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 8560181037701221892104) (lf 7852630117) (lf 7852630117)) (node (lf 3391763) (lf 1044942872669454404) (lf 3391763) (lf 3391763))) (node (node (lf 8633859947400709554314) (lf 6420241643651337650206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 9372081028500401651824) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 6789077437138304417806) (lf 68727060930667) (lf 68727060930667)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7527091324072197799966) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130538755527983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 7969885230639977381902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476770955) (lf 1080971123556745246) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 8265105209906579554348) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 138001057972280) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 7969822184643240591382) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 12080930868) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 7896125296833490157620) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 9076437670186895654920) (lf 1827031) (lf 1827031)) (node (lf 141304358887615) (lf 8707908128071660404772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369281669) (lf 13691805772) (lf 15369281669) (lf 15369281669)) (node (lf 13758931077) (lf 9298077857433082495048) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 9076842994153359736840) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 8560262136579375169606) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 16040452239) (lf 9371864810638310735902) (lf 16040452239) (lf 16040452239)) (node (lf 16040681671) (lf 1130504671472320532) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 6125057704176870785044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 1130538759554515012) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135041812513980596) (lf 1153052356557783062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155863) (lf 1135007172595253302) (lf 5973155863) (lf 5973155863)) (node (lf 4228309023) (lf 7379562420672666271798) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 8781325793804024987656) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304224555201) (lf 7969876246530466807864) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503515783) (lf 1144031961552699459) (lf 15503515783) (lf 15503515783)) (node (lf 15503777927) (lf 8855401037858544992332) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 7969669056758351577100) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 1099005860212703312) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 7895990184446622285868) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1130522263792844822) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 8560172037099036901396) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435940873) (lf 1135014320024813612) (lf 5435940873) (lf 5435940873)) (node (lf 12416639157) (lf 112161863598126) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 138004682096720) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365782) (lf 8560118002699601379364) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 9371909859828724056118) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 1153049060304551992) (lf 3514795) (lf 3514795))) (node (node (lf 1044936279761125512) (lf 1135039060579942512) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 9298239994716249522262) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 1153022669072302092) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293511) (lf 1153056760107286632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449555) (lf 1130534359360454692) (lf 16443449555) (lf 16443449555)) (node (lf 141303419363561) (lf 9003056024455457079316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 11678277678) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 7084369478396991160372) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130537662861443182) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 7969885242734605287460) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 614467) (lf 9371864829330008408128) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1153030365385375752) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 140750642348100) (lf 3359007) (lf 3359007))) (node (node (lf 11068316684945203691532) (lf 8264916051025648255006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 138004682096667) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 6789140487533087719438) (lf 68727060930661) (lf 68727060930661)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 11142112669538808283150) (lf 7527136360068471586846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 828739301008433164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 1062927584633421838) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 909820592747806859) (lf 1134996726899245086) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424633258007) (lf 8855446056262632734764) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 1130534360702631992) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415221) (lf 891795194960723990) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145159) (lf 1135006070465912884) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 1826975) (lf 7305577260705321746440) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106302) (lf 9076861023945032040484) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113556504708) (lf 1144026466477916236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 117661166649416) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798663) (lf 9076870015751124008968) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 1153040265150922822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1433773) (lf 9298122870339612098590) (lf 1433773) (lf 1433773)) (node (lf 14966907023) (lf 1130531059751780372) (lf 14966907023) (lf 14966907023)) (node (lf 110621361578709332567834670) (lf 738671708118220820) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3154370575) (lf 918841537910636588) (lf 3154370575) (lf 3154370575)) (node (lf 7010591510958326464662) (lf 9297978763947629002798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 138001997496390) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 65428660084791) (lf 7231871364596804927524) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5973155849) (lf 900825483422752832) (lf 5973155849) (lf 5973155849)) (node (lf 8523341855) (lf 105565330604086) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 8560027915313891016712) (lf 827459) (lf 827459)) (node (lf 1157564759124213952) (lf 891813886658396216) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1515687) (lf 1080987068958376032) (lf 1515687) (lf 1515687)) (node (lf 48933166964805) (lf 8855446073854818779212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551800420) (lf 7231862344203410636812) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440961) (lf 1099008059235991632) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 9297942734051098345516) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1130537656955863062) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017710) (lf 891794095449096212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 149538950201352) (lf 819750800632234030) (lf 149538950201352) (lf 149538950201352)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130534362850115672) (lf 761931) (lf 761931)) (node (lf 1144050110474928310) (lf 9076626836764408348708) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12819095703) (lf 1135014321366990912) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028280) (lf 9371954895824997842998) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 882780299124572168) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 1153055657374416952) (lf 3244301) (lf 3244301))) (node (node (lf 7181017131) (lf 16912769148) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852041) (lf 131956428636256) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261412394) (lf 972854491232206860) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 900827138461597726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 8265006130714777223212) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443400341) (lf 1130504672680280102) (lf 16443400341) (lf 16443400341)) (node (lf 16175177961) (lf 6789140491931134230550) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220741) (lf 1135002771931029550) (lf 1220741) (lf 1220741)) (node (lf 2056383) (lf 8855256909476329340980) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 140754334695542) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 9002902910864219226148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1071931485487497224) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 9076770969544670511172) (lf 3490079) (lf 3490079))) (node (node (lf 11068532865973856010252) (lf 9371720695450234617886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044945627757707400) (lf 1130485978969063432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 7969732108252646506510) (lf 62129722466349) (lf 62129722466349)) (lf 3473761))))) (node (node (node (node (node (lf 548883) (lf 3195235) (lf 548883) (lf 548883)) (node (lf 130303739125901) (lf 95668115193886) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 1130512367248523272) (lf 1679563) (lf 1679563)) (node (lf 110016382146554406048989228) (lf 1153011674090078222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490004103) (lf 963857187447791646) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 8265042159511796252716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154915823812) (lf 1130531060959739942) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986913395) (lf 8707601875600417259542) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 819754092724666420) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 8855301945472603127860) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 8707493781512778776584) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 1062939679261327396) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923200854310916) (lf 1008918477656555596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 131954281152576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 8707836055084459556872) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 1153051260133146692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452175) (lf 8855337962174994251806) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 140754333827084) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 1153051256509267982) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 1144021518340046878) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 9372026947921477763116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 1130512371275055172) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549875) (lf 1044917583902015510) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870386419851398) (lf 963870386754863158) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2072765) (lf 123157382692916) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 1153002877594271752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 1062940778772955174) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10847144907794593103878) (lf 1080981571400237142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 131954818023496) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 6789041407241773760524) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 1153056757825585222) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 16174817455) (lf 9371954882630858309662) (lf 16174817455) (lf 16174817455)) (node (lf 130855441318030) (lf 140754333892628) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 828743700665794580) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938911367) (lf 1008913530458210348) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 9298023799943902789678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 1130537660177088582) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 8707610890496253411364) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 221195) (lf 963875879145463872) (lf 221195) (lf 221195)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 972878680488017976) (lf 3187075) (lf 3187075))) (node (node (lf 1515685) (lf 1135030262339436640) (lf 1515685) (lf 1515685)) (node (lf 44535120453641) (lf 138552156323916) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 8781388846397831544844) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 9003056061838852423768) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 878296495940796446) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 8855247897879028072492) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1130504672546062372) (lf 1761491) (lf 1761491)) (node (lf 62129722695761) (lf 972858889278717972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 918829992434565166) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 9298167915131978907694) (lf 516139) (lf 516139)) (node (lf 778267) (lf 1130534363923857512) (lf 778267) (lf 778267)) (node (lf 1007723) (lf 8560172045895129923620) (lf 1007723) (lf 1007723))) (node (node (lf 999903581552427150) (lf 918844288233209928) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581245) (lf 7527172407557188288576) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 9076689904751377694788) (lf 3457297) (lf 3457297))) (node (node (lf 15772000427) (lf 17047249022) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 9372081019704308629600) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 9076861010750892507148) (lf 16040943787) (lf 16040943787)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 8264952079822667284510) (lf 15906218125) (lf 15906218125)) (node (lf 1663115) (lf 1130533257969762312) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 9076626824669780443150) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885804043) (lf 1008913529518686238) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 134154915709076) (lf 140754334040102) (lf 134154915709076) (lf 134154915709076)) (node (lf 16443662547) (lf 7305658333195195957270) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 963869287243235380) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 8265042163909842763828) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 6789041405042750504968) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 140748494864420) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15369347237) (lf 1080976073842098252) (lf 15369347237) (lf 15369347237)) (node (lf 15369576645) (lf 8265060189303468556360) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 1153040260990173192) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 1098987168514834502) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 8855355976573503766558) (lf 16040452263) (lf 16040452263)) (node (lf 129756131049612) (lf 140754333843470) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298240007367613317292) (lf 7969669061156398088212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 810742495423397932) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669491) (lf 7896017207143898185774) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1130531062973005892) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 1153040261929697302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972877333) (lf 12215148598) (lf 5972877333) (lf 5972877333)) (node (lf 4362592287) (lf 9372026952319524274228) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 675614716265152520) (lf 15101321433) (lf 15101321433)) (node (lf 141304358772929) (lf 9076861025044543668262) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503581351) (lf 1135024764781297750) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520135) (lf 139651399532616) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 6051207673089068548108) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1108004263508508752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 1974465) (lf 138549069316126) (lf 1974465) (lf 1974465)) (node (lf 53331750395977) (lf 1130511268676403222) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 7305793440084505690132) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543159) (lf 9371846805035894243374) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 127550328799259) (lf 15101272279) (lf 15101272279)) (node (lf 140204310323383) (lf 7305739405685070168100) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12617678988) (lf 1080969471201927232) (lf 12617678988) (lf 12617678988)) (node (lf 17114325151) (lf 9298077847537477845046) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 1107986671322398776) (lf 3416479) (lf 3416479))) (node (node (lf 1908921) (lf 16107724912) (lf 1908921) (lf 1908921)) (node (lf 48933703852101) (lf 9298167937122211463254) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145189) (lf 1153012773467504652) (lf 16175145189) (lf 16175145189)) (node (lf 3162439) (lf 8781713156148537688168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 819744752982736926) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 7084369473998944649260) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130522264732368932) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 140747421122580) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 9372026949020989390894) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1130534364192292972) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 9076680879959936892964) (lf 2056427) (lf 2056427))) (node (node (lf 15033958558) (lf 1008916280780783688) (lf 15033958558) (lf 15033958558)) (node (lf 2105537) (lf 8265060184905422045248) (lf 2105537) (lf 2105537)) (node (lf 7315693605) (lf 8707754990291166740488) (lf 7315693605) (lf 7315693605)) (node (lf 3424531) (lf 1062957271447371844) (lf 3424531) (lf 3424531))) (node (node (lf 1417261) (lf 7084324430306089467934) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 139654889193596) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712141) (lf 675618014800035854) (lf 62129722712141) (lf 62129722712141)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 7896026205547059920926) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 140746615382024) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 8560181040999756775438) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 8855401020266358947884) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130522266074546232) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 1153022669743390742) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 12080144436) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 8265060178308352278580) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1152999579059339272) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 8781695104366632828964) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 99517413499013) (lf 1135019267223158860) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 9371864833728054919240) (lf 15369543813) (lf 15369543813)) (node (lf 7986864231) (lf 1153049057083326472) (lf 7986864231) (lf 7986864231)) (node (lf 3326247) (lf 8707836089169320017990) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 8265105202209998159902) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 1130511268542185492) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 6789140490831622602772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3154239499) (lf 878307491996762156) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669463) (lf 8264961095818015064110) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 140750642249755) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1153055655092715542) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 1135007169977540662) (lf 3825377289) (lf 3825377289)) (node (lf 8523341879) (lf 7527136373262611120182) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1153003977105915912) (lf 843877) (lf 843877)) (node (lf 141303419248833) (lf 8560172056890246201400) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 100617059360903) (lf 1144031966183538774) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 117661435084876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 1153003977374351372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 1108013059601662032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 3557187603) (lf 8264925065921484406828) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 1130531059885998102) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 8781532965983954173972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435924489) (lf 1144008874291871788) (lf 5435924489) (lf 5435924489)) (node (lf 12953526455) (lf 9371864819434403758126) (lf 12953526455) (lf 12953526455)) (node (lf 123159866687688) (lf 17181925456) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365750) (lf 8707691955289546227748) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 8855446061760190873654) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 9076626821371245559816) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 1144046257687216240) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9372026971011221946454) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 7969876222341210996748) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 9076870070726705397868) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352149) (lf 1130537657895387172) (lf 14564352149) (lf 14564352149)) (node (lf 16175194345) (lf 1153049057888632852) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220755) (lf 11677491246) (lf 1220755) (lf 1220755)) (node (lf 2056381) (lf 7379517383576880857140) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130538762373087342) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 8560181053094384680996) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 680003) (lf 8265105220901695832128) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 972852292208951304) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 8560262135479863541828) (lf 3408159) (lf 3408159))) (node (node (lf 11068532865973856059428) (lf 8855211861385427648542) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 1130480481410842632) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722662989) (lf 7231862345302922264590) (lf 62129722662989) (lf 62129722662989)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 8855301933377975222302) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 828739305504964620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 1107963581578215438) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 1134993975838007326) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 123156845821996) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 1130537659237564472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329300533) (lf 8560181045397803286550) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 819742003734659206) (lf 1144013272338382900) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548469) (lf 8855401024664405458996) (lf 1548469) (lf 1548469)) (node (lf 17114587295) (lf 666607517010395144) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 1153051257985663012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 9371909869724328706120) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 1153052355618258952) (lf 7986798631) (lf 7986798631)) (node (lf 3522861) (lf 9003056051943247773766) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 12953444525) (lf 9371909846634584522782) (lf 12953444525) (lf 12953444525)) (node (lf 16040648847) (lf 1130533258775068692) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 7969732111551181389844) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961448981879698046982) (lf 963864884028997667) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651925158) (lf 9371765740242601426990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1130522267014070342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975162455) (lf 7305658340891777351716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1261038683465875464) (lf 900827140743299136) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575607) (lf 9298023804341949300790) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 9076536749378697986056) (lf 843843) (lf 843843)) (node (lf 9482770506746634698944) (lf 7969885253729721565240) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1368201) (lf 15033172003) (lf 1368201) (lf 1368201)) (node (lf 57729259987013) (lf 123158993305676) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 7305649320498383061004) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 1108015258624950352) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 9371729710346070769708) (lf 16308936883) (lf 16308936883)) (node (lf 7583965257) (lf 1130538756467507222) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 7969885233938512265236) (lf 1974385) (lf 1974385))) (node (node (lf 149538950184968) (lf 864786796906020910) (lf 149538950184968) (lf 149538950184968)) (node (lf 499763) (lf 9298122879135705120814) (lf 499763) (lf 499763)) (node (lf 761883) (lf 1130537661385048152) (lf 761883) (lf 761883)) (node (lf 9372058511608756486326) (lf 1153022670682914852) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14966579351) (lf 1144019869408149568) (lf 14966579351) (lf 14966579351)) (node (lf 175926223011896) (lf 131953610063926) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 7969876220142187741192) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 1153056756886061112) (lf 3244303) (lf 3244303))) (node (node (lf 3154468875) (lf 16912449603) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 9298240000213807661152) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1062926485121794060) (lf 16040960235) (lf 16040960235)) (lf 3457357))) (node (node (node (lf 1122313) (lf 918823944785068062) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 105564659515436) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449541) (lf 1130511269750145062) (lf 16443449541) (lf 16443449541)) (node (lf 17248952557) (lf 7231862349700968775702) (lf 17248952557) (lf 17248952557))) (node (node (lf 1482901) (lf 1135014320159031342) (lf 1482901) (lf 1482901)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 6789032397843495747592) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975724) (lf 9076689887159191650340) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1466531) (lf 1144024267454660680) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 9371909865326282195008) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1098953083654373384) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 1153040265016705092) (lf 3522847) (lf 3522847))) (node (node (lf 11611234469) (lf 7527055295275178770462) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296258696) (lf 1130493675550572552) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792429645) (lf 8560027918612425900046) (lf 68726792429645) (lf 68726792429645)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c101809903d9454e2b88f0aa1231edc4204807908e201c2a146fd8c4a18a437e9090a2a31b144188839908a20e28a7c7d1216145363408f0ea29744e471e514982e6016485ac59f21690f9e1f385d4a28f12441478124a28b0dc48a1c031070d450625b8e82a27f07ac182513d82e6167c15081a8a27705cc2d081a8a27312041c38ee2a26f00c40168e3d09023b8a85dc7110b4205cc1b990bb0db2155c248865d0746085489ac7d52236069a899c7b70fae42c2898c13d1da144be1b9859d09260e8a896c467098544ae29984d6a1ff43fc3cb5129890238f2106c20d04020c12893d11909ad449609c8e3ca24704341d15121a03a1f4288fc0792239440e4239102a23b04c4741511b8fea1e5288cc5331e1d445e10791169e0f44542e08f070ad2083c7719117885202ca88ac5650b81444e88685c0a2231704887d0af221b426c408510b86e215c41c351098f6e1f5c8575107827a3c0a260c7111e1d12fe25f84ed0981441623384bca2071f241c3510185420a3287fc7b7102e16f287ec3b907ca17042b48ee2a1f7167424c83a2a1f3057c86442c58b6201bc1db42c385860be416250f7807a42fa845c17121150a360b9828ca1eb0494007808aa1e705cc14a81a9214a170a878c83d0ebd43be25583b6a1db003c005811ea1d7002c090428d8b2a018c0d44289851a0bcc14450e982861b94282833d0e1a3fa40ab483b8a2a0e9c25c46c38a861b0c40388471075439e28d86490e3540a61a690288c5f049c585831314c1049e1868309061629aa091c127002e048a315c4070889151e31785470c55439637184ff014a41dc30281fb21c7213c3cec82f0f39438622584430136033a3cfc7c50f3d437e2c985c0a1bb1f3c85850db83b2088a86cc5890339435e23d84f8a1ab1a3435a50d38d1a161435a50d18222039c14582daa19f0acc1578304a19b02946ef50cb868a0af2864c0e30241431e2c084290c5d3ff611186e51ff9061e0b8803303e6061a862c68d2175430e07f8286a183024c06750bf812602ca36ec6eb0dd21cf236cc6d90aa21b720dcc5b3037142f6153885b90b61ebe42187aea17716ac38886d688e311c407b848aa1731b5c36a82bb09751a662348698a16f05f40f28026a16b0a540d450b380321582858c5a1215f0dcc1d0471584661c5432e50ad86e6019c1d150ab8f0e42a64118834a14f096c18250a58f862042851cc9f04d6310a7f9c6e31fe5428632d80cf0889427e2b086ed0d2613e21f8c3f10ba91d160048781108a1d12425c32d06ad1d3e425874f0ff2149a84ec30d0de50e161b88384a13721143e7509982e2061a379c6e30de5425e035808aa12b1b8c18886f2a11b1bb4846509386e215a41e88384a123080c182508f88f213e2846c68f09f1422e135856b006e0622844c56907aa1702843c6b10e01421628f834f0e41420e22b80daa0df41bc2935081871610b283fc6eb0a2e1b4438f507d82860cd40838156a0f70cb482b50798d5a1a9c2b050778626181437b5075861a13f428190738a5241be1ad87038ffe20043e044dd8dd60d0c289872f0e3e16ac18d87030bbe419a211c51320dd107e20f84dd084541c627f85f91fe541be375872f20db0d0c390506b893e41a63a88778a0cf1ba438087030d1a15fc2b04097803a025c09284b309f14196294870f20c73f9c3fb477390861dca830c34d0e45417e2b58186a0bb12a41db505b8d8a14ec2e0503f800a000481f505984b60afa82ac15b20aa033a82bc30d06b5415600e8120a0a72114408505181c60492391c6eb0e45413e23384f8a09b412c2e0481f908a207a825c783102541262c4804f0731411e3fa87caa08b056c08f801d019d410e0b482508f07211c3c150418d1a1b6a3c5c26705b51d363a6878a845708ac1128304a07f15a42e0903d9fc60e1a3f5c4f905ee053a3bac7eb0ee940ee203842ca05f40bc3ba47598eea1d643fb8528a0731bac0dc85af0b661c8a81bc65b206140d60bd81b8a067038c08f5031880e1122817c8570fed40b607e80f7004d40ae80d8528a0531bac28d865b0e41409e0bd85b503714096233848c8ebb20f43ae5023a0461c9c3958bc4a0472ef43928bc0903b20f440e50218642407e3748702a03b211c3e447e590ae1f923cdc84d0f35406e7f887f88fd7215c42447e990021faa3a8c7510fd140663e587f50f111c76375871ca02f17047f1c7c9108e204a40dc5431fc6206a80ac5df0c4d20a64148668a02716942ea48558af21ad42a885d4905b16ac36b482990aa215c41447538ea620b2808c2c705fe08ea807c17d02fe0c12806c6e9064a188c3824fff86563ffa805c7530ece036a804d00106ad1da63e080db0eab1d543b447a9909a1ea2803c37d06fe13e2415c82b0cd940162fd81faa007096c0f1831d060940067f887ba9fff095415348058f021f0e422878c8eaf1d5c3e147478e8e20142a14ffd8e1e21743d2c82f0f493fee11188290f43215c3d04ff981c6009a7fbc46709153fd60c881d49fe719a437b882b90563fc6426884a9fdf050c197835b02b23fb63dc8feb90ae1dd27f4c85f0efb20043be4fe790ae21527f2c54310223f8e42288049fc30d6c7efc85510ae1ee21afc2e703f50d761af82dd06b914b60a18507065e055a295c52d09b214aa7eec2cf06560d727edc40d0885) (ReplayFast.packedGroup 6 0x466a868d0a50b7d431e2ef8fda9a7316ac2ef856098db00e46369088908342d440bd0a50b811f2e88685be8d0b14741d0c407088500b669c8053005a0f6477183e11e06120469c8053005a0f8478183cd1de60ee41d084ab224d0e868c98d38805b34e41d08ec100b2014c1d08ec1005a1f2c2488d39218e38f43428e83096e01e47868841051e467c81943a1837a0e82116c3710ad20e1a016c7cb092200b47818d3900a63bcc1b9859300b60e8c3e887d5108e1fd43e48815230a3c2c09c8e3d00a612141168ee28f9700b47818d3900a60e843e590d11e1a1644881913100f206f48288ec1051e05cc02c81a90f2e1edc40b9196a263440c02990d11e1a16440168f031a723bcc02d912f0faa1fd440a9129a1124614892d1951dc5440e69c802d224a3c0a868c7cb074234e415b90c71c7a4144038919ca18f00b478181391a711f2e7418685805a3c0c0998d3889830dcc8c543a1805a3c0c8988d3880ab083c863402d9a72014c1d0802d092212a42558f0d1d06015c0988ed100aa210486e405585424372016cd3900aa00b402c90dc805b01541d08d3900a61a1474184c11e1a16443e58e3d005a434287ec1730436069a868c0531e1a1644893805307ca43f47718c6d90260dc42b491028f9701e40299051051e0ad4760817303521e5c3db881722a61702260c3a10d0a3a0c03c805518da16c48bb82b70db241048288125098242141b582db063e4342342c05322863b042ca86851e1a44043cb87b7102e44d42e04685a2863b0469c83a1025638f42d880530b2a449c1f28ee306e215a4018912900a616540b991390f961fd44068795034e0a3414786d90db613043428f090c66150a8a1c1bd00a945061b8822d8ad2450a02ac0531da20e842dc914b00aa16d40ea4055874201e402a8f0d06f634e41db813707ca38f477180312281015669c915d00b2015c02a8ec11d0637ec11681b8a2bb0e842d88d3900a604dc0988e3d1d0601e478280e307ca0494771828f05760dc42b480311d8205cc2ca915d0351455e0b981a8a2ab05cc2ca9166a26b159c8d0511d8bc645521d0cef307423b0489a87d50fea205488e5135a2da34e288ed1a300a50e8677981bd074143760de8ec09e0f05cc8ab821b22690e86768911d1d820e847418d3900b6014c2c981371c7a457c00a800b00e237ec86e919920a63c1a8afc0e300a6457c3cb87b7102e454c86f43a19a72016c029859306e6460c3cb87b70741447669c805b00a6164c1b9911d09220e8c3ea87f5102a468e8c290df23433c2c2b4847f1dc544767688d39223a3a0c03b81371c7a43248cfc15b233b37ec0a49198a3371c4436a519981a237021d0c7d7074106e603b817b057606e282dc593215d21062ca817303521e5c3db88171082416a29cc5390b7d465e84485c11dc6159c8cac4851e1546460628026a31712541d151858ace437a8b9c593221d45362f084f8a283014c2c883e51dc60dc41dc91850f961fd440a90fca253014c24091531dc616fc81ec371006240f288fc65b20c143be3cb85430f6e203a029d19500a5424603c90ee88ef11dc27c443d887a13e2782c37b00f212dc1db40539da244a4029806f1e0a3c0c09d9191007e38f2782cf052252014c03790ef2315014e7688d392252447c8b98ec11da234e478291290b4e0dec02983b9076e12448a091971e164244786905d1e060f5c771914d07cd424602c859f2121465e894805307723c142d38579229a1752832c50520c945ce78281c51a723c14894807b22e63b428c0c33f058144a68c0919500a63bcc1e591291e05112e20384f8888f111c277844a8fa7208c3e983a4a32b073c7824821907a20828c9ce3d02563a0a8c8c053231f0ee404548278c7e1e5c3db8826906f42d434387970d461edc41b518d82b604828afc06722bd462e7688053077245f474151898086022a894c05307823b8c8948ed08f63215c3d882eea25304dc894514b9d06447676881311a71014e782914b00a6073c0378d3900f244721f3c5a707cd461e114830480a73c148a581cf00a545ee2888534a20f1a3436a405383a23b447798d3900a6441a89bc49522f5014e7688053223a01dc760913706e604dc71e90dd108a1f1c8c2d153227145ee1b985a122f6460e149913aa297452c8c0cd3903a23c12899c06701c644cc092517da2fa022a8bfc03f0115424685a86870d8a42443cb517d807e04b471e517580ce45d28bdd11b0745457e89d90b5051e457c786517989e613bc25c514f8f92211c033914ea2d300f4045514ba2963c128b3c2930351458e1bc804922cd452e8b49163229604dc71e91538902120c8a98ee2a2ef12b415b8122a2eb44bc88d90b582e642d28a0c295052645047865173826204f474190ef1e0545c62ec860685670abc159820ca297452c779917121de45a28b8ce830262458a877c5a706f60fac877516f88d613e28b6c05b2161452e04181c122963b028b5c373054243ec89d911ba2361f528a5c05b21ba21143e3914b22d33c0c09e9162a2970dcc8a59162a2670a3c899913aa2cf10a41cc5165884e13e28b1c1cf1da10f9e2bd83e6a2c3145427c515f895a04928aec78f108e1f248a5c137229544ce8998796a2b714bc26b515986e20e1a82ec37b0b4a0fac82e511da23a3b428abc599215d44268848796a2ab)) (q (ReplayFast.packedGroup 6 0x171429b85c2a23301bc78150fb8a3e059a87ac40b013943ce63584f8a1cf3a141e28e80a0230d1480850dd85260a5474550bba176071484b806b001e049414790e71e0600f401690dd209243946f950dda1ba37e2873c06b21763c0c84b8043005a3ffc895802d1e020eec77850d99bf20eec6fb50bba12e00f40218029001e01ac0168125051e436485d8dff1bf236946fb90450f8e1f0c76081bf1be542ee86c802d00d6425c021803d001e049414790bb21ba4124872c0d3037e36e286ec0d31b7d4366016806b212e010c01e800f024a42ec01483b71e0a41b42c690d91bfe36947008df70cca41147f19070a1b30a3c85d80d31b8a36e46e38dbd00be455c33290a520e142ee82990b981a642e281cd0391dee0f4477050b99b8a0f446de4ee787b60f3c77350b1a03a4562843c28f20a142167f58156a0ff103c22450778b2a069a838c5690b7d41b62d683b6a0bf3b541e28ecea0ab37fc1e28df8a0a737fc1e88df6a09337ec88d8ec0a08b10548495039878a0eec77350278b020e62802c4ed09e61112801c415006a15a480b90929e0f3c1c77a83c51e213ffe7ff8ef507763b927ffc3cf07863b82786c5110c553c2672083c51c753c1e1ed83c31ded3c162da83b69e07169c1db4ef38b5642ea37ec57f0df9025e00a80969dc716cc85c4ed180e243d242bc59521e5213637190709083165442048438b323c1a41fc067226d20be18990e4904701c4822481980e24152407c17b20712036189900490170f248c2480980ce45aa400c37321f51ffe03391828e2b19e438a47f582e2417a3f9c6e320ed137637490868847137421143f18af60fc20a9c14302a505660a181588df31b8c37c418582e206120c5c171031506260b8818887070dc41c1438986e20e223e2c2cb1ffd055e0a1815682ab050c0aa41ab82e606aa1d1c3730745069e0b981a6834b05cc0d2470b8dca1c2a386c6e50e191bd637186f4874b0dcc1d246f78dc61bda387c6e50e1d1dfe3e2877e8ed71f143b5476f90021dba048c80101211f8640087fe8f6f20043f0474b8f6e1d2a004c7f500111f563fa87d48fbf20bc3ef47db905e1f6a3b3c82f0ecd038642180e08fb3210c3ec47ab90861eaa3b6c84d0ed91d6e426875a8e9321343a447dd909a1f722eec8570bb913ae42b84ea8f5b215c3d647f1904620fa2eec8190bb9150e40785428fdf20342a147b59016150a3d9c8090a8513ae3f784ea8edf1fcc275476d8fe213aa177c7b505dd1d6e3d982ee81c31dbc07047498eda0382048c75b012100263a480088e971d2c0044ec180ce44ea162c37b05893a0e0bc90d88d331bb434c41878ade061a71ec6eb21cd37ee03390b09b831bac83641ed82fa07b238dc6eb0e351c7e375871e8e431bac390419d82f206722f4c6ef0bd11c0637487008dff1ba437f43b786f60eda132c17f04c91c16374870487330de41cc4c6d8a36447a422c5b11e0920f60be911c8f930d2483f478d8dd642121cfc07b204d0e1e1bc9048835301840338df2811b0bfc17d82be80a7164c1b99113073d00b601680531de60e1c03381bf1d81014e01681bf00a600b404683e91dc60fb478183b91d8216543e48c6d211238f440880e3108a1e34029859502e600b43e4806b074e3a0c09081a902b6017c6fd408d811a414c768408d9d820dec01687c900d620f416283b71e1a16b4784808d1bf6022c007918c907b1f242558f0300a63b042ca802d00d6022c021803f1dc638f43afc3d518d9023601687c900d6017c10d90b50f2220f43af808b001e00f40908dc102a2023240bc59502e6205c0d44e83805a0fa477183ed1e060ee41d380530b2a0a3c01687c900d604940718c6d1c791f260168e83200601b486e8ed1025a38f48bf90dd1da23a0c09a8f03005a0ee41f687c900ca3bca86ec02d0386400e8019053839a00b2801ce831d82018c82983b91da200b4760806320060e1a829c7c91e063a0c09a8ed0845b00e411647c99d06414c01683871e1e3c343e4805321ba44462c888172201414e1c38e831da200b41f6900380de45f2787c3ed06f612a41624f0b8bbe18923e9c15102dd0e1e01687d31e060e1c71e813b039a3b423e7c5932286414c86f408d811a02fa1c3c02d070e014c3e78e8300d63bcc2c987d31e060f240719143108a204489447cf80a63bcc3e98f0307920e1c09787cf1c7a159c2b491248fa700b40e687d2908f16048b147cf82e6164c1b990df102221143c687cf224606a241ac34520051f4e779802d00a63b443e983b9077e3b8c02184811c7a04b484b8e828fa7014c3e48846870f0e1c1dc802d1d82014c77983bf1dc6070c768859307923c0c2408e3d025a3a0c23f8f0b04de1f241b98f0f0a66135c24884ad1e1a1a1c35187d310690e1e0168ec1070e070c71e8ef31da2444478181351d06038c89787d50fea205489c8052a22338f48a98053108f44447794387805a3b040e18ed102763c0c3e49119070d1f2689a8052870f014c779859306e600b486f88131022211c42287c90f9e0e8c24884d707e63b8c01c83868f2f1edc3cb514b8e221b628a3c34b02dd450e0b983730f1a1f3c0d49147074544e62c99128a25f00b403680530792164c1b983a3225e124478682bb02490aae1558304a223164c8885131880e10ba893c043221b01a404551038b56) (ReplayFast.packedGroup 6 0xa361f6828c88770fcc146c1351d8506a60d4828d039a3b342b48c670b2a01741dc85c1102e4444408828f1dba1f0c84d81a71bf6086c7678ed90b6210ea146c05d0772455414987950faa37ec09a828d07da414c770428da0a63b920d4c05d039a0ee41f483f303523b3c76988091bf6210c8248edd21363b6414785ab1022202c8208eda835301748aa87950faa37ec77a4055839a071404383b9005a01546f58df31bfe37d42ca828d1bf206a46dd8da50fae37dc2b4884120920a3c092812301ce442488781a70a6e08546e24dbb851a37e41dc87d71bee453c01a47d7839a37d41468df907720fcc6fe8e870fae36e64088daba13637ea3ebd1751c0a14dc32f86651c023bcc703428d8b2a021c1dc83ed07d237f46fb875f1bd2038c092828f207e414a02ac1cd038a0ee401680551d0a39ec73e85950fae0a341dc8e811bf6426c408904921ba0a3c02f8e850a6e197c7798e8c8faf3a1473d859500be073462483b907d23a2c73f85b120a60a3c146843b886a10ec27c822d8d261b6a02ac1cd038a021c04483b91b5636e402a822d18e23bdc7628ed500c237ec4218f0920921f5c78b828f052a1e5c09281231e32069c00e80e701d216ac6dd422d845a3afc75e80611b87164c8578569222508b60168f09045a3b3c7668dfb0ad241243e8909b051e4074408812520e2007407186671c6e3b5c01c820f1b8d08b602f822d024a0a3c8ab87950f861f544088dfb1dc215a42e0422d80be039c071822d22ae069c85a828f042a086c6e181229b8f0e1420880b29b87370c6fd909b102237148388eef1dd6452c7784dc5805a197c3338dc50db21bac1a7820d2085371678e820f2085370e77f8efb22963c02116c78f0f2a40743ea8dfb1dc208b471d40559b7236ac0e681c5010e02241dc83f300aa31c477b8ec51daa3c4403091751bf6210c78490491e321f5c78b828f0b561e5c0928123034e007407380e91b77085428e862b09f202cc2f2824b041a0d3c32e4055839a021c04483b9005a01547678ebb0b2637ec824909b051e2044092801d222e36fc76b405587e60ee46dd8ebf1d8601842c990af213620444058537222a3b2432f8ec700aa1bec7654dbb9e1236ea6dfc5650cce16fa6ddc087077236ec1478dbf024936ee02f881722ae36ec2b387950f861f544088dfb0a6e3bf432f80550df63c026dfc05f01120ee400e80e701d2445c6dd828f052a048c6df8dfb1086426c4088537222a197c78e8f1b1de63c7a6dfcc6b02ba057c10680b3084e43ca6ddc05f102e455c2b287951df21f546fd4db99b5607340e2808701120ee41f683e91b723aec76a8ecd00be15a46dd80e3024a36f614788169b773b542ca91249b7300b46dc8f11027605247204db99b723b0c09d81491c6936e602f85951b723b942b49053051e04942e0801d01c6204c6de8e3f203a00e48494db98b2a017c09d8db920a636ec8444db99b72421c71c4dbd8822104c059820f1e2536ee1478811024a048c3e180e301d2069c618821b1c86147421a84f89b73205c6dc85671dd936e62ca881722ae158c2b287c31dd2204410785370cbe19947758ef10bbe1bec3134dab839a07141dc802d200637146dd8dab01a636fc6dc8dbd00c2164c6fd88430ad2412484d8dc710820a3c4088dc920e2197c7798dca9b570ee404383f31b8604ec0698dbf1b7244cc6d54dbb81a636ea6e2c0d31b89400e0e681c5010e0ee401683ed07d2411480180e3024a0a3c069905521c9400e6e190031d763b5471b85950ebd370e0698dc2a00704ec71a8dab1c821654801505580be3714829c569102d41160698dbc9e0f101c84041c5837e071207cc0f901d93b9e2b385c0806b00d48224e898d1a440a0e2c1d1038936be8ab911b0745171608683a2838b17146ff90bb038a00b46f58df31b5e37e40e691291be936be031806f058a41b47028e010cca215c0e68df48b8b17140e290bb1b5e07340e290bb005a3b9c01e808b002a01742238e8920aa14740b3862b088a0d2c1a780b30bca0524125865d1e0e16342d590af0fae1e5c82987ff10123b7282aca25021a0524783904920a7439c75d4f07a26e3b3a744c151021202f47448aca9dcf034c8728dbf225236ea744c243047a05bc78680b29d0f0a3c8244daf805a3a047428e7b1bf6164c84d881101a636bc86f91150ad23a1c4238e7e8b8b071485d802d039a01bc83683b70b1a0a3402e82c522d2022c02180d321ca37146de8dc91dce36ea29cc51d068e059a146ce851cf63a2402f821b0cca069c3c887c31042204429c863e838b00b4783828d1be601b478281c520a90a3685d8f071bd600b42e2828d223243642408de903a604b46fa428da0aa37fc829806f058a41b42ca847f1c0a380470182a10cca159c87f828ca26f04b471d513585e20b1a873c12d1c6942e6021905f8af60e6281cc64d088d3c1e0e881cd1e0d3c262ca85a11ded3c1e0168f070b8a42ec87390390902417c0968f089e0f00b40378f0322d2022c02190b88b8b00b42e281d11e0d3bd609a8ef48b8b1714897c043225701bc045512985264122892cecd1c6e3b543af8ed2a2470974076511f8cea175288ec5a5220d3ffe13080ec9d173a1473e8e7f1d1639ec2b4805f10813b9e2b488408b8b3ffc0378f031dce3b941e88f108b870e642c2848a8a6f))) (q (q (ReplayFast.packedGroup 6 0x1582884c6a90d5e15827f2c6030be63f92881c5030a0a2dfa847c3270dd218642038705211e10aa874d02f0a55439e29580db0ed71dac40150e5815e053a86ec4f309de12f286cc15903fb40bc29341f983fa0b840fc50bb9fce3fac19e8f8502b218c4857c0b50899424e2338515074e134441d84bb0d6e0404874508786820d3c3a050839eda35e41e08f8aa0ab0f4c1e88d96a0a73dd46b383df1f0541160d882c28edf1b8c3b74fe59fca16fa821c4a5088940fe1938700a06b0c2c78450198b0e06723f9c4fb1d9a1fca801c61908553fe60d682c29fbf1cac3258fde8edf1dbc37b4fdf869a1c827eccfdf0e193f5e0de823a9fa71e8410e4fcd83b220ba7dfc46f01d93e8e18d901e9f0b0cf4286870e9eaf17f45ca4f2f881e027278fc09f03e93c7627f86f681cb1a540724f1b9e2e088a78cc51b1b813c5e3be87a69e27136437b4f118b0e160c3824f0983b207ea77fc60509fe1be277ec327203d3bee27f87f29df318c43874ef7836e432a30bc0090fdd183636486cf0c2e18342b04ef586621c323f4c7e9093d3b3e1928ece9de706341414ef18c6a1c3a3b7c76f10a13bbe80486f49ddb1adc08082c29dd706c415e4ee9a0021bda772c7b70835216e42d870c9dc33f9c3874edd84c23b6e23580ec9d9f1cc47674ed9831a0a1276bc46709753b561d885609da718d44144ecf8c36407a766c8510fc2148a414c8290e1d3b2619e870d1fd20562763c6c117a53ace27184209d1f11d427c4e798d821c323f4c7e910bd1ede3db88509c7f213c3ef84209c7701348134e3982021adc1604d43814a02f40ac90831a531d9c3bd42ab868a0aac11d405780ae350c03380651a51350e02b8d4300c634b202bc05700b2016c7474e2587de44626f3c03b1cfe40648854d9980e23fe201ace3f1c4a38ec01a8ec881cb03941324035806a36647e983cd1bce38e478e423980e608e271cce25006a36640e381bb1eae3cbc09881371d6639e40388ec69bcf389401a81811bce01cc0ea8e3b1c4a08d40388eb3006a366409581331cf23f341b484831fb219e429982510e860c8c3824de7806a36647128e3b1f7e035c6f38093046a033c0a48e391cf13b2e2ca805920ee455c12a833305df088c3d282ee9d9310fc7d14ec781c6168401a8d9900b238940ad918d206636be248828f1b5d3b162ca90889d0b1ec43cc81fa8f171e2c0c44e25806a36647428e249d8715d46f94ebf860a3af634882649d0f07b418245e78bce07b2742c0d51f7d38ee01a8d991c76379c06b8fbe894b129c25284f89c7738fc7e980351b3238ec1ef8fbe9c7738ec01a80811b3138ee71f8fd31c763c742b58e851f463f5c2c780351b323efc33280d50b7e389440880750f86052473c81371c723d5c74390c09c7300d46cc812b1c713a2e10d90769d0f06f410a90771e5d3a167df80351b32016c7eb8e3f1fa610ec2b58f1d1c77071c71d443b8b1e10ea21ec437087939fe1368e7e9c7f38fc7df4e818aea0e1271fc0351b3238fc06b8de69cff15cc0c44e7d878242ba73dc4090bd1390e12d82c09c7f073c71dcf57006a366409b81491cf138e60ad8eb28b7716ec1c24e37807209ac0c44e3580c60a4c8ab4dff9bfe204a703c46722c138163e6874d031136ae6d587809bfb01a48b44df98b46447a6fbc575213240648ac4035806a37f2030c595209900d603080351cf207440e681c91fa63d5c78e85952116412c6fb406180c23efa6fac515206101861dc81d11fa60f141e88fa3225e3e1201ac0351f4601bc6fa8fcd07da45fa01ac0351c4a01846fa8fcd037e3cbc6fc917f039a01ac0e881c91eae3acc7e98f1d0ad6380c1df84811f09380e14988169bf337d47e683f31f0a0fdc7e980351c4a01841dc8dc29beb00fc01a8e251bf23acc03580e31bea3e8c030808b077207440df81c91fa63cbc78e856b0f9d380628a84b89bff1e0c0c44df580d606fc0458f2f03a20ee41f48df51fa537e60e681351ead00d60e88fd31bf23e1401a83d11f7d00d66fc80351f0937e60e88fd31bf206fc797912707720fa47d18db91bed37e62ca8dfc806b07440df8fd31e5e37e42ca8de71bee204c80e80351f7d37e601e8fbf1bf206fc0e48f2f1e3a16547008f8507a237fa700c069231e15ac2ca80690b7e20446d58fa307d2022a6ffc03b0ad616fc409901d0f060e1484c841103de43da6fec1bf1e5d37e63328fd7037e3cbc21f8fa3078a37ec3ea88150b2a37de0e48f1d0ad617026facf850ad216542e08813203a072478e8df38076456211cc2390b5e40d26ddc0270222033a260c0650981081e10385e31b7537ae293876d0ff137a612d82829b970524144426384c61a626e4c1eb0ac113b627684f3089101560df80549b8f153c3124dc58a3a059a6ddc09503d916ee7f185ba9b4b14840b7484389922f4a405c34702dd1f5e20990928f97101c215428d86920c120e2c06322a906a62b4911080ab074402a405d9b7214da02ac1c50772073402a805d1d8a3b548948ef7039a3b541f681351e21017602a81cd038a0ee402e8df31bea018c2ca915505261e543ea88170772159c2b48e031bee11fc1f48dfd098237e202ec055039a07140d48ebb00ba164c1468ebe887742bc33287ca80bb073475d843b1d7a15a402e83b90b82204484d87d7215e3afa3ebc1cd1d76) (ReplayFast.packedGroup 6 0x1a6c38cc31f21851c5e1168b2717ca49943a192110e861c5c1288bdd031a1c6434d91ea8e330c3491b835b0f763fc437985eb24020c3491b835b0f763fc478e87b90f5a3fac93489bc8e2f482438b87190dd61b24128825b0b560c74807830503ce3b64803926f8d661582936c0bd148148263a19208901f030c01340738372203c03990faa4d7067c82c42398472203c03b8166a4d30b3c5a452678a361c7a932d1c317c9498e17f82f51b91498617f82f50509497e0608026a2670df4899525d9186231c2b0525b859e2d5a92cc5fb151d495e5de91fb1539084618e80ff029e084414445e9881a17a292ac25d004d08b61168b82a4a30e2c8f884869313087414c8152845b2f945938989045a19cc9285253813e053a928c67f2421493e4e089c50c15483e367920ea49b07a401347558eaa1f02116cbe5164e26241258649048a493416a851b080e110c1d483a70dd644c427c91a3069e08b4391524d861a0b241ae87bb0f3648f2925c4f30885492618f825b2485491e2d8838b07f9025e05990bf012e059a349c6eb20c213e42d88693095e1b6a922c1e90475490e1a686eb0d9e1b246e45241809210026e4d00f1b920c1291fc25305fe0a940cf823aa47b2b9454f8bbf03b2478a91bc32d246d1836324851b06921834391523b8d361bca91cc25d01ea3b6a91bc32b156d48d607f828aa467097c182523186f20dec1fc522f817a0562916c38f0d66162a915cae5017a290a914c5490a8a1b6a913c81d0f0948961d583faa2ab0df48aa5223a2be41f2910d007216d487e00e8124a3b71a4c2b049b980d243ea4c4cb8305920c344dc85eb0e8626242a3835d0f763fc4379869b05aa0e2c07f9019091a05bc23491b323b61e324c4c5eb061a0b241ae87bb1fe21bcc37b869b09b213fc16a818d05920d743dc8feb063a47bc4c38989169241f407f8a2d051646cc3c6825f0b56177c36d85610b0240624dcc7431372482a90ec38b0855486e04c81ec93730b241ae87b90f763fac3d68ff120520b540c689b9240226f61868f1d0dd6261c4c48b4915a60cac8ff8a2d0a3e0d3c8d9878d0b561adc18e80ff029e486c10649b9861a2b8c5ab832d23fe290428f91b30f1a16ac4dc91ef177926e635b8b57137a26e418e84ff0dea1a6c07f814f0516486e05480ad04a6097c12e82a70db6009c08083ad09a23b5a90cc51f069e1c8a90bc6a321521ed290ac0ff029d484e32b8560a4231e340b7520f8d921582906d1af02dd482e8148250a3c718148f15209a36605ba903c75706b148162858158a407027c8405201816244c28ffc0bd235547f63dc8354a3f70c3477d882f10a60b9c8fcc75706b547de1a38304a3eb0e2c3e551f3821e142c0ab482b8bf211644158f1ca3e313cc21551ef863a03fc8f6c0b1029d3c762fc8f1ca3d703fc14451e9832615828f3c27b0425479637785e30609478e05281faa3c306041298284a3bf088c3d087b8a3bb190c3238560a3a7145422451cb874e12fa6a1c3391a8541963729064a07b0efc81e443b878a10ea8c5c67f2315458e2ca9162a23f0c3488f4dc3877e370a778c33b1de146662b3914ea31b15cc8cc4e7d80b639f276cc31d1db13a2e038918c9bef016474546e7807637da070c14501c1177637385dc8e9305143a44091828e02428cfc50d23a539e619b8e789dff14448184e8180763a02400c3131dfd01960328800a013402484a50b98a3a472a782c583233d0fd61fa90b89d0701ec782404f809e3a0a69cc3431b8234e438f51db8b561b6a8ecc33d1fd63f9c28691d302ae1adc08084bca3af13ec22a8528a3ab03f40a751d3867a1c328e8c1ad219539e62848e78a39f0c2c1aa4fe58bfa3f928e6c50d1fd63f9c0ab82970e19472e1a580cd02cd472622184f9238f16c425783b6a38b141429351c38e8640a28e0c1070a5914e608d8538a0d741ac0ab51bf9fce1c3c38584e705361ec28dec1591a5203728ddc50b0212055a8dcc4c90a5546de29391b5a0c61c328d9c51f069e1c7a8d8c7030a5146be324878ca35b116406d51ab820e054a8d4c4cf0a69468e8d18448a34f188c80f51a58eb205628d1d0c100ea110a87dc34f21f54686176832b06aa0a46148821ca33f011c108819c884b109427c503d8ad240f486f507780b241da712d01d1d850fbe712851507de42e4233844aa33b101c703505180d641428cdc109021a286a8ccc271031110ee033843aa32f071c14350b1807642c2868d0d1034d04a60388128a2d715d48b55195807615d484c50b3803642ca71bc5751c6d443e8878ee6a32715a41c2502ba0561bda8c7d01b0ded462e37d918586d61cea8c1c2a1092e2d4a8bec67d0aee18a28bbc3b922b145b64029098a2d700ec74087cd0e9a42628b3c50d02b1458e2b285bea2bf3fb41ac515d8f3a1efa8aac37b08853b262868ec88503012c14051538f06204c2de514f8b2217028a5c54f0c590e963ca87d50749450e33085bca26f062c89b8788a277010c01f8488a27310641ec8384a1b3141c86c5137a08e0e22899c37b0899449e197835889bb0c8426e460b8c1618542b051258b0215fc243511f89fa402437b5039874e033481c511b86560a8c88cc3590f5e1ef288bc6ef0bcb179427c511382260464013501988ce1344244428185024062888c37906fa10aa309c6130c12)) (q (ReplayFast.packedGroup 6 0x1df48dd53278dd246728dfc33b0f4246fa96cc33902860d0c18a86e3062607645d08dc10f3218c493b822303021e8c96c8284a64b0cc41ad46178346068430b532380e2047a152c3331fce1eb415287b0a64307640fa529b84a64a6c0fa531f86661ec298ec51b0e42193c32a925ca5a7096c969531b88263a0298ccbe517ba0cec31a8222a62f117c06f531581a619a23a2c74503112006189880121c6478a989c51d20614c462d886d6a61f029c54f530d86660cec5ae4ba186723fac3d08159044614045d0518184b64602985c5fb0de54c2655189f51fd22a72148c7770ef61d6c3d28290a60f0ce419d8a46a5ff0d0c97f530589ee026c2068e86a60715fc2bc8682a603112432385610c16161421552ff8e5a49d291ac0d71a1d09de19d8feb245d029e053831d25fe1c140c69301246a0c7413b820f029d4c06053831d25fe084438252ff8d62029a97ec76701bd4bee4dc81d525b7168c96d50af8fba1d9c21080db080642ba835c50b20d54bc632792f0a5f316e40ea522182be045c0889220a5ef1ba48d9878d0a3e16ac94e52f58e5213722d7c5af0cb94bce28d87210e3e193c90752f18caa4422945c6b702024a2a04ec0a901394bbe3188f84a5db0ea422352eb9746101c96b52e98cb608ea944c33d0a1a4a247c252e7819a08ea972c3bf1ad14b8e21f84bea5c3096c15e49b980d626e296fc80f1b894b76203844ca5b7169439152d984a61d6a96bc3a70a2a110a925c51524954b5618284f701394b162d286d6a4b7003406751f9a3f22ada927c6311e31043e285833d1cf2043c94451f996ae28645ae8fe986721d72775c4030841079e0f385e8832f0c740cb80fb05052e863188720814f029c1248b82971f01ac09242018402459a569c00f02491e161dc85c08ebb18d491782019fd23e120ffc1171dd5029e1a980a717c5066e8fc8852814f08f4186824b014e0cc41ad87b90f763f9c7f88bdd1e3a066c8f78ad283373c7477884d90dee2efc2f592008217142477840a7863a0634053825b05aa493a053c24b061a48dc053925b06b61eec7f88f1d23de49a2053d23704960c341aa87bb1fe20634133819b0216073c0e681bd03fe092c18683550f763fc43a187bf0ece1ee4133831d03de2e3c6cb8c19182e35046a5856b17ca16540b781850f021e143e1875d014e080490a4b8f96ae3c748f78b48821748dc125830d06aa1eec7f882670336042c0ffc08517423c748f78b8e8217092c91b830d06aa1eec7f8816f031a1d0c76f8ca519461efc3b387b904ce0c740f78d5903a206fc7aa8f250ad616540c287810f0a1f0c3ae8b5917ca029c17f81fe814f1eb437191b3069e1adc18282530f620a9c080810b21f6069c05a81df01b2037401992c5014d4b4e08d82c0a5a3041c15352cf813e4852966c2d5063a063412d924ea59714541a486d125694b261a49274a58f143483e52c589fe105c37b52c3a00a12ea960c32b059e0d62855d0ab0d454afe28f834f00e54af65738a4523fe2d6a95dc25d01c60a0a95cc30d0de94ade3688722a56b19243914f1b8c6a3c6a959c4e70e194ac63dc835ca55f116431a8668854b0a9438552ad85c20d52902d20503e94aae32b9060a55340d4185879b25094a9e1ad830b153d4a9622c8bb2a5471c1488481eb0bd1492e92584ba836b146c32a81b50e4616940ea515da2ba40d2950c3a707f54a7e7f580bd131213940ac529da00e419a0c8c19105054a6e0c0828484731adc636407380e608e490c52758c9249d294cc51b20614a5e3928be2a52b186480f52939e3a2efa948c51b0c92468a947c0490911481e9038860a51b0e9c223528ba33e4a267f481569c73467c71c8156a50714743269282a50f13cc21852858f760d6a941c0cd20614a060bf9254a4ff1064799527d8dde079c182498982863fac3d089890f6148be286922ea37f46fc10f47558eaa037293dc3a707fd49e6520880d13e93c7e18f86e30f361d6c1298f1ea4ef17ec0ec81f6a4db49b457152758a361c8278fc28303023c7c0a7500ba0161dea407c0c9101d47262f586f285db40c420380c923910a961768219054949ce19c8158a4bf3fc437b519181964642063c0c724bd49c636882c0a4cb066c5c1524781f64392902c18105051c5e05e83392409173605a90fa8337066c0b7427ba182002c85f419b83362f94593822d0e2e17343249219069e147c375831f049609ec18292650b620e9c92386daa4cb3f6c22380c303d909ee1a786eb063e403c28f8649243201cc8aa825f04ba499436d85c70752111c06480c304f6009c04481d4a4cb0e9c2238443104613cc26884ba83ff07fc927c0ff0505491e346871884f70c7c1a7851f0dd609ec0e48191029e491c04b524987164062916d1a321011836196907b03b23f4c3dc45cd8c9205bc28f92190d9e1b248aa85cd153e47ec5df8407249e48722e6c34904b61bac18e900f060a18340f3920f0b9a0664916464b81ea03ec013419b8e2e2c9c5f286eb069a192c0cd851b249231b2349c51b080e1a4c221524982de08f481c80cd217240c422383ab063e03fc092814f001e025a908c2cf16b148267f6815283371c5c5f2822d164e192c0cd816ea1873fb41ad419b8a364554636825b069a033485c84490576045c088840f04760c7c924817d004e03ec0cd8282937b) (q (ReplayFast.packedGroup 6 0x1bb491945e7808a011c144422d9c4a204a04cc0990bcd087e11683210e8a05bc10f86e9069e403c40080a717c1372e1a7851f0e4643ec60bc4b7088d087e10f82d5261e2b949868745045a0c845c18c170e0a17ac96792a8982f1ac411648019dfa4bdc2ef878c8e8b08b410f836d09b908b610f82d517c6087c3a2816910021c1c133822d182e48dc0538251261e087c164831306aa1eec3cd91af0cf20bb491e4c178e8a2f9e0b48b8295cf26e4045482f863e491a176d2190a3e1bac176480197c62f945ac874502d22b9498781d9014e20bc18986e3261a087c39e81bd039a2e0c95387b91fce46fc73c863115ce02144004ae79a96305c10d87b11a2e0a640ad8d3690032efc9758bcc8e8b087c16c816e843f20043a28ae7014e087c5f0c72504a12d5e233848d091613444234745900228643a24ae988de13e20c8c31f01f606423a2cae5063e087c4008ae7261e07643a0930d17060c2c52392110f762ba49958745014a2efa574c6b11001291e185835a844307641104a419fd61e840a9821d0202067c15e4221a60e08845214a1984b6252e35887189003087c5f088010e8523be3bc8773028120065f1816915d20d0c0538be115ca1bac18f930f03b20c4c4a585fb100223bc1998a1904b62f9a477c3130dc60c7c90a809f24f21e7442786f70de6137c34d88ef1d0920062fd831303b21b8c18f8143017a0ce45208849109e1ec43ce88009483050c18986e30dee1bcc26c869b02b21ddc3cd875b04a6291a4a5c31315ca07643718be115d20c7c520926d02860ce46e58799242a03fc4a58f1f04b61ddc8ff8b569b970ce40a18feb253e1ec438b815316ae094c5e5810124e12f9e90a87191296438c91d4be195d2087c5f092968e8b1e6c0fa81810e8a0a240a48c1e97c32b9410f8ae90e5a1c1c133926517c24c3c0ec882f0a3e1bac324921905da2efa5f0c21f0e5a05ba5d0c449088e103476a4ae9843e2ba40b4873c95d32b9c0b746f98a1a0cf437c4ae786de087a37ccfeb1fce38e210fc0a7043e094410f920d09ba1be2551c6b7098529d6207844c8df31be45f248ef84a61c6237ccae50df2029c54f88ef0616076419d86e5264a1ee438c825304b61ec49088ca28e8b1e6c18f874503ea30740c08dca91df087c5c148c780f2049237ccbe50df22f8a400c2531296485237cc0a7043e1be457288c704a21a6c0ec880106260cec37288ef264a1ee43dd879b1fe21bd437984df0bd61ec41298bbf2262252e18f809f02924812477c31f129625245b7851d080e4234477921502b605240578a57901e097476d48ef880e11243219300918f1a6c18f8a7d1542231c4618aa3065a0c3483d87b90f763f9c7f886f50de6136427f85eb0a3a1c3c5478631080e485407f8449085602bc0ad880f08f2448a0ffc34703fd223e12d91f68e8b1e6c94d875a8df305bc10fc4dd043d088605e8be526323c5c917421f82d2087c37c88ef03b2088452280bd0672146c6e0863104461e9c3be8717257a1f245e7422191de1be4053824f043e08840b48745111e493c99881d914320ccc1118f1b0f45223e1278221043e1be4477874506261b8c0ec81430672295c3bb875b04a6223a52bc3391bda056428092d8911f088438c4745817a0c7c0b483430dd6403c4478744948f0a14182818103ae07da477c22111de0c7c10f83430dd6403c3a2c51b1b82193c32a80ff0e320a2412f91e88df3029c18f821f068608840b48a5713ea493c37c8339017a029c46386eb201e0a14182819303ae088c3d392f30efa47fc53a46f9814e097c98e819323d5087e1278169014e4c2410f8ae7148a2f9c5ef81d9260e0a4605e86f8843f029c18f8169049e4c24110831315ca07641488a41148e18d43a2821f0f32383a10fd3070dc63f9c3d091bf0e16087c8fc86b724d51d1631a81d906261b8c17c833f050a28640c091bf0f3249da148c31f02d2093c1108ae5260e029c98481d906261b8c0a1836305221d143bb879b0eb6478493b4745817a1d140a9825b02020a140dd92e08523050c0ec831317c23834917422197c605a4127829106864c3c053831315ca07645d08a41249e17ec5748f1b0f46088c1108333033e28643e492e11032389c714857f20293c6e18f879b1c1f4b3c93c4ae9a49e290434d86f3109e1e743a98ae89743076418983430d3602f45d088492616076419c8143062637b4706c77701fe3c7a6f6c33923fe1c5c5ab87c917950a461278169014e4c241488a03148a290452381d9260e0c4c2fd86352476212442787a10f3a1d4c1118ae9a62a49e2148c0a702d2093c984869b15d2076498380bd06c60a445f38bdf0df33c6c9174291817a4c1c053930903b21a6c18f829104b61be43bb877b1fe21e9410e819f057e1adc6f68ec917c137b6189869b26151be618980bd03b248bc0ac815317c2136408085fb25c21be40cf8fd310910a4698483130dc602f498381d902861d148fc87770ef6041c148875b0f4a094c10e829b1bda15fc8f286269bdb076498382230c621a6c4008e97104637b47078e0d024617ec28a84b725ba2ef2574cae715d22b8c189850d067a17ec37988491fd63f9c9638157233e2adc08086b723014c269848a56a663096c38c532f89b21be2996c31f259d1d1691791ff16b903860708744a6571864382532990be) (ReplayFast.packedGroup 6 0xd743dc8fe70f763fc40938be31e3a2efc91982db19490236945835304a22f7434f835d0f723f9c3dd8097024e023491e8a43068a0cc47f886e517c6223454f48c58a2a476205fc79121e202fa446c5fb019a1bdc37984d909be07dc4b7870e8d3f08bc0de81c11eb63d543328f50846f0c241858a64811f0d4c0b7408d835a025c11b835d047a1ee43dd81271fce3fc491e808f1652299450785fb1e260232047c331035a3c941ae87b91fce1c2c3dd8ff1047a328c14782150dca023c522888d13ea17ec34f408f86ba1eec7f887b91fce08f40d68f25051e0cc404684d90a12023c5e78259823642e2047c08f0ded02361a281ad06623bd438786b70c623fe4046815b0475023e10a8fe70e1606943c890f119461b942fa85ed0bf6231406690ef1c22096402f80bf011e1ec211bc1ad1e4a0a3c19886e5012e2c945ef830906b21ee43dd8fe70e1608540d2878f1fe21ea44dd8173194608f454e82370d3f425434f869d03ee077487742378c0217c411b88068e17166c2cf870aa1df05cc87781a4846f096434e82370f614a9e1078250854b3f9c37292b305494a8e184835aa53f0c3437b529b809242fa94bc46d09f14a4e8f49168a13f16c484f528b8442093c5c1527988a6037a93bc1d9061e1d6a92cc255059a4b425f3d19d0c512f061a390b9019a194c08b8111047607a40f5902d004e4394314422197ce08840b74bbd9fe23c723d3c345035a0cf428691d125160afa110c24904862b94110930883ef1e6c3ad826903ed1e8e26f86f685df17ec0ec83130dc6050c17782230f461e9c3cd8ff10efa49dc0ac8269265d2a865de8bc1154217f45ef4bbd977a17e492c4bbd977a2a728d3c325234d49c619283048f8b0b2c3e2526d803e0064067526b8c2218849075269859a0a9a932c51b0ac2483c32a87228d2f1a5c2378264a4bf135c2474d0b867a342a92bc25504e538a61988e28a2370954165911aa49f0c5c30d8733203d48ce5ac8e79246549361888f1ca17b043485e5119a2321ee291dcfeb1fce3a047c280b524751da63b4835c830301fc0c092f8a48f0b445c1523d866214347f7835b016a1ee47f58fe702ae467c7c281010d6e18c4808523b8c6208ea919d19d1799484e34686d6a4230d2495b429186720a42902c5a70ac147e630c9130a3e71c948d75197835a404289fd07b1fde1eec26c925e846f07c41394099846e026285ec3370d8242f473c408d844a023288ccfeb1d01290619c8a408f8b44643e24ef788ce3bda7e9c32b06b13bde35b84bc951f0cd48f946a98a8a1ad2352c0e704c91a862bc86b484570dfc1bc8486843f2d645f286c11799058e352853b0d41025e0b183210dd2087c7e9816f0696403c04b825b05aa07fc8e883050322057c08881e9227d06be6e98d5101a2382a04bc1630642025c90a40a7861607da04bc163064206bc54791e10dd2087c7e9816f014e05243a0822705fe147c1a580cd18da196c8918fd70bce025a113d197051506be54791e102c60c84374821f1fa605bc1a5900f014e1aa435786fb0e82147c80381af029e09fc13e80fb01ea0a046e4822b25f63bda0d7c3210dd20d2c80786a90d5e147c803822705fe06ba114c651242506be1a58321019a196c0d7823a844f147c803834b060a37240f48229044e486487d86cd22462b4e8f48ad3016547de18581faa3d738646ee80d11aed47a600a800b0165479636c8f5ea3c313740b141af835e4a8a8e6c50d067a055a8c3c3210d621c128b3c33d23993a0619e91668b8f171c1d483fc9a830ee474047b7883e1edc77d46938cb61a4a685c3591fda4b1a0b1c16305aa0c7c10f816304b6342c76a8fd3068a06b48e8824503220afc0ad811b02221d0c6a091870abe155436a5187a3021b542ae924d0e8946062a985ab248a009a71cc5fb19e5350637591870f19342e7e9816e977b18145de416382c62f8a4b7c1d70c623f5a4b6c0a501bd058e7e9816f043e2a3c3a18b8324220d743dd8ff11a1625b40b18b5892db20bc1a5831f0dd6147c8d9878d201e401c71c82290cae43ec871874522261b6a0b1cfd302de058c5c1821f151e48441ae87b91fce1eec7f88d0b105e2f9473c8085019a42e428e90e31a822e644b7896d2225350673c862b074e2f32685c30d014e4a4c92b4a8f848a087a0b1cb59043e3f4c0b78245170648441ae87bb1fe21d0c10a80a704ce2a3c8c08163037a073c0e681c71a2e352c6cb8d4100be16542b581a70f1e1e0c0c28189014600dc68581491a4d46060538fd3043e05bc1228743170648441ae87bb1fe22a3c1a5831f1ab232940e4900f105e0c7c06690b90a3a438c03592bb227f401c0134a8f861a151c5479257039a3c7492c8d9a9c730d2c18f82271c71448e28f80cd206d2a3e2a39123061a495c195835b0f763fc478e8a8f24d217ec7ac512394fa2e045b78313014a3c7422c92fd109d38e671c830482c70d2c18f822702c638e40e68c190609438e0f480ab21e940560f886f29fa7090c10f4f2f874e3c7e28a92c28aaf155c2a786da9e370e2c2444ef7804e031c0f492d49dab045c77b4e3984ba0c040bf882f200e031a714d2070e1d389e0f48f2e9c1f10347034e0d8b06189a32cc6ef227d194e32986590ac137b623384d10716121a5f0c1170222009a14ec3370a1a467c14e81568e8b))))) (q (q (q (ReplayFast.packedGroup 6 0x13345d74d4fa3a60eda6a6cd4d077e353a79bcf3707823d02899d1091abe44cc6c24dcf9b9e123292ac4f3091512ce259885ea36b46d429452479dc21fda91ec5051de948ce2078444a45f1414198830b20e548ae282833120e5487e29592158e060d7234cc01d001e02ca12fc25f0d31482e1989064a3db13c427b8442a3c30c7c90a51b38a4203ec33f836f23651aae12f86aaa3b70ea42db51d587b23daa8dbc61b230d46ce8c3873ca36314142945109a2123ddc1e08f94a29735dc752812b1ccd44ce1df8d6aa2130f341ec8f62a1ef0c3499250f1867a4362877c1311d4942ce22b909588ba2e4a800c35d0a0a46c242dc6c116f50aa642d82a89feb0cc40cd4f5f8a3a05ba7a9c32122121c12795c505236d192e18f9281050e0a140bc864a9e2705e40bd81d49b9f0e1c144425d93e628f43028a2a81f3097407c4dab8a8a452a0fec50703fa055269cc32f06b51aae3558698994713242668b9c801b003400580ce96cf115c5b34c17a4fe3d2a5efcf891f520f346bb4bcf8a0e07f40ab428d8dd6096c1464bc18c92146c9658349076e1b3c3914ae39fd64ac2257c4af08792a7627e84fb146529d6185830d11a5299627e92b894af13f427d8b72907b3fac83e45e7863e403c92a830489671f842944471a0020d72157c61d2401066e186819b2571081619c90d881f701cc3968da480e70c7c324851b0dd614841a79219201e01cc07d820501fe47b480384b321f60abc91485e708e20e64422848909e61132238d2ed088e1b6c46386ab08e1179e26b92ed0892111c36d84f307ca1aac24644b382b6295a102c073063e1bac1a7900f0c92486428d825b0d921b3c182927d063e03fc90a8205200e49bc14542798fc214aa07dc96f00e70c7c375834f201e192490c851b00e6448c06690b9226603ec15784b3107903ee324807321724864571825b056e0642039c31f0dd60d3c807807304b60c1407d82790967192428d9133178109e6061921b0ab2203c5f0923881f7096c16a819080e7192490c834f0a361bac039882f080e40c413c92d705d901ce28d834f0c92486418f86eb201e01cc89990fb14ca43ec3249219063e003c00580fb024a12cc256928f029d01ce18f8073217e485213cc31f201e155c90d8745060a1b6c12e8553101d01ce28d834f00e6192490c831f0dd6403c009827914ea1b3436385e694eb0c7c28d855724361d1436d8a7525b63fd213cc34f0dd62a7413c45c7899a021422e83e284f30d3c07d864924320c7c375855724361d1418286db04f2171c90a47558eaa0d722e3c52121ee01242e3925e978343ec83f8be09703140c24d4b2989922dea571d0b9019a192490c800f0016305c09245e7863e48542f38e070d6610342b04a9d81f60c7c90a84670092381c2468279260929d618f90f724292996157883d802a02cc90a42af896e29d48894015802a487a05fc339028602fa094c12902cd0a8e83c8700817f3fac3d687b102a6085c151408d855e02fc046834324ce023477e903f0afe1bac1938343201e1a3428d86eb200e34e2400c30d1fdd02fe05f902901190bbe2c386b4817f02fc0b791e1049202fc54e863124560bba385d26d14ca1582177cbdd164e2a7c5218ae517c60ce417742b380d2496c045412981ce0c1200bc01702510abe05f816e841b005c99140eb869e1bac193900f100102fe04686eb069e2f0411e81ef02d2147c3c691b323c202fc10682db257e3c9415790fb01d6375421f8f511e8a035c6ac81c903a23b7c5e78f54855f056c073870a841b05a404686eb069e2f04191900f1002478405f823d0f1a18c48d9828f194643ec05a820d037a073c0e682b3055e0c140eb883d087e2b8c5948b8101ae117c6e790491bb52e067958fb91f260f348244ae397022f7c571907b065a477a106c08d0dd646cc3c6834f178247840b480bf194643ec3e4820d1baa0a3c6d58f25087e3d447a2904907720f0c26b8f529b5706fc6ac80d71ea1083604686eb069e0c8c807851f015a08348038261101d328e0ad80e7056e1c2e106870a97cf0ee482440eb887203aa5e7c033078a36ac3fa40eb841a13e4075826481cf0ae40734bc1811a05a4905470b8e1638423e2c32b0f892ca66cb8d830cce366a00bc01d002e033a592d00723b613e254ecf19011929968598021019d1a560bf80230032048416340e781ce099634a826493eb0c3c74249bb864647b24b7c323015a4752385cdd501a63d4232cc0bd23790ab619d922e84433fac8dd408d97ca0884046809706a602fe9238b26811b02fc11e808d017e469c77e928b0bd60d743df875317ba2b949578bbe83b70c2413a40bfa516023c04b8b2725160d4c128808d1dfa40fc19386e9012e02fc16d81db069615fc85c81131d7a19645f341db8db2087c7af40bfa5160c241a9825106ba1eec3cd87b91fce023477e903f064e1ba419881ad04a20a3c1a5900f02a208542f5857f2172033428e9007153e028405f82ad0cb218a4203908d178102fe7928e110e16069402f80be8143076c05081fa811b4a2c046809717ba2c9c5f1808f06ba1eec7f887b91fce08f44b785eb06121bdc26c8ef115c925be184835d0f763fc41918f1d177e02c48f689bb038e084c181896e937732944b7c51d111b101c34fd0d70861023604b8b2725162f7404b808d06a6) (ReplayFast.packedGroup 6 0x16de37584ad0db114ee98e858d0aca0e8c66485ab228633121d1d0ff22910bbe98e83810cbe20241778c81198601642b28661198a16ac664884107c214ec240813718710bbe98e858906f21bbc27b84f102f2427c2d682ef19ee198401a42efa63a16b41c082ef19de322c2b2805910820f8429d8481026e3102177c661027a336c24081a7826e30fa0c9c02b03920bf41808c0318fa064c648931d05de324c14385a70b5a0afc64c8c9d07464c742d68c9d0b4e32642c68059034e4c742d38c990b6e0f7c64a42ef85de072c64c42ef8326324498e81c9180631f402c83cd05de45cc2dbd1631936202433f8ca485df163432f8809193645cc88a41938326324c0e58c99039240f460141938dde1bb40bc837b032632642be9204832731f401581c918060a1c650859f06020bf415f837b07b2064c2d68c9d05de41c41d1c65f0cc2202464d42ef80b2069e40887c3034e37dc10a8c288327072460180310dde1bb40bc85610b06064c64d82ef102640743eb8c94850f1bb437584b700af16c436a402b83921bb417e86eb06020af40e58057180631f464c8c4d0b2a00ac65082870b6e32441d185c5192616c409986df0952325a1d1c6ed0dd641c432f8809105a0e8c64d45c58b2a016440887c32136171476045b7a63a16ac64e84f102f20de437784f70b12427c64981c91806072c64c87930b6e327a3c9c567087632522dbc13308fe325a143c3d9079a324464985b1263900ae0e48057180631f462681cb19320bdc18091010f86204401585b707c20f6464b8c9109020a1c02745b7a332327c140812b186900ae0e58057193231f462691010f8620442ca81c91806082c0158c9b07be36fa177c6ed0dd20f648cc82ef193d00ae0e58057193231f462691010f8620443c7901d0b2a0724601820b0412326c610802b0b6e0f346498793228632722dbc56518fa313488087c310221adc2ca932f0b7e1e4c1d1c661193900ae01585652271015e0e580570746312c02b83a3102a16dc62888090b220e8c8a487c31022450c62c4c518746197c6288cdd0a6d314640887c3229216da40ac0570746314440a8c8b0cf2323a40ac81500b2215c66ec3df0262314a628c815101231442b28c5982623162628c5910b7a20443e18cdd07be45246288c8a99bb16dc02c8840902b20542db4c5187b20f343c98c80902b197c404859100b242d43e188110262316c62c91150cce0f641e6879318a1202637786e910291e4e2d6931d195114ee65f8cad19ba16b498e43a3839607246068c0117fa0e8c29d8c5f182216b46038809266e0f24605453ba2021f0c40887930fe20a542ca81c90b7a14ec2b485670d8a3014609849708fe302a62fc6ef0dd2197c3308c0f102b082c70643a383924c7460281a907a2302202bc1cb06020bf415e81c90dda1bac02b83a3262230521d1c5b7102a16c41d1481580b20dec37786ed0dd605e498e85610ac620546258c5f0dbe12a482d4c5f9c06317a82dc6ed09e21bac27a86d70979312e0988c56902b1bb4375881519d632bc36f83d70952336240ac6ed0dd60f841ec8cb5195a12a436f405786020bf415e81c900ae1bb437588150dae305240ac1310dda1bac36b8c5e80af072402b8c010b6f04c462540578392015c2d58c15074704c462f40578392015c0e5830105fa0af437585b7266a0a4c5fe8c5707461b623ead09b20b50e8e62883cd0b1a13c427a849109760e8c3e887d5203a20547738c5d08fe450462753358b1a072c0e484f109ea455c3ca87d5266a124425d933918a204c4603533983920e8c99b83cd18ae4c64096848118794cde0e48c0d17fa0efc0968c0509022fea99ac6eb0db1450e2b29142a66732ec1e08c18a66314cc39c532f98fa3134649880919414b1637686eb25894c8e2d884b70dbd30a64118c289da30fb42558ed0a63b1bbc376817906f216242b05319998232bc1e08c0ca5b30c6c96c53158b0a3fda987c4550bf240aa986c5950b81181e33185d903e6181a868c59521a102fe197830904aa0d5405f87b8a6171c0c7e9530986b60b8411153078c6a41928d2c461017a4692982c32f0a0e41ca980c3130bf640aa8d2c50709fa469297ec507205544de2ba9136a5f700fc84b401782b6005a97cd2f91f263da41e78f9ca5f34be47bf83bb1f614be61cd83c325f1062e019826d031542b62d090aca5f33dd41de8f929fb30cc42848fd921ed481e9038ef4a5ef14142598ef4a0c7141c2949063233d4bae2798486a5c3143c76b4b9188ba115c5c851b58a0a46d2804c3090bf6402296dc107066a2f3a96cc7350e013fde2678ff6a29b449431286ef229942f612a90bca23344641ae52d5861a17ec7748a46a5a319a43a987fca59f0c6c39992949cf7183c73d52c38c3e1ab43824d4f9a9e111a8c6c33b1e55389e01b918c818b031471347cf80ce1f3a3b7c30d0edd410e28a9042a177143485d4dbb80e236ea815c4fd20554af619b8ab2840b4af44818205114d4af6923833d25770cec43552478a0a491c293526f895649ba55fc331065a0cac55f52b79abe0f446c252b386261bd2958d25508854abe28285070a0628fa143c47f050d4a3e05e8204a5170cbc8dd50c980ee4322939c0bd24e54a0627b8448a4ff145425d526f80f20eda933c5b50ac1497e24584890d66496e02483989e83)) (q (ReplayFast.packedGroup 6 0x1d040464cb5861a3bba3e3c30d258101960329006856b0cc4795406584560de41bf848d01fe246400b8c7b06f232ec2b8837b19961bac2a98025003615741368ca5196a0ee42688df30daa1f1c67e909b00ca318c09282b51bf6323a65ac97906f6332c1bc801b0026022c9994c8d86fa0dfc67d84f8990b115c2944c7f86fa0de4801420198fe0804288882d0cea14d263fc5110a6a144463f8c818dd2401a63fc79718fb05b439d4c5f8a261c9c29a4c5993423bec46c420186f60de41fc86df040205b449f42018dbe0dec1be8511105a111431880b502d61e5c43e8981065e0802628c8a7017a240a465c9cf0bf2265245ec8bd131e181446548bd8bf217ec45e44bb8a1e12ea625c4cd13891b7e00983b90036022c36f427984f22142621d10907960f841eb8f6498670ef41e48d608dbf1b7c6194c41807644da61fc37b06fe3802619c37b06f230cc6af8d6b077635da619c37b06f230cc1e383d31ec530ce1bd83791ed60f047c44c2ba61614aa416c51122a9089e615837b06fa0dfc11388830a6614bc1dd8ccb09f1089e416837b06f2089a416c37b06f220b497c4c2b86f60df41bc837f184a4be4298822709f130961bc85330a5e32ec80346df8dbe0dec1bc8c2498530f649724c2595fa356c1e18d5c95fb0f3c1de8d688dbf0f5c36f49ad84b60c74779496b8036004c045492d86724692441c5330a5e335c80348578ba60fe2420c25524d120de2998f74902b2054293482d8a62401a40ac5050a0614041bd837d136e110c3248461134d202626489ac8f9f115c44147978dd6144c8034793899225aa36fc37b06f20f741e58f608daf00f492045c58a8a153c31445c38ad616fa2dbc3130bf613f437b45af8b861222015c5330055162622b8bc28b0f198c8b84583a2163f8c844453b86de1cea15dc6bb100d0a1e37786eb045e16ba113c227050e32fc1dd8ccc850f0f3c1de8cbc844f329c65483c31959082e37786ed06f6499a00bc1bb002d071e37686eb0b660aec36f405b8dda1bac02d419390264074113418f8dda1bac988405d98120f6c605405b8b6212a436a402b86da1b7200bc1c70396017400b819300561bbc37686eb02f20a1c98e8caf06e2016c1bd85610ac6160c2c3818f19ca33a410584b70da9082e643817305fa1ba418082bf19d6167c14a91490d0e1e5c5b18a770be2150a02dc1cb002e0a1c98e8c870392330498c805b04150a1e10585b10b5647b2105c0170396321c02e8193005613dc27882fd06020afc675829504160914676867919a2339c55d821b01ae30b4611815b2345082e4048ce50dd21bac5af8b630bf629dc67682490e75017600b81c90396303202dc5a100ce1bb437586d51b5e1b5a02bc6ef0dda0dec9024017832600ac0e482fd0602017402d8c01180a16542b4820b180e015c000805f17f20a1c15f8c15052a005c2de8c5f087e304200bc1c90ad216544098811203a1f0c0d28215002e12ac60583d522b108260238209217d015e0e4820b180e165437686eb00ae20443e190b522ae3054147932280af07241058c0700f215a42ca8ec5181612ac02b8c15108216f41dc8c5f20da304202bc6ed0dd6015a105c5690b2a072403383bf108230541058ec520e23b9c6058c5f182630642568e891821082e1df806722e5016e02e820b00b6370c1e68593074614ec29b43a3879a016c8b9420b80ba064c0158179074631fc02c820b22921f0c408858907be32a22c4c59510ae14ee88a865f101232c2105cca70dda1bac65a820b096e16c442285630dbe0ee46de43a38ad20f64113901d102614dc986865f101232243338c82844f15a41ec914484171bbc27b84f1196a329c0d3c37b213d01760c981a700ba082c29d802b044e038c2e283a30b12159c09e8cde8b130f3409e87cf01a201c4615453b890a089a1d1c3a3263a1ba42b28567184a33c410484291b550e8e0c981a700ba082c2e283cd1b724c32177cc85027230ca113c13d026e30ea105c1a700ba0f3402d820b044e11fc6464227a63a1634887420b80ba069c0c9847f263a163424083cd041604dc621420b9b723b9a02ec1a70392064c0158c0100ba11fc033931d03920bdc1808c130ace12045fd822704de013c1258249041620dc60a420b8dd21bac35b85ab095a304462f8b2d160e2cbc7ec8b1e80bb072498e8c0b079245d460a85ab1822317c02e41a7a63a16342c483790392064c37784f709e20bf4375830102f2069c6008c0702e6427c2d682bf182a304414a8c5f0416302c17783a310122d844968c0f0aca17648a18813100e1ae41d88b5087470724125828102762fea177cc150dd6304c2b3868716be24c45b285bd048a204c55d8637100d082e0e482f7060212045fd847f1826089c137804f04962bf20d3c3a3034e330c404867f1995069e1d1819305de16241bc86ef09ee13c40bc909f034e082c404867f191e33f402c808510ad082e644803519b601641f08856834f0bdc180848108fe089c027820b034d0e8e0c982ef0b120de437784f705ee13c417e830102f214ec84f82bf0746120423f8227009e092c1248b2b170e0b2c5af43a3a63a13c42c4817906f21bbc27b909f0aca16342db83a30b8b04f464245b7827a338229dc56503260bbc98e858d0056320402c83a3199214ec40887c322ae0a3c2db813d197d) (ReplayFast.packedGroup 6 0x2714625880913ce226c849897886f3141464242918ed61492113c7291b8107f61698e42804b17ec97e4021867a46ea00dc3430e39004e468802506f60de400987cb0bd6111c05a837d0886146c342801b25ae008403289c5139e4b3c11384c503fa228427e8313231e20520fec4c503fa26c44db84fd21e107f608484c503fa13f44f040218026197c1bf837906fa10ac0a485590a96189c6dc86fb04860a4200dc9790036008403289c50aa6152c79885d51ddd006e009837f003645a21bfc37d06f210b2010c01306fa0de4215802100ca271422e896b06f60de4777867b114d008603289c51c1a004c967844506fa0de445c898112fa141427e83130856401c2f586f710a21f8427e837b06fe149c2628793187e12d493f401380ca271425988bd004207441bc84410c3a3dbc1bd8f8d096635ec1e080128c3b15648be80218ab2152c010824f0c51008622084b306f60de47c68f6f1f660efc009c9671172004c01080b32199110625980250bd61d3c2208797112a18723cbc7330d05110612784408e9f12cc2a9854b049e175230ec8b912ce17f44b944b38ab2152c127862909660dbc7d185590a9618a42208fc089670dec0128447016a0df4221851d0a36140425984c500ca27147ec87cf10ae36fc86c8527067a1fe44f58ff118b112ce1bc837b07f201944e285d31fb11116012837b23d9089e2e99230840b1d3c37b4201878a0f7c6ad4065905a009610289c502da009433c8065040a27143ea900704020dec1bc8cbb1996335c1dd84b280cb08144e2816b00ca08144e287970402089c26a898080cb0cc430e87d5040a27141008631044e220c2998c2500ca1a6c42e88491fce11147c284d310f9217618682010de617ac209911109aa259a3eac205138a14bc100461d93c208144e282010a5e3202032c065191912ce26a893e888b3e1438785091111081610284450faa36fa222c85d088a22dc2828205004a18c430e885702d236fc259485d888a22dc28288670a511f560128857088a08143ea44b389663e1495d870e888b22dc2828205004a18c41bd837d08ae1934474833b0e1e217442f88610f4a1df43ab82ad0f9e147422280b511aa4c244a248d588ae081445b80250c9a23a4318850506761c3c42f877d055a05a43e748bd88ae11744b348b79c1a279a455c4830505229e7ba8f930782360a44ac96b1ddd21ae7a48f33077e3cf2433c0250c621fdc7f388b68fab3834318899512ae279c27d920a8c3b19340124205840a1044012865f06f60df41bc8ee7085619c47ba8f931f72229c2c9856920e216ec40880010fa908161be837908562254012866f0c3a17ac63f8e0d0c620dec1bc886713d613f422e898107f219342628c510409219e012886b10be1df443388a1055a193447f486790d6217c3be88591fe2009427e86f70626219c156864d115521ae28280250c623e14387833b0c9a21aa44ac37906fa009463f85eb0c3a10b404f81691c1a22f444a89eb11aa193447f895d06624aa244ac4fd112a1bda45ec37906fa00942f5861d085a027c0b48e0d1092213c7f3879d117a23644b190352506240a45ec0250c62141445bc70f06620cec32688e2912b0c3418988b68dbf0cbc5234441917a275446a85fd133508d6196835a804b38342ac855306fa0dec36f8025088a08d428a89a70cba428444a89db067a18c49948f84804b00942ac854b06fa0de4220842b1902189a36fd0ff004908d62a985590cba0dec1be86df0a2208d236fc0250dbe1314318837d06f22714230842b0bd624ce968852a91970b9c16e81fa804b1b7c01288cb09aa263c4b58932931f25cc4b38459110524ce777845308be263a465c54b0aa613542ea4025938a3f6401285590a96189439c8fc111962782453c37b06f23dd47c983bf1f7121de82a9052804b15642a9910b0a22271428a85010cba428436f863110ee05bc1b685530aba1b544e284c5004a006c7ec81210a561fdc7f58ff9126641f444d4877898a21dc2ac854b1f4608fc31448778aa6157436a887709f6265243bc37b0a4e1fdc7f58fe710ee276c4d088a708aa3e4a43bd2471f0a21da453c9db12c6268445389b70a5a115424c8fc2a217154c2ac865d06fa0dec11ac2350889442616e8f1c90ef0cc443b46df86f60de436f83fb03a20fe236fc6df12f143fe1be8379016210b2850c37b06fa14740668444a13f402c0ac4fd988c23f62717c1371c5d41be1868f1ca0b70c34837502fa5163fb48935003899241ba7f1c4c925b53f6622b898e902b20542954f378a360dec00d837d004242842214f3188c211744b94b9188c22e42777c37b06f23bbc84183bf1de70f346ae4eef86f60de47b08c291f153b9e1be83790cde10aa3efc5250fbe1ff2762c4c91b7a4a2a744c4c902122f3a706c6eb0a36401a381c70306b1380e07d92749bf71c949644dc38c323bf26dfc4fd09f6266a6ded02f0a4936e61bc837f09190a4642b8db902d2469c1488c808cb30ce432c429191f2273c468889b03b20a4428d89e69b73215c77e85590a9609243144daf8906053a42bc733207e0c9c6d7814f09061b7c1bd837910ae25e26aad03f0cfe1c12662ccc51e6e35526d7c01300424b3c39980b31a9b186c77e4ce786f20dfc2444cdd864e053a662cd4d079a0f647984cc386f20dfc358848c997b))) (q (q (ReplayFast.packedGroup 6 0x2fe403a84ab013e024c35080050002018c0c487f517fa0c3c0f78845182a0aec0d282190bb608548608251023619fc1db8c0f0aaa4c6c6dd80491809176e37086eb168a2cd4384863706ae201c3dc868b0f610aee187800502e6068414f82550bb60aec31e45db8bb6176474246a1802e2ffc2ca85c310261e0c255807510221f0c2b590d122ae0854147818f21823054880815b17f912ae00b8bff0dde13dc3748bf70066061c3fa8c0f03de0dee33f837b0c4d0a5610d805f21a108b60e7822d039e016c668802b19b2035461684ab00e20a52255c05b06d61ba4375873b039e334402d80d5185a0dac36e82450956035c61144ab82d643020e1c05b039e00ac0e143a3a4ee1eea14bc6e90dd60dac33c873a852b04cc62b422f802e15ac2b38c768387070c6688cd907ba08b60e68c0c8387073402ec05d07be0f846664061a162204a02dc05b19da073c03041a98926014a02dc05b199608b460c83cd002e31ec2b583a321bd016e03081c319c606a402d8ced212212046318c4703a604ac60c405b80c2016c66b83df039a30620e2c06f22d1016e0e18ce30352016c67e801718f611fc2408cfb188e46648258e268353335c1168c19045e309c1168c19038a005c63d8cbb0aea00ec02d8cfd00c206f40e78c8f19da167c0d4841101aa16ec6178665087e33e20d4c05b19fa01840de8c8f0b3e073c67681c51976070c67186e9052a104c679820f1b5649bc0d48c62852b005c63d857500761ba48b58b950b7607bc32f85fb0a8e33ca117c0d719ad08b60e68060838b32ec0e28ced07a2335a0e2ccbb038a30641e98cd6838b074c03041c3838632ec02d8cfd00c20714676822d07ae074c60c422d8026016c67e81c3038a33b42d386ef0dda08b44ba8560845b131427a8579090d071600b8c7b197616441ea822d2111070e02d81c30b6a169c67681c5045e0f8460c8043212d08be02d81c30b6a169c0e28079191e0a541178c18838b33f464784c509e20bf418084f518c612f416391828387131402d8cfd002e31ec27884f5038633b42b581c5229e20443e1829718c612f48808e83191d0a5e02d81c3038a018403c822f18320a540de8c8e852b005c63d8cfd19da15ac8a788130f0600bc0c4826710221f0c2c8806100b204e48ab8c47051e40cc0b482da845f01e48c441c58956070e00980610dde1bb42bd856112ea074c66b83dd1831016e02d884518c6070c6768ce300c2074c0998c188387016c67181c5108a318c030822f1832070c6478063002e31ec2b58817051e063a117c84518c6016c0998ce280c332940308c19052a33b41178297199621144334297802e31ec2b5802f079a21f2117ccfd052a33b440a80611832329400b8c7b0d4220b4665886102f60a5c105839f19c615fc117824507c233cc67c8661174d218600b81d4905b15ac01783cd21be2d0c1668dfe852f05ec350829519da20540308c19194a16d4105926f0b0a318c65d829707b22d0a350c29519da2054652801718f6018460c82f7060233ec142826d16222bfc1e683e1052e07546658ce3105a318a14acca500c2306414a813d19c50a5640a8295258a33f214ac013194a1a8440a8061002e1bbc37682f7060221841428b1115fe245414a8297191e318c2d4926f0ac2332c2bd9332902b20544418ccb0b6a018460c8ca5026204f4631926f19c5220e40a8883038233b2441c01718f615ac0308c19079a3294017887da1be04f409b881319c6311c3c18e7f090633ea40ac28f194a005c63d8061183200bc17e86eb0602323c15f82bd108a332c760878f0f0639fc09e8cfb19c620542568189223a15ac67648678262318a430c0170dda0bdc374830110c11a8600b8c7b0dda1ba4133826d0d4233ea430c8ab0d41205600b8c7b04da09ac40a8cfa905b16d493748158906311a255cced038b0f6c66b406180c207446768815038a338c1ea91891975071640a81d119da06fc6478061194a005c63d82fd060245fc623908b0f021f0c0e28c63212e003c0218cbb077e332c78784ab057e049240ac1d119da06fc6478061194a005c63d806f00d6332c63183bf07921ffc65d8ce30f1e1e0c8458481188d018640a806103a233b2030c01718f615ac652882d188e0184845485d90264c3242bc5450da920b6652803f22fe425c0378c632252332a40ac1bf191d1a4e20385110cb641843498eff08861b3c36880cb076d2026168902e8fab119c2678486884f053c244848b00921614213839885db192417647cfa1ae40ea3cbd07b1fda0ab22aec46120e5152e17f82f505050dee2a38581085908ae00790ea80cb01941158ddd0826375a115c41708323daa032cfab1bca10547bc4013802601944e24013802613141158013098a0dec07f8ce686f7004c290854b0aba202435a8c810a32145c1bd47938f72449a30ec461243d004e0098957116e1c7430e89e08e3b0cc428284fd20b51876198871d0c3a246418483590f821f848e2852b09f611844ca8c7f139d1d3e230852a8e3b03fc6614685890640fa30ec01312ae0b4448c455986921c822a9c33d23761324874437d8fee14aa009c1690aa60df400989cf1136279c19e875d047e23e22a9c1691e6d12d619d8ed28553095415441fd867e07f2259c2d320b111162828ef0888311841bfc33b260d0df6126801286f7) (ReplayFast.packedGroup 6 0xc0474184a905fa16d493782c1073e1ba4375802a80a7090c122873e8057090c122873a800b004c0158001045a05ec002820b0b0a017400b830105ee0a140298b11034a013403d84f51d0613c425e80e3004e16041c98b9302921ba45d6801706060bdc10980c515123f345664053800200ac116817b000a082c2c2801706020bdc142806100ba2c44422817b0416161403d81a5009a014c0c78c5d04da31320c7c1350266022c6014053802e0a4c6334005845a01840c784f509ee005c27890f30352017400286b709722e72002c013045a01840c784f509ee005c27890f30352001402e817b0dde1bb463c85b30ac2158c02941a9802e1244249849518f2071c624418f80260004002822d005601740bd80170dde1bb417b84f10dd60c0427a856b045e16142428561050616342d985c10972204c3c1818f16262c340c481b3006e2bdc3608c44831f004c002856b000208b402e86ed0dde05ec015822f0b0a158424285b300c2063c0d48c9304d630e20c7c18f194108be00980050ad600041168061005601740bd819f002e1bbc37682f709e21bac18084f5050a09bc2c085610b1a16cc2e084b910222e745d78b11213614240d9822f09822d0c2498337055109be00b830105ee0004142805d04de326c678826d162109be00080050ad608b4030802b00ba09bc11781a50b26437c026881310221e0c84d818709820a1c0a48c20850f09b409e8c5d053e304a137c01706020bdc000828500ba2c42030c02b00ba08b40028001002e31bc64b856b00c232fc86f88130f06422c61d848519be39fc01782ba80c3005c637800100560174116817b05ee0c041058585050a09bc588402b80ba08b40bd8005000200ac64b8cad00c2082c1438813052e211462a8131057706fc6054297802e31bc2b5914f19c10a1e00b8c6f007615ac80e878303120a1c1374061802e31bc2b58061197d0a1e2bf8cdb0fae3332015c05d045a00140008287005615ac14b8c91194e164c86f881310221e0c84d908b098204f461b8c4f180a00fc14fc07701150a5e2b586ed09e21bac27a82971c4a204c8a78ee319910a5e2b5806180c2437a015c01709ee13c427a8c6921e6164c00b903d0ebe2ffc0158c30850f08b40008287002e319c0df813d17fd0a1e116817b04160174002800100b606fc14b829f0cbe0a1c15d8cb30cca32a215dc5630076379c15d91950f06204c844914f0b1e304467b8131108a316a15dc65f0ac61ba40f782bb0afe151c67a84110b1e405c8c942bb89ee1ba421582bb19de199466942bb8bf63d5a14fc17b04160a5c29b8813203a06fc0bd820b0ac637cc09e8c04852f158c648803b052e0a7c33f86791936325464e84130b1e16ea14fc03b052e158c3748ba9050e32742c7858320e216ec64f88130afe1e0c64d860523290a5e32f8287193a163c3308583193615fc64f405d800a08b40df805c845b00142dc8001002e075427b84f109ea08b4034917f1bfa1faa116c05b045a13c433c9280852b434c2444293826a3122116c22d00b509be64b826d19bd08be663826d19250016002805b0d0208b637486eb0a75070e1678d0a834b005c0d28c6718ee09bc61841a5a14609b41388c34831f005c63c826b188900ae036917e800b00040028c99181a04dc61e802b0292308a015c0d719a100160008005037e005c6388c99190e425c007803f008630f46578e370f021f0c84d802b171e063c67590b500ce017c09d8cc1185a3b4466c418f892221142568cc119b20ef4856402b990e0bf4180828f057e3b044228cc0800b005c638800119320bdc17e830118ae001413382850506121465781bf0aea00ec15e8c8700c606243c087c3216a1ffc675818f1981001662b801718e2000464c800504da09ac6748c3d090a00fc65781bf190e022c0378cc1090633641de883e800b000402d81bf18ae326417e86e90dd60c0415e8c8705262c0c580813519b20dbc2998af50e3a2bea000c05b002e1bac11680010ad61594117918b18e50006000805b037a070c116802b052a0a3c00b81a5000a204c408878321360db414f829718f10a7e00b86eb031e1b6424890ad18d60a5e017878a800b165437486eb000a16fa0d2c22d00b606f40e18001052a217414f81a5045a016c0de8001052a16540b98783052e201a14fc1c312ed06960e181a500550a5e02d81bd052e070c116800100560a5414d829f05921b8437486eb05762ec41b58b6b061a0d5c3dc87bb1fe20bbc545823d04962b3c5d581e10c662fd43d842ef83ba17c43d187b08577165400b86e10b8220443e190770c6e078466a8c7517ea00bc0c487f501aa0c3c7654295852a320a0d2c6eb0d762eba015c001045a070c02d81bd052e005c37486eb005631d4645836b0b2a01648ab87c30e76204432f85c28057000411681c300b6005c37486eb0b1e00ac02c9157034a1f0c016881106d619948b1873b0cfe31ca015c22d0b1e00040e181bd00b6005c37784f70dd23194641802f0cca170c40987830fea07bc0158c1b030e0dec644402b837a016c0158000852b035c60d802b8056052417741a58b1e455c3e188110dd21bac2e180058cbe4612000c013039a08b40e1805b037a0a5c16480170dc230246008c1117fe2fc41b581730b2a19942b585c30876204c4088c07203a1e0c3e1881f052a)) (q (ReplayFast.packedGroup 6 0xd1c0b28161114222c432e899b04ee084c2f58623117a257c46f894d0a0a12d245ec845117a278c28284b511ca13ec4c548e58a0a12d44d348bd908a240447388dd11e2141427d89b084ef0e8c1a588b1108a09dc3a092a71df922c61258298914309dc4e0488b922625244e489e7111521e627d83090ab9211642283431141211614c8325120a0e8a36ac4f3086a12e214cc8a106c60a64008801f01661b541d188a102ca423a067c019003e058406746d5914209dc8a3827702de004400f82990166101c450814d0dd2156c2aa890502ca058432e84ed09f10a6637482990daa21148fc832702fa05fc182834b04a1211636a83a28ebb0ca449083450692268236ac36311410a66374829906360d8c807429985320e8e13b816e85330a642ad817b02f2228466e834b068e09441d181d513c20fb61938d54874745f43408efc853309dc0bd807f039a26441f680971186244c05288a106520d8c4a4816f05a20d1c0ae834b1b62373460f8c1d239e24a4476829907450fb627d845707da037c3b387bf0ffa09dc450832906c605bc1a3834f0daa291c8d8895e8dab22cc7ee88b087db115c27d8277014a22841b1816f11660d1c1a7890f2002235a13fc5071a8509de45083270652276c3ae8ecf117a1cc40a7903f1dfa05ac5678345069219cc93684850cfa09dc0e6827f07da14d213fc0190a1e43e436a42778aaa05ec00c817903aa0b24241827f0a6a1004493850f076e0d5442287b912fe239413b8878959f0c9c3ae873102d640fc45e814f13b62284567848318bd2b3e1a9824506a11d764ed88a10eba2a2e1a58345069a25e44f1889706ba1ee47f592c7125d27ae26991ca8b870e9c2e1475d82d61d743938efd13b6144c1a989eb064e14d49538dae8ebb1d7445049eb914227ac1a389250ebb0ca447a89e313961d7444b49eb924a276c1a988a102d60d424f3c3091129278613f82da93b705b44a949d5867221ca4e7c47f0dfd2716198832d12010fb6008801901160fb422348bd8e6222f24d3c8a1068e269c49549b788c24c1a4d8c461134f14a440187571fb9268646f894d10e61d744af499ba062265622b84611315263e38480bd20152326122907308c223224c0c17f02f20c74141497d91ce02f443f486185aa21824bcc2cf125d258e289896292e71cac8d7496b8a263f7a4b3c6b71075258e395853491f323e4458495d8a0e41f24abc54d0abe0b5435a486f865e0cac43749458a1e46a249fc4fd0a4d249e184830b11592496393903e923313f40cd491580024672482c6eb069e403a441c331239e1ee47f3923d138205ac7f58897055a220c47a44ad895a135a455c8ab1209243e45982cf1161241648282d11241242626a917a92071c3c331852891ff23fc4e885fd132d23fe30285fb131523e649a85fb125523be82b88ee8d2b1a5443648ef92122534926894091d724d445891fb124923a64a08fcd11bd238e4648efb1315236e165835c91b3000422548d5a33a101c0008f1b11230524840469580460064090817b06120b4446883590f723fac7f38695110a26cc7c28e811a16467c31880b5124e1adc4d790110f2e23aa34ac8d106120b441ac87b91fce05ec40488a3112242f4284810b10de3bd443486b7068a1a52436c023003204840bd817f121221b448d890f123e0c348178797021e236c48282c9219523461978331114522f6008801f1d9e4a5405948b992be0b2c49c48b7913a0d2c47d48ab859a0b3c48448a18dd20c9c80746d58aaa05ec2af817f057a0b0c1a486d491371ee426c9084912b143440b48898cfe49d2441c34502f605f491d487d8da231b2433c6cd0c9521860d6905890bb21746978e93026e38b242ec85d1a3e04c4723485d825a04ac6a84845988644cc57e8c331ab520fe28a83a70c5520b68af8156903f0e2c21684d509e6122240bc32f218649ca0f5c1eb1cf520563588211230d2046263880f88ba14aa3ffc4fb08ae4c123fac6050dc11fae78f8447020218c494447d78ed603723d1c4c90a4d1e2e0588f068ebf01ec38f46c78d9a1b1c03047098a0e49ca370c30d1dd20d6a35dd2c30dd214742258469080e112431586bb0b7611e438246db864e03f487246bb880e112431585bb08551a861d3927e8ca70cc4951464b8a2e1c6a31ec5eb00b5184e47781568c17144c38f807b0e41179e32a864f00c1176e017805922da455a2e1d0051075024e0498045002517060a6900e8b7f1ac45ab918680f716ac80f85df00f516ee2ef85ad00c1160e2868560871b0e34057842c8acb17ac8984561867a3fac7f38e810e1e02d43188efe8a77146c206864f089114de36d828d0da9004e0098d988983004c32544ab80263d4a21dc0130bcd0a8e00982a28847004c935441380262f821cfc01324c90dee00986528453004c114436b80264bc2177c01317410aee00991dc8553004c96f429f80264bca14bc01323210a4e009880e818f004c063428780263722142c01324c509be009920e84d7004c921422f8026444a116c0130c25082e009860a840b004c81641c7802642da0d4c01320f1063e009842280f7004c833406180261582013c013004d0176021806f07d20edc8ce839880030004116405b89fa1414102402ba2fe00168b4814e8003016c00080050dd200ac27b84f10dd64cc433c84428057) (q (ReplayFast.packedGroup 6 0x22cc1898fcd12820a6c2e0816124ea44c4203895f0bd6016c26690811275170628e91310ce640c214dc149029a24144af851d080e0cec14d90310c62419422e893b0ce6487214dc16102b6403c6318c47025604b460c81cd1949059602e836f04a222cc33c867f1f9a25040b2814d0a3a101c45d903082cb1484067405d80ba0594464835304a209dc53a88fb235e2714480835b0a0a17043dc86311dc101760b288c906a6094413b8a75065a0d6c3dc8fe700ba234c8d788d70a0a3be42e0405d84ee29d4196835b0f7e1f6c3dd8ff102ca23241a9825100ba0a6c42284fd1df61b842f5851d235e267420387cb0c560e041cd85c7243a25fa422d1af13d10a6e196835b0f723f9c282870f0c62170428e9031108901760ec827714ea0cb41ad87b90f423f9c0b288c906a609440bd817f016a05840ad821d044618c402e86e5247a1adc16385c1126a0a6c1508c610f61170627e86e1245617ac34185d308ba25d202ec35304a249d4196827713d2017427e81cf0dc217ac341416584ee05ac1a9825114ea233447688f9118641ec7e681d90f72170405a816102b6183444181651391220e04b891305a23f9c0ec832d0dc6220c4948e7904aa268c3d882a5233a0a845f9488382f605fc16386b71105170628e8407046640c44e486310ce62b3c90e9131125200041a385c0919b05ac4e348c98a420dbc128867f0cf2004400f80cf0a3a02cc818814d080e22ee0b0900f243a0002067c36f04a219fc89880ce908b265c27d84572455033e00f801101660dbc13b873d0e0e1f4c42289dd019e23a445940cf84ee0dbc128873d069e033c8fd88cc908b09dc43988451139222628d86490e5645ec8708e3d20ba1a0a422c55f0a9a156c2aa870b06a6094443188a323f621fc119c649253108c6454879710c50176371827714ea05fc8fd805d04622404451907b03b202f43dc8a41131224e2118c55f0a9a156c2aa870b14ea49d4324851b0e5640c4473887f11f2141c40b405d82d601740b2c905029a033e4449131132101760088019003e27144ce89c909fa066c370869b0bd6130448f9131029a05240d2900e80a709dc17882fd00a6033c482816502c20d2c4af89e911ae09448fd805d1339033e0678277048a0d341a2895f13d2275c46b88a3127207c6083889a819f0ca413b8251019e08c453a835b0f721e84119890113d2235c45191fb03b202f44ce82230c6207c2119ca7506520d6c3dc80cf069219240f888eb046623ec469889d03b2205c05e84e5131108ce11988a923f6239a119ca75119a1b8c8fd81d912fa262443f423192b222cc4af88df0c923f340f8894080a7014c13b895911660c4c2808845048a0d2c1188233129a1d74439816f258e3bfc3bb8bbd12812116459827712b20bf412888df019e3f344a0805d80ba07c2280c5111ebd07c6818851d1089014e1948277002205e400f8a7506b61ee47f3805304a207c40b58347117602cc47c85050e1e232434089790a023d4476f86071ba923e62ad85550a9a157c4e388ed24ba3f344c348c98a9a156c3168a7506b61ee47f387070a0a1c3c318873d0d0522ee0f8816500a6033c12882fd00ba40c2280c979223e277202ec5550a9a19cc33b87cb00ba3c4a0f8c053019e094413b8a7506520d6c3dd8ff10f723f9c7f5870705fa15542a6817b06a207c414e88631df621fc20388450c6219cc33b870f08563c4c280805d80ba18aa422ceff02dd0a767f38feb0a1a302c0ab41f191f60ab444e405384ee29d4194835b0f723f9c7f586e50ab615340bd8179048a0d2c1a2862700a6234c44e8935028614348b38157233e0a7415087b11d7607c47914053846608c41a2824504ee29d4194835b0f763fc442282770e0e232477f8052908b238c4228f1d0bf622ea029c24500a60232464c24504ee29d41ad87bb1fe213f4282929f1192306c4b888f89837118498049a58ab615542a6855f2052192428d870b2061265618e828c910b133c442497189fa0d6c3dc8fe71cf248ac28289a5132a1174387840712e218c496b4aa382022a8a109c17d02f20c8c1094c1189fa1b82605ceed233d301623384cf0979300e2878ef697ff0e5c9754bf984c23efa5fbc54507312fd6234844a8f6f18143db4bf1864e1c125f0c5790aee1bfa092c00f00160492303c4170ade061c913860688e30c4c23886f691370cbc523889b25a92ea620990b897430c348614b8f9c9204ac6a94b6b82a22d16290808e8dab13bc36a4b1386122022586c3d118512c0e16690bc831715cc0c544b3867e12ca17dc57921a90a1617d82849603005c5ff4afd802e31ea0fbc30f03ed185e0b9861693130ccc4c44af78dd24a72152c33305492b4e2d99180959f1b948df49e785f248fa16fc2df2341278e00a8ad285df145417749db865a4aa23e2c3090f892756184911a873f0d241cf49c18626478a4d8c33524b10a7e1a4829e850b0c0c14249a78a2e1b1c38f49a18a2e266e18d8343044d1d7e23384d10d41089e394875f044d262e636865b03d609ba493d09312291c0e38185268c171c9c30548e582fa05fc3758343060922f63749270916302142298d8291430d341824845a53e13fc4c841db859609540ed43a3a33a26ca14cc9a113aa237a13bc6e905320c948078363108a0a64192855b0aaa05f40bc83a30696) (ReplayFast.packedGroup 6 0x11842838fef0ffe1b7c05a89970f721f047f58fe70fc214b4295801f13d2249c8cf8497135d007e0bd817d069a4ba2008c0530022007c08f80110046090c4a6411f804608f412188b312be141460d401f80a614840118277003e24141b391c2803f004400f8053004608f412188b310e6141c60d401f8046253400cc36f20510046029852106a605bc029802304ee047c11e83530a421cfc1a5855b0a9a00440be8019003e189c0bc90f702ca275c46b8e39087505e618684fd0f763fc494f81790bf6235c230922a82f31eec7f887b91fce238c4eb850506621c3c31880cd262505961ae90f705a2247a08fc02306a6014c29082772385016618684fd08c217ec7f9405380a60dbc02c82770e850166029836f04ee1cec01186eb069a0a6c011834d0dd60dbc13b85550a9a00440be80190abe05fc00f816b08760a1c35a814b00b2256444e891b16263fdc4d7405984ee0dbc375817f0aaa008c1a6854d0abe0a1c0a5830702fa007c00c801108761ad40b5811f00b2272a08fc8b310c622b45898ff7118101661b7802300b20b6c44b8953059217ec1a6817b02fa05fc238889b09b204047f782c7016a1c447eb405992a6225c0bd817f065e226c36f92d502021ee426c90cb1fd60afa029c0532052008a029c08d04ee0174029895f13d205ac468830d11460d6c3dc8feb251625144d94053811a008c11e827700ba008c10a855b0a9a05ec3138053039a073c08f800115fa323c6798c1919da0ee42b7805921a2199c66b411f8592047c5458952823f05ac2a6855b0c4e1554008817d0032157c0bf801f050e10ec183814d023e225c0bd817d24760cf43dc8849148e256489888ee823f05ec0be8863116648ec3c9405384ee01740b5854d0ab6189c0118555002205f400c855f02fe05e400f8053023e0a1c21d814b029a1ad40b28e4d1eba3b7c6ea8f5904e207cc456416582fe22ac3d38896823f0bdc2a6855b0c4e33cc57e8ca5000213dc278816b02fe05e408f88ff03e6309c29a842b0292134c23f8283034a21b208fc17f10c61e9c487405d8486008e02e824900460594118805d04ee047c4908939126a2374495907b05621ee44948fe70889047e13b82310046156c2aa865d02ca017408f873f011a1404109829911f627a44e88635059e3d6a14cc9c502fe13f41868c1103360d6c34d87b91db23f9c2ca89c5061a0d6c3dd8ff109fa275c48f8f1d0aba22e44ce8503194a0e8a109c0230462047c13b873f011a14044e2805d05920d743dc87bb1fce3fc414c830d223e17ac2e089d71e3a084c4ce45c1861a13f42cac50524561c3c33189ca8a0308c4011895f0a02253446f833b09fa26da14cc8fb13d211144e8411f84ee08c40b2805d0562254a011c29902ca08c402e82770562047c2ca802311bd047e0b2805d04922482011c29902d609dc02e823102ca0a64158859510e602f413b805d0462059414c82b10b2a21cc2af854d0ab61554385894d0dd60064011811f0536041c6f887151bde116477f89408b2b0d9c472450180ba09dc1248958856305ac43782b111f6227449a80bd06d33f740839208856305ac437830d06b61ee47f582b109b20afa109c0b104250afe44b907d125d0ac6186835b0f763fc437085eb042602c44e58f1d13210a6602e82990646241214cc16f049201720b2c05d04920174158829b0ab6155411883230a02197414c828f03de09dc0bd817f0e7e323c67c816f02ca056c15e81cf039a255c2ca416582ca086c47a42b185320d8c4054299851e08c402e81ef04ee05ec0be82bf06d207344ab82d5039e05ac19182990a021cec2ca900f219e0ac42888c050d29165660c8c8f15fa33b467d85670b2a176a280c6eb0692403a14cc2990eba1bac14d42bf82d605ec00c802302fe14041a482bd057e1b4409045018abe15342ad85550e1608c402e82770cba05b414c8eff0c4a084c0a489810d6a3fdc34a429b8646403a118c24b00b9033e26a853480bb033c1b3836306de09dc02e900f115223ec2ad854d049e189c71c88f080bb01742af854d0ab6155438580cf06de0d8c1b3816504ee02f444e88631f9a25f4472900f09e240c4127865c82cb30bc80740cf80ba369402e82770ab615542a6855f019e22cc469823124ba211446b40cf819e094402e8277053621a42e0887311be02f419c855f0a9a156c2aa870b12be14047408f1702c921a613b805d0abe15342ad85550e1629d442288d106b61ee47f58fe70f42140429a888310d202f4451889d1f9a21fc77f86310e1e1424442486991f621a448091fb0b06239a441c55f0a9a156c2aa870b02ca21a4740890082cb156c2a68011003e076411186311dfe18b40598164908b09dc128805d0b83157c2a6855b0aaa1c2c00c82330c5a222214dc8ed11f2025c4d2888a819f09442af854d0ab6155402e870b04ee004400f86790536033c05985c111da025c119888a8b83157c2a6855b0aaa1c2c77f429b8ab615542a6855f1166234c118925d0e56235a067c2510cfe19e402e8277019e157c2a6855b0aaa1c2c395853102ca237c47d91fb2062239a0b2c16512b222744f48a75112905967e68165053644c44ce429b9f9a1e5c898887e82cb40c44a0405d80ba05940b4816b1291059602e829b02ca05a446f429b84ee05a44ac416582d2059427e805d04a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5644f816912b510763ef841c8d8f1c9c814400382da000c4aa4409881201822b0c37706e61b1a228c72709b90f8e2878c0481e718643988efc800705ac00184cf000613144d5861f1131000e00181510e29000e44c800308a2264c4b189e50a1a45ec398856101e6277a001c451132627343f383e30ee2117c00180850f260dc41b987aa87c7000c2038511000213e4262800308e625dc81d845f013e0f8a3f3c0031229199e00084f888a3114433389cc8f5735dc7c4912f1ed51cbe1cc87d48ccf1cbc33389628e5f1eac39786670e6245ea3d5c45113991cbe0b589e513be1cbc28688988e5f13fc44c86e506ee0dd40a1872e8f27132c4d547658afe182415d8e3c8d6b278479d46678cce1c521f1c08506e20dcc06f83e30fb21d92228c71508a2199e26284cf0c3e26aa228c71502861e4c28686b508a20c9c197800300020d4c7f48667135614442338e0723b2109c3dc80ff2546245a35ac37706ea1ad2228c65f06a61e4c383800312f6114439d83711eea000c4bd808506e63e4c8978d828f27116439f89df0e2a279449287270d62245c4a28309101226aa3b8c00312ed1cfe1b883750e7d187e285861f20d24a2a158c34d05611cfe18684ff0e7d1dbe08687c48ebb0e4480c473f8bf23b9478e400380061c5239ad1af13c91cbe27580f28e2b05ac44c46f3859e0b4444c8917012a24c2363c55f0fce127235dc69b0dee17ac928436d8e762422001c00309aa317c1b64695864e0ac21b6c9e50a1a0cf400186e909aa45ec39a873106da1a54740877d10be1c3c4d586670c6a273234ac0bd1356199e19e810f237624c44aa88f71fd62c4c3dc89170dbe20d44674003800624221b6c50d067a056633380b502b23b243be86b710be4bbc1d38221a2f24b5a001c9df0d2a000c28689e4800f03fc7fb400382da1a54003800281e71ee487b400792aa0cbc186800721861b1a003c10902861b8c079855f09fe3fc41868993000e26aa079c32f061a4a12003c38b0faa1a6c0a486f30bd610ca001c6950dc6050c1bb83750006258419e80070eda21643bb919f02ae46ec35b810113d6251a003c4d509fe250c35d9249109208844a340038d2a000c26a8007065e1b8c0a1837706ea13ac3b687b90eee1c540798156800f13fc197869500061354003877d02ae46ec08080f30e2a1ee47f3875d249215844da40f386e20dcc09a81311cbe394c1f48d20800f0cbc18687c106b5000e37184d50286150400380030a7e03bc1b6816d0d8e1ddc3bc8feb0efa3fc42af87510f72217c27f86bb061a0cbc3e3882d254604ec079861f0ee220e43628ef513c91aee39f894307163c6c058848f09e622d434d921d062647221b6c4d5025e04ac09686bb06da04bc095812d02120404077872f12aa1b8c26a814306ee0dd418691270f723f9c27584ff0eba0dc41b9838b1e363d8c6af846b015602bc03780268e5f04b4084810101de1b8c26a81430e5e157c27f873f061a449c3dc84d51fce207c3aec99f130a300c77a473f903e250a397c12d0212040442c87bb0e2a25844a38c03233d1c5618691268d8f47340ab832f12c11aee1b883731e7e3cd41f48d528d2b135434a84d90a161aec197872b139a1b1c37084070e1717ac90e46c78dc217e44c946bb8e561cbc28986eb128e0e9c4a78373233a119c4a1914d08b217e47c646958e5e2554395830d065e205c40080b5061a23dc32d835b1dfe1eec7f886948d6b13fc2fc876e8d2b273478e89928ccf0e9c3f5462786920ac230fc37706e6042424e42758a323b5a070c315214d00be01787ab02e204f409c813304ea03822edc2a10bb5182e28d92b48b83169c2234095a3c203fc12d831f05aa06441418017111e02542e082972471179e91c822c8b83096c16a819103fe009a2ddc17d091907ae203832725861b6c37484f917ea09dc0f5846b00c2082c87192dd076a009a2cad19d080e147406690b909f22fd4871846b04ee0bdc46392dc86f313fc1bc455f86ea0ddc3b6455b859a0b3c584455580ea3c0a2a6d19d07e9059601d81648a5b0c34371832f059e26248fe4501880e14741939123250603343a0901f207e187c8468277206113c627d837889571f043f087b91fce0cc428284fd1206304200fc5f9003d108e28883a0882709c41d1d0ab0311089e2bf85e100c100460088226873f00444cd437b802226821b5c011134d0d9e008898a85ef00445d440938022024a177c0110d750b1e00885ba857f00442f342bb80221b1a03dc01100f50ac6008860a8027004400940578022015a154c01109550a8e0088b24853f0044151429b80222bda0d3c011034d0a660088422852f0044209429380220e7a143c01115a509de008837a84530044114426f80220daa118c01105dd08be00882ba845b0044154421380220a7a105c011052d08160088292818f004406341a9802209ba0d2c011045d063e008822c82ff0044105417d802208120bdc011035105e6008818e80c3004403040278022009a0b2cec30aea3812031c0632279047e90e84f31e35017619d8ffc80a741f47f68fdc8047414c43b8fb907b2360a00fc4ff0dc10046008824500450046011827700a600444e8805d047a256410a8a75023e227445b816513d2033400f416582f605f4282833106b61ee40668fe71df208ea08fc8d314ea) (ReplayFast.packedGroup 6 0xdd60778cdc85d31464203883f09f20e34237820485cb101c78d838b08d610b41c682d7040a0eac80242df8a3206940b3409388ce20fc2038f1b0126420214eca47053a1ee2110c3a70e1e1c3431886b704410b5e05580af004d06c62bc857717e1000e00189df0362000c1d682df098a4c9c4c984fb083a141437282e505ae14a2172c37706ea1fdc40184eb0eae0ba40a182e486e7103c1b842df898a133426489df13ca25dc4d586e9083a119c28b837b122e13e44aa830905a20b7c44c840f06e20e9c13a4371823206940be875c85bf145c283832f105a040408391050da224c2161c5fb08e1000e16f841b11320b7c4f2816903620b7c26484cd08360b0c1b98977135625543798003139a1cd496583a701f60b6c79e400392aa1bc400183710cbe1cfc3a189930f920e2c92486b51bd90b0e26284c90a4626d422b82c3133d148e37588991356147c23384f908ae101c4c9441b8a0e1b8c27e81430abe1ddc1ba837709d61fdc0a880030a5205bc384846113ca106c39689cc88374bfc81488f285bf0b7c0d883ad899226aa18cc3a902fd0b7e0d884c5099a0b7a171c3ad04e90b7e28284fd0dc60ddc1ba82d70a521fdc3fc880309d63fc43ab82e905c6050c37a869b08ce122c07f82df0a0a13f429487f71fce0dd41bb86e309d60ba44b3870c85cb226448b81692546255216fc87b121605a4951893c85af0b0c22b89928587119c46a41b183620b5c3b882e505be13f428286e506ee0dd418c82c31bd60ba479586b709fa149c3fe87db06e20dcc0b485c710f6102e23385be85871b9427e82df0a0a0ddc1ba8deb05d23cac35b82c309fa149c3fe87db08ce0dc41b985c70b7e24f2161c4fd06ee0dd437285051bd60b8c29387f91fe21bd4401875705d23cac2a0853f0a7a0b0c3e391510d450b7e27e85050dca0b7c488841b110e05a4161894685bf1b943838505081626148f0809f05bd102e27e86f106e20dcc20d88870a4e1ff43ed85c712d2000c1c581690e7a102a20dc4fd06310bae967816e85cb06c44d582d70ee20b9420d816911324c9c291837106e6424c17589648a471b9427d831888370b9416b877102d2227c20d89271331106e16b81430ee21414372837706ea13ec27587f708ae1492172c9df05ae1dc41728955264e0cc428286e506e20ddc1ba87d90fbe13ec29187f70ff213ac3ee841b0bd62fc4242848319551f7e2958803083a1d5c951890c8fb30cc407786e908ae119c20e890d05a24a8c3dc87bd1fce1dcc91e81410d6e040428a8e070986103c1d9817c85cb0b5c3b887d9264e0b9427d899285cb0b5c3b885050dca0c6417247d999ba027c374850505be46744a147658da605ea392c43d09850b5e00182d7138516fe268883a8ac333745ab8bf0883b03fc2df8cdc85af06c416b841d13be27941bd89550e4a27342b086f30c39158628b86e908ce13e41bd89550eca24c436892110fb204042b047d9865e2f3c27d919d13251d9628380528e4b1c9477e8765207d1dfe28b8467069e069490c81670edb10fc2614561886a130a20ec1b113550b5e4d589e50ee20b5c20e895502d2226220ec6eb0ee20c3444c841d122e0b4430e89cd233a4b2c4c9893108ae30aa20ec34f083a0b241678931069e1b44969441d8c3a380c4e643678e3e1c8c324874286330ddc1ba81430a0e37aa07cc46f022603e2175c45d0b8e14ac3ec87fa85af141c0a1837506ee1b8c27e876d0ff224fa14ec1ad053906c63b8836703620b5c4aa81010212043418c856109fa0434080800305d610744cc8937012a2474168861d13a61b7439e90fb05db147c20382ed071a187a20ec10d02120404379841d0efe267c30e872513191dfe36d86e90c3a1c544ec851f21f6187e30f844a8e2b1474847441d80060dc41b9870706621d044c989310c32025448b92a30f7e1f6c2e391f512ed0bae17589df083a0cc44c989172546370c3e089cd0c7b1f843a745618a060b9220ec0eb13c90bae04a84dd126d0b9629388030eae0ddc1ba82e51bd60ba4171841c85cb0bac172841d8de60d62205c37106ee0dd465c8cb71bd50c6628184fb05be027c8f0840b0586241c1a384fb0586027c8f080a5063222ba205c09f12460d1c05288b5063325bc191814f01ee08b2161c30905a20b0a16bc77106ce06c4001816e85870ddc1ba870305d20bac6f541b1821a0424080850302d221c40d8888105be0294124886483630c640d8814f06e20dcc161852b0ffa10743ed817d0b8e102c840887a85871174783887a83630d4c281809f05be220405880ab015e21940d8877f08c2117444f889310f60c4c97f8407243a18f445241b1867e0ddc1b9852b0fee1f9416b8b810d6e0b0416182610362009a20ec37706e61fdc3f28b810d6e0b5c82242df86e20dd427d845708390a9e16f82a686cf1dc41b3837306ee140c24e87510ff6149c27e85610e2a0dcc1bb8503093a1d443fd852b0a4e13ec3bf816912a91dfe4408875259e1184449461f88d608122b0c7710a060dcc1bb849d06ce1fb43ab86f306b90d9e1b983770a0612743f6877f0286187c0ab8a8f05d6158427d84fd02ae0ce48e6815513ca02d41b3839f11fa266428d9036873f146c1cf436792b6248c4708943064e4b0c1b347ab81de03f407b8141020208b23c9c43922de08123b8c0031385)) (q (ReplayFast.packedGroup 6 0x51e2b5801904ba051c1b68add074605ac83d87b90d3e076483d87b90f42101c288832d0aca468c3188223017a28ea2b2c1d920f61eec196830d226247842f586e10146136440b8a0c874725cc1d1436d828e09742b580190c2e2b741b6907b0f721e847f584070a221b1454b8a3903b202f4939822309b218c437091a30ac90db63628a9920f61eec3cd81d90bf6203405187630fb5051e12e82af003209742b58353028e1bac1b68000828f101c28881468c2f05ac00c40038006185a3a5c0031fc91d1e001874a8e17000c3d9454380061fba296c003100d0de6001854286ab000c3a340098006002212ec0190ad61c2c125816b04ba2b445468a2b03b21e5c05e852d0f6a2eea12ec25d23f6295212ec4ff0d8a0d4c1aa86e123f60974539826906f10d5618682cf06aa1ee43dd8feb0f3618048ff89f28fb7027c8f08a0c8f6b1cac93a8349168d1e761678b528e1715ac38580188ec70c3405e913e8e7f2ed48fd8a968e1705ac5e986c5061a0d6c3dd8ff10daf3c745db46c5865e0cb450046c388e6112a34fc9f30b062a6a34eca3b0b062f6a345cadd16a60cd48ff4689800210f2170c5f908b2213433482e105ba3fea300c1d9138117d604292788be3021498b456b803205b45bd44eda0163a021d1c4070a221bac27c840712c64a44239903a85db18c4916426986921cac93a41f78cb60626276846b041505de36b80b3217e41fa0a3c0b10f9e26ea0a2c0bd01b61d843b18feb0fba3acc939401980322f32051cff10dc64a7c051909c814f0c3419683550f761b8c96a85fb03b24024051c4df03ed00665ec80190fbe028c0c484570746029c22e845709fa1474176856b080e17d43dc87bb0f7e1e6c7f88767253e17ac0a2921d1595051600184fd253e17ac898809f0c0217c45328fe7080e0c34371832d03b207d40b886890a0a1c3c38686310c721a1c0bb90310f6a05140a380b50fe2183406c82690d891a2690e8b9e8beb41ec87b8ae08ad7115c5db42698106185a053c45d08ae0bb413482af080e2a140538a5484d3000c22b84fd15a22eec4c1832d20f614147fa8c110f7215b47f3870f0e1a18e431b85870d0e206a0c4c18923f609a41d1d283176d09a627e922f23f60c3437182ed15c22eec196907b03b2066c8398c110f721eec3df84e70bd618043cd87670f6244c4344809f01be07d4041826907450bb63758bb705da08ca0c4c18904822a62181c32b156906260c4830d09fa48ac5ed42c3868e068e6e2809d8fb60a5c27b8303013906261a7860b1c061adc54c83230dd62b74590832d20f61ee43df87ad0ece25bc13990fb02021f6c4208b5281472f643ef830d0032028c230845708ba2ed45cd851d080e0e340c48adb019a42e489190e320620a5c5eb863116be14141678e288313101c053c32d0e163042051cbd90fbe00640d184fd245e01645eb91fb176a448c2fa405989fa4b5416180590b6e17ec17382d1109e21443ce87530fc247dc053866d0e9e028c2b581890b1e133482645f5a3f617d456d8bb520f61f043f0852b098a13341728b9a8beb13f43f592d48bdb04a490c41a38fbe2f6439f801903460c3427e91c30ffe12ac11e8a9a83470c3427e86c303461a2c3ff85ed09562c8c5dd82d10c3a13343c58b9e8bdb12ac8f78bba8347147437581a315b62a5c5da832d016226ec2038c110bd61a7a0d1c80103462a3453182d10c3a131426688088347068c5688aaf05a21874266878b1595068e375851d09fa0cb40cd8c110bd617d42f681a3016222344dd41a3800641ec3df876706461bac3838983162a25bc139869d21f604043ed8b470f8a068c4ea480190022a5c8f78bb49003200452a91ef15a1200683d87c10fc21d3c26284cd10022a34404c2e5150920068f78bb68fff48ac5eb47ed865a2b82361c7ed17a5068e0d186c28fdb13f42fc86e10fd70cb456e4333866621023f3d32d10191f7e39f8b7a84e702d406480c301b605f4929402f800619a433585ef0bee16443618687005e09ca3edc29724421f66207809c85cb101c44882e48f4f4ab41114771865a07648ef91ce8edb2dfc561844116f114de3a285368e7f05a400c47358d3617ac262925119451bfe230845717691a2e37f8461152d05de0018fe7067607643d8870f0e1a07d40bb868b0c7209a490b46ff953629541bf8a96803300640b746f3859e488a35dc32b142d1ad635d86f486f32a6c52a879714f500665e683790d6a1bcc5ec8a3b0032141c5eb8c1b047e2a6a379c6b517b228ec5e9892d15b91b564de92b28d6b0de497f8bda86f32f3436a86ff047e1ad427e87210de613f428283790a52118422e8bb50f162e6a390ca01088228e237fc24d0da91bce3fb8feb055a2b7236acbcd0a0a093c5ec8a9918362f4a35aca3d15be3fa45ea46239476041c5a945e5908e123a18bc09f19b90bbe30f82ee83330c5c14682d30352066493045c786623f84778455f8e5203aa218c623201a101c05889bb090a10c22a0c25b05aa1e9a29fc0f71e3512ae25590f68a7b1b54703452388d6231a163c3490da20d9a03dc07b058e12e21b5c51708ce1ba437f901f0d5a0bc41b585e50e4113ae18d829e88e3119c462446f86361ca4380441ba432119c28f876d21f50eb61c9839507570afc30f90308007000c3b843778e8602321b3c51b06cd) (ReplayFast.packedGroup 6 0xc34915419b840a04640a1c1a5038e1f62081c36105b23afa008c01101430284123802e814300bc0b68bcd028e00bc008924f01424b3c13f40c582563932008c147005e0dbc7d1801119ba083c2f5816d011a0d8c04f80a106361ba41218207060a094c08184dd018a118454b8a3917ae2b6c58f81430dca0cf40ec89f4818b03144c78adc820700bc1cf8146802300bc121801081730dbc0174011805e0d8c0a4802f02da02840a380110172066c7838ca3020614ac3fb8feb035628ea081c46108ba2e6a05cc02f014205b40a38011033602e40d192af02061fdc7f581ab8e122b720d1ca2b09f6068a0cdcbd117962b647f48a3682070eb429484fb177503169578a39140212d451f40b984ba1bfc5e540118636146c00840a182d200be0a3802f018a1cc46e18b7b005e03140a38ecf0e6240fc77e86090a2214d43588763033605ac2f583270cbe1ba4484829f1d1e120c323840f19ba027c8f480b322d200a42c68565036e0c2c8e787b90f761efc7f5879b0ece028481a91f702ea077413d829b1d02473496380b50172040c22380091d061e5441281ab0c7e352406a8f28853728ac2fa8a2484f72eec2fa8b9e836f2a344588a84833705ac39885110a6a3bf4304903f064e3b3c4b586491c7a0a6c2d8844704f6120c66e40c596f600bc0628147086205ac0cd8a3b15320d3436f419b880e144437489251d1e317a062cbd3028e00bc5bd819b176e031477e85eb02d60c9c158890908b2159451d8bdb173a14340428053105214048de8b530c621d8c59080b506ba0c243dc882d1fce04041d1919e818b2edc1d5816b0a2203145ce84d50a021d8c1ae87b91fce3fac51d9119239a4b1c7c2919f016a04045a986310d6e40449768449036e103c206817d02f64952280ca3b0a1a014c2a08b52818b11640b583b9010a14043b1835d0eaa1ee43df80b51fd63f9c3b385f1013e28ec66e80c5239a4b1c7c2919f02fa04045a986310d6e06dc8084501a30e1ac48f080ff0a6617921d5c32705622f6a0cdc19b17a507c605e8188833700bc2808147005e2dec1d58bdb0a2203ac36283270c4e28ec56e80bd16a61a2c3ce819b0ef63fac35b87a50f7207c438d43ab875614062808fe915b914060b58a3a8757051c3938bda86071784224402f979a051c01783030a022dec1d583ad0662200c3ab8a4715311406125802e875b13c45db43ab805e051c1778bda8607186489880af04e605ba177d1f302dd068e3908a3e805f068c0178cbc84e714740ff402f828e0c9c0d18bcb0dd200bc22f825d1732101c1c6851b210207ac96181ff17ea0afc8d1402f82de068c0a386e9005e2f2c04b8a95163a0c3c5bb82d106ba1eec3cd87bf0ece1d4c193827317660b9628f83270dd21b6c9618bf5075509ce1a7851f014a17f407a80db0cd2075c05a86310bd9068e0b78b7b005e068c5e981471532085c2808bb6843311ac29f42178616118427d80a50bfa08648eb84e308421f8c3ab879f042d086618587f910061e6c3ab821781ea0b9c52341a396f600bc0d18bd283ff0c9c37482ee83472b7454c832d03b20c2c52387bb0f821e6c3f080f50e9e2edc26282e51945068628e81ea81eb02942fe81fa805f08f4017409d8c421844030402f82de00bc65e802f028e0c9437481a1013a085c07a81a3075a06845eb8b1f0a0a0c2483984fb08622ed20d1c3250862068a07ac2d5031a096c07a888e83470eb40d18ae115a22abc2828878834707fc1a392a30f7e1d9c4b78273034507fe59181ff1629085e0178147013a0eb40d082190e8240fc77e91a70d364a9c66e80ef13c2165c184835b0f761ea40ed8217156908665eb8b511fba1f0421887e109e22ed210bcb55168e07fe27d837e813b1db427d843116d900be0b78bcd028e00bc19281a103be2dec590830915ba1d8c42587bf0ece25bc139809d21f5077e16a818d04b60a3407ac54b03fe065c0f280f5004d00be5e68bd3028e00bc16d9187254e47820d0c4310dfd00be5a9814716f60c0c2cb82cb06123f4c3e087e10f7e1d4c3b387bb0f5218743de825508c21c1c1928add135210c41398bb721f6475c08084e109ca139c3e289d50eb606840ef8217043200bc06e4597902a2c822b5c393091d0eb619887ec86070cb4181436d8dd6147c5fa83ac86d313f4294901b1df509fe56e8a99147609fc5db42a78a0e1d64384425d88c24a920f8c6310f4d066e19782cf020e054c3bd87791fd61e943d787b9054d06261978368828f2f6400c856b028e09740cd8617031207c42b28a47069b1a743dc41f1953643dc34f87b88313144c37584070cb61a4c27c838d0311066e2b5825d0032051c0f8834d02d608541b6865f033647ec5db419b86620c341ad87b91fce2a3445f89f309fe3e148cf86e1033617642cb86870bfe18fc410870a86db0cc4186835b0f763fc43dc8fe71fd60db439f8f1d151a28ac44d8e811f0a467c08080b50c620e8e35b919686db0c341b691fb168e070c515436d94e6070c4f9434d977647ec54d41f1861a25ac1a6816b18da1cfc36b81f10d9e0db43dd879b1fe23c74546831f0a6e075c3f3436d86da0d6a0f8c30d07460d6c3dd8ff11e3a2a345a381f114551b5e18686d710a61d5c1ae876385a22c8235dc6ed17e91596198832f147d0e8e19786ba86db0cbc51d425d847a))) (q (q (ReplayFast.packedGroup 6 0x119c41d875f06361ba41a08113023617fc32e840f03da069418283910eba099413e84868d17176c1d3851501f613ec295868b15de297c370c5fd014a1b84499468b81f61a2c29585db074e145427d869f06721c945e7469f8ffa1d4c526869f13f91c2e2fe80a511951a7e34f85fd014a1b8631886a08d1705a403e437389a23ec2110ca0525b62ae207dc37b00fb1d6c34580fb179201f434581a3a12628c203ec1a3216601f4370868b0e160dcc33880fb0e4216ac1ac82210edb13f45e342218f821f843dc8fe71792141411091c48ce30c2c1868a928b8713345c940fb86e61484163870b0d1603ec2e18a31169a2f1c5d091c081f70dcc0d180fb05c5190e321867083bf0c740ef409389a2024a02cc46100b1109e27984268d17104434540ed863a03b2070c33f01c11dae2ed801087d30fa489742cb868a218205fc2cb017d1d96197882c8ec7142c76244b78d4e1ab425b437386e61d6e345909503451bfe3748e07081e145408d86ff0a710dce1b98da48b870cb419789fe86e71ba43af83731c0d16ae1678b4c8acb4a342b285ab0b851d66196832f140d1cfe1968331065e282a392c1010ebd1c0e27e830d0e051c86196833115ad03ee29082c701f646ba338c6470ce11c6e41d86470da6208c946470b8d162dc2370c11b0ebd1a2e22b81a28d1305f42b0467182f619c45f844b7845e08c20e3c32d0dc1068e6d281c70bb61c2c38d81a2838f1c2c52b81c715822b1c2ed8a53096e09761b48efb0c0a138c71f41c78e16295c2ed871b0d16046c29c81c70676119c12e875f0d111c6e3858521058e1a2a385c5190d16046c29c80c30dff0324374846702fa197439287650ac11b863028c108daf0cb452346c5970e0dfc5c5469f8bfa19a234bc30b10951a2e2ed80fb0d2e29fc362868b0d3e14141b48b888d17176c07d868b0d2e1484906869f038d1b1634b8b708d431fe485787fc8d2f03ec2ed869703461a7e26e828b05b63d4234ecaab152213c440187571fba29da0d1c1ab034648bc5e491fb17dd068e55481a315551a5e34580fb0a4248320d1c4fd03451a4e77e903f0afe1974314468b8bb60942330caa70bf22ab225bca53014a2b020eec32d20f6291c55441c7971a2b245408fcd16e9012e0b3912a808f0674025804719b9059e01e81dc81f7176c12891b30bb6094433c816701f60b6c14580b50a4205bc41180c924961454221840f0ebe13140be90b31d26391c09581c682cf03ec21b85db04a219e42a58e0681f7176c12886790a2a14842248447081a03ec1d8816f069e1cf40bd83ec81f7176c1288679088e0ec428a8449081a19fc290816701f60aa439e41678bb6145412886790892103420781ed0a4205bc28a8679088e152c0b38113096e182c39e83ed064e3afa20dc11b0da2106a25cc5a7097119763778e0e8acb0e9c28a928d200a1592325c4fd17dd18fe2668acc8c37173c03046179cde3ab40958d828c1304ec68f45ff8dd2381a28bc517242117c652882a715e517b62958529099a14145d745e78a2a484436892e28bcb119c89d808b00d601bc76b45db849201f208ac11517f1162655885891421122e14a848a8b6711845e240c5818a3a5a2cfc5451b8d165e1b283048b1b17848e945898a0e36f43844565a22e19722adc1311d5913d627a86970609152e27b92d7000114fe1f083d51ab914062d885a507fd12d61d3924a875b0aec3254221898a08821d5c5a7097d01c603890e08747030c919437d8086409a1b1c70504c602721b0c45d06f90d3637581e31141066e1a689ba80fb092c290807d02de1bac28b846709f2103c206896f069e1dfc16f819b0d9a1e4c07b878d0e8605ec2b0434d8162101c3e743018b3e15d42ed42ff9bc236040688e1e85fb3edc7da8e691eda15c4343841285f335e46be86611af5066e0cd822c85170a2c2ad8b3c85c711842c4428b8ab60a2a14dc11d022a009a145c2d115fd09fe55d87c715e109d61678b6284a717e433440ed85fe479a03ec0ed23de01f20e3c7d70a5506de7378ead025a3d420a1d083161a3bcc7b040ad86620cec95e40a9815202b203ec52102de03b407c8519064625bc04a80ff083a478404f80a9034a009c0a184c509a2179c10283b305f20ca489686b703563cac12981b700fa01fc0e341b78b660634909828a835713f427d8bc68287119c171925e81db06ac076852102de050c85c832308ce25bc13a84c509a200041298e070a56103c4018757171606dc29c80c9040a05f47ff41b7957e06da13ac46704ea1a841d980011c0e103c0be84268287056c4b781190226050a13dc1331e8d094e22e8457172d071e295876b01bd03b607681ab81624674783800081db03b427e84fb178e03b427d896f08ce14840b785190dd213e4207840d034a06ac35686a702f60ec413a84c3098a134424186b70b561b4c16d82310192022c129923d10be1f8484a852a81db25bc290816f01da044c0cd40ed92de119c290816f0a32071c0b382f905fa0ca427c840f04ba0ecc013817d01d90976233851904ea130c26286b71e55071e4b784670a4205bc28c832301860324102817d029e03b41808261038e10f413a84d122d20b6c12940ad815a0692129c85d08ba2d9a0eec03f19b9071e21e927f0986131435b82b4836f4a8c59941aba07e2fc430d87408347) (ReplayFast.packedGroup 6 0x4bdc35b922f050a0b2c52d428584b613c4401875709f6115c917907b06ba0b244a58aa883f713ec22b8353005e4bdc36081fb050a0b621a5c2c910290b6611e8aba850b13ec22b8353005e4bdc360844104962d7a0fdc3530a4202540b741f980fa13c440187570ca607e403e84f110061d5c32984fb08ae48bc1258a6883f30cc427d8b2b08aa0dfc52381e3956208f4534407d85b201f45c54181814a17f433681f90302037a03ec07d03c6016416c802f220613ec290874103f6115c27887f71fce39e4193903f1dfa17142bf836102de1a9c14f82850bbe2cf41a581ad25cd07ee2648457058501f6122807c815b096c16a8191052e474203ec2d900fa369402c802f099213ec056407d80b20b6401781e32206091458484f10ffa1d9c3fc879b08ae1b9426484fb14fe254456280a5061e0cec8c681d9248e07ec0fa80df21ce01f435c86bf0c6e180c0c18081016e2da43a583790ba6333c3a3825724ed0b0e53f87f3171109864b7835e83c7016416c852109e21fdc3fc8fe71fe2092c3a081e309ba14840178e7909f613240b780951676121c59f91091e55078e16c85210496016401784f10fee3f9c73c845709f60dcc0b78361167a078c1a388bd04c225bc06382c286e7092c16c84f10ff23fc45c38b09249a2e221b0c6c5158902b604a8487015a3caa1afc2c302b60324061820502fa3b7216cc5ed02d20d841af84fb00b20044344837305b2170c52884fb0992140c22b85250ff21e6c74492db05ce0b7407a8a7885b30b6450c43738a06115c290854706e617c21afc05900221a241b0816906be13ec264850308ae14943fc879b14da2cbc509870b1d110d7e27d84c90a06115c29287f90f362aac5288beb0bfa0294187835f1d110d8602c84fb02d2091c1b0468980b205a427d823f06c117b60b4824f00b2004427d844f0bda090c5034671882e340a330c6c10fd117d64f68369141117c639c8fc08bdb110452445c396c22f5c7f18a4c89cf296477d8aec890f216c59e444f867a3a221bdce7914350d865288af317b6097619c8e8884b30b44273405d86620cbc51a405980ba0dec243844f06f60174243825d06c2176c338825906f601745e38b4d15222f2427e80590656141483990b320722f0a2cbca91061628c45a6850709d70cbc379436186c209745b844e7859e2be2268d12506d509761bd805d04ba121e32d80cd1b95097622b825d09a2121c273821717d5139e2ed8aaa89a309741bd84fb00ba121c12c84d106162d941678fd30f821f8481c85ec89a3176c2438aaa896f0b44599448784b213ec12e922f0bb61a7212ec45704ba113e227837b02d21ba42ed85190a421d0481f8efd0afe18a42f0904e84bb0dec0b48487014a09745c444878bb629fa227c24500b909661bd825900b9100e1988a4686f714841b0816e86e719841b485fd17d90d86121805c86830b3c50d42e386622942156c2d114210a465988efb14d1068e0be814e81cf0954273931e80fb133414885f480e302647ed921a80bb039c56a82e301ce01f402e80710eda0dec5e4407182d228c47f48bc280bb01f4073805d25fe2f2202ec07d01ce05a402e81a30b8501760738a3100fa039c2ed82e306c2076427e84d9055a02f47f58ec900ba1fdc35b86310a5611741a08733207e145413284b700e244b21b0c4fd152609940b489f1212613441b08a8285c7039c03e837305c605a41538a3084f3118413c85b686e701f497f80e71792039c03e840300fa039c94783728807170c849837382d228c21a0d0931729039e22b80e706820dcc0528af104bb13ec12e43738682176c52d434189f601f407382a706823f340b48a4e8683176c0b484fb054e27e218bd2ff15e509f65788efb14b508b65258efb13ed04562fc85fd13f503ee08d81150459039e22b80e7068218fc07d8f410676141403e827d0e660c6c80f87010bd613ec29491b50ff21adc3ee83168683115c03e827d0e6603ec37484fb0a561fe43ee834102d2493c77e85eb06e6381c2018421054e02944fe437384fa01f43998efd09f60d0481f85eb0a561fe43ee918d0d6e0c5e3748e0704ca100c8bc842109060c5a1a0c52b0ff21f743fb807d04fa1ccc07d86e909f6493c77e85eb0682297c70380a51dd50d0603e827d0e663bf42f5924f02d213ec3748e0704ca100c2688421014a27b213ec0e701f613ec03e827d06e605a41a04373889e11545d343419e82131428285290fee11c431f837f099a289a13ec27d01ce2e4429580fb00fa2bcc28a85db02d209941a0427d81ce2e4429587fd0ece1fdc03e827d0bb605a413284d1144e27dc042896c84fb039c5c8807d09f60dfc2ed81690be209963748e07081e19741d883b302f61a22073c45701ce01f43998265098a119c3af865d0e3613aa132c0e700fa1ccc1b940e785c6176c34985db00fa0c6c374826504fa1314233875f083a17fc32e883b081e07b4073859684fb13ec1d3827d0a0a14a43fb84d10bb6121c2f88a0489a33f9c7f5851521764734268919e8be313ec28285290a2a17c437089ec8be3141429487f71fd6145485d9063239a13462798aa2890f13ec13e85050a521ff43b385db06760dfc8328631054e27dc05280db016a4a32132c5db00fa1344132434189f60a9c34f427d88ae176c07d84fb00fa1a2c26285f104cb)) (q (ReplayFast.packedGroup 6 0x1fdc7f591bb06721fe47f881b483fb132403b852b09fa16ca03ec1df00fa023a0efc1df1b4907e635386ad052507966fd808e83bf04540cbc39f011d045600e8059032e04540a3876d00ee1fe47f88a3104ba06d65e38bc315aa16dc11f8a90832f007402c818f022b2edc08a84fd153a295c5898b1a822b01dc3fb8feb0229063e97f808e822b2dc49458a30811f06d408a818f011e065c00e8059005e13240d58b4b166e0cc40ef91870d621d3c30e880305921d5c1088a4714e1077e12c861c8357132428283370d82077c26d8f2a832f065c0c7801d022a023c19386e90a421d0477e903f03560d1c0ee825b111e178c37e41dd89922dc40d9cbc303f62c620d5cb71032207e20cbc08f00b200ba047c115011e00745e184c9032e111431e885e832f00741218ad4831f007408a850500b2063c0ee84db09fa2f145dc84c9032e295c0f284fd012a07ec58d419782d2063e00e811500b2063c27e8a9d178a2ee401084c91fd61fdc3a7418f803a0454047844f145e28cc0c784ab1439063e227801d00ee1fdc7f3844513fe28cc3fc8ff10b6e08fc4f84115803a2f240d5801d00b2004408a818f0d620fb20c7cb1916062d3208ac1ab03fa007402c81970022136408a8331068e025426486e91632194c16883090f721ef43e08e291fce1dcc3f086310e1a46e435b845d0a3a09843d58b9319ba027c0c785d302ee3a3c206817b0366476a0c7c26115222fc413185eb031e276c97680cd15a9085e00e8b7083fb06ac02c801d0022093c5b881f9032246dc2cb41f994622c4c58c41e5969e077e73c810d0cc106ae0d58197803a2f240ef801d032e079404784c9056a1b040c88b4c83cb065c00e8059176e01dc40187570ca62c6208ac01d0229077e00e8bc903bb077400e8059176e132438e8bc683bb065c0dac01d1791065e00e80590022113c518811582d22dc2047c059003a2eda03bc5030f4500760ee8077003a04548f984fb00b2023c1a9802f0992140c29387f70fca0d3c28d81df032e42e4636865b019a040435b84a3093e0e6c231844d081e10340f289e3024a48a466e862901c641445f880272082278414081b483cb31b485c811705ee06a41cb86ad0b75065e0cb8aea83bf077408a84fb00b2023c1a9802f0992140c29388030eae0cb436b92a31fba29a40c88a7683bb01dc08a8059011e13ec1a9802f0992140c29388030eae0d741648261102a0a2a08ac4fb00b2023c1a9801d005e1324281852710061d5c3fc8ff10a4204540ef87432052077413e41df822a023c1a9801d00ee13ec02c802f0992140c29388030eae1fe47f8807305b20a4208ac08f003a01dc27d823d06a6016401784c90a06149c4018757022a098413f41998c3a2d7a0cbc21714b5045626485030a4e200c3ab811520f63f745b14115865a4a8c0ef907b166103ae02c8146813b0cb4951408f811e007403b845709f6016404e802f1652140c29587f70ff21f943ee80eb23e6045485c8c6d02021adc24f84e914fe029421085fd170d045602c801d00ee023c04e802f165203ac8f9825081d7115c28182c2813b05a403b408f822a092427d876b0992115c2818525003a01dc1a7819901d6023c32a864f0e22065c13782a904be02720cbc7fb0ee61fe43ee828b02f61eac5f88cdd0bd6027404f8469032e107a047c23d08ae1dac26484fb0a0614943fb87ad2432023c8f0820f230d023e35b808e8333098403b411584921dac03b801d0a4204543a1878d0c622e2427d84c908ae140c29287fd0ea6094c5c3411589f61dac26484570a0614943fb87ad069e1484120807306ce1adc130808f958a1dac59e8b09021a0cca03bc52102de00741cf808f09f601640a384c908ae140c29287f91fe21f743fb87e500ee007428d8199045a04540f285f50cb631b435b81f908ae140c1b489f883cb045428d84fb0992115c28185250ffa1d4c3fc87dd0fee1f941a186690c621c8c35b81e503f327ec05284210d4213a41cd849a83cb3f344fc419989f6132422b85030a4a1fe47f8879b0fee3fac38b8e8905ce0b7412184e701ea4c3c52e4077803a0e7c11f8199003a4bfc03b8a4f003a4bfc0cc80770ed6132422b8a490bf224cc318836f1e3101de27d876b0992115c28185250ff23fc43fb8feb0e2e3a2416e8af109f64c3c37a82210d3601da0ccc01d047e4bfc0cc8a4f09f61dac26484570a0614943fc8ff1149249342c4419989f61dac26484570a0614943fb8feb0e2e3a2416e8af1261e2baa0cbc3810919064612d82d51295026604c85572431023e97f801c80fb0d24701407786921bac18e825b060a079493e82d3032e066426081fd00ee416200ec05900fa0d4c0fc8457005e46e44018757050a01f402c8353005e115c8dc88030eae1484047834506be096c18f816f06ba0b2476a80ad0596064400e80c103d20a1c29b435f80fa07e425b807d00b20d4c0178457242a46e2047c08f00fa01641a9802f08ae46e4401875703f22aac36b8af285b30b441ae408f80fa01641a9802f08ae46e4401875703f2023c142c35d059e2d92047c23d011d07ee168861c811f01f429081fb012a023a0fdc07d03f201641a9802f09f6115c3b191b910061d5c1308a130e7e4a8a0fcc07d06a613ec02c81f908ae00bc97b922f0d8207ec53b805900fa07e40fd84fb08ae) (q (ReplayFast.packedGroup 6 0x57c07f882f04ce059426b80010b2a1acc2b5416587720e2c0b2844b0a4618aa0b2cafd02ca32ea0f4c01d04ce005c29081bb22461d020ddc2670486005a02cc1e900b206ea0f4c0930377051c05c84dc81c307a487a40999c5e34c200bc2bf0132093400c801680371bac28d844a802f132418a80170672042412e84db20d61adc00d833f04b60b4c16084b303760a0a00dc4c9002e0ce4084825d09b641ac35b84fd003a1244290812301c24b3c00d828717dd006e18a83430e5a3abc00d871f09ae1914277921d210205fc103874481c3132419c91bb1fd61fdc295825d09fa0b642308be8802f093c00e91ef05ba0aa400e849105a6096c18a91e101fe1c640558de9002e06ec07084b303da153c88342dd8552286c0d58a5085b30dbc26e42a985b20aa427e80770ff23fc452485b713f10b6697a8a4e8597192422342c3a0920872160c0ef0672140c248825d0212136c309906b05921adc72190c920b10afe00882b98126016215ac09f1e0d0a9e0bf868285271184153428189fa16dc22d8ecc831f4b3c0c7424d9562006404c801d0502281c149824d14b50a4e9678af109fa0c4c1498abb04b60b4c15a88490da90ad619f86f9062d0a4e27e895d25b61ddc26282930c7d0a0600e8281140e2bac5788507183647bc52d4281905e1ba418a85210d62461c26e92c3083a478407f860f06ca081c21480ab08761d14247806109ae0ebc2e5808707f902666d2801982d2026400c8ac482e7154435440f988c22caa04cc099003205a458440c5818a04dc0988e3281d334dc6ac812d1a4d02660b480f9055200742908173012a147c20386eb09f220bc18f834f01d2030c064809881d3147c1a790fb002a03a446392dd0c9e19540f685370e8a0d9c96182be82e71bac14040f9803205a407c852102e6007207cc169056a03e40a38b29003a06ac15c833b231a491c35b84870c620d1c12d931302b60b5416042b989fa025459f42b582d22e2a14cc27307410a46042845d01bd024e8ce800101261d7a0b9c32102e509ce32384070d7608bc0bf8393085501ce1859320803300640398ab082e71ac426e932b0e8101ce139801906a6148457884fd061a05cc1a7807306ce1d0c575878d08c218c432a8ff30bf6296c2ed831d0ed614dc28185290ff2200c7f88757031a29941ae869b059249820b9c01915e20c3427e8af30a0a0cc42ae8aeb02e60a16157801c82e70cc45788a5b23f62464608871d01f21cd456a4019803205cc374832d06a6007438a8431165629a42308a470f821f840ba91b9050a2c420b9c019065a05cc3b58b31182241d42f5845724022c620b9c01906a618bc11a87c10fc21eec7f88a6905222cc458c84fd02e605d403b8b33162200bc37582e880330064139c01d105e09ca0e3c73d23c905ce0e3817280330a6419680f90a42006428182b509fa0c3480142b58a42006404a8bef04ea01cc264861d17d10aa68f7801c8533007429080f90032025414384fd061a41ec38e87bb098a328c149cff10d690a1e0d58b6281f3016407c882f00b2101c102883f0002381a142c2e9005d05ce19681728503467400e41738dae1ee43dd87c1123230447f3879b0fc205ca0bac4cd101d05ce2b6830d09fa1414387923d0a5218e431b86870d4620c44198355103a05d40b981710b0e183406981f484ff1b3c364826f82fe09ba13ec255061e1eec13e87a924ad09f637187b90f761ec47f8901484df10cc21783930811028e05187ba84a7097c129426b85e644d2131c6730cfe1e3212fc25f0a7e06d212fc3cf07b60f746b042599af22f7c1e48d6884a74adc6bb4247809a0e62090c0790241013e02781d483f3091c5e641e783ce193c32a871103f1091e2658ba284833c5c86d4229a5861ba4328865704520a7c0bd84690e261c14212848c84271c0480f857f042508fe3dc84e51079011e1938f11008d07e619281f906c5079e28d8349064a1c8c14c870503ce07e2116c46709a10886192836b0c220a7a0f0c4050c6617bc0f085dc842f0c4c4154211908e273a0fec5550891045627f811483cb1c0480f857f0c52177c18141df89a64a820eec3250c4215e438241b59eda3ea41eb8d788333136484f41978dd6145c368853c822b0cb43fa40eb86460d3203ecedd004d00e615c826a803b023c01c810300fa007402c8521005e132417780eb16e20b3c30e8bc281d72cdc2d580ea8207065c01cc03900fa023c00e80590a4200642648115169a040c0cc8b73059e18740398bc48333007403e852100b2006408a8b4d09fa01dc40187570f8e2dc208ac1690207148402c81e50031026621d809903d900e608a80590022132403e808f003a148401c81df23e60772075c199166d00e600886eb0abe1ca4237812301d63bf475784d7090611fc1dc8cdd1c663a6c782803907063a343e6874d020638dc74b41039dfa15fc19386e703de1a6408182070bc6091c3144115803a06d40b4811483cb01f400e84c914622d343b692da83bf007403e80590516077c58c8b71162628c20efcb4714562c545b681070a0e0c243b241b38ae6104a075c10d0212285203ec07d012a016407581df005e13240f2801d036603ac10b41df81d600740dac059005e2dc42648503178e2c6449f82d1242903ae0b4807d9b4a077c0c8801d146201f400e80eb03fa) (ReplayFast.packedGroup 6 0x2e8a0d0cd83039a3d420acc50d02b1063e36692aa82eb1bb43778060824f01bc1db410f886e1292047c017150e2c3c5d2808f1681040e12981ff020606d41e98f7682070f7c8ea40f9802e08da058d15d0d2d02be00b8ae4813b005c1bb40978a2213e2047c31106ae32d426f827c80ef0cc414e4059802e025a012c9fd1f9a28d200ec017043d00662858816802f0094047801700324a0c012808f0606027403b8019004a023c00b80af03420cc4282801d00b2049c523871d0f8218f459640af847a005a04ec025011e06ec00c8169013a06ac2828019003a0164012808f002e2c1c57a80af14c2306c0d08b0a815f098400cc01d00b2284400b8025011e02bc03b8019015e007402c852102de063c598401989fa0062057c077004a023c0dd8059003a284400e805901f2154a03bc01d00b20094599405b880e458200ec017004a023c0579283004a023c049805b05a2004428184c9003a0cc438180b100ee2fa2058c025011e005c0d080af968a016a00ec4c90a06016c1688025003a01dc5f69215127d01de26481fb00b5007602d82d100ee132400e80250c3a293203bcb6b00b5006622780110c9a006202dc07700b6005c012810f011d016e08186f1004a023c02d84c90161016e01281030de2027427e8505011e005c29387f91fe208f402d809302e9016e04e850502061bc400b8025011e0c4402d85eb09fa149c11e87f70fca2c0c22781b3080e47d400080cd0a3a42e4871844b0d760404231849d0736113413b8393250e02bc17b8b3516760a0453741b385b227ba0bac28714f5043e9418da482072e24012808f002e06846d2409d80ee00945c540778486005a00cc5151bea032c0ba40178032005c28e8025011e09cc35d82348033027400b801902d20ae40178b03021e094400b8169057200bc03b801904c22acc0818abc813b005c03b802515de0064012808f02d22b24168861d0992024c5704077802e05a400b851d004a023c35d807704e608d203bc017004a023c04e8093005e132429581b308c201dc27e8be8813b009404780170a3a027419d850500321fdc4018fe70eae1c3c32986310d7607a411ad031074205540bf83a90002097c0578395207505563e591f5072a05520f4c445170d05d61d084070a962ba41d884f905ae11b413741558002097a04ec01702d2005c00c809d0de200940478093028e140c26482671715027600b816903d200940478017003205545c6809d0f821f840ba8bb107160b043e541e9804a023c169801700320094264810f171a07ec5f64155804a023c38a8016821f005c00ec0250366023a00bc01d037608d40aa810f03d2005c14284fd003a141426489f91422149c18787fd00b61d9c2f5913123ea027c1488a28846b0554087801d1b4a4b3c52741e984f2043e0f4810f057e08d422784fd15e1043e15f824d03d21c24161810f1fd61fdc40887790ea21dec3d280bd0672141c264825d0212136c27e849d05262aa2161c0250c960972149c1d905850936142815483d300740f48155849a0554524424d857e0554149824d140d0a4e0aa8279804a2942126c461088a217c3f091b882ab01640aa8aeb057e11842a98155046b00945794155803a05540588155003a1ba4119c40705d505560aa8fe9046613f45f4801d099210c40aa810f1fd208cc26d87091fd61fdc40887790ea21dec3d280bd0672141c552810903b20b0c24e423382aa3fa400e928f0126210a0aac7091fd61fdc3bb879b003a00940aa8b2f02ea2eac3c591f51e0e2a9c2f5809f061e3c220aac7091fd61fdc00e8461237206ea012c02502aa0064891801c820713f4168921500ed0096012801d05ca0552012c2b902aa040c18884fd004a00bc03b87f91fe21bdc2f5801d080e0db42154103803a08cc5278235004a2e2418482d1065a0d643e087e10466293c081801d0dd605d41748bac820700740818235a2462bc2081c02517122f64264801d0c3a2fa437582350f821f844088bad080e040a119c02517120c242908507162613ac5ec82c716c505560128da482070e3412f8232804b090c1cf8169004902c60498146804b0094126801725fe2cc427e8a1105262caa012c0250bb6051c281810325fe1bac13c8311137602c41778461205617ac0aa42798bb6051c2648be908c214ac3fb8feb149e1c24578402582064bfc375802505de0b9c13c8303899206ea177c4fd02062bac524928f233a210a012c01702064bfc5f48461149e2aa45788507131e196404f80851e0e0092175ce0700210b9e4fc892d14b5055628d888c81b7036c694815484cf0b44196870284272fc42428cdc83cf0c940f38212836714740d9425f8a3a187a0ffc4c504bd03ee1a380fa802f099c00b407b80f6407a0d9c6db03fd00de01b81b28503140c140402594522c445d38bad061e118401242dd94a20dec51d42d9943e306c511412780b2049c5338a6b09fa1572169c093005d0b0628e84070d7609cc18c844285533aac7d784951f210a062638280850f2df42db8b78850711ac00d42078d6e279a0f4c52105d506ee049801082cb3fb436f40598a4201640dd816e82bf3ec475684951f2503a61e38f94818b031407440ad9d4a12647c44059803a01641339283002d01661338017019a00741338017217207a4133801700b2124487180ad0a42))))) (q (q (q (ReplayFast.packedGroup 6 0x1da196c3d300ed0c761e8807686330f7403b4317899601da18ac3cd00ed0c4e1e5807686170f2403b4303878e01da17dc3c500ed0bde1e1807685e30f0403b42e9877e01da16fc3bd00ed0a8e1dd8076852b0e7403b427b87c201da12cc3df00ed05761ed807680bf017c0ae4247809a0e6423d88d88473017c0ae87911042086c2cd85d90c81060622c818082eb05d415142278af6091a0bcc02f02f2051a0e1c3cf00ed05ee12f827a800f2e1c0bd8be903860c3416787c709d640bc3dc87bb09b22f4c3d68ff125721a6c0038b2b017e26c411c8aea800f001c0dd41c3970e05ec5f4830d038505ee0a8822704b22fac963877d10be05ec20e8ec684b3089c22881ba844f2e1c5958309044e09645f59029017e2baa12ccb2b066a2e1c9638feb0f724a8a113c1bb0e4e070e0e18bea835f02e40178fa3028d04be70480d11ba102160428076813304bc14a8098822706bc12c92351b4d019e03383a4815314cc81f8efd17c214bc3748e8f09aa11fc35385e100ee089c2d385a3088e02a4314896f221a044a0e3c043038d04be04c8b8f025e04cc68d425f84be04f487742aba2960aac09781391a5d0b066c48d25025e34d2155ce671c5a04cc68f41038206100403b429f88ea10f214ac12d026a04c46904285900a018a011c02300ed09a66fc85c10ba9097e6bb81351a5d071e8138303073105fe30a817f02ea4a5a00ec01d038d096606a80d319fd03a61ff80e900ed00de343803682870ff40a1807682231864378865f0372096408b811105ae44c212cc6f10cbe06e41a38dc50db61ba412f42578946138425041f188e647c2065c4070a22196c63684230892032c8e341ab88ce45320b6c33125461ee47f382d106a61434589919f0eca040435b83e3005d03d62fe84590cd101de0d5851103e22ebc0b68b69000203d451480770b061ee40cd8403151105b60b681aa83e303d40f88a29035605b403b8b6883e306ac0b68b69080e06ac51485130dd6066c54486df0f723fac94582ea81eb05ac0d5407780ee07c45c94077972606ac197800104ae2e9c00f8bad064e189c5d78fe9159a01dc11e8a8880ef143422c832f061617f436f80771fde20a43dd80b50c621e6c15581d701e9095e0d5825704d22eba12bcb930356143412b8bad1d9e2a241858817048a2b3212bd1fb0f2e2a2411e8acc83e32d0c0f88acd03560cbc1008baf12d61b1c5d3801f175907c60f88b4284674a2c1194235a62a0e62112c6dd194903c6082825701e211943a442018a1a014a0dcc29305ce08dc169816f037647cc13c8005005e00743b741a585ca1f4a03ec087011205f414b807c81d3080412c80e905ee35aa0c7c54910ad05ee5f5919f1491025e203809682d305ec08d416182361cba0aec59b21f9046e3ea804d1fed04660ea82250371044e17488a71ace0eec6ba40a98b92186a047c2cf05a20a12038c0a30469001600285ff04ca103c038808f015203f416f90870c86111a054c0a9000a158432e817b02d214640c780fb848a0b1a054c0050ac233742ff840f0dfe0c9c374865d00b203ec089815d01523af474340fb800a158404780710dfe0994233851909864314223408f82d2016400286ff05b617fc20782650cba119c16c85190192056c0be927f0ebe130c66e856108fe45a40bd85a5198a06aa038c0050bfe103c13286ff064e1ba432e809300b21464046903f1a9a0a7c35386ad0c8e08c406480cd00e205840be830519ba1a6475e400588ce05a402c8313062a103c04783b3086e10d40be85390232372c16d8dc50e7a03141788004811f05a4233809d06260c5420784f70cba016428c81190986023c39e811b0a721b2c36980c9087201840be930301f60e5c812411b8e7a0b6416d8f511e8a06ac04283c5077635647aa854d1e75023e23381190a32130c85c8169013a0c4c18a840f0cba024c16c8059046e106c15d90fb05820b6c064817d011e08147df82f3029e092c85f408f92de0e5c2dd869b05f6023c4358453052104660b4846706260c54207865d00b2046c08c82db02fa069418b834f06ce0aec256829517fd0c5e16c873d1ea2056c70880d501a635648b48dd4862b146433343138a320e9c3af83a306e1028e19681d901461a5a16ac2d513590c461978ae323750c3e7588d97025639da13dce9304f6354217bc259078a361212cc20101d20f6c1e18d6c81d30f7c1ee80e8840309645ef83e107963e2a0a1c2f702862c3410043038b0a1c1217bc14305ee0f4c1dd8d6c85ef35841e38f64847f0cc4903415989a6056205fc10711b608fc05f42e7849e05b41734241867202f4120871685df39dc758812d1ea902661778099027a04ec68c42ef9a563a5409c8e2a85d301fc45383c707a63da2173c36f01190b961b7824f01190b6611b82d105a701640ff41f9869e182a00bc01703f10b1e00b8cbc811b005c04642c3802e2a82160c017246d0afe00b90228573005c501429d802e26fa149c01717c50a4600b8bbe850f005c55b4285802e2bea140c017169109f600b8b3884f3005c5ac4277802e2d6a137c01716b9099e00b8a2c84bb005c5074253802e290a126c0171709090e00b8b6e846f005c5c14235802e2c5a10fc017160907fe00b8b2683f7005c53e41e9802e2a7a0ddc01717b906d600b8a448367005c5f241ab802e) (ReplayFast.packedGroup 6 0x1eec3cd800900b20b9416d80cd064e06ec009808d01b202e413c810d0ede275411e86b7033e07a490c818104520a42001c2e50026000c4dd8250800706ec02c82e5008e0d743df87670f763fc43dc8fe70026023406c80b900060404086805120de020c66e816f013e00542e691ac810703840da400385220b94001800902dd000e02c82e5008e0b4c05782e5013a06ec1ae87b903c21eec22c808d01b202e407887bf0ea61d9c0098cdd013e1da406f80b7010609e43b789d50d7a086c00185f70cd1011e04782d100120972009c2e502de004c06690fb01ee03f41024015801205440dd826f021642e4023401381b2002407188c7024a0054009810100b20b9404780ef011a02e40a480fb027e050407c823681f701641728009011e1dcc3de835d046d03e602c808f05b609e40ff812f09261dba070c00904ed03660d280e0819b0234173874081930b9c0b740c18e6214d205dc085237902c67da8f7106763eb204dc31905ee070c6ad40958076404a048c37101350206197816502ad01f67a2807d1aea04f409b8f9d1cca12041b88f9280fb3d1403e8e65025a3a8c035909722d201040218ddb1e023da42ba8e370f12411c7c98415071101f67a2807d1f3a12047b4808103a23e82040c31d1f2501f609d81351cca4bec7514073870201fc2dc810280e30cd48d5405184ce0024140404785720024143403989a645ea004c2e5001209140398009035a08f404a8347013a011c0288071019a43ec14b8167064e48640d6834721f608ec15b803903620462038c0c124890146039865b001302ec16c800900e643ec0fc82b704c2192408b80950a3e1bac1a382cb0a7611245e08187081e04a403e814d0225002603980bb23e602bc004824d00a2090c7e6810e80a302ec03981f901920a0c16b827e801301cc05d80950836004403885eb010207bc06480c302fa00240ad805080e302ec16c80af016a01c4040c26103d101c632f809500e61dc40588631013e02943c6921904fe01c415f40518192030c0be814f05e63b6c10282f500e607e432483470bd206a41cb819500a206fc0e682bc80130b641ae87bf0ece1eec3cd87b90fca1f0405a80f903f21adc324865f0a3e1bac383809f01b201fc04280830102174c131815503d24a6c0bb8209028613141cd829f087a10dc12b858b08c6069c09581050936175c2f484e303ae02440fa91f702e215bc0048747104a1f348bb8e571caa163c31d40bb84c20942039c2e5036608dc02c81ff06120a7416c828f01f602bc0028261005e07a42848073052638a405191fb0c6217ac1488155262501ce0ec833125461eec01780f10a121efc3b3879b0f721e8418482d9058e044414880a5016201cc30185f3030638a411f86390d7214b42a1878f038202dc05d41c1843a03640409156830f07b490d907e82f300ec6fc40bb81760022087c26103f503b6199839c808b0a240768ed880770e0c08785770b9e3f0404685770af61f2c288810f0afa0e0c01681cf0ba2158c0bc8c951e660bc401d81d103820e946a88f2121223a4c0958e47008a1e043e180631e9e12a40c7922907261562022cc95030e42646e981ef008a47a485f80b31e06103c821417983a20e0c2bd810f0ba2360c129809b2122156a087c10f0a660c6c08785790aee073c1c1857d0af6174401681dd03de05e47a38f6b1f5a09b42478c41029201920bcc7d5062e05e20eec7cb005a1f540bc8085062e3eac7b58d77075e4a4c6ee410f8636174400081cf070615ec2bb85790b9e043c0ee82390e524bac21582c31c0e005c7d5423985b207441d241dd8b9e0774124809c821f0c6c38385d10002073c1c1857d0af615dc2e7802d06de0b647a58f3305e207440e090911aa23c8474983011e9a08e40878e0a86031c4432d8f4f04a207bc180431b8636173c0d88c7c863715dc2bc85cf0e721d0418d8704875f10641d4c1f315210e967998f4700ee3542178cf331e7a0744178409b81363dd2178c2f11aa108ae1159096871300ec1c443a387463dac6ae83131ec10e8e1d1807705e23e221d1cd6905be35da1cfc4a722b50e4e21a8476870717442e7838307260e7619b8bc2872715dc2bd87ca870b070c1968d9b0a66361a1c1c5d106650dfe69182fb1a39087e14582db043d0dee6c383031f2d0d56945830d06a90de68148ac486ef2a448378aa886ab3fac1aa4373970e29fc2fe8b7086e30dc415183031acd0dc66ba832d1ed10db619683191ef10dae7a78d5706063d0a11ac3e5090208d41db42cd9f563e349378ea88553378c7e284171f5109f66bb86711b0d094e1298f7f1f620cb46c7425384a63dd418c8d6684a7070c03b8d8281cf1394073421f82463a5a070c00504a5026e6c182f11f25022626a838b04320fe4081806f01120b5c013908101360382047c08f04fa0b3410f40ad855202b424b84931d39043e087855486d3125479e436588520d921b3cd0302ba34121b2c67b02050d8e6c082f71ae50d861b083631c360bdc70b436382ba0c2c70943619c32385417d8e20835f0c5c0d7434d9dfe0d348bd435f8bb2017c2cd821b104d019e2d0806686b3364c7da83031f3d0d5e5e48bef0c0a2aaa1aac7b91a710d362bd8df8868b3e040e18fc686870ee41c2407787ae01da19fc3d900ed0cee1ea8076866f114c03b433388be)) (q (ReplayFast.packedGroup 6 0x8c40ac811b0d1a1aac3408854826b04646b18d91181e15ec09a8399001601247818d0708ce10f468980d31af504d66078407012e11cc70381af1b0d046608c812b1b0e05746bd412b80b2366a08cc259023204e40288e83026a0e1c240847f08e639ac095825904f60e6c6698f27005a3ef4166843d1c4e16b470e87811f761f0c6fb413984b209ec7d5413599a603ba08cc2591edd00ae0378043005503be239809680670e6c0e881bf039207347208e691c8a392c17b80ef0b4239c423f8043212e39d48868e310ae609b471a878f0f0639fc0c2803303de36b408c929281df03bc17d831d1c9d03be73082a31ca902661bf8d1e80f300d403c8f9a80b7016c01a80991f3600d417d8fae8133016c02c807905f63f0a03cc0591f4d016e01a8fc900b23f5201ac03500b613140bf405b898a0c5c09a4035806a016c7db827b1b01016e0ae83191b2900d602d8035098a0c5c03c8129026900d601d81cf0069016e09c808506c500d601a813906d604f41b140359e06131401a80ef00ae04e402d84b102f602640e18319048e359209cc4c5006a04e48b4808b008640ea09cc4c5062e01ac03784bf026b02e407c4035826a00d41fa81d300de05e48bf81c31e9e04ec7364035810a363401a8d8d1aca070c6c04035826a417c113838700160124781803502720c64736403588ce15ec02b8d3f1a12381c21a80951b0236740b68607006904d60b48135030e0c4c17b8d80830f35cc09c80771cc6089c7b3413587ea074c0bc82df1e8604d409d8ea125f6398a0bccf39026a04ec74c92fb1cb105a67cd81691b1a0fd47be82a31f5d05a67cd83031f5d058e18a82fb1a3d055e7d082591ae9043e5c58021144102c62359164802f005c3e5409d9ef2059c7d5404b8b460072020ce9b05463ab201fc07f0c2e0964187402b97ee05a2007c00f013a058c0bc80590056026c71d867b003a167c37d92b08057003c0b185770cf6027486386290c4a0c9413480690055003e00786fb007e010403783b70cfe167a020c00f0df6061c04e8059020611e433f914c807f003c37d80590cfe05c2007c18700b2003c2a28581020601bc08783b6805336ac31685e11a9d003e33f8187013a016401481031c76409c0ab9255001e002c836844901da3a2c155402981da000401482c5009612bc3128f0b0b1900a60c3805900de06543128629064a071c04580b10052010401f818a832b01bc2a785e10bbe0edc8e9910d22fe0fa401480410162062e016818b1f5e00dc733418b85fa0cec7b980371ca1061e2d3867b0039058e02c80c106fa011a022c059008a01941c38195008e0aa402183990ac616140b181a505f6061a0b1c2a91f1237747d5802d0b2607cc7d681cd1e8e062c13687870f0642a440981630bf216f2022c19d03a2067c0ce805901820e1c02183990b0a01647d68fab1bba00b40f981cd1e8e2a4413680451631067e0ce8059033e030402181a501a644341b041a59bb20bec6f1419d80b203a40ce819f8d0203b20cec059010a35da0cac3f500b2021413e4187882e3e5a0bfc0ef0bc903060bf80c08307443408c418181f202740bc83a081370e8c04d83a30302357c1518d6a83030e8c181832d1ec505fe0c0815d02fd06060c082f703863d920c0cf6d05be3e2a0bfc0c106160cec7b0417181de06aa04ac0ef003a025425c416f88ce1222058c0b1068a057418e8f7a82db19ec08b416b803a02541d540c181823dac7b182fb1eed03060608f8905d23ea2060c2a3063a3e52001c0c1000505a611a8002807300e40014167870a000a044c089000505961a680028197032c001416182da000a054c0a9000505660b480028237046c001415782c2000a04bc097000505560ac800282a31a5400140f381e6000a0a6c1df000505063638002827f20dc00141378c4e000a097c2b1000504a61f18002824b108c00141199e1a000a067c0cf0005045e4a28002822724240014111924a000a087c7d50005041662f800281fb4b6400140fb9dfe000a07cd17b000503c6767800281df143c00140e589aa000a071c4d300050386288800281b31cc400140cd8e56000a064c5130005031e3938002818705ac00140b78e6e000a057c535000502762988002811f0c647e2403da21a00f41f4903a811b052404c408388ce000c21e84ba80b314cc0014051899e000a027d2e10005011e001853301d1007601d85d4802f101c28a817e80133c0c005905e800b366c7e083031f49000e001824f02de0b64001865f001206e4378805905b6001400e8047002e135c0428d5315ce26e48bf8043091e05cc82081f8808f000c16c865f001206e4378805905b6001400e804703f2197c00481b90de248a486a824502b604942e9851f257e092c0ce81d50c920b2c22490511e1e4952023c00305b2197c00481b90de2016416d8005003a43ec061800300b2002416d82d90cbe06e43788005003a07e400182d90cbe00240dc86f100b20b6c002801d044a155c028824b00b2000c32f800903721bc4002922921aa155c16d82d9003a147c12280470ba6147c95f8649088613cc92a848d07e6013a028c34f01ee03f40a580e5018e0c1412581ec808f10dc0d340158eea49ca001c2e50fa60b9411b82e500060272009c0850666037a001c00305a60164172804701920d743df87530ece) (ReplayFast.packedGroup 6 0x199c001808523c2028402383b3081e05f40d1848b060e0c8c25e80e1015e011c000843d048a02640ab80d3003902660708101015e003c02b80cd00060b9c06182c901c20d5c04c80630a1a47643b2879917122b143008b7080c7018c5104099813227e2050c0e10d0202ba04dc2d11661026653f8aa90f2e296a047c2ab01fe0b6c0bd407d82021adc24b8129005d01b608080e3000901a60c28b1880cf198c1af4063949e47ec518404181c20e9c25a928d21c20474411400d801a112201fc0e31e5d00ee072816f071e00ce205865d057500c619e815480570424040401d9a1e344409d8d0c8017044c002c00503a20014005806900de45fc00e81cd036d00760058017000a01a4037917f003a04b4015831d039a3cea015c00b000a01a4037917f039a0bba00ece5b063a39da005c005039a045c00580050086022c036910d07d2007400b805501f211fc04c81b7021a00ac73282fb006500ae0968f451eba04e4792400b800a010c1f4800b02fe417c240807d00220c5c0ce815e8017002c002401d800a0e1c005c04307d2060a002c0f9000200142dc812b003a0e7c0158d83063a359c018811708e60edc27c800b086a409c34180ec8063360c18e8d670b7200c4095402b8b7200aa018c001073e1b0a00ec0050b7203e400b801d00570cfc12c802b1ee900762dc812b0b6216d42d68d831b3e352c6d1831d0cca359c23f8da10ace018a002c017010a365c00285a90b4e16946a58d7502ca12641508066800b02146cb80f90002007432f803f1aea0e7c08b85551d06345c6a58031086a367c1af867d000900c601d81fd006213e201fc117005900c6234822e8057120401f40179d5a00ac00b8e9b18c6044c0188ea305ee03bc75740318062044c00b8e9b18c6169c1f78d3706323abc1f880410cde046a020c0310b4e005c74d811318c60fbc69b83191d5e0e7c1f88eb50cfa072c002808f1d1a181c6db40318226005c74d8eb104b20bec69b912f1d45005e018802b01420e0419680411a6e169c01e8017003900c6015841101420e0463180c51a6e00c404d83eb1d4603c475a85a301c21f2c20380970aee431c03081750d1e3ae475b859d0ae239f4890834281e300ac20880a10b3239f43e8901d0396350474640c581420fdc07c40a18226056204dceaf0226070a015c0f9022600ac69b8259065a0c0c7588e9b1d46045c004402b8226026c0158e9b03a2056204dcea300820bec1fa8eb0812302f41bc404b8096049203bc06909020164095822b008604ac03f80771d5a39bc09681a080ef060c076406b8d0a3372034c077018100b601680a080b703c481f8327252636ba016c06900d6031401681d10736016c03b406b805a01a4035405b80d200b402d806b84964a4a02dc02d00d2010c1cc82e701860fd4045806b07364434165818f00b6126403691e1018a12040a7805904d6087a034c02d073603843158069221a010c0ae402d873605a4016839b0122026a062c39b062e03e40078044805b00b4113839b048a1a0433b81cf088e20640624099805e03f40a3402d873603a40a18481013211fc0b684730cbe093c0178295026a058c18a85671812025c1c3802d22a6389a0b1c135073603a402c8fb8826b0e6c07481430902026423f816d08e6058c17d8303012e0e1c69e8271026a373c19b8b18826b0e6c07481430902026423f816d05f60c0c0b1824f005e11cc04b83871a7a389c3c087c3037a351c760828f021a04d4061812280cf019c760413982723b0206ac2ff02ce36a406a8d0880bb03345e481a5019a030c02e92a30f7228c40d3cfeb004211c400841a5816e2dc204dc3fb0135067e2d3801c833b0bec7e5417f80a205fa01ac0351b19065607084f88317466c31140c9819a0324067418794420904562418585a22dc20bcc32f05c505b61ac816d062a0bec6bf416d9ae209647c7416981c20a62069c0d301aa0d9a0b3c2ff01a6035c68a41659f4e3f0c1818da280c716442de90a500c5058e0b1830304b233020b1cc0d05f6301a09fcc1317fa30045fd8b01182a0a147134135826a04fa08cc40701c207f4092403d80de41b401e80fa80ef046403b415da2d240ea0accead063a3ac203bc05900ed04fe09f8d2c826b04d474f82591d3901060208ea282af35443048d76827f34cc17d8d2e8133026409f8e61060639a209fc09902c6096472e411980b20464151831d1f4101de09f80771f71024602c8090826b0c0c18a8ea6825704d40ab812b0606365a09acfb91f260c546c1412b85f6055a08cc13f1ed20bec7c1409d882e0ea203bc2e91f25015e03b8057013a3e341898faa813b01dc02b831906f5001604e807706060c4c7d580570009027602b80771f1a0c641bd800580b20012047c04920be07c48b2407780ae35bc6bd82f702560dea02bc05700ee01646cd805700ee0cb402c8fc080ef0e040b3809d00ee35ea02bc119026a015c02f84070f96046c0478e070aaa059208dc0ef0f95017e08c805f00af3394658857b00ad017e09a805f1ede0db402c8f8680bf038409a811900be381c0048fb309f20c642398fc480bf0e1c09a8119086e10d408d8e8300123ecc18c8fc508fe120478a8e231f9e3cb47e88e7300be04e64028e268237103421a8437026a04641d880510236023e0478fb282370384057857b20be))) (q (q (ReplayFast.packedGroup 6 0xc3444d835b15221ee411e8feb15aa02f40a940378016001c01e804d000a0164082819100ae11645e480371631015e1478d2f07d206fc74e8be71d21013600580071462116469781cd1d260d04168805d0322284201ec00500b2002c0038353009a0fa402a8a3108b2015c027802f00ba07340c882ad00790176518800b000e0d4c5278063003e27e402dc23d0eb1015e027818a80ab0164084804f005d01360028059000e002c1a9804d0212041c017805508b22d3401f80310bce2f2202ac00b000a016412f8755016a00fa026c00500b2002c0038353146211646bb82ab181205ec12f8149029612141ae87551a021eec05a80a51fe227e48378a4f17e2023c03e8203219e0352002c00700160d4c07c8005002e0fcc0718d83005e11640848a3080970c9c09b4043809a010c0ab403b841a00ea020c0ad097e00ba01ece9306d23d1a001c00302d500ee0018564806b03840cd402d81c207aa014c00307cd008600186288037000c128401580061cea003c003001629241a9800716be00545f5834902a22fa4186801b047a2bac00c803d005d006e001801517d60d4c0038b5f069205445f4830d0dd60cbc552835b23f61ee45e18feb04650056001832f00261ee400a8a471549005600a801386a63fac009928b239a0164036802e802b000c1a9800716be0cbc3dc92a3259a2caa005c00300160b9c5c3400b85ce002c51040139fd611c4010802e8017000c07082e700262dc422c800b002a29fc1b980a500360504814865b1712151c02c82170f6e377c7d585b902ee0cea00dcac5003602f419c8198802b0b9c0098b7108b2002c00a81e7018e2cf4048810700e2005c3bd81230ece00e4020401585ce004c5b8845900162e2400a8085047a2b1405e865905c2037428586310ec200bc28b8feb00e22cf200ac2e700262dc45c485f909fe116400a809f047a006e0a28ac4802b0b9c0098b71171217e419184590016005400180e3092200d401d803300520b6c145838f182e377a00ac2e716e200bc28591e1161208f492680151589004e070800b0dd6066c00182e70016006c00980cb04a1004e00580e505063c1c1c582d7010e4892005c2e717160cf42868fe9158a004c5b88407012600bc08492890c6203ec05a802d06660e34005820a805b101c06d92030175004e00182e717163fa45628411002608f41b9401385ce2e2c7f48ac5047a000c17380130e76116420885471f81004e070800308b210441738b8b1fd22b14193823d14fe029427680b5002600c40f2802f00b200843bb877b0fba1d9c3a9841f01be01cc336401385ce29fc0528b8b00261d847f5810f005a00ba024cbc91fd22b52022c0e121ad010604280dc80771bac175805101fe00ec213403d8f9201640cb40378612058201ac0030226065c39d4027818e1f2200ec0e1064a119c02880c7004e00742a8807b10cd008e001819f00a200f401140258006012c03b40118006119c0289097012a03a2001c0350cfe0914125803700aa0124022830d008202e400180c901861cfc1ad87b91fd646ec505802501fe004201bc0e1009201141868035008202e419880c3048a19e433f93250f723fac8dd80371462101c8d1913080ab012402280550186015c1688a110f2e0914558405781860124022830d006a010405c80030ba640bc508803714620abc044838b13f2281c05185eb0f9500de01a80d9006d01560248045061a00d402080b90006032402a902f0186294202ac0490006032425b4045808a012401a805901b2030c52781a70f721b7c1258aa88093092c0708049042a00d402080b901b202dc0018a7f17123f345b8840701860bb40c34049848a00d405b8ac4808300d433c8059000612d401a8679000601040ad928c808300d433c824500b201040014045806a036400180c917dd00de1278245049628844fc8a07022a293a01ac0e1019e000a011c059004500b60288470805301440b84027818e088200ec05104590046072811e801b0fe4060400b81ca0862004c051009d000e004800300b2002c02d806b01520844011400b800601440168059010a030c006800b045635d2006c0090006014402c800d24de002a006c00d0a8a17242d683b5049600a4341400d80ea155421f83b70d06092c6d5400981c2000c0288059010a030c07981691d06101c35d827302320a9c22485b1076a091440c90c105664784216848102e604fc3614003801205a40708009015e000c33f913080070384042800300220c5c0578009001a0fa46bb8e831a8a0e5400080c3029202ac1b280b1004e015c09080751a22019c33c82c0801b0034203903b038a00d2006c18101810026070800300220c5c0578085001213cc00e8035001a1a04060400d81c2030c093806f048a16b4006808a806b03840168d6b020619d40fe401d81c2002400180af001e004418b80cd010a0e041c3847b08f20074022814f07d2017c1918d771a06027469d401d870e00b492d80490a8a063c00e910d024e015472f8079006e3e6200ecd3b1a42362c01b80348013038400180af001e004418b808500ba007407080af001e004418b8001008a0fa421e80091aee034c688405d81c202bc24480ff0292019402e8b1880070384057817f00061a040814003922a119c001801d829201242d7400381c224540bf80af08ce) (ReplayFast.packedGroup 5 0x1c1a98459003e00145988003047a2bc458982d1017a00840174005801e079c0038459001a002c1a98003047a0014017801116662bcc16880bd00431d5403f814d01090046005832f000e3fa455892a300261ee2006c00f0016001c1a98a31142211641848011149e079c0bc8a5106b6000c11e87b90f7e281c7f38753021618d4017866b0cd216e42f58efd00b2099400640118016001c02d801e801f002c0078a3113f247ec0048a4f065205440bc400f801e2a4458c800b065e001c52387b91fd60d4c94582d1002600bc5e4802710fa2f1c0538ad4801f002c1978007003e00245348aa906120d6c3dc800f00962aaa007c0130015002600384590016291c2fe80a50f761efc3ee87670ea6107c06f80f50cda15a419f858f03261e12002c327026e04240c8800e8007000c002812300160d4c0178101000e0024008805d065e0c44945850b003e0b2404d87770102096c7f883771db2121416a4011800e002422c8003000a048c0058353005e04041c08327026e06440bc800f1422294418492a30a12171c3dd8a070fba08f44fc85fd014a107a007c00700162c4c2858b3301023fa40f1400980060014091800b06a600bc0808a3100be0c440c88068800b000c0808007000a11641998a31007200c45e480c700bd0016002805901c602140bf8d82800b000c0058353001e01fc042846724f615ec1d380f9000a06542df840d0a0201843658008801f002c1a980f9000a000c0038467032a004401483e9074e10d400782f880230d4c07c8005032a103c7008009056e010c14d4009881e10348768011071e00cc00a803b047a00840598212800b1bac37480148007002c1a98009005e001400b8059000602141d3804e8013001400b8059000601fc00580070012116406b8a3106220b2409e808d1b690026002801700b2000c03f8c5304be3a4c15581491b66073c02280d101d210dc6f740058006021403f800b000e0d4c098813306ba1ee43dd8fe71fe20014017818b021228c422c906f149e0c9c09b80e507222944155810b029203dc503820b23d500160018133010a01fc005800706a600e4002845914620e9c02a400581c60aac6668149010647aa001c00700160d4c002805900120004199800f006e00f4001817f008e0aac17c8435008900f6003833300b2002c1a9802f062e042402e8d77064e071a01bcd2f1d4a05fc18b802e8013001402c800b000e0d4c01e804d065e00dc01f84591a5e0fa402b8041020a002436c403f80160d4c5a682cf03120c4405a803f005d015e22c801f1a5e09d40e68e92806f001c01e804d006e017c22c805680bf002c1978007178e)) (q (ReplayFast.packedGroup 4 0x5045e3889b047a2a42004c00b000a0cbc0048007003e000c0068b6304ea2aa40c482011fba02d405e8bef0f722bc4636865b0f5a081c075400d80160014197800900060c9c0068a770312080405e8aab025e296a006c00d083a00140058353005e0d2c188400d801600140018353051608f41888011005e00745798b65017e2cca002c0030016001c5188a1b08b20cac00f8009149e27e41a08fdd0f721eec3df87a90ea60014508823d001a0444063869b1dfa076c1078374801b281c50d8a1104aa002c1848fe7064e1ba4003835305ba29441a885c7054a18d407386b70cd2075c2f584f5060a3bf45f881950d22016435290dc800b002c0038003143628c47ee87bf0ea61ee47f3832b003e293c00489f908b2001420e82dc800b001c08880c70d5e40842f586110cd218c41d6818b0246005a001c00b000e0d4c001825b000a28c40068a4f00c6007c4fc875901d605e2006c19100050016005832f000a0024003801f000606449668aa8800b002c197800306a600145e3830d1a721ee47f587a1251600bc18f8013179221f428b828d15aa18c40eb80bd044500160018007064204dc5e485410091000e007823d001a002c003800316320c2469c87b91fd60cbc1a9804915aa02f400c8153005e040436881288007002c006832f001e) (q (ReplayFast.packedGroup 2 0xc3758097080e0e3400689f903ee001c2fd80030016281c15a89da801b1e2c001400980160d4c0018093005e1bac04b850b0012014c0158b1306222d8c5548b310592265416a818d08fa4982004c35500150016375809706a600d4065801a8007002c0038003000a00245a681070312080405e8bc915aa) (ReplayFast.packedGroup 1 0x6180010006002c1a98431005a006a000c00b06a6001400a800301f201440898001004a03bc01140058006002c0048a4f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31629 : (runProg 6 (evenMask 217) (s31629,get4 s31629 0) p31629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h78 h80 h84 h88 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1124 88),Z5229,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1870 u104 104),Z5980,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2752,Z7091,Z2752,Z2752⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z4219,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1353,Z5463,Z1353,Z1353⟩,⟨(R u106 Z2177 106),Z6416,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u88 Z2884 88),Z7311,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z512,Z4418,Z512,Z512⟩,⟨(R u93 Z1495 93),Z5596,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z6723 u104 104),Z2382,Z2382⟩,⟨(R Z3207 u110 110),(R Z7538 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z883,Z4588,Z883,Z883⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6861 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z7756,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1171 u24 24),(R (R Z5265 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨Z2778,Z7152,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z250 8),Z4248,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨Z2213,Z6528,Z2213,Z2213⟩,⟨(R (R Z2969 u42 42) u60 60),Z7368,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4470,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6757,Z2435,Z2435⟩,⟨Z3261,(R Z7580 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z953,Z4620,Z953,Z953⟩,⟨(R Z1788 u39 39),Z5779,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6882 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3536,(R Z7786 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1231 88),Z5303,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2023 103),Z6220,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2813 u39 39),Z7209,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z340,Z4346,Z340,Z340⟩,⟨Z1409,Z5533,Z1409,Z1409⟩,⟨Z2240,Z6580,Z2240,Z2240⟩,⟨Z3018,(R Z7493 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4518,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1582 93),Z5667,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),(R Z6805 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3315 u124 124),Z7699,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4698 u60 60) u124 124),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1822,Z5809,Z1822,Z1822⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6951 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3618,(R (R Z7811 u64 64) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z5432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2050 8),(R Z6289 u64 64),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2841,Z7259,Z2841,Z2841⟩⟩,⟨⟨Z429,Z4379,Z429,Z429⟩,⟨(R u29 Z1470 29),Z5576,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6648,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3105,Z7522,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z758 80),Z4551,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1638 80),Z5704,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),Z6842,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,(R Z7733 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4724 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,Z5865,Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R Z7014 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1133 88),Z5233,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1905 109),(R Z6000 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z7119,Z2762,Z2762⟩⟩,⟨⟨(R u84 Z183 84),Z4232,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1357,(R (R Z5470 u60 60) u124 124),Z1357,Z1357⟩,⟨(R (R u106 Z2184 106) u110 110),Z6432,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u49 Z2902 49),Z7316,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z519 12),Z4426,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6729,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3229,(R Z7542 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R Z907 u20 20),Z4604,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1737 u42 42),(R (R Z5750 u60 60) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2558 113),Z6865,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,(R Z7769 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u88 Z1178 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1969,Z6128,Z1969,Z1969⟩,⟨Z2783,(R Z7169 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z281 78),Z4314,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1386,(R (R Z5506 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2223,(R Z6540 u104 104),Z2223,Z2223⟩,⟨Z2979,(R Z7372 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨Z1553,Z5645,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z6766,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R Z7608 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4681 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1797 103),Z5784,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),Z6899,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,(R Z7797 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5307 u60 60) u124 124),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6240,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7241,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4354,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1413,Z5541,Z1413,Z1413⟩,⟨(R u12 Z2249 12),Z6596,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3038,Z7498,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4534,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1592 93),Z5675,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,(R Z7706 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4706,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1826,(R (R Z5815 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u84 Z2661 84),Z6957,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3633,Z7821,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4198,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,(R (R Z5440 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6364,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7266 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4388,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),Z5580,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7526,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4567,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5714 u60 60) u124 124),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2525 49),(R Z6848 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3397,(R Z7740 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1082 93),Z4730,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R (R Z5869 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2731,Z7039,Z2731,Z2731⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z5244 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨Z2769,(R Z7127 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z218,Z4238,Z218,Z218⟩,⟨Z1362,(R (R Z5478 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z7324 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,Z4447,Z550,Z550⟩,⟨(R u29 Z1507 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6741,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,Z7546,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4610 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u106 Z1753 106),Z5757,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2577 49),Z6869,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3501,(R Z7774 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1182 88),(R (R Z5282 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1975 u110 110),Z6180,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2787,Z7182,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z293 78),Z4322,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1392,(R (R Z5518 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2230,Z6552,Z2230,Z2230⟩,⟨(R u106 Z2991 106),(R Z7387 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4503 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1557 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2471 80),Z6772,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3304,Z7688,Z3304,Z3304⟩⟩,⟨⟨(R u84 Z970 84),Z4688,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1808 103),Z5788,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6921,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R (R Z7802 u64 64) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5311 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2042,Z6260,Z2042,Z2042⟩,⟨Z2828,(R Z7249 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4360 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1425 12),Z5553,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2270 106),(R Z6608 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3044,(R Z7514 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z724,(R (R Z4541 u60 60) u124 124),Z724,Z724⟩,⟨Z1604,Z5694,Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R Z6831 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,(R (R Z7711 u64 64) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4714,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1830,Z5856,Z1830,Z1830⟩,⟨(R u84 Z2670 84),Z6983,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3644,Z7834,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4207,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,Z5445,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6380,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z7272,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z462 12),Z4406,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1484 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7530 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4574,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5722 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6853,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3412,(R Z7745 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z1102,Z5213,Z1102,Z1102⟩,⟨Z1858,Z5874,Z1858,Z1858⟩,⟨Z2743,(R Z7067 u64 64),Z2743,Z2743⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,Z5253,Z1161,Z1161⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨Z2774,(R Z7145 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4243 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1374,(R (R Z5496 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2209,Z6512,Z2209,Z2209⟩,⟨Z2942,Z7360,Z2942,Z2942⟩⟩,⟨⟨Z556,(R (R Z4460 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5622 u60 60) u124 124),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2421 109),Z6748,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3255,Z7555,Z3255,Z3255⟩⟩,⟨⟨Z927,Z4615,Z927,Z927⟩,⟨Z1761,Z5774,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6876,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3527,Z7779,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3850,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z5299,Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z6200,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2805,Z7205,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z305 8),Z4332,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1402,Z5528,Z1402,Z1402⟩,⟨Z2236,(R Z6567 u64 64),Z2236,Z2236⟩,⟨Z3011,(R Z7397 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z580 12),Z4510,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1567 29),Z5658,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),(R Z6798 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3311 u124 124),Z7695,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z988,Z4694,Z988,Z988⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨Z2628,Z6946,Z2628,Z2628⟩,⟨Z3614,(R (R Z7807 u64 64) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1261 29),Z5427,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2046 8),Z6276,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2832 103),Z7255,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4368,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u84 Z1450 84),Z5572,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2297 45),Z6632,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),Z7518,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4546,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5699 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6838 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,(R Z7726 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1044 29),Z4719,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z5860 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z7002,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3654,(R Z7848 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4214,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1337,Z5453,Z1337,Z1337⟩,⟨(R u106 Z2170 106),Z6396,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2875 88),Z7285,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4412 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1489 93),Z5589,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6700 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3183,Z7534,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4580 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5739,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6857 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,Z7749,Z3463,Z3463⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z5219 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1865 u104 104),Z5960,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,Z7086,Z2748,Z2748⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1125 88),Z5230,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨Z2753,Z7092,Z2753,Z2753⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z4220,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1354,Z5464,Z1354,Z1354⟩,⟨(R u106 Z2178 106),(R Z6420 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2887 u104 104),(R Z7312 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z513 12),Z4420,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1497 93),Z5597,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6724,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u110 110),(R Z7539 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z900,Z4597,Z900,Z900⟩,⟨(R Z1734 u42 42),(R (R Z5744 u60 60) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R Z7758 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1172 u24 24),Z5266,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,⟨Z2780,Z7158,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z259 8),Z4250,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨Z2214,(R Z6529 u64 64),Z2214,Z2214⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7369 u64 64),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4471,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5642,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2456 u64 64),Z6758,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3263,Z7583,Z3263,Z3263⟩⟩,⟨⟨Z954,Z4674,Z954,Z954⟩,⟨Z1789,(R (R Z5780 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6883 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3538,Z7789,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5304 u60 60) u124 124),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6224,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2816 103),Z7211,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4350,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1410,Z5536,Z1410,Z1410⟩,⟨Z2241,Z6584,Z2241,Z2241⟩,⟨(R Z3020 u60 60),Z7494,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4519,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u124 124),Z7703,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4699 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1823,(R (R Z5811 u60 60) u124 124),Z1823,Z1823⟩,⟨(R (R Z2653 u20 20) u60 60),Z6952,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3619,(R (R Z7817 u64 64) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4194,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z5437,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z6292 u64 64),Z2083,Z2083⟩,⟨Z2843,Z7263,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),Z4380,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),Z5577,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R Z6652 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7523 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z759 80),Z4552,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5705 u60 60) u124 124),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,⟨Z3393,Z7734,Z3393,Z3393⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1840,(R (R Z5866 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7016,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1134 88),Z5234,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1906 109),Z6004,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,(R Z7120 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4234,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1358,Z5472,Z1358,Z1358⟩,⟨(R (R u106 Z2185 106) u110 110),Z6436,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u49 Z2908 49),Z7318,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z520 12),Z4431,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1502 29),Z5606,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6730 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),(R Z7543 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z908,Z4606,Z908,Z908⟩,⟨(R u106 Z1749 106),(R (R Z5751 u60 60) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2574,Z6866,Z2574,Z2574⟩,⟨Z3496,(R Z7770 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1179 88),Z5279,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6144,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2784,Z7177,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z282 78),Z4316,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1388,(R (R Z5507 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2224,Z6541,Z2224,Z2224⟩,⟨(R u106 Z2982 106),(R Z7375 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4498,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6768,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3298,(R (R Z7611 u64 64) u104 104),Z3298,Z3298⟩⟩,⟨⟨Z962,(R (R Z4683 u60 60) u124 124),Z962,Z962⟩,⟨(R u103 Z1798 103),Z5785,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6903,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,(R Z7798 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5308,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6244,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2822,Z7242,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z345 103),Z4356,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1414,Z5545,Z1414,Z1414⟩,⟨(R u12 Z2251 12),(R Z6600 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3041,(R Z7500 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4536,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1593 93),Z5676,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6817 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,(R Z7707 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4710 u60 60) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1827,Z5853,Z1827,Z1827⟩,⟨(R u84 Z2664 84),(R Z6958 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3639,(R Z7822 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4200,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6368,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7267 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4398,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1476 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z6668,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7527,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4568,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u88 Z1650 88),Z5716,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2526 49),Z6849,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3399,(R Z7741 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R (R Z5870 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2734,Z7054,Z2734,Z2734⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,Z5246,Z1146,Z1146⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨Z2771,(R Z7137 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z4239,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,Z5479,Z1368,Z1368⟩,⟨Z2197,Z6500,Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R Z7345 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4450,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5616,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z6743,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,Z7547,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4611 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u106 Z1755 106),(R (R Z5758 u60 60) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2578 49),Z6871,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3503,(R (R Z7775 u64 64) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1183 88),Z5283,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6184,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2791,(R Z7187 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R Z296 u72 72),Z4326,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1393,Z5521,Z1393,Z1393⟩,⟨Z2231,Z6556,Z2231,Z2231⟩,⟨(R u106 Z2992 106),Z7390,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4504 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2480 80),Z6773,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3305,(R Z7689 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u84 Z971 84),Z4690,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1809 103),Z5802,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z6924 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,(R Z7803 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1254,Z5420,Z1254,Z1254⟩,⟨(R u8 Z2043 8),(R Z6264 u104 104),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2829 103),Z7250,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u8 Z357 8),Z4362,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1440,Z5554,Z1440,Z1440⟩,⟨Z2273,(R Z6612 u104 104),Z2273,Z2273⟩,⟨Z3045,Z7515,Z3045,Z3045⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4542 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R (R Z5695 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6832,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,(R Z7717 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1035 84),Z4715,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,(R (R Z5857 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u84 Z2673 84),(R Z6984 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3647,Z7835,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1329,Z5448,Z1329,Z1329⟩,⟨(R u106 Z2164 106),Z6384,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2870 88),Z7278,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4407,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨(R u93 Z1485 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6688 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),(R Z7531 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4576,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5723,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6854,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3434,(R Z7746 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z1114,Z5216,Z1114,Z1114⟩,⟨Z1859,Z5890,Z1859,Z1859⟩,⟨Z2744,Z7082,Z2744,Z2744⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z5255 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1945,Z6052,Z1945,Z1945⟩,⟨Z2775,(R Z7146 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4244 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2210,Z6516,Z2210,Z2210⟩,⟨Z2946,(R Z7361 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u93 Z1530 93),Z5623,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6753,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3258,Z7557,Z3258,Z3258⟩⟩,⟨⟨Z929,Z4616,Z929,Z929⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6877 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3528,Z7780,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R (R Z5300 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u103 Z2020 103),Z6208,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2808 u39 39),Z7206,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u8 Z306 8),Z4334,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1406,(R (R Z5529 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2237,(R Z6568 u64 64),Z2237,Z2237⟩,⟨Z3012,Z7490,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z581 12),Z4514,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1568 29),Z5659,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6799,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3312 u124 124),(R Z7696 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4695,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1819,Z5806,Z1819,Z1819⟩,⟨(R Z2649 u60 60),Z6948,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3615,(R Z7808 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,Z6280,Z2047,Z2047⟩,⟨(R u103 Z2833 103),(R Z7256 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4370,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5573,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2298 45),Z6636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),Z7519,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4547,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5700,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6839,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3368,(R Z7729 u64 64),Z3368,Z3368⟩⟩,⟨⟨(R u29 Z1050 29),Z4720,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1835,(R (R Z5861 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2694 49),(R Z7008 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4215,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨(R u106 Z2171 106),(R Z6400 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2877,Z7307,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z502 78),Z4414,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1490 93),Z5593,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6708 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,Z7535,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4583,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5740 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6858 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,Z7751,Z3464,Z3464⟩⟩,⟨⟨(R Z1119 u24 24),Z5220,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u104 104),Z5964,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2749,(R Z7087 u104 104),Z2749,Z2749⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1127,Z5231,Z1127,Z1127⟩,⟨(R u45 Z1879 45),Z5992,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z7093,Z2754,Z2754⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z4230,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1355,Z5467,Z1355,Z1355⟩,⟨(R u106 Z2182 106),Z6424,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2893,Z7314,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z516 12),Z4422,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5603,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2385 45),Z6725,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3209 u110 110),(R Z7540 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z905 u20 20),Z4599,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,Z7761,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1175 88),Z5271,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨Z2781,Z7165,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),Z4251,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1382,(R (R Z5503 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2217,(R Z6532 u64 64),Z2217,Z2217⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z7370 u104 104),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4478,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),Z5643,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),Z6760,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3292,(R Z7587 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R Z958 u20 20),Z4678,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1791 u39 39),Z5781,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6887,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3540,(R Z7790 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5305,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6228,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2818,Z7221,Z2818,Z2818⟩⟩,⟨⟨(R u103 Z342 103),Z4351,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1411,(R (R Z5539 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨(R Z3023 u60 60),Z7495,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4520,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),Z5671,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7704 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4700 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1824,Z5812,Z1824,Z1824⟩,⟨(R (R Z2654 u20 20) u60 60),Z6953,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4195,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,Z5438,Z1304,Z1304⟩,⟨(R u45 Z2096 45),Z6352,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2846,(R Z7264 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4382,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),Z6656,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7524,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z760 80),Z4555,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1642 80),(R (R Z5706 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2523 49),Z6846,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3394,Z7735,Z3394,Z3394⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4727 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z5867 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2719 113),Z7017,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1135 88),Z5241,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6008,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,Z7123,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z4235,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z5475,Z1359,Z1359⟩,⟨(R (R u106 Z2187 106) u110 110),Z6440,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u113 Z2921 113),(R Z7319 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4435,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1504 29),Z5611,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6731,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),(R Z7544 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4607,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1751,Z5752,Z1751,Z1751⟩,⟨Z2575,Z6867,Z2575,Z2575⟩,⟨Z3498,(R Z7771 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1180 88),Z5280,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6148,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2785,(R Z7180 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z290 78),Z4318,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨Z2225,Z6544,Z2225,Z2225⟩,⟨(R u106 Z2989 106),(R (R Z7376 u64 64) u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4499,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1555 29),Z5648,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6770,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3299,Z7618,Z3299,Z3299⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4684 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1800,(R (R Z5786 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6911,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,(R Z7800 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1242 88),Z5309,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2029 103),Z6252,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),(R Z7247 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4358 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1416 12),(R (R Z5548 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2260 12),(R Z6604 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3042,Z7512,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4538,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6829,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R Z7708 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4711 u60 60) u124 124),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1828,(R (R Z5854 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2666,Z6960,Z2666,Z2666⟩,⟨Z3641,Z7825,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,Z5442,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z6372 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7270 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),Z4402,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1477 29),Z5582,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6672 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7528,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4570,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u80 Z1651 80),Z5719,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2527 49),Z6850,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3403,(R Z7742 u104 104),Z3403,Z3403⟩⟩,⟨⟨Z1091,Z5208,Z1091,Z1091⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,⟨Z2736,Z7057,Z2736,Z2736⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5249,Z1148,Z1148⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨Z2772,Z7138,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨Z2198,(R Z6504 u104 104),Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z7346,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R (R Z4458 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1527 93),Z5619,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6746,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3246,Z7552,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4612 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u106 Z1756 106),Z5759,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2579 49),Z6872,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1184 88),Z5284,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2015 103),Z6192,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z7202,Z2796,Z2796⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2234,Z6564,Z2234,Z2234⟩,⟨(R Z2994 u124 124),(R Z7394 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4506,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1565 29),Z5653,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6775,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3306,Z7690,Z3306,Z3306⟩⟩,⟨⟨(R u84 Z972 84),Z4691,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z1810 103),Z5803,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),Z6925,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3594,(R Z7805 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z5425,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6268,Z2044,Z2044⟩,⟨(R u103 Z2830 103),Z7251,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u8 Z360 8),Z4364,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u84 Z1441 84),(R (R Z5556 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2279 106),(R Z6616 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3046 u124 124),Z7516,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4543 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5697,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2514 113),Z6833,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z7722 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1039 84),Z4716,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1832,Z5858,Z1832,Z1832⟩,⟨(R Z2675 u124 124),(R Z6991 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3649,(R Z7842 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨(R u106 Z2165 106),Z6388,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2871,Z7280,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4410 u60 60) u124 124),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1486 93),Z5587,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z7532,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4578 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5724,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6855 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,(R (R Z7747 u64 64) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z1116 u24 24),Z5217,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z5938,Z1860,Z1860⟩,⟨Z2745,Z7084,Z2745,Z2745⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),Z5259,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,Z6057,Z1946,Z1946⟩,⟨Z2776,(R Z7147 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z244 u77 77),Z4246,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1376,Z5499,Z1376,Z1376⟩,⟨Z2211,Z6520,Z2211,Z2211⟩,⟨Z2953,(R Z7362 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z558,Z4463,Z558,Z558⟩,⟨(R u93 Z1531 93),Z5638,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6755,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3259,Z7559,Z3259,Z3259⟩⟩,⟨⟨Z934,Z4618,Z934,Z934⟩,⟨Z1773,(R (R Z5776 u60 60) u124 124),Z1773,Z1773⟩,⟨(R u49 Z2589 49),Z6879,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3531,(R Z7781 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5301,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u103 Z2021 103),Z6212,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2809,(R Z7207 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u8 Z308 8),Z4336,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1407,Z5530,Z1407,Z1407⟩,⟨Z2238,(R Z6572 u104 104),Z2238,Z2238⟩,⟨Z3015,Z7491,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z585 12),Z4515,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1569 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z6800,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3313 u124 124),(R Z7697 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4696,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1820,Z5807,Z1820,Z1820⟩,⟨(R (R Z2650 u20 20) u60 60),Z6949,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3616,(R Z7809 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z5429,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2048 8),Z6284,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2835,(R Z7257 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4374,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6640,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u124 124),Z7520,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4548,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5701,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6840 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3375,(R Z7731 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4722 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1836,(R (R Z5863 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2705,(R Z7009 u104 104),Z2705,Z2705⟩,Z3672⟩⟩,⟨⟨⟨Z139,Z4216,Z139,Z139⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨(R u106 Z2172 106),Z6408,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u88 Z2879 88),Z7309,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4415,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u93 Z1492 93),Z5594,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z6712 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3202,Z7536,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6859 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,Z7752,Z3465,Z3465⟩⟩,⟨⟨(R Z1121 u24 24),Z5221,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1867 u104 104),Z5968,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,Z7088,Z2750,Z2750⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1131,(R (R Z5232 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5996,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2757,(R Z7094 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u84 Z177 84),Z4231,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1356,Z5468,Z1356,Z1356⟩,⟨(R (R u106 Z2183 106) u110 110),Z6428,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u49 Z2895 49),Z7315,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4423,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1500,Z5604,Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z6726,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z906 u20 20),Z4602,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1736 u42 42),(R (R Z5747 u60 60) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),Z6864,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,(R Z7762 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1177 88),Z5273,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1957,(R Z6100 u64 64),Z1957,Z1957⟩,⟨Z2782,(R Z7166 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z272 u14 14),Z4252,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1383,Z5505,Z1383,Z1383⟩,⟨Z2220,Z6536,Z2220,Z2220⟩,⟨(R u106 Z2978 106),(R Z7371 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z563 u76 76),Z4490,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5644 u60 60) u124 124),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6763 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3293,(R Z7607 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R Z959 u20 20),Z4680,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5783 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6890,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3542,(R Z7796 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1236 88),Z5306,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6232 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z7240 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z343,Z4352,Z343,Z343⟩,⟨Z1412,Z5540,Z1412,Z1412⟩,⟨Z2247,Z6592,Z2247,Z2247⟩,⟨Z3037,Z7496,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4531,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1591 93),Z5674,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7705 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4702,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1825,(R (R Z5814 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2660,Z6955,Z2660,Z2660⟩,⟨Z3632,Z7820,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4196,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z5439,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6360,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2852,(R Z7265 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),Z4386,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z5579,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z6660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7525,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z776 u77 77),Z4556,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5708,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2524 49),(R Z6847 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z7739,Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4728 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5868,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7029,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1137 88),Z5242,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6012,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z7126,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z4236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6448 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u113 Z2927 113),Z7323,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4446,Z531,Z531⟩,⟨(R u29 Z1505 29),Z5612,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6737,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),(R (R Z7545 u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4608,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u106 Z1752 106),Z5756,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2576 49),(R Z6868 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,(R Z7773 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1181 88),Z5281,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6168 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2786,Z7181,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z291 78),Z4319,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1390,Z5515,Z1390,Z1390⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨Z2990,(R Z7382 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4502 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1556 29),Z5649,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2468 80),(R Z6771 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3300,Z7625,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z969 84),Z4686,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1801,(R (R Z5787 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2614 113),Z6918,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3575,(R Z7801 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5310 u60 60) u124 124),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2041,Z6256,Z2041,Z2041⟩,⟨(R u103 Z2827 103),Z7248,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4359 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u12 Z1419 12),Z5550,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2269 106),(R Z6605 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3043,Z7513,Z3043,Z3043⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4539,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1595 93),Z5678,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6830,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R Z7710 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4712 u60 60) u124 124),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1829,Z5855,Z1829,Z1829⟩,⟨(R u84 Z2667 84),(R Z6970 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3642,Z7833,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4206,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,Z5443,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6376,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,(R (R Z7271 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨(R u29 Z1483 29),Z5583,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7529,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4572,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5720,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2529 49),Z6851,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3405,(R Z7743 u104 104),Z3405,Z3405⟩⟩,⟨⟨Z1095,Z5211,Z1095,Z1095⟩,⟨Z1854,(R (R Z5872 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2737,(R Z7060 u104 104),Z2737,Z2737⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5252,Z1160,Z1160⟩,⟨Z1940,(R Z6025 u64 64),Z1940,Z1940⟩,⟨Z2773,Z7139,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4242 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z5495,Z1370,Z1370⟩,⟨Z2199,Z6508,Z2199,Z2199⟩,⟨(R u113 Z2939 113),(R Z7352 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,(R (R Z4459 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1528 93),Z5620,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),(R Z6747 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3254,Z7553,Z3254,Z3254⟩⟩,⟨⟨Z926,Z4614,Z926,Z926⟩,⟨(R u106 Z1758 106),Z5760,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2586 49),(R Z6873 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3506,Z7777,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,Z5298,Z1190,Z1190⟩,⟨(R u103 Z2016 103),Z6196,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,Z7204,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z303 8),Z4328,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1396,Z5527,Z1396,Z1396⟩,⟨Z2235,(R Z6565 u64 64),Z2235,Z2235⟩,⟨Z2999,(R Z7396 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),Z4507,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1566 29),Z5654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z6778 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3310,Z7691,Z3310,Z3310⟩⟩,⟨⟨Z979,Z4692,Z979,Z979⟩,⟨Z1815,(R (R Z5804 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2626,(R Z6931 u64 64),Z2626,Z2626⟩,⟨Z3613,(R Z7806 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),Z5426,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u8 Z2045 8),Z6272,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2831,Z7253,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z366 8),Z4366,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1444 84),Z5558,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6628 u64 64) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z7517,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4544 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5698,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z7725,Z3339,Z3339⟩⟩,⟨⟨Z1042,Z4718,Z1042,Z1042⟩,⟨Z1833,Z5859,Z1833,Z1833⟩,⟨Z2681,Z6994,Z2681,Z2681⟩,⟨Z3651,Z7844,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,(R (R Z5451 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u106 Z2166 106),Z6392,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u88 Z2873 88),(R Z7282 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (R Z4411 u60 60) u124 124),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u93 Z1488 93),Z5588,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),Z7533,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4579 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6856 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z7748,Z3462,Z3462⟩⟩,⟨⟨(R Z1117 u24 24),Z5218,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,Z5956,Z1864,Z1864⟩,⟨Z2746,Z7085,Z2746,Z2746⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1170 u24 24),Z5264,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,Z6059,Z1947,Z1947⟩,⟨Z2777,(R Z7150 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4247,Z247,Z247⟩,⟨Z1378,(R (R Z5500 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨Z2964,Z7364,Z2964,Z2964⟩⟩,⟨⟨(R Z559 u76 76),Z4466,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5639,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2424 109),(R Z6756 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3260,(R Z7560 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨(R Z1786 u39 39),Z5778,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6880 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3534,Z7784,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1229 88),Z5302,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2022 103),Z6216,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2810 u39 39),Z7208,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z326 u39 39),Z4345,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨Z2239,Z6576,Z2239,Z2239⟩,⟨Z3016,Z7492,Z3016,Z3016⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4516,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1580 93),Z5661,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6804,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3314,Z7698,Z3314,Z3314⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4697 u60 60) u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1821,(R (R Z5808 u60 60) u124 124),Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6950,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3617,(R Z7810 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z5430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2049 8),Z6288,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2840,Z7258,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4378,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1469 29),Z5575,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),Z6644,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3051,(R Z7521 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z757 80),Z4550,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5702 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6841,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,(R Z7732 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4723 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z5864,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z7011 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3675⟩⟩,⟨⟨⟨Z141,Z4218,Z141,Z141⟩,⟨Z1349,(R (R Z5461 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u106 Z2176 106),Z6412,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2881 88),Z7310,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4416,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u93 Z1493 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u110 110),Z7537,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4586,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5742,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6860 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,(R Z7753 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1122 88),Z5226,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1869 u104 104),Z5976,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2751,Z7089,Z2751,Z2751⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31629 ok31629)
