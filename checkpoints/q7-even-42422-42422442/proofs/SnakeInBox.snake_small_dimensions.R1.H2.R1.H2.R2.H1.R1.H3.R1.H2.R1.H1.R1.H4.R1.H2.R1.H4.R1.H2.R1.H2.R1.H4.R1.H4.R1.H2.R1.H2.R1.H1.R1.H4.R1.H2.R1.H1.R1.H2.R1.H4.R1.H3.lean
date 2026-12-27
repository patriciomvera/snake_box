import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s11518 : Store4 := (node (node (node (node (node (lf 57349) (lf 7010591510958326464662) (lf 17249050817) (lf 127556637646918)) (node (lf 7379454317793767399556) (lf 4362592303) (lf 878307490654584856) (lf 7379454317793767399556)) (node (lf 13745439023113) (lf 14295834777) (lf 13423345728) (lf 13745439023113)) (node (lf 2751766537) (lf 15638012073) (lf 130852286726156) (lf 2751766537))) (node (node (lf 4630585349) (lf 12416639157) (lf 3162383) (lf 134156257550452)) (node (lf 7526974222789667537028) (lf 1153027620231151800) (lf 109963243708468) (lf 7526974222789667537028)) (node (lf 237595) (lf 16980386013) (lf 16913268860) (lf 237595)) (node (lf 1400971) (lf 68727329169461) (lf 130852286791700) (lf 1400971))) (node (node (lf 2617319431) (lf 1564861) (lf 3506491) (lf 828744798566613014)) (node (lf 12013707411) (lf 1035937878814244998) (lf 109962840899630) (lf 12013707411)) (node (lf 1351843) (lf 1892515) (lf 1008911881727377460) (lf 1351843)) (node (lf 855780147877691534) (lf 16577798329) (lf 17181138976) (lf 855780147877691534))) (node (node (lf 9740061028098481635332) (lf 4362575901) (lf 3252619) (lf 9740061028098481635332)) (node (lf 7822122132367603810436) (lf 5839167571) (lf 1008901984511967260) (lf 7822122132367603810436)) (node (lf 100617059377319) (lf 16443547845) (lf 127553751810056) (lf 100617059377319)) (node (lf 93089501971846011145191444) (lf 2072701) (lf 1107976778201088038) (lf 93089501971846011145191444)))) (node (node (node (lf 1335429) (lf 9076653869361651826838) (lf 3195139) (lf 1107994370387132486)) (node (lf 7453250302387237781643) (lf 12953575607) (lf 12886237248) (lf 7453250302387237781643)) (node (lf 18143619751945) (lf 1646745) (lf 1671368) (lf 18143619751945)) (node (lf 128105521160359) (lf 16980484301) (lf 828747553117241358) (lf 128105521160359))) (node (node (lf 9463472261) (lf 12416639145) (lf 3391773) (lf 1153002877594271752)) (node (lf 96216999387271) (lf 565315) (lf 117661167280214) (lf 96216999387271)) (node (lf 18143888187405) (lf 16980353229) (lf 1008905283852206120) (lf 18143888187405)) (node (lf 15906349221) (lf 16980549813) (lf 127553751924758) (lf 15906349221))) (node (node (lf 10134560903) (lf 2056381) (lf 3547567) (lf 140753461493782)) (node (lf 46731190542357) (lf 13490512009) (lf 116558433779736) (lf 46731190542357)) (node (lf 1351717) (lf 1990851) (lf 1008923977160769600) (lf 1351717)) (node (lf 532527) (lf 16443580601) (lf 891802896575283236) (lf 532527))) (node (node (lf 92918464454791) (lf 8389107741) (lf 3391869) (lf 92918464454791)) (node (lf 47832447000599) (lf 16443416773) (lf 13691584552) (lf 47832447000599)) (node (lf 6715398561535624495238) (lf 7986798631) (lf 138004682309640) (lf 6715398561535624495238)) (node (lf 6936804533563976614036) (lf 9445872513900345000124) (lf 891813891691561016) (lf 6936804533563976614036)))) (node (node (node (lf 1335431) (lf 35737953558569) (lf 3178761) (lf 15973810331)) (node (lf 9731940491) (lf 17114325175) (lf 1835171) (lf 9731940491)) (node (lf 10330428900450345598996) (lf 1728667) (lf 16913072252) (lf 10330428900450345598996)) (node (lf 128104447385737) (lf 139654017663206) (lf 130852286742542) (lf 128104447385737))) (node (node (lf 11074117765) (lf 12953526453) (lf 3244321) (lf 1044936277746974728)) (node (lf 95667109314694) (lf 1459212463387459588) (lf 112160656195612) (lf 95667109314694)) (node (lf 846763051944411276) (lf 17114603743) (lf 954875282463555624) (lf 846763051944411276)) (node (lf 129753781928076) (lf 2023543) (lf 91269867290656) (lf 129753781928076))) (node (node (lf 11208351879) (lf 2056383) (lf 3162439) (lf 1044926384021225508)) (node (lf 99516071190675) (lf 1044945627757707400) (lf 1008905282778464280) (lf 99516071190675)) (node (lf 11342749829) (lf 7852564517) (lf 698139315229851656) (lf 11342749829)) (node (lf 12148170899) (lf 2105529) (lf 828753601303609382) (lf 12148170899))) (node (node (lf 92918464454789) (lf 16980123837) (lf 3539325) (lf 92918464454789)) (node (lf 819738705199775878) (lf 14430036119) (lf 116559910174766) (lf 819738705199775878)) (node (lf 8486322024707295297670) (lf 15638257863) (lf 698139315498287116) (lf 8486322024707295297670)) (node (lf 31339772698647) (lf 141304358953199) (lf 130854233006136) (lf 31339772698647)))) (node (node (node (lf 1089541) (lf 31339638497305) (lf 3326217) (lf 138005219967094)) (node (lf 112710479126669) (lf 4362543137) (lf 878307491728326696) (lf 112710479126669)) (node (lf 10268893321) (lf 1810525) (lf 15034122324) (lf 10268893321)) (node (lf 1044936279962468488) (lf 139654017630382) (lf 891797948303196180) (lf 1044936279962468488))) (node (node (lf 13221798021) (lf 12953526441) (lf 3309863) (lf 747678904554356756)) (node (lf 9731948684) (lf 8412670170696942895236) (lf 1638544) (lf 9731948684)) (node (lf 35736342732825) (lf 1876163) (lf 1008906383766503470) (lf 35736342732825)) (node (lf 3154468903) (lf 16577781943) (lf 15570526240) (lf 3154468903))) (node (node (lf 13356032135) (lf 1400987) (lf 3424597) (lf 1153022670817132582)) (node (lf 99516339658901) (lf 130305886822541) (lf 13423050780) (lf 99516339658901)) (node (lf 1368103) (lf 15638241445) (lf 747682759421771784) (lf 1368103)) (node (lf 8929043885775664726162) (lf 2072827) (lf 138004279902246) (lf 8929043885775664726162))) (node (node (lf 110511187435657) (lf 1548445) (lf 3539327) (lf 110511187435657)) (node (lf 963870386017198214) (lf 1843415) (lf 15033860148) (lf 963870386017198214)) (node (lf 3825541159) (lf 16040911015) (lf 891797947766325260) (lf 3825541159)) (node (lf 101717107859607) (lf 17249067233) (lf 891820488761327684) (lf 101717107859607))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9076653869361651925158) (lf 141304224555201) (lf 138004280164422)) (node (lf 1006739467) (lf 8523358271) (lf 109962102767640) (lf 1006739467)) (node (lf 31337759301653) (lf 1745049) (lf 13691781184) (lf 31337759301653)) (node (lf 3825541129) (lf 1049465172316979368) (lf 698139315632504846) (lf 3825541129))) (node (node (lf 2483134469) (lf 106115288719513) (lf 3408153) (lf 135255769178230)) (node (lf 1171471) (lf 140750441922748) (lf 109964250497078) (lf 1171471)) (node (lf 1286299) (lf 15101304989) (lf 17047486590) (lf 1286299)) (node (lf 1925291) (lf 16443662517) (lf 747682760361295894) (lf 1925291))) (node (node (lf 4764803079) (lf 1548467) (lf 3350935) (lf 127553415413782)) (node (lf 12013723795) (lf 8486466154191170060422) (lf 13691846800) (lf 12013723795)) (node (lf 1368227) (lf 1990891) (lf 112163609280564) (lf 1368227)) (node (lf 1071961176664260774) (lf 17248985321) (lf 747687708499165220) (lf 1071961176664260774))) (node (node (lf 1188972293469052934) (lf 8389140541) (lf 3449251) (lf 1188972293469052934)) (node (lf 7822230218758660702340) (lf 1744981) (lf 112163609083932) (lf 7822230218758660702340)) (node (lf 96218610196615) (lf 15369543845) (lf 138004279656456) (lf 96218610196615)) (node (lf 93091568025198314593337364) (lf 14020088513050675216444) (lf 140748629696550) (lf 93091568025198314593337364)))) (node (node (node (lf 1597573) (lf 1515577) (lf 3219847) (lf 140750777180230)) (node (lf 1155085) (lf 12953575599) (lf 1638595) (lf 1155085)) (node (lf 31338296188949) (lf 2056413) (lf 14228717652) (lf 31338296188949)) (node (lf 128104447402121) (lf 1135037413930598604) (lf 882790748645785614) (lf 128104447402121))) (node (node (lf 11074084997) (lf 12416639129) (lf 3440925) (lf 1153003977105915912)) (node (lf 79174434898054) (lf 581699) (lf 138551888207996) (lf 79174434898054)) (node (lf 85837127663781805736280084) (lf 14832738461) (lf 1008911880922071080) (lf 85837127663781805736280084)) (node (lf 15906152589) (lf 16443547829) (lf 138004279771158) (lf 15906152589))) (node (node (lf 11208302727) (lf 1564851) (lf 3195205) (lf 140748494503968)) (node (lf 46732801155093) (lf 15638012101) (lf 15033630744) (lf 46732801155093)) (node (lf 10773348921001831055364) (lf 1990819) (lf 1135030264285593664) (lf 10773348921001831055364)) (node (lf 532521) (lf 2007225) (lf 127554355945508) (lf 532521))) (node (node (lf 110510650499207) (lf 12953559221) (lf 3416479) (lf 110510650499207)) (node (lf 47832446984211) (lf 14295802005) (lf 116559507521576) (lf 47832446984211)) (node (lf 8486322024707362447522) (lf 6912794663) (lf 1098963530357309448) (lf 8486322024707362447522)) (node (lf 9002857885867424759972) (lf 9445872513899808129212) (lf 127555698122808) (lf 9002857885867424759972)))) (node (node (node (lf 1597575) (lf 35737953558553) (lf 3211529) (lf 16846274792)) (node (lf 112709673787531) (lf 17114325167) (lf 1835203) (lf 112709673787531)) (node (lf 10330428900450345582600) (lf 2056395) (lf 17047289982) (lf 10330428900450345582600)) (node (lf 128105521160329) (lf 1144045712696983726) (lf 138004682358798) (lf 128105521160329))) (node (node (lf 13221601413) (lf 101716973658265) (lf 3195173) (lf 1153022668803866632)) (node (lf 79724190736521) (lf 1459221259480481796) (lf 11678122030) (lf 79724190736521)) (node (lf 990895282651873428) (lf 843877) (lf 123158993895464) (lf 990895282651873428)) (node (lf 129754989936780) (lf 17114783987) (lf 101165472088096) (lf 129754989936780))) (node (node (lf 13355835527) (lf 1466539) (lf 3211591) (lf 1044936279626022948)) (node (lf 99516339626131) (lf 614411) (lf 7084369463003828371480) (lf 99516339626131)) (node (lf 12148056197) (lf 6778560549) (lf 698140414741495816) (lf 12148056197)) (node (lf 16308936883) (lf 1908921) (lf 882796796832153638) (lf 16308936883))) (node (node (lf 110510650499205) (lf 1548469) (lf 3359103) (lf 110510650499205)) (node (lf 963853893275631750) (lf 15101255893) (lf 15033810990) (lf 963853893275631750)) (node (lf 1384489) (lf 15638257831) (lf 738675560435449868) (lf 1384489)) (node (lf 65424767508519) (lf 9445881521099734106302) (lf 138004682702904) (lf 65424767508519)))) (node (node (node (lf 872488965) (lf 35737953443865) (lf 3490059) (lf 17181925608)) (node (lf 13758505101) (lf 11806208975238779568160) (lf 112163273637928) (lf 13758505101)) (node (lf 12416393367) (lf 8389369941) (lf 138552693194836) (lf 12416393367)) (node (lf 1044936279962452104) (lf 16577896691) (lf 127553751908372) (lf 1044936279962452104))) (node (node (lf 1105927) (lf 12953526425) (lf 3391797) (lf 891794094777696276)) (node (lf 9731948680) (lf 8412670172895966150788) (lf 1671312) (lf 9731948680)) (node (lf 158333969637400) (lf 1876131) (lf 1008911881324724270) (lf 158333969637400)) (node (lf 4228243495) (lf 140204310421687) (lf 16846225440) (lf 4228243495))) (node (node (lf 1122313) (lf 2056347) (lf 3539285) (lf 140753461624870)) (node (lf 99516071190661) (lf 1062970472097464516) (lf 116558702215196) (lf 99516071190661)) (node (lf 88858040197222780681601030) (lf 16443613413) (lf 828747552714588168) (lf 88858040197222780681601030)) (node (lf 31339638464533) (lf 2089211) (lf 129753513418790) (lf 31339638464533))) (node (node (lf 6198790635083801870468) (lf 2072765) (lf 1335440) (lf 6198790635083801870468)) (node (lf 963870385950048390) (lf 1761481) (lf 13423263798) (lf 963870385950048390)) (node (lf 2751782921) (lf 16577781927) (lf 127553751842828) (lf 2751782921)) (node (lf 135802102669479) (lf 17249067201) (lf 127556503429188) (lf 135802102669479))))) (node (node (node (node (lf 1106053) (lf 9076653869361651925142) (lf 17248821441) (lf 129755660902470)) (node (lf 80396297311661228071944203) (lf 8523341879) (lf 109962102800412) (lf 80396297311661228071944203)) (node (lf 18143619768329) (lf 1843401) (lf 116561118134336) (lf 18143619768329)) (node (lf 92919941079177) (lf 16040960235) (lf 738675560569667598) (lf 92919941079177))) (node (node (lf 4630683653) (lf 12953526455) (lf 3424537) (lf 135255903395958)) (node (lf 1215997189164187654) (lf 140750441922744) (lf 13691846851) (lf 1215997189164187654)) (node (lf 1269907) (lf 16980353237) (lf 1008901985317273640) (lf 1269907)) (node (lf 11745452171) (lf 139104664576181) (lf 828747553654112278) (lf 11745452171))) (node (node (lf 4765048839) (lf 1548459) (lf 3408193) (lf 140747554947094)) (node (lf 1220629) (lf 128106595147973) (lf 138551888052348) (lf 1220629)) (node (lf 1400995) (lf 1925315) (lf 1008911881861595190) (lf 1400995)) (node (lf 1071961176664260750) (lf 2105589) (lf 828752501791981604) (lf 1071961176664260750))) (node (node (lf 1188972293469052932) (lf 4094074909) (lf 3187075) (lf 1188972293469052932)) (node (lf 7822230220957683957892) (lf 64327135043605) (lf 95668786282536) (lf 7822230220957683957892)) (node (lf 100616656707719) (lf 1892455) (lf 129752775065608) (lf 100616656707719)) (node (lf 101716973625493) (lf 1711436586065559612) (lf 140754334040102) (lf 101716973625493)))) (node (node (node (lf 1138823) (lf 35737953558581) (lf 3514795) (lf 15839592603)) (node (lf 147335430619140) (lf 17114341567) (lf 1671363) (lf 147335430619140)) (node (lf 31337759285257) (lf 1810587) (lf 14362935382) (lf 31337759285257)) (node (lf 101716168319113) (lf 140203773485231) (lf 127553751859214) (lf 101716168319113))) (node (node (lf 13221568645) (lf 106115288703145) (lf 3490077) (lf 1044926382142177288)) (node (lf 95667176464522) (lf 1614019) (lf 15034056899) (lf 95667176464522)) (node (lf 85837127663781805736280076) (lf 16980353181) (lf 112163609182248) (lf 85837127663781805736280076)) (node (lf 103365502861452) (lf 139104664461493) (lf 129752775180310) (lf 103365502861452))) (node (node (lf 13355786375) (lf 1564843) (lf 3227973) (lf 140748628738080)) (node (lf 46732801187861) (lf 13490495625) (lf 918826693161189400) (lf 46732801187861)) (node (lf 88255274414891845003001860) (lf 8929278100447367282850) (lf 15973179515) (lf 88255274414891845003001860)) (node (lf 3691421747) (lf 2105577) (lf 130852890828836) (lf 3691421747))) (node (node (lf 92919001325703) (lf 1581245) (lf 3441021) (lf 92919001325703)) (node (lf 100615582834835) (lf 1761367) (lf 15033761832) (lf 100615582834835)) (node (lf 8486285992611741450374) (lf 16040927463) (lf 140747891343368) (lf 8486285992611741450374)) (node (lf 9002857885867424759956) (lf 9335178535360133824700) (lf 138004280049720) (lf 9002857885867424759956)))) (node (node (node (lf 1335443) (lf 35737953542185) (lf 3227913) (lf 134155989114996)) (node (lf 9731940485) (lf 1581121) (lf 783718705078321192) (lf 9731940485)) (node (lf 84122774184073) (lf 1663131) (lf 14228750420) (lf 84122774184073)) (node (lf 828755251310133384) (lf 131407344877742) (lf 747682760227078164) (lf 828755251310133384))) (node (node (lf 11074183301) (lf 12416622761) (lf 3309861) (lf 1153003977911222292)) (node (lf 79724123619464) (lf 11953940565910645915652) (lf 12214992950) (lf 79724123619464)) (node (lf 990895282651873420) (lf 1892581) (lf 1008905284254859310) (lf 990895282651873420)) (node (lf 129754989887628) (lf 16577880247) (lf 107762541953056) (lf 129754989887628))) (node (node (lf 11208417415) (lf 1466523) (lf 3293511) (lf 140753461608484)) (node (lf 117108525670547) (lf 13758980235) (lf 1008906382290108440) (lf 117108525670547)) (node (lf 15369412773) (lf 15906709733) (lf 85221278220296) (lf 15369412773)) (node (lf 12282388627) (lf 1024123) (lf 891803996086911014) (lf 12282388627))) (node (node (lf 92919001325701) (lf 12685058205) (lf 3383707) (lf 92919001325701)) (node (lf 963870386017198226) (lf 1761493) (lf 13423247412) (lf 963870386017198226)) (node (lf 2751782949) (lf 16577847527) (lf 747682759690207244) (lf 2751782949)) (node (lf 30239992635415) (lf 9445881521099733975230) (lf 140749837656120) (lf 30239992635415)))) (node (node (node (lf 1409359877) (lf 106115288719541) (lf 3195149) (lf 15973843099)) (node (lf 13758472325) (lf 106115624304824) (lf 864786796906020910) (lf 13758472325)) (node (lf 12416393353) (lf 6241820701) (lf 139652204838996) (lf 12416393353)) (node (lf 1400875) (lf 9224480056519836713138) (lf 138004279754772) (lf 1400875))) (node (node (lf 1006706695) (lf 516147) (lf 3424565) (lf 1098959680723746836)) (node (lf 9731932296) (lf 1630279) (lf 14228258900) (lf 9731932296)) (node (lf 303139) (lf 1925351) (lf 1135030263077634094) (lf 303139)) (node (lf 3154436111) (lf 2105591) (lf 15838961696) (lf 3154436111))) (node (node (lf 1188963496369373188) (lf 9224227824150015983770) (lf 3318163) (lf 15973843176)) (node (lf 99516339626117) (lf 990904631520952460) (lf 15033663516) (lf 99516339626117)) (node (lf 88859811084653856798556166) (lf 15906676933) (lf 882790748243132424) (lf 88859811084653856798556166)) (node (lf 64325255864357) (lf 2056435) (lf 130853025046566) (lf 64325255864357))) (node (node (lf 7379454317793297612932) (lf 16980091037) (lf 1597584) (lf 7379454317793297612932)) (node (lf 1253401) (lf 1843413) (lf 116560447045686) (lf 1253401)) (node (lf 31338833174537) (lf 15638257833) (lf 138004279689228) (lf 31338833174537)) (node (lf 100617327796375) (lf 141304358772929) (lf 129755526684740) (lf 100617327796375))))) (node (node (node (node (lf 1204357) (lf 9076626847213796245654) (lf 1157564759124213952) (lf 130855172530246)) (node (lf 9597722763) (lf 8523341871) (lf 123156242333724) (lf 9597722763)) (node (lf 31337759301641) (lf 1843353) (lf 15033958464) (lf 31337759301641)) (node (lf 128104447402149) (lf 16980484325) (lf 747682759824424974) (lf 128104447402149))) (node (node (lf 4630814725) (lf 101717107875993) (lf 3375389) (lf 138005220016246)) (node (lf 96216999387275) (lf 140750441906360) (lf 116561655652436) (lf 96216999387275)) (node (lf 1269899) (lf 14832803997) (lf 918833291304796200) (lf 1269899)) (node (lf 15906201765) (lf 16980549845) (lf 891797948437413910) (lf 15906201765))) (node (node (lf 9597689991) (lf 1548443) (lf 3522881) (lf 1153022669743390742)) (node (lf 29139004497941) (lf 15638012103) (lf 13423018008) (lf 29139004497941)) (node (lf 1466531) (lf 1925283) (lf 1008922877649125440) (lf 1466531)) (node (lf 385065) (lf 2007273) (lf 882795697320525860) (lf 385065))) (node (node (lf 84122371432583) (lf 8389107765) (lf 3219847) (lf 84122371432583)) (node (lf 1237015) (lf 12544308438262509879316) (lf 13423149096) (lf 1237015)) (node (lf 127005875364007) (lf 7986798663) (lf 130852286693384) (lf 127005875364007)) (node (lf 134702591025317) (lf 141304224719085) (lf 882806692436803640) (lf 134702591025317)))) (node (node (node (lf 1204359) (lf 31339772813337) (lf 3547567) (lf 16846258408)) (node (lf 147336437276676) (lf 12819292335) (lf 14228414548) (lf 147336437276676)) (node (lf 31338296188937) (lf 1826971) (lf 1835208) (lf 31338296188937)) (node (lf 128105521160357) (lf 140203773452463) (lf 129752775114766) (lf 128105521160357))) (node (node (lf 10000375941) (lf 106115288703129) (lf 3522845) (lf 1153012773199069192)) (node (lf 95667176464518) (lf 1630403) (lf 10201727000) (lf 95667176464518)) (node (lf 121506572181645) (lf 1040479) (lf 123158725460008) (lf 121506572181645)) (node (lf 129754989936804) (lf 9298262528114529304756) (lf 130852286808086) (lf 129754989936804))) (node (node (lf 10134610055) (lf 1564827) (lf 3293509) (lf 140749836845088)) (node (lf 86321931657363) (lf 15638012041) (lf 1008898685708599320) (lf 86321931657363)) (node (lf 12148088997) (lf 7852564549) (lf 698136016694919176) (lf 12148088997)) (node (lf 12282405043) (lf 17248886969) (lf 140748495478820) (lf 12282405043))) (node (node (lf 84122371432581) (lf 12953559197) (lf 3506557) (lf 84122371432581)) (node (lf 100615582834823) (lf 65426780905495) (lf 13423198254) (lf 100615582834823)) (node (lf 8486322021408760414342) (lf 16577798375) (lf 698136016963354636) (lf 8486322021408760414342)) (node (lf 9002857884217955877012) (lf 1720444884831944766) (lf 129754721378360) (lf 9002857884217955877012)))) (node (node (node (lf 7158066364012550996100) (lf 35737953542169) (lf 3293449) (lf 135255500742774)) (node (lf 10537279629) (lf 4362575905) (lf 878297596123529256) (lf 10537279629)) (node (lf 10268893333) (lf 9224371956932425629850) (lf 1835212) (lf 10268893333)) (node (lf 1044936279962468516) (lf 139654017663150) (lf 828747553519894548) (lf 1044936279962468516))) (node (node (lf 13221666949) (lf 106115288604825) (lf 3162407) (lf 738671705165398036)) (node (lf 79724123619464) (lf 8412634141899923931268) (lf 12886081600) (lf 79724123619464)) (node (lf 8117414155484147122316) (lf 1925349) (lf 900819992709611566) (lf 8117414155484147122316)) (node (lf 1433647) (lf 17114783927) (lf 108862053597216) (lf 1433647))) (node (node (lf 13355901063) (lf 2056371) (lf 3342663) (lf 1044936279760240678)) (node (lf 86321931657349) (lf 15772246155) (lf 1008911879848329240) (lf 86321931657349)) (node (lf 8412526037914533249156) (lf 15638241477) (lf 738675560167014408) (lf 8412526037914533249156)) (node (lf 16308953267) (lf 1040507) (lf 127554490163238) (lf 16308953267))) (node (node (lf 92919001391241) (lf 16980091061) (lf 3408255) (lf 92919001391241)) (node (lf 7896026202252887867526) (lf 15101255881) (lf 116560312827956) (lf 7896026202252887867526)) (node (lf 22542605918217) (lf 16040911047) (lf 882790748511567884) (lf 22542605918217)) (node (lf 65424633159703) (lf 141304359002337) (lf 140754334187576) (lf 65424633159703)))) (node (node (node (lf 2483101701) (lf 101717107974313) (lf 3244301) (lf 16846274796)) (node (lf 13758603405) (lf 1153027620231151800) (lf 878307492130979886) (lf 13758603405)) (node (lf 1269787) (lf 8389369885) (lf 15034138710) (lf 1269787)) (node (lf 1433771) (lf 2007157) (lf 129752775163924) (lf 1433771))) (node (node (lf 1543577607) (lf 94905178124558540946620442) (lf 3391803) (lf 1153022669609173012)) (node (lf 10134659219) (lf 12027736550504384708614) (lf 1835152) (lf 10134659219)) (node (lf 319523) (lf 1892547) (lf 1008906384169156660) (lf 319523)) (node (lf 131403384938639) (lf 2023657) (lf 15973179424) (lf 131403384938639))) (node (node (lf 1188972292462395396) (lf 4362575925) (lf 3514795) (lf 1188972292462395396)) (node (lf 117108525670533) (lf 581647) (lf 918826693429624860) (lf 117108525670533)) (node (lf 88859811120682653817520134) (lf 15906676901) (lf 891797947497889800) (lf 88859811120682653817520134)) (node (lf 64325255864341) (lf 2056427) (lf 138004682555430) (lf 64325255864341))) (node (node (lf 7379454317793767399558) (lf 4362592311) (lf 10939990040) (lf 7379454317793767399558)) (node (lf 18143619768341) (lf 1745097) (lf 15033876534) (lf 18143619768341)) (node (lf 3825541157) (lf 15638241449) (lf 129752775098380) (lf 3825541157)) (node (lf 105015642742935) (lf 17249050849) (lf 130855038312516) (lf 105015642742935))))))
set_option maxRecDepth 524288 in
private def p11518 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6d40e1413384fa04ca191c32308d9036606c81308c930314357428b851619b2144c289053913ee142822284df0264137436787fe0ea214ac2fd0a150206040829505e6035c353432388160b9a179c3070a1d088e19783d681030204287420b8512088a040c50104da02042888403064219ec1c4850881031aa419184d90a0209b418f840505420d9c358808109f6131c105823109ea073421e850b05e6003c22480ad0c910d9e11d83668d53140425cc28d04da1aa2191c50109720c8c28743e384ce0e841f144b984da108c25c40d7813e1422067c279012e04c406780d700ce01dc34c86b68d7f025435f46c1829e07a235fc091002d1af60a781948d77026c05e41e384ce078a22dc2790d7510be217845a8d770c8c21146b7812e04c40d981ad01ae1ada35cc1ad0d6f0d7c0ab43fd84da0ff235ac2690d670c7c1f246b184da11ba357c39f03d91ab602880168d5708ec04046a987f60a8a112c289044a0a72353c4d90a0204e426342a1851208941504149829206b221ec267074203340f1c1e3087a11b41f146a5818e04aa1fec28d07fa0a8a32fc405046202021d4c3a907d10e9e1d383e888df0a2c1514459880a1a6a210c46f084110ce1b9816a8847025c09a43178852108a169c1ad052f068c1c5423f8512087432f412f82c20702011c35300450006086802508660002072c02f01ca048c097831683b30dac0ae413b88b2008a060c0c103b102161698085047e0a5c09d434f80be104c341814a85cb0b941a742ef80a20bba15cc3630571194601a86508d4700140ab468b830e055a329c01b007a017a15cc039057119460c7835903ca055a09ec1dd06a204f2235c3530565119e02f868b02b9008e011814a804b00940ed813c88c70d8c0ab446184da0a7412681b285df06fc177422384460a7222fc289053d11760e781e8867b0cf41c5445586da112a103c385040d0d3e1a782b48893143407484fa88870f34040436186c2194a220c35507050fbe02480f286cf1014040436182f21942177c37902d905f60be8366856301041b04207855a0bba0fbc04503ed0536155820682570484095413d827a0532096c12102590aa615482b082b704fc0ad42bf85560afa0aec13f02b90f8e1ea83e287cb0f541f243d787ae0fba217c449085d021622f80848833110c20c443f88ba115221ec4630879106e235841a88631184218441d88ce107211fc441047d106e21f823e810b106c042468d808a1a32153c3d9054d1a1e145866e873b0f741ce43f587b60fd20b6c14302d905ae0a1816a8263048c0984137824604da0abc14102ad05a60a1816885770ab415d43e987b20fa2161c2af058507660a381d887db0f641f6439784d20e5a342c0550d0d199e156868486530ca433341b584a6093410141b1836209140da46a1870a0e2a15bc35d056d11d6147847488cb0de41c841fb828607ea15ac2a9056907ee1bd81fa87e30e141f840f180ae03c2210c36d07050d5e2328420806f0d5c175803686c304fc0bd8360882f0aac20c84170886117422b8439057e03a434642b9855a0ae219bc33707290ade1568033056d018e09f806281e30dc415782c701e10bc619f8341002d07de15581f7040e1a3417884548d2f0abc1aa8033058a0ade16c82b688a30e141c883b3069905be0a1816e80cb0e6c02e406386d21a5a000c063000201920fdc1fb02dd112e1c28394806f0ab401b439b88a2112a0afc13f06d207dc0af42c186e20abc16382c0806f00dc1cd468d827e0dac0af468786e61a1a1cdc2cb05710d9e09f810703e21a340314361837a0572178c45d08710bbe1cd8361069908261b082e90059081e1b382ef057d0186030845d082d03e6103824b041103d60db80ac81e30bc41614007800e0014078400f81f2003c07a469f851e080234ec28b0cf91a6e11c8080826b048c09a40a1824e048c05043f187e20e4234cc1450342005a34bc1f302bd1a56145829c8d270aac02282be8d23091c12c81ac8d1f050c1bc834c8d1b057c345c0af08211a2602380b888b3017c219c43308a3119c209440b88c61162016c2ad059a00b415c42b385520aca204c46508a10fae186831505b9052e09e814a821307041ca40ff8b72166c08480ff0ac201242d442a786520faa152c3d907d20fac1cd835b069902061538241054901fe040800500fd000e001840b0811109623184248d0f050c0fc818902dd164e15681410072005a2c8c5930b220c5a342c36300720ada227c45d089d1a0e23384328d03030412e4089824e022233fc2af058105c60a181708cfb067c0e2426f824609ba20fc461083d19ee1ec83ea8cf3119c2254673824619ca137c32b04de04d233bc44f08ba10d233ac26d0cd1027e195809e8ce70cb433943f387b60fca055c127015519ce13e81348ce3067c0e1446f866a0cdc1c8440d881a11ba337c26d053919b6117865e8cd705140a3825c8cd3067c0d9466787b209ec1c483ec872f0f541cb4665888a10a623584288cc7053c13981ac887711ac21d466185c20b9a23ac1cf088f067c139825c886f048418f812a873311a42224397863e0f8a057c465086d02b61cb833d07310036056800d015d103e207844688d311ac234447388ea11ca116c22d0cbf09ac14e442d84ea07aa04fc123013e09e409a440d881a10b2099c1230265) (ReplayFast.packedGroup 6 0x1ca0aec0230052057417881730356049409381f1002e050c33682cf070507c60f3847d00f20202079c173024a049c0248023005206ac0f8866d0286005c08c8049024a03cc03e82f7092507c60248023005205cc08c82cf00f9079e2dc817303ce0dcc167844083cf16c402e81790b65017608e805c816702ac059802280bb01740f2c0050052008a0bec305097d0576092812705dd03fe0928127068a0d1c00b405d81fe017402583d30cd9017607f817300fa01ec01180b300ba0b3c336405d85e205cc12c8125061e093c093814303f605b400b81c5055e0d1402e82b082b70b7c2c640ff82e60d7c0ab81e50356008c1e9815b01fe12ba0adc6890045039e1ba8394814b194c04180a50821028609281270286016400b406586a6009c1a7405780ae096412381ae80af11342bf8315024a0c340938141006208cc2ed80570b26005c2fe82db055e0284302804506d601940598565004205ec3394065889a15fc0938031024a015c0a08017055e079a02bc6b700ae0b2c306405780ae00ec119844d0afe00c418a830d05b6028407385ad00ca01a42b285bd02fa02040c782d081cf015c302804f08ad0196226857f00620c3418a82db014217f402b8605007608cc07382df0b1e02cc2b285bd02fa0204168835900ca055a02bc03b0466176c026805300ae15942c785ad06ae17f401081bd02f6017c3068411015e05740ad836903e2188c1e085ee86af015c029858f009a159411985db04b2093c1ab81c1037a05ec2724357846618342d6858f0bb609641278255058a063c0e085ef040206f40f88536846708cc028805903cf0d5c2c74065804219440f3859f0c42040403282e4846711342bf8031028204940938017055e1814119845785be163a119c44d0afe049c018830d062a04942c982db0282005c15780a1016616f404082d104661872229c17700bd113604586ae86af0b7c30240a586ae029220fc2f10cfd106602880b087ef05ec2f143c987921a9a039c125024e02040398079002e048c2438489027211fa1e4c2df0c0d0e6e0bd85d68673060c2e8417d8bb616b430285ef06d605f205ac24704b206cc2b38561004602d42a7830106710a961f882a486730e141b68395009e154c02885590ab607c412a824f040202a425a43018022004c1b683c8816b008c16f855f00b2028c12c824f0ab207040de80b509650bbe19c833b002d0ac62c682df0c010aa636985c0827716340de85d682530964127867a8047091c12c80230359023e16f858a8047049c0928593062a0c3416e8141004600ac246801680bb0e441e783f480471abc0118129062a0494186812700ba023c2ab859305ba04ec2b34233830e0bba09dc36d02820d541c2839107160954188856d07ce0fc41fb839d095a0d32070c23303290176011805d0af20494093808f0ae6164c2bb858105be15d42b7408f84b2091c0a4405d84b2091c0a48259048e06b40118129062a049418681270b260b7402e844d024e04940a08123011e14b426f849b002e00d40a985990a4e031c06684cd060214c2047c18307a617a202ec127024a164c00d80230252010c158845308ae19e420e84190b9e023c02f805d02e605ec0c180fd07360aa417180c901c204ea1cdc5ff0736162a09dc13b0b2a0bbc2c142b1862a0c3409381250b260b7401181290562060c20f844d828204940938151002e0e04252441f862a0c3416e852d060a14ca1cdc2ef0ba50ac600d82b107a6010c00d839b02f61744258841300ba138c226841f08d5138e07e8127024a164c2f382b305520ccc17186c901c20bb42cb80f302021692258c41d08d7173c2c482ef0be10e6e09381250b26179c0a0812300be137c24d8413002e19e401a81530552165c06685268563010c0b98187031e174416f836b0ce6162209dc5cd0be219442d041298af61584300804300360c540928123061a049c09485cb0282164c16e82d10bf6138c2528017006a054c2cd8543018e033402e839b055104a6021801b024e060402f813b0c22104c199841d0b9e163433980b1037e175a011c2c10c220b042b0857b024e049415782b10286005c00c831502460c3436582dd0bf6008c2e580350b36054417780b7025212c2011c46b00451b2e093812504b2091c366467787a6156a1e4c35504aa0c441c2834d07920f041ce42b185820ac2078c0f10b4511ae33b846a856309640928247024e15ec2b085d705621b342fd42b1808205ec00d805f0826104433c80af05660ccc158815d0d96163236ac17b0bb919ee0e1867a8aef006c01085768da70a642fa45c58302060c2e246c3848e0c3436140238302008a368c36d07211b3e1e6856c8d9b164c0d646cb836e19ea2aac0810aa90dee1fa839086f30dec1bc83750bc10dee312837b0bb91b2602182be81c30494091803501c11b1e1c2868e8d8b054c0d646c3878e1b0a178c125024e0bc21d6c3b3075a0e72361c3cd07d11ade04085bc8b9f020c04645758086049c05881bf0aea05ec1b5867283f30f3c2e74129825216e2003c1f9000d1abe123825903651aa635381bd0bb91a9e18a830f061a0c442c8467b824e02c2339c127016206dc233466d8b9605d42eb43ad87860fd21d2c673005e04ca196c3a5075a0d32099c32d026509d611381650329036613a80d888db058407c427d82c2)) (q (ReplayFast.packedGroup 6 0xb2c2ae80b500ba0f1c0d5855b0aae009c1a9825b062a0494123830f04aa0c440f5856b027a10d422782b505ca0b8c07285508007015c1aa800100060dcc1c1818b0d9d000e02b830f049e000c1c2836d077e0f341bd40038006001c02383c8800f00042b34003800201741e6812904b2093c0e18023024a091c09385670d5200a4151800303260aa424e849f002d000e0928127092a125c00b40018006004c30380130006015c003800d003206ac2e483730286002c1aa805d070a00042fc82ad05b20d3402c838a8003050c0928247049e049c1a98065007600fc00b85a70d0a16dc14e85e90532043c0008481022e166200cc00d00ae06ac00980030baa0104006805700ba172403285f9056e0b2c0034013801a002c003805d00ae0abc05086970032004c012801d0b6a0b1c040401d855e02840938125002e050400e802100be104c33c80330ce5007600e85d2804b010401f80f080270abc00580a10026010401e85868027093c157800b014209640e08127024a006400b814101fe003400380570d2e0dc402e83950025007603285c28033003400380570d2e0abc00580a100ba0964127803b00a6070400c81ab002500661b8844a8027173403285fe801b0074011800d00b6014c05b84ba801b008c00880130016015c003835500b60964127800d003a0dc40508053038202dc26086a9070a0e4c00c834c803b008c001800700ae0094303400d87d6008c01d80030016001c02e8057058a15e400d805f082202bc303836d00aa014402785d50b4e182c1f8815f0c11000e0038003003600740068577006e15c2006c057000e000c00f8021001a171c16582b6801b06ac02b400380c2003415e800b000e017400183c9024e0144058804300ba017c2088409082619e409381250286005c15685ff005e0bb415f803386660aca017c5bf00ba049412383bf0c4a05342d7868501f617c434a816105321262001c08b00860aac08f802f0066028c094804f00be104c2088415015e102421885bf057e15342ee85af027e07643468105037606e40fa80eb010a000a030c00d00ae001c1aa805d070a0db4030838b035601ac02b82d906da0e14021805d072a06dc03981bf00ca023a039c05705b20174021805f00ca10442e980af03b101ae021805f082202bc16f83950b0a06dc0df81d90b850186361800680b30db41c28349069601ca006c02300ae001c005800d00aa013c028801106aa0db40098385069a010c02e805f082210240578395072206dc0ec85a3029a0ecc2f0405586da0e1412c824f0212008c008835506da004c1c2834d04aa0c4402a839d07461a2c348405580220d541b6801308a100360068033862a0c3c186831105be1642006c02300a2096412781c3001a016c05e402f86d61772012c01100260d541c2836d069a0e4400cc30f049e095418883ac801700140118031005e00cc00c800700ba0964127805500d60dcc0058059038a05b40c4807b008617c403085ff004a1732030c005004600bc2d04025804a0434030843480f717e42cc85c90bd20d4c0004059800a008c04a80aa8017001c0358373000a008c005805706aa0e1402c868e80d701ac00280230012002c02b800706aa01ec2ee406b80aa001401180090016015c003835500d601ee1c2836d069a016602c83850012002c039c247061a0e44152807a80d7056400281290791016604e838a80ab0154003402586a6009202ac0050581001e00385d70082016402b806b0119001e02c80550bf6017404182af014200bc018859b0b960d4c00080730bd600fc2d4811b000d01ce02c80550bf6020c15780a10062172c1a9802f00e6166a041c0570c02020c046c1ab0b95020e021806a80e7008402e805f0002104c2f5867905ca0f2c30a406b80aa17ec02e806480ab017402b8125024e0ab41ae803305b20aec0d585cb003e01cc2eb81430142005c300803b00aa017c2d4841308221a0c204814b029a0d44308861706f201aa039c01f0082017c209868302960d44174861480b3184402b8385004601cc027805100b2017404186010bae16a40fb80e70c2d020e0118051036e1804011803b0af6175c00d836b08cd01ee187824f04aa0c441ce83e707e901ce2c6857b004600ec041801b00ba017c209841d011901ae103861480b3008c0298059007601742bd858d0276029202ec05700d601741cd80730356008c02c806b00ba01cc0d580230736014415840738302172a02ec06b00ba1582035c35500d605040d58023002601cc1b7845100d606ac02e80b500f6060c2f8407b878201ce03d805d00d606ac05a802300aa01cc18086d480f701ec03581ab00ba02d41b98073079e0fda03dc06b02e606ac011800506aa055c02e80b500f60f3c180822107ee09641278051038a05aa03dc17306aa01ac0d58023000a055c009805d016a050412c824f04aa0c44102807300a205ac0e28385069a0e8c1ce407382f60ce2035c05d00d6155c02e817f0ced01ae0c081f90b89017602e8259049e01cc023804b038201ac033807b0b1217440de84b280f701cc035806700ba095412780f300960804123829d096e084425a406b849e01cc023825900960704026817300d601fc05c81ab0cda11541e4406b80e601ac0be407383ce093c02e8247053a05cc011802902ba01f403d83050926) (ReplayFast.packedGroup 6 0xa4c148816a809b054c042402b83fe07f412e4003800604aa011c2210045009e1fc802680230d64015400984420132003c0090022001c23d401184e60042050c29304b901ae13c8110808319340ba864a8013124409f8008805b07ac01681e8807700ec11e80fe802b08c414e401189220026004830501010026183801105fa0c140044007868e0cec0a28141025a001c0d6400980120054071833b06960ebc24184ab0942129c06580b8803f192c32781db003d00ee01d83990231007e0ee806a80230c1c17e82f9060a0534004801501c6050425084830952032c1708115002212141328081019a18dc0ee80a0802312a41708483094200441a082c3001200540718115090a020413280cb0286050406686370c7218ec0ee801f008205dc1b58417015d053617e848e814b099409c80a480eb01d40a88194829707140a581c08267067c0e08669026606b2067c13904be0c7c05240cd863a0334067412b834e06a412e4027876e009a03ec07d0255021603e808480bb01f402e406580fa0192029c07d00a5016e03e805a809b01f4026401980fa00620a5c07d0d8d012603e8048828f01f435f402580fa009203fc07d0d31005e03e8016805700ac03f401f8082007a09ec00108e904ee129824503d104ce03e835f0d8d047600583c50651046612f8217053501f603e84928223025c0d6410b86c205fc0ba865681eb0f340cd40a386360b840658132810f09ac04340a18142032405140cf81ba10bc17340b9874218f2047c32b006d021e10e845e8047073c148802280ff06440ab407d860a122a01cc039010d011e0e782730d8100e620686b4805b0e7c062806a8027004c35a401b864204ea001c08f0006033c01c824904ae006c01682cd04120bac33381ed023a01f403f8047013602e2016c08f06c600b400dc3df011e0ab41ee836300361a3c0a583730c25006e047814b0036158c1b685688037023c001801b0c26046416581110571006e047814b06ca0f6c1b6860f0bb206ac2be801b01ea042a08cc17b0bbd042e0bd804108cd023e1ef83db02321b44047810b0c1d0466047810b0c3d044617f82fd0a5d042e1ef83d90221023e189830b05ba06ac16d40038006061c30983df07b61192001c003031e0f4430d4003800606641be814106b2042c1ef83dd069a094412b83bf0406023c1c084a303e60f342f2408f811e189a085c003033205041ac810b06da17ca085c3df07ba0d342f9808f87b6023a031c4cb008b141c09c84dc800706340c2819102e6094412b85ed0bb2051c3018045029a0ec40fb81f300c6080c2d58439023210fc09e82ed000616742f6824904a20a742dd82990216134a0a6c1910c320ef430d414b87be0f740a082ad06c60d320a3c191055e0f7c1ee8141028e0d341af860e828f0ddc309413b84e204ea057c0c9015e028202dc3db00b504fe13b832106cd007e00f8452827b0dac349413b88060fa209ac26d041503ce20080f2826700ec1d08322816305ac0b483350d4500a61138028803302c400c412d828204b2097c26b0d2904b60a281ae825709dc19683ec811b023431681790c6104260e881ee81c30a441dd810880bb19ac02e825c8133053c070400d81320032094c327006d049e1418522816702cc27f4121845205840da801c816702cc265411f82421372014c0ed0051046e13682a081e709c407941178196198208ac133074a038a005c27b0015044e0d6838502230d7c1c5410f87f60a82075c26d051a0fec075410983ae080a082c28f0ce1013e141804e81ff0e8418d80cb03c503ee10781e081ef08a41368288814b085c052803c81e70c941d340f18452080a075c239053d02be057842a81cb09a4072402983aa00a2073c35f01cd00c60cf8669035e00c4074c35902ad039e015815681cb10a4234843703be0e5a02bc37300ad0376132831d019a04aa06cc31f0879034e13f829a819f00e423140bf84ee0ea205bc2830445014e1c68052816b003c32040b381d2147a027c04f07ad02c60a28143038502be21281108097065c0cd804b02e102ae1438522814b199414d40a3862e044a050c31d019204aa04ec0c90cc1023e19f8345072102360c1817b0cad021e13484368107094c0d6407384d2020a02dc29300b501360e7807308ea0f740e78475051e0f7c026405b871e0e3402d404f809e11e2042c14700b9004e2068012810711a4359407b87be068c12e407384e605541d581ea80db04940e8844680d70c7c134812b081a0e5a032c0d301ba005a030c28109e5017e19a833680bb074400b405b84e6111c33581d30699016613f84fe80ab0a0402a405780a205ba02ac27f0a71014e1c7834c809f103c14d404d869a01240b3820280930ed41dc834c8087053c0cd4025804a033a01fc06d04e900f613286a4802709a4009403b86360f8a01bc279084500ce134831f085211a40958649072d00be18d80c904d204aa014c1610d3d009e198829107e9009604b80d880470edc1024021849a09040d7401d851e04ba00cc1c3038a021c3564013863e04b2006c32b0269002e1c482a68007012405f811501ed00060008003009a0b240f2841e800f026c1c540018006000400382c70ac1001e00085548007000c003860100160b7c059858c8017011c0ad4007800600042b0400380060f4c02b8001059e))) (q (q (ReplayFast.packedGroup 6 0x14c03984dc810f02dc04a4049834601240da4061801e02cc321405387ca0c6401b403f8a8e03142a04033803a147c05184f8804304b40104027810e1374031802901c1008e28384bf0066009c11580cb004600fc092403380a612fa013c4bf0a0e014c02d8521004e132c26e805b0066018c283821b005213b2013c02701e20f84019c50700c20202013c4dd00b6018c290850704d2018414d80330889006e00d802709ad024e23980c28113089427f403989ba016c2908089003a032401c408981fa0bd4059405d84ce0f540e68063023e137425c8523050a030c23b843b083601740ce826d0136052203dc343018201ea02fc19f051e11d40714027803615141078540803b12f404484f70a32116c02f84db0a360c7c04983fd0a0a009c27e801d04fe0294264409380be146422d84db0a3a024c28280e909e2026428c805f08b6136c04980a08113146404e80890143116428240898112146422d84db0126147400381c909e1027628c845b00be136c04c84f1000e03a428e80930a0902660e384ea8127146c14181c909e2067c0e584bd09d6145404d866309ee033c05c84c88123018c327400d801a12fa046c05f02890176132805c80070c9c0014089827e016a040c4f901021482029c0530279016628384f900b2020626580cf09b9006e050801a80ff0bec005406d815e01fa02fc05b009f0c14005404d800e03b2017c1c709e500b602f80fb09ad006e26a820d09a1002e00580810036143c17980d709b2131c0168511005e0a52016c50f064200b405f84f4805b006c06b84d901ba03cc285401b803613d432f850e80370bcc263850f0856102c00d8511005a14340498294803700b4215840b0a1e0bcc06b84d9003603cc1cf84c70a1a0274285402d85f2143a005c5010016144c2878081060e01342634029843e00b2005c04f00da1364014850f016e045c00584c480db027c027c4c3005314240368261010202dc0e5804f08ee072427384ef013600a40cf85110cc6039427a406d8a1e116c26c405f80be086c10c854080bf14ac10b8528809b0fe4183802705f211240534025817612fa00cc4bf003201e4287401980320a2c11786ab004a13b4026806c804b013404c4019804a006411d826d0d2a04d4355805f016213b4036c3cd0119017e11d826d0d2a1aac00c83cd026e013605e80bb01221062012c01904761aac07a823b0cde016c126826d035a026c0d7812d0d2a04d40b583090049006611d866f049a09b434a813500b6019c037807900ee05a4054809b003206bc012c0d9021614ca00cc01101ce055c02f865c802f009404b80bc800f031c074801907b60a4c0368143033e0704003801704e60224026816309d2072c28140c7802e145a026c00100990316051854a8143084c10b853e808f0c7c13183e50072031c23880c5081e072405081cb0a72149410f8046818f00e406381c90a6903ee2688215099d03c602d852081df135c0e584ce81130684048808905ae04ca02ac1c900aa1384067853481c3152c0e4853c802b09ac00a409589f6151203ac35b03d501760e680c701f500fe03a803e809b09cc12e805d009a025404140d9825a1102041c2430105010e11a804281ab067c089866881a70d54350403f829e09cc331803f08b9032e283801d860e016c2908307003a13e426e80d909fd007600e813a8187088c291401d8396007427640b980ee1aea054c6b908c1000e06580d50005003600680628053026c1c4827b0cd1001e1ed8293003201b40038143070e00a40008446813b0c7404e40a18272034a049c31b021d006604a80c2802f0f6c149806d04e6005c00080a0802f09cc0cf809b0126030c0d981150032005a053c00f0c89024e0d280a705aa024c044401981520062038c0b900e1030e0cf82730d8902e607f810d020e18d2038c62b0c66040c314405382c20a3c11483b701c2048423680b901e2014c05380a901860dfc00b8071033103b6092853b038e14aa06dc13b0a0d01d607780ed015d016e08e8516807f00fc0d080da8053092c00cc25303a6052a003c27b033e06bc334829307b601b40aa8019071e0e3402d830d000d00760b08029003a089c03a413d839613b206cc303041a073406c851880eb02a40538075002d04ee0e484f281b7034406d8016824b072c0e48524822f01cc23b403384e60884019410f8742045a034c26d021d019604b821f029e198c09d81a100ca01a40b286bc81c7049407140098012096c09e40bf880202fa0a2c279012e19a41c58279033e025c08a40df833e01aa06ac0df01aa050e05380a9002d000e147812304f2067c04b80030cf9050613682248077085c01d401d833e0072069c21304c2034a08cc1190cb205ec31941198306046207fc0ff0c8d01fe03f81ac826f08dc0cc4133836604541c5412f833e09b435c8674825b0cd419e4125824a1a02095c2d3036104660bc862e822b06cc1af81ac81430f6c0cf80a082231ac41e88686820306b40d88355052d03fe080863e809f0cbc027403d863e00f2019c1cf0065000e33481ad0266075c001402d84e6053c0e7802c81d3101435840cd846204ba065c279012e04da005c3ff001502e6147827c80fb00d40744007800e01f2032c00700c9014e00380528013001c0044049800e0122057c007028d005e0038016810b) (ReplayFast.packedGroup 5 0x18c13c84bf012e04c401b830b024604a4000805301be00d402f40038a0e036c000812700a603c4002800701fa016c25f801d00060202000c005000e12fc0008069004601fc07881290065000625c800900fe001c07e8005001e0004006806300160f44039400d8526001425f8279012e023c046807b0261002603f813b0012001400380fd007612fa004c05b01c2001400380550a0d0016004800501da0034002800701fa12fc02d814f002e022c04b84dd00c6004c290400d846a0042002c2310009002e0158006800b0024005823f00b600540068009000a053c010804a802f0034139805b0362020c03a812a801b12fc04d80110cc6093411680110012001c07e84bf00b600340298407004d003600380fd04e600340088005002e01fc0304017897e019401140118012002e01784ec8013033400440078996001c00b84be800f132c00c84bf000e001403b80430195001e00c8007001200fa003c01901d90016008801f0016001400d807f0166003c0434005803e01140298029000a062c1b984bf000e05c40288024803f007c11f801f000a00a40b0800b097e016c016802780ca009a016c01f039e00a4002818703120f0c2168094803f00140148187009200440028029030e062400584dd00c60254078801f09f100461e6869b000b004400283cd023500ae01c8644800b00a41b9816f000a015c2198011097e016c13680cd0d3a04bc018809b01a50046076800b008200b41e9802906e612fc02d83bf079a024413c80970022023c06a808507e5004602084bf01da002c01683d30122037c03e801104f2067c2fb85f50052014c015807101dd01060768009897e0024003805280170c24005403f819612fa014c029007e010400880458462110a014c03f008200440148045001203b2022c029097e01340294041805200fc25f8049008a011c011804100f2108408280ec8083016c011840700c60104276404782820116014804504da011c02c83cf08de02b432a865b02ea13b202cc4430089011e25c8045809200a401f84bf008a01bc03380cb04e601b406883c70211011602984bf00b61484076800700b100a601f84bf032601dc0c8802909960264075804909ba011403980070a0e011c0784049897e016c13c8097013e0402014c03f03220dfc0c980290886014a014c4bf00ee016c024806b09ba03dc20380f100c6007c01484f881330edc148807f01f2080c0ea83ee812b016c0118406810f0f4c1e68646807f00fc2768381001501ce00d803900fe02d201fc3cd07a6046201dc12900b6135c01f8548803b13e401d801c80a7141c0788263097e148c043847708d2)) (q (ReplayFast.packedGroup 1 0x148400080ab0a2e002400284f9000612fc137826d000e03f402e80888013001427c8003097e09bc26e8001000e00f404984268007036c00380fd0006) (ReplayFast.packedGroup 0 0x9e000c08884f300b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11518 : (runProg 5 (evenMask 217) (s11518,get4 s11518 0) p11518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h79 h80 h86 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have good : Claims4 f s11518 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1407,(R u124 Z3303 124),(R Z6578 u52 52)⟩,⟨Z193,(R u29 Z1555 29),Z4080,Z193⟩,⟨Z567,(R u108 Z2283 108),(R (R (R Z5258 u15 15) u36 36) u79 79),Z567⟩,⟨(R u24 Z1001 24),(R u124 Z2674 124),(R Z6086 u55 55),(R u24 Z1001 24)⟩⟩,⟨⟨(R u1 Z39 1),(R u124 Z1443 124),Z3382,(R Z6678 u54 54)⟩,⟨Z295,(R Z1655 u80 80),(R Z4430 u36 36),Z295⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2358 109),(R (R (R Z5305 u15 15) u48 48) u79 79),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z2965,(R Z6218 u55 55),(R u93 (R u86 Z1076 86) 93)⟩⟩,⟨⟨(R u1 Z91 1),(R u93 Z1484 93),Z3595,(R Z7296 u80 80)⟩,⟨(R u65 Z440 65),(R Z1814 u103 103),(R (R Z4816 u8 8) u36 36),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2514 113),(R Z5603 u48 48),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1195 u88 88),(R u124 Z3087 124),(R (R Z6346 u64 64) u80 80),(R Z1195 u88 88)⟩⟩,⟨⟨(R Z165 u36 36),(R u29 Z1503 29),Z3854,(R Z165 u36 36)⟩,⟨Z507,(R u45 Z2084 45),(R Z5110 u48 48),Z507⟩,⟨Z967,(R u113 Z2556 113),(R Z6006 u52 52),Z967⟩,⟨Z1328,Z3158,Z6442,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1411,Z3319,Z6594⟩,⟨Z244,(R u93 Z1580 93),(R (R Z4210 u15 15) u79 79),Z244⟩,⟨Z576,(R u124 (R u108 Z2288 108) 124),(R (R (R (R Z5268 u15 15) u36 36) u38 38) u79 79),Z576⟩,⟨Z1024,(R u86 Z2780 86),Z6126,Z1024⟩⟩,⟨⟨(R u65 Z62 65),(R u124 Z1448 124),Z3452,(R Z6763 u64 64)⟩,⟨Z332,(R u49 (R u1 Z1669 1) 49),(R Z4566 u36 36),Z332⟩,⟨Z682,(R u109 Z2363 109),(R Z5347 u48 48),Z682⟩,⟨(R u86 Z1139 86),(R u124 Z2985 124),(R Z6270 u52 52),(R u86 Z1139 86)⟩⟩,⟨⟨(R u65 Z116 65),(R u93 Z1488 93),Z3620,(R (R Z7394 u55 55) u64 64)⟩,⟨Z472,(R u108 Z1853 108),(R (R Z4930 u15 15) u79 79),Z472⟩,⟨Z883,(R u113 Z2518 113),(R Z5738 u48 48),Z883⟩,⟨(R u56 (R u24 Z1210 24) 56),(R u124 Z3093 124),Z6366,(R u56 (R u24 Z1210 24) 56)⟩⟩,⟨⟨Z173,(R u29 Z1510 29),Z3874,Z173⟩,⟨Z522,(R u108 Z2176 108),(R (R (R Z5199 u15 15) u38 38) u79 79),Z522⟩,⟨Z983,(R u49 Z2590 49),(R Z6016 u55 55),Z983⟩,⟨Z1354,Z3207,Z6498,Z1354⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1418,Z3351,(R (R Z6658 u52 52) u55 55)⟩,⟨(R u86 Z276 86),(R u93 Z1592 93),(R (R (R Z4234 u15 15) u48 48) u79 79),(R u86 Z276 86)⟩,⟨(R Z588 u44 44),(R u109 Z2324 109),(R (R (R Z5275 u15 15) u36 36) u79 79),(R Z588 u44 44)⟩,⟨Z1031,(R (R Z2834 u103 103) u120 120),(R Z6154 u55 55),Z1031⟩⟩,⟨⟨(R u65 Z67 65),(R u124 Z1452 124),Z3471,(R Z6833 u52 52)⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1734 u36 36) u38 38),(R (R Z4759 u8 8) u38 38),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z718 u80 80),(R u109 Z2411 109),(R Z5383 u38 38),(R Z718 u80 80)⟩,⟨(R (R u86 Z1144 86) u88 88),Z2999,(R Z6298 u80 80),(R (R u86 Z1144 86) u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1492 93),Z3642,(R Z7495 u52 52)⟩,⟨Z488,(R Z1867 u104 104),(R Z4986 u48 48),Z488⟩,⟨(R u86 Z921 86),(R u49 Z2531 49),Z5962,(R u86 Z921 86)⟩,⟨(R u93 Z1286 93),(R u124 (R u108 Z3097 108) 124),Z6406,(R u93 Z1286 93)⟩⟩,⟨⟨Z179,(R u93 Z1530 93),Z3879,Z179⟩,⟨(R Z559 u79 79),(R u108 Z2224 108),(R (R Z5228 u15 15) u79 79),(R Z559 u79 79)⟩,⟨Z988,(R u113 Z2604 113),Z6034,Z988⟩,⟨Z1368,Z3242,(R Z6518 u55 55),Z1368⟩⟩⟩,⟨⟨⟨Z35,Z1427,Z3359,(R Z6668 u52 52)⟩,⟨Z288,(R u24 Z1623 24),Z4272,Z288⟩,⟨(R u108 Z600 108),Z2329,(R (R (R Z5293 u15 15) u48 48) u79 79),(R u108 Z600 108)⟩,⟨(R Z1040 u88 88),(R (R Z2838 u103 103) u120 120),Z6198,(R Z1040 u88 88)⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1457 124),Z3505,(R Z7189 u80 80)⟩,⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z1762,(R (R (R (R Z4774 u8 8) u15 15) u36 36) u79 79),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z789,(R u113 Z2509 113),(R Z5527 u48 48),Z789⟩,⟨(R u24 Z1149 24),(R u124 Z3034 124),(R (R Z6326 u52 52) u80 80),(R u24 Z1149 24)⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1496 93),Z3710,(R Z7587 u64 64)⟩,⟨Z497,Z1969,(R (R (R Z5063 u15 15) u36 36) u79 79),Z497⟩,⟨Z936,(R u113 Z2552 113),Z5978,Z936⟩,⟨Z1304,(R u109 (R u93 Z3141 93) 109),(R Z6428 u52 52),Z1304⟩⟩,⟨⟨Z185,(R u93 (R u86 Z1534 86) 93),Z3886,Z185⟩,⟨(R Z563 u79 79),(R u124 (R u108 Z2274 108) 124),(R (R (R Z5242 u15 15) u48 48) u79 79),(R Z563 u79 79)⟩,⟨(R u24 Z994 24),(R u113 Z2614 113),Z6066,(R u24 Z994 24)⟩,⟨Z1394,(R u124 Z3296 124),Z6534,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1408,Z3306,(R Z6580 u52 52)⟩,⟨(R u1 Z195 1),(R u29 Z1557 29),(R Z4082 u36 36),(R u1 Z195 1)⟩,⟨Z568,(R u124 (R u108 Z2284 108) 124),(R (R (R Z5259 u15 15) u38 38) u79 79),Z568⟩,⟨(R u24 Z1006 24),(R Z2677 u120 120),Z6102,(R u24 Z1006 24)⟩⟩,⟨⟨(R u1 Z41 1),Z1445,Z3433,(R Z6682 u54 54)⟩,⟨Z300,(R (R Z1656 u80 80) u88 88),(R Z4476 u36 36),Z300⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2359 109),(R (R (R Z5306 u15 15) u48 48) u79 79),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R u124 Z2976 124),Z6242,(R u93 (R u86 Z1077 86) 93)⟩⟩,⟨⟨(R u1 Z92 1),(R u93 Z1485 93),Z3613,(R (R Z7301 u52 52) u80 80)⟩,⟨(R u65 Z446 65),Z1815,(R (R (R Z4859 u8 8) u36 36) u38 38),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2515 113),(R (R Z5608 u36 36) u38 38),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1196 u88 88),(R u124 Z3089 124),Z6350,(R Z1196 u88 88)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R u29 Z1504 29),Z3861,(R (R Z166 u8 8) u36 36)⟩,⟨Z509,Z2136,(R (R Z5148 u36 36) u38 38),Z509⟩,⟨Z968,(R u113 Z2558 113),(R Z6008 u52 52),Z968⟩,⟨Z1330,(R Z3181 u64 64),(R Z6446 u64 64),Z1330⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1413,Z3320,(R Z6598 u64 64)⟩,⟨Z247,(R u93 Z1581 93),(R (R (R Z4216 u15 15) u36 36) u79 79),Z247⟩,⟨Z577,(R u109 Z2316 109),(R (R (R Z5270 u15 15) u36 36) u79 79),Z577⟩,⟨Z1025,(R Z2781 u120 120),Z6130,Z1025⟩⟩,⟨⟨(R u65 Z64 65),(R u124 Z1449 124),Z3454,(R Z6778 u64 64)⟩,⟨(R (R Z348 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R Z4582 u36 36),(R (R Z348 u79 79) u103 103)⟩,⟨Z694,(R u109 Z2364 109),(R Z5368 u48 48),Z694⟩,⟨(R u86 Z1140 86),(R u124 Z2987 124),(R Z6272 u52 52),(R u86 Z1140 86)⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1489 93),Z3633,(R (R Z7410 u64 64) u80 80)⟩,⟨Z475,(R u108 Z1858 108),(R (R (R Z4932 u15 15) u48 48) u79 79),Z475⟩,⟨(R Z906 u22 22),(R u113 Z2519 113),(R Z5745 u48 48),(R Z906 u22 22)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R u124 (R u108 Z3094 108) 124),(R Z6378 u52 52),(R u56 (R u24 Z1219 24) 56)⟩⟩,⟨⟨Z174,(R u93 Z1527 93),Z3875,Z174⟩,⟨Z528,(R u108 Z2177 108),(R (R Z5201 u15 15) u79 79),Z528⟩,⟨Z984,(R u49 Z2591 49),Z6018,Z984⟩,⟨Z1355,Z3208,(R Z6510 u52 52),Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1419,Z3352,(R (R Z6660 u52 52) u55 55)⟩,⟨Z277,(R u93 Z1594 93),(R (R (R Z4236 u15 15) u48 48) u79 79),Z277⟩,⟨(R Z591 u44 44),(R u109 Z2325 109),(R (R (R Z5276 u15 15) u36 36) u79 79),(R Z591 u44 44)⟩,⟨Z1035,(R Z2835 u120 120),(R Z6156 u55 55),Z1035⟩⟩,⟨⟨(R u65 Z68 65),Z1453,Z3489,(R Z6838 u64 64)⟩,⟨Z380,(R (R Z1735 u36 36) u38 38),(R (R (R Z4770 u8 8) u15 15) u79 79),Z380⟩,⟨(R Z720 u80 80),(R u49 Z2490 49),(R (R Z5385 u38 38) u48 48),(R Z720 u80 80)⟩,⟨(R (R u86 Z1145 86) u88 88),(R u124 Z3026 124),(R Z6306 u80 80),(R (R u86 Z1145 86) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1493 93),Z3644,(R Z7516 u52 52)⟩,⟨Z491,(R u45 (R u39 Z1886 39) 45),Z4991,Z491⟩,⟨(R u86 Z926 86),(R u49 Z2532 49),Z5966,(R u86 Z926 86)⟩,⟨(R u93 Z1287 93),(R u124 (R u108 Z3098 108) 124),Z6410,(R u93 Z1287 93)⟩⟩,⟨⟨Z180,(R u93 (R u86 Z1531 86) 93),Z3880,Z180⟩,⟨(R Z560 u79 79),(R u108 Z2269 108),(R (R (R Z5230 u15 15) u48 48) u79 79),(R Z560 u79 79)⟩,⟨Z989,(R u113 Z2605 113),Z6046,Z989⟩,⟨Z1369,Z3259,(R Z6520 u55 55),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1430,Z3368,(R (R Z6672 u52 52) u64 64)⟩,⟨(R u86 Z289 86),(R Z1629 u64 64),(R Z4280 u38 38),(R u86 Z289 86)⟩,⟨(R u108 Z601 108),(R u45 Z2335 45),(R (R Z5296 u15 15) u79 79),(R u108 Z601 108)⟩,⟨(R Z1041 u88 88),(R u113 Z2921 113),(R Z6210 u52 52),(R Z1041 u88 88)⟩⟩,⟨⟨Z88,(R u124 Z1458 124),Z3564,(R Z7193 u80 80)⟩,⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z1763,(R (R (R (R Z4775 u8 8) u15 15) u38 38) u79 79),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z802 u8 8) u15 15) u48 48),(R u113 Z2510 113),(R Z5537 u48 48),(R (R (R Z802 u8 8) u15 15) u48 48)⟩,⟨(R u24 Z1153 24),Z3038,(R (R Z6328 u52 52) u80 80),(R u24 Z1153 24)⟩⟩,⟨⟨Z141,(R u93 Z1498 93),Z3715,(R (R Z7629 u55 55) u64 64)⟩,⟨Z499,(R Z1971 u104 104),(R (R Z5066 u15 15) u79 79),Z499⟩,⟨Z957,(R u113 Z2553 113),Z5986,Z957⟩,⟨Z1321,(R u109 (R u93 Z3147 93) 109),(R Z6430 u54 54),Z1321⟩⟩,⟨⟨Z188,(R u93 (R u86 Z1535 86) 93),(R (R (R Z3982 u8 8) u15 15) u79 79),Z188⟩,⟨(R Z564 u79 79),(R u124 (R u108 Z2276 108) 124),(R (R (R Z5248 u15 15) u36 36) u79 79),(R Z564 u79 79)⟩,⟨(R u24 Z995 24),(R u113 Z2616 113),(R Z6078 u52 52),(R u24 Z995 24)⟩,⟨Z1395,(R u124 Z3297 124),(R Z6546 u52 52),Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1409,(R u124 Z3309 124),(R Z6582 u54 54)⟩,⟨Z218,(R u29 Z1566 29),(R Z4150 u36 36),Z218⟩,⟨Z570,(R u124 (R u108 Z2285 108) 124),(R (R Z5261 u15 15) u79 79),Z570⟩,⟨Z1018,(R u113 Z2708 113),Z6114,Z1018⟩⟩,⟨⟨(R u1 Z44 1),(R u124 Z1446 124),Z3434,(R Z6694 u55 55)⟩,⟨(R (R Z321 u8 8) u15 15),(R (R Z1657 u80 80) u88 88),(R (R Z4556 u36 36) u38 38),(R (R Z321 u8 8) u15 15)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2361 109),(R Z5335 u48 48),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1082 93),Z2979,Z6250,(R u93 Z1082 93)⟩⟩,⟨⟨(R u1 Z104 1),(R u93 Z1486 93),Z3615,(R (R Z7306 u64 64) u80 80)⟩,⟨Z459,Z1847,(R (R Z4866 u8 8) u36 36),Z459⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2516 113),(R Z5658 u48 48),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1198 u88 88),(R u124 (R u108 Z3090 108) 124),Z6358,(R Z1198 u88 88)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u29 Z1506 29),Z3866,(R (R Z167 u8 8) u36 36)⟩,⟨Z510,Z2156,(R (R Z5194 u15 15) u79 79),Z510⟩,⟨Z970,Z2575,(R Z6010 u54 54),Z970⟩,⟨Z1347,(R (R Z3182 u54 54) u64 64),(R Z6448 u64 64),Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1414,Z3337,(R (R Z6654 u52 52) u54 54)⟩,⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R u93 Z1583 93),(R (R (R Z4220 u15 15) u38 38) u79 79),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z579,(R u109 Z2317 109),(R (R (R Z5271 u15 15) u36 36) u79 79),Z579⟩,⟨Z1029,Z2828,(R Z6146 u52 52),Z1029⟩⟩,⟨⟨(R u65 Z65 65),Z1450,Z3456,(R Z6812 u52 52)⟩,⟨(R (R Z350 u79 79) u103 103),(R u113 (R u65 Z1695 65) 113),(R (R Z4604 u38 38) u48 48),(R (R Z350 u79 79) u103 103)⟩,⟨Z695,(R u109 Z2365 109),(R (R Z5373 u36 36) u38 38),Z695⟩,⟨(R (R u86 Z1142 86) u88 88),Z2990,(R Z6274 u54 54),(R (R u86 Z1142 86) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R u93 Z1490 93),Z3635,(R (R Z7422 u64 64) u80 80)⟩,⟨Z478,(R u108 Z1859 108),(R Z4943 u38 38),Z478⟩,⟨Z907,(R u113 Z2521 113),(R Z5939 u55 55),Z907⟩,⟨(R u29 Z1255 29),(R u124 (R u108 Z3095 108) 124),(R Z6386 u55 55),(R u29 Z1255 29)⟩⟩,⟨⟨Z175,(R u93 (R u86 Z1528 86) 93),Z3876,Z175⟩,⟨Z541,Z2189,(R (R (R Z5203 u15 15) u48 48) u79 79),Z541⟩,⟨Z985,(R u113 Z2602 113),(R Z6026 u64 64),Z985⟩,⟨Z1356,Z3209,(R Z6512 u52 52),Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1424,Z3353,(R Z6662 u52 52)⟩,⟨(R u86 Z285 86),Z1606,Z4258,(R u86 Z285 86)⟩,⟨Z593,(R u109 Z2326 109),(R (R (R Z5278 u15 15) u38 38) u79 79),Z593⟩,⟨(R Z1036 u88 88),(R (R Z2836 u103 103) u120 120),Z6182,(R Z1036 u88 88)⟩⟩,⟨⟨(R u65 Z69 65),(R u124 Z1454 124),Z3495,(R Z7187 u64 64)⟩,⟨(R (R Z400 u80 80) u88 88),(R Z1736 u36 36),(R (R (R Z4772 u8 8) u15 15) u79 79),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z721 u80 80),(R u113 Z2506 113),(R Z5516 u48 48),(R Z721 u80 80)⟩,⟨(R (R u86 Z1147 86) u88 88),(R u124 Z3029 124),(R Z6310 u80 80),(R (R u86 Z1147 86) u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1494 93),Z3649,(R (R Z7563 u55 55) u64 64)⟩,⟨Z492,(R u109 Z1906 109),(R Z4997 u48 48),Z492⟩,⟨(R u86 Z927 86),(R u113 Z2549 113),(R Z5970 u80 80),(R u86 Z927 86)⟩,⟨(R u93 Z1292 93),(R u45 (R u29 Z3115 29) 45),Z6414,(R u93 Z1292 93)⟩⟩,⟨⟨Z181,(R u93 Z1532 93),Z3881,Z181⟩,⟨(R Z561 u79 79),(R u124 (R u108 Z2271 108) 124),(R (R (R Z5237 u15 15) u36 36) u79 79),(R Z561 u79 79)⟩,⟨(R u24 Z990 24),(R u113 Z2612 113),Z6050,(R u24 Z990 24)⟩,⟨Z1374,Z3260,(R Z6530 u64 64),Z1374⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1440,Z3373,(R (R Z6674 u54 54) u55 55)⟩,⟨(R u86 Z292 86),(R (R Z1653 u80 80) u88 88),Z4378,(R u86 Z292 86)⟩,⟨(R u108 Z611 108),(R u45 Z2336 45),(R (R Z5297 u15 15) u79 79),(R u108 Z611 108)⟩,⟨Z1042,Z2942,(R Z6212 u52 52),Z1042⟩⟩,⟨⟨(R u1 Z89 1),(R u29 Z1473 29),Z3566,(R Z7199 u80 80)⟩,⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z1765,(R (R (R Z4777 u8 8) u15 15) u79 79),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2511 113),(R Z5579 u48 48),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1154 24),(R u124 (R u108 Z3084 108) 124),(R (R Z6330 u54 54) u80 80),(R u24 Z1154 24)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u93 Z1499 93),Z3756,(R (R (R Z7833 u52 52) u54 54) u55 55)⟩,⟨Z502,(R Z1972 u104 104),(R (R (R Z5068 u15 15) u48 48) u79 79),Z502⟩,⟨Z959,(R u113 Z2554 113),Z5990,Z959⟩,⟨Z1322,(R u109 (R u93 Z3150 93) 109),(R Z6434 u55 55),Z1322⟩⟩,⟨⟨Z191,(R u93 Z1536 93),(R (R (R Z3984 u8 8) u15 15) u79 79),Z191⟩,⟨Z565,(R u124 (R u108 Z2280 108) 124),(R (R Z5251 u15 15) u79 79),Z565⟩,⟨Z997,(R u124 Z2663 124),(R Z6080 u52 52),Z997⟩,⟨Z1400,Z3300,(R Z6550 u54 54),Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1410,(R Z3314 u120 120),(R Z6586 u55 55)⟩,⟨(R u65 Z221 65),(R u29 Z1568 29),(R Z4170 u48 48),(R u65 Z221 65)⟩,⟨Z573,(R u124 (R u108 Z2287 108) 124),(R (R (R Z5263 u15 15) u48 48) u79 79),Z573⟩,⟨Z1019,(R u86 Z2778 86),Z6118,Z1019⟩⟩,⟨⟨(R u1 Z45 1),Z1447,Z3451,(R Z6696 u55 55)⟩,⟨Z329,(R (R Z1658 u80 80) u88 88),(R Z4562 u36 36),Z329⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2362 109),(R Z5343 u38 38),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u86 Z1128 86),(R u124 Z2984 124),Z6258,(R u86 Z1128 86)⟩⟩,⟨⟨(R u65 Z115 65),(R u93 Z1487 93),Z3619,(R Z7352 u64 64)⟩,⟨Z471,(R u108 Z1852 108),(R (R (R Z4927 u15 15) u36 36) u79 79),Z471⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2517 113),(R Z5733 u48 48),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R u124 (R u108 Z3092 108) 124),Z6362,(R u56 (R u24 Z1208 24) 56)⟩⟩,⟨⟨Z172,(R u29 Z1507 29),Z3868,Z172⟩,⟨Z512,(R Z2159 u44 44),(R (R (R Z5198 u15 15) u36 36) u79 79),Z512⟩,⟨Z980,(R u49 Z2589 49),(R Z6014 u55 55),Z980⟩,⟨Z1348,Z3195,Z6494,Z1348⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1416,Z3339,(R (R Z6656 u52 52) u54 54)⟩,⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R u93 Z1590 93),(R (R Z4226 u15 15) u79 79),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z582,(R u109 Z2321 109),(R (R (R (R Z5272 u15 15) u36 36) u48 48) u79 79),Z582⟩,⟨Z1030,Z2831,(R Z6150 u54 54),Z1030⟩⟩,⟨⟨(R u65 Z66 65),Z1451,Z3458,(R Z6817 u64 64)⟩,⟨(R (R Z351 u79 79) u103 103),(R u113 (R u65 Z1701 65) 113),(R (R (R Z4734 u8 8) u15 15) u79 79),(R (R Z351 u79 79) u103 103)⟩,⟨Z715,(R u45 (R u39 Z2396 39) 45),(R (R Z5377 u36 36) u48 48),Z715⟩,⟨(R (R u86 Z1143 86) u88 88),Z2997,(R Z6278 u55 55),(R (R u86 Z1143 86) u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R u93 Z1491 93),Z3639,(R (R Z7443 u64 64) u80 80)⟩,⟨Z486,(R u108 Z1864 108),(R Z4947 u48 48),Z486⟩,⟨(R u86 Z920 86),(R u49 Z2530 49),Z5958,(R u86 Z920 86)⟩,⟨(R u93 Z1281 93),(R u124 Z3096 124),(R Z6398 u64 64),(R u93 Z1281 93)⟩⟩,⟨⟨Z178,(R u93 Z1529 93),Z3878,Z178⟩,⟨Z546,Z2209,(R (R (R Z5225 u15 15) u36 36) u79 79),Z546⟩,⟨Z986,(R u113 Z2603 113),Z6030,Z986⟩,⟨Z1358,(R (R Z3235 u55 55) u64 64),(R Z6514 u54 54),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1425,Z3357,(R Z6666 u52 52)⟩,⟨(R u86 Z287 86),(R u24 Z1620 24),Z4260,(R u86 Z287 86)⟩,⟨(R u108 Z595 108),(R u109 Z2328 109),(R (R (R (R Z5280 u15 15) u38 38) u48 48) u79 79),(R u108 Z595 108)⟩,⟨(R Z1037 u88 88),(R (R Z2837 u103 103) u120 120),Z6190,(R Z1037 u88 88)⟩⟩,⟨⟨(R u65 Z70 65),Z1456,Z3498,(R Z7188 u80 80)⟩,⟨(R (R Z402 u88 88) u104 104),Z1761,(R (R (R Z4773 u8 8) u15 15) u79 79),(R (R Z402 u88 88) u104 104)⟩,⟨Z722,(R u113 Z2507 113),(R Z5522 u36 36),Z722⟩,⟨Z1148,(R u124 Z3032 124),(R Z6314 u80 80),Z1148⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1495 93),Z3651,(R Z7582 u52 52)⟩,⟨Z496,(R u109 Z1917 109),(R Z5007 u48 48),Z496⟩,⟨Z933,(R u113 Z2551 113),Z5974,Z933⟩,⟨(R u93 Z1293 93),(R u45 (R u29 Z3121 29) 45),(R Z6426 u52 52),(R u93 Z1293 93)⟩⟩,⟨⟨Z184,(R u93 Z1533 93),Z3882,Z184⟩,⟨Z562,(R u108 Z2273 108),(R (R Z5240 u15 15) u79 79),Z562⟩,⟨Z992,(R u113 Z2613 113),Z6062,Z992⟩,⟨Z1380,Z3293,(R Z6532 u64 64),Z1380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1441,Z3375,(R (R Z6676 u54 54) u55 55)⟩,⟨(R u86 Z293 86),(R Z1654 u88 88),Z4380,(R u86 Z293 86)⟩,⟨Z618,(R u45 Z2339 45),(R (R (R Z5298 u15 15) u48 48) u79 79),Z618⟩,⟨(R u93 (R u86 Z1070 86) 93),Z2946,(R Z6214 u54 54),(R u93 (R u86 Z1070 86) 93)⟩⟩,⟨⟨(R u1 Z90 1),(R u29 Z1483 29),Z3591,(R Z7247 u64 64)⟩,⟨(R u65 Z434 65),(R Z1789 u36 36),(R (R (R (R Z4779 u8 8) u15 15) u48 48) u79 79),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2513 113),(R Z5593 u48 48),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1193,(R u124 (R u108 Z3086 108) 124),(R (R Z6334 u55 55) u80 80),Z1193⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u29 Z1501 29),Z3763,(R (R Z164 u8 8) u36 36)⟩,⟨Z503,(R u40 (R u39 Z1984 39) 40),(R Z5079 u38 38),Z503⟩,⟨Z960,(R u113 Z2555 113),Z5994,Z960⟩,⟨Z1323,(R u109 (R u93 Z3151 93) 109),(R Z6436 u55 55),Z1323⟩⟩,⟨⟨Z192,(R u29 Z1554 29),(R (R Z4054 u15 15) u79 79),Z192⟩,⟨Z566,(R u124 (R u108 Z2282 108) 124),(R (R (R Z5253 u15 15) u48 48) u79 79),Z566⟩,⟨(R u24 Z1000 24),(R u124 Z2669 124),(R Z6082 u54 54),(R u24 Z1000 24)⟩,⟨Z1403,(R u124 Z3302 124),(R Z6554 u55 55),Z1403⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11518 ok11518)
