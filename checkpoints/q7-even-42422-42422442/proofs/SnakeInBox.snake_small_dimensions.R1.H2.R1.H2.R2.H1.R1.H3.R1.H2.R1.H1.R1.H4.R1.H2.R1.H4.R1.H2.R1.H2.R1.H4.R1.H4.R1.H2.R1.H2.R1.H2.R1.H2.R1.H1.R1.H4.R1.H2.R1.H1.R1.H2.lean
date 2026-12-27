import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s20287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080185396) (lf 57349) (lf 57349)) (node (lf 1044936280432230536) (lf 1130512371275055172) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 135804653068487) (lf 3309863)) (node (node (lf 9739988966106397196292) (lf 9298023803242437673012) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953460909) (lf 1098997065461956616) (lf 12953460909) (lf 12953460909)) (lf 1990887) (lf 3219847)) (node (node (lf 86321931657349) (lf 138003205947404) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288703129) (lf 9076861034940148318264) (lf 106115288703129) (lf 106115288703129)) (lf 16980484269) (lf 107214061240366)) (node (node (lf 6509797401) (lf 792723704772952100) (lf 6509797401) (lf 6509797401)) (lf 1153027620231119024) (lf 7986815033) (lf 5100863504))) (node (node (node (lf 1597579) (lf 117660629778496) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1062958374113345606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 778323) (lf 3350935)) (node (node (lf 24740957921293) (lf 1135012667535917120) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 972874286065123342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6778560549) (lf 1335312)) (node (node (lf 100615582834823) (lf 792718756098211854) (lf 100615582834823) (lf 100615582834823)) (lf 1466539) (lf 17248936169) (lf 139651063988296)) (node (node (lf 10773132750418740527108) (lf 1130500274633703462) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 125357547602052) (lf 141304224719085) (lf 10201333784))) (node (node (node (lf 11074084997) (lf 16912449620) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1062977065811017832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728715) (lf 3457357)) (node (node (lf 1215980696489771014) (lf 828747552714588168) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 65424767508519) (lf 1108004265656238102) (lf 65424767508519) (lf 65424767508519)) (lf 7047274535) (lf 774708756574732316)) (node (node (lf 31337759301641) (lf 1130494775867523092) (lf 31337759301641) (lf 31337759301641)) (lf 12953559221) (lf 16577880243) (lf 85768349646864)) (node (node (lf 12282355879) (lf 882802294390292528) (lf 12282355879) (lf 12282355879)) (lf 59928551710789) (lf 17249050817) (lf 117658213859356))) (node (node (node (lf 4764852231) (lf 810742496564248620) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 1130538762775740532) (lf 35737416622125) (lf 35737416622125)) (lf 16980353181) (lf 3309929)) (node (node (lf 3288473609) (lf 140747891343368) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 8560172052492199690288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 1597524)) (node (node (lf 972878684850667668) (lf 1130494776001740822) (lf 972878684850667668) (lf 972878684850667668)) (lf 8523341871) (lf 8523800663) (lf 810742494416699408)) (node (node (lf 12416508041) (lf 882806692436803640) (lf 12416508041) (lf 12416508041)) (lf 16309215443) (lf 3162383) (lf 117659287601196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138550545711156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1130531062973005892) (lf 11745468587) (lf 11745468587)) (lf 9076798002144061571222) (lf 3457325)) (node (node (lf 9740205143287027277828) (lf 1135006070466150452) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282405043) (lf 9002677717688710758412) (lf 12282405043) (lf 12282405043)) (lf 1925283) (lf 3441021)) (node (node (lf 6641530511650192507012) (lf 1130533258238197772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516139) (lf 9076861042636729712710) (lf 516139) (lf 516139)) (lf 1648378493627318318) (lf 98966985932852)) (node (node (lf 4362280977) (lf 1130512369127571492) (lf 4362280977) (lf 4362280977)) (lf 1614019) (lf 1024123) (lf 138546787385360))) (node (node (node (lf 872488965) (lf 622664) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1130537660177088582) (lf 95119232770189) (lf 95119232770189)) (lf 679963) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 1144031961552781398) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 9002839848374808018958) (lf 101716973625493) (lf 101716973625493)) (lf 15638241445) (lf 95668450738192)) (node (node (lf 118209782145159) (lf 891797947900542990) (lf 118209782145159) (lf 118209782145159)) (lf 2056363) (lf 17248919785) (lf 702645106632753168)) (node (node (lf 12148121765) (lf 891803996086911014) (lf 12148121765) (lf 12148121765)) (lf 98531217821732469624815622) (lf 9445872513899808129212) (lf 7084369463003828371480))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060943) (lf 1099005862830047336) (lf 61026184060943) (lf 61026184060943)) (lf 1663131) (lf 3539285)) (node (node (lf 11745222795) (lf 891797947497889800) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 8707691955289546227748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7986798663) (lf 107212853313564)) (node (node (lf 3825410057) (lf 882790749048438804) (lf 3825410057) (lf 3825410057)) (lf 12685058221) (lf 8389566517) (lf 11677319184)) (node (node (lf 15503646887) (lf 118759068229680) (lf 15503646887) (lf 15503646887)) (lf 12249124496039062568972) (lf 3195139) (lf 774704902646890524))) (node (node (node (lf 9597689991) (lf 94563100852268) (lf 9597689991) (lf 9597689991)) (node (lf 11215908654132681342992) (lf 972855593964519432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8523604055) (lf 3244397)) (node (node (lf 7748434236364146507923) (lf 698140415009931276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1108004267401068592) (lf 3825655861) (lf 3825655861)) (lf 1908967) (lf 17046986878)) (node (node (lf 221203) (lf 882790749182656534) (lf 221203) (lf 221203)) (lf 12819292335) (lf 140204310421719) (lf 819750793317302288)) (node (node (lf 11879620745) (lf 138003206307896) (lf 11879620745) (lf 11879620745)) (lf 12544200348022960848916) (lf 3277079) (lf 98967723868206)))) (node (node (node (node (lf 1335429) (lf 12214435894) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1130534361507938372) (lf 1417261) (lf 1417261)) (lf 1777878) (lf 3309873)) (node (node (lf 1006739467) (lf 100062001168438) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 1153018271025725452) (lf 16308953267) (lf 16308953267)) (lf 7315726437) (lf 3359103)) (node (node (lf 810733704834072708) (lf 1130538755796418572) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 9076861061328427384936) (lf 1548467) (lf 1548467)) (lf 1958119) (lf 107214598111286)) (node (node (lf 1297071878934036496) (lf 1130531060825522212) (lf 1297071878934036496) (lf 1297071878934036496)) (lf 46734412161093) (lf 2056435) (lf 95667712540696))) (node (node (node (lf 1409392645) (lf 16912449608) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 138004280311912) (lf 103915728511117) (lf 103915728511117)) (lf 1810643) (lf 3293509)) (node (node (lf 774704907278172292) (lf 698140414741495816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 1153052356020912142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443547845) (lf 13086851088)) (node (node (lf 963870386017198214) (lf 1130531059349127182) (lf 963870386017198214) (lf 963870386017198214)) (lf 4362575925) (lf 1908913) (lf 810731499300257808)) (node (node (lf 15369412773) (lf 1130531060959739942) (lf 15369412773) (lf 15369412773)) (lf 127008023044231) (lf 14093884496544902398014) (lf 94568469331996))) (node (node (node (lf 7231862348606289805445) (lf 6641611587432091074604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 140754334580840) (lf 131403384938639) (lf 131403384938639)) (lf 6510321741) (lf 3408225)) (node (node (lf 1140973581) (lf 1044920334828765192) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 9076861023945032040484) (lf 135801968418983) (lf 135801968418983)) (lf 16577798375) (lf 11678277678)) (node (node (lf 101715094462601) (lf 118757658886164) (lf 101715094462601) (lf 101715094462601)) (lf 16980091053) (lf 139104664461493) (lf 589840)) (node (node (lf 8486322024707295297670) (lf 1062946279485440048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663119) (lf 3514795) (lf 9371810766343270563868))) (node (node (node (lf 10134610055) (lf 1135001672419541036) (lf 10134610055) (lf 10134610055)) (node (lf 11879702701) (lf 7305658325498614562824) (lf 11879702701) (lf 11879702701)) (lf 193520556818524) (lf 3309935)) (node (node (lf 29139004497941) (lf 1130494775330652172) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 9076897059339120836656) (lf 4362543129) (lf 4362543129)) (lf 9224444023324234301610) (lf 878297596391964716)) (node (node (lf 1286173) (lf 1044920335768289302) (lf 1286173) (lf 1286173)) (lf 4362543153) (lf 1144050111280365782) (lf 98961147199504)) (node (node (lf 15637717129) (lf 1130533261190987832) (lf 15637717129) (lf 15637717129)) (lf 119311441748167) (lf 3178789) (lf 11677564974)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 140754334285892) (lf 59926672416805) (lf 59926672416805)) (lf 1777816) (lf 3359031)) (node (node (lf 7453250302387237781643) (lf 105559559307328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 9076897039547911536652) (lf 31339638464533) (lf 31339638464533)) (lf 7315693637) (lf 3506559)) (node (node (lf 10256777027746147745798) (lf 698140415144149006) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564851) (lf 1153056760375722092) (lf 1564851) (lf 1564851)) (lf 1958063) (lf 105564055797824)) (node (node (lf 1368227) (lf 1130538757407031332) (lf 1368227) (lf 1368227)) (lf 97926681115943859833552900) (lf 14020088513050675347516) (lf 10201137176))) (node (node (node (lf 4630683653) (lf 786508) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 138005085618292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1827027) (lf 3293511)) (node (node (lf 774704907278172292) (lf 747682759421771784) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 9002803822876323872788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892455) (lf 810737553325326360)) (node (node (lf 13745439023113) (lf 140754333843470) (lf 13745439023113) (lf 13745439023113)) (lf 4094074909) (lf 16577896691) (lf 783712100156669968)) (node (node (lf 10846928735012479320070) (lf 1130538757541249062) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 57729259986953) (lf 9408965512754617893054) (lf 105563585773596))) (node (node (node (lf 2617319431) (lf 783720899605282860) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 140754334613612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8389369941) (lf 3162467)) (node (node (lf 3288473615) (lf 1071941932593037320) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925158) (lf 972878686393401392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911047) (lf 12886237248)) (node (node (lf 119307280490633) (lf 1071941933398343700) (lf 119307280490633) (lf 119307280490633)) (lf 4362592303) (lf 134706416615604) (lf 786448)) (node (node (lf 15637733541) (lf 1107982273275625499) (lf 15637733541) (lf 15637733541)) (lf 16040648847) (lf 3227913) (lf 105564659515436))) (node (node (node (lf 13355901063) (lf 819754093328646196) (lf 13355901063) (lf 13355901063)) (node (lf 1450159) (lf 8560081958509419560968) (lf 1450159) (lf 1450159)) (lf 1925349) (lf 3408249)) (node (node (lf 83417800140907063963435012) (lf 882790748511567884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526455) (lf 9002902921859335503928) (lf 12953526455) (lf 12953526455)) (lf 16980484331) (lf 94568939356204)) (node (node (lf 990895282651873428) (lf 1130537656955863062) (lf 990895282651873428) (lf 990895282651873428)) (lf 869299194305118384) (lf 1144050110474928310) (lf 100062001020944)) (node (node (lf 15637880969) (lf 1130538758749208632) (lf 15637880969) (lf 15637880969)) (lf 135804250415303) (lf 3162407) (lf 138550143057966))))) (node (node (node (node (node (lf 90117) (lf 12080218164) (lf 90117) (lf 90117)) (node (lf 1044936280432214152) (lf 118760410406980) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 135804116066455) (lf 3326247)) (node (node (lf 9740205138888510980100) (lf 98962489540660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581233) (lf 9076861008551869251592) (lf 1581233) (lf 1581233)) (lf 1892547) (lf 3375485)) (node (node (lf 99516339658901) (lf 1044920335097200652) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 1153055657374416952) (lf 12416622745) (lf 12416622745)) (lf 1135037413930598572) (lf 95668450983982)) (node (node (lf 4362313745) (lf 828752501791981604) (lf 4362313745) (lf 4362313745)) (lf 1153027620096901296) (lf 7852597305) (lf 6443040784))) (node (node (node (lf 1335443) (lf 12885688384) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1130533262130511942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 778315) (lf 3375425)) (node (node (lf 42333143965709) (lf 138546787385416) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025196665124454420) (lf 9002803819577788989454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15906709733) (lf 1597456)) (node (node (lf 118207768879239) (lf 1130504671069667342) (lf 118207768879239) (lf 118207768879239)) (lf 1466523) (lf 1958121) (lf 138549404860500)) (node (node (lf 10773348927599370608674) (lf 1130504672680280102) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1630279) (lf 141304224719069) (lf 138548666662936))) (node (node (node (lf 13221568645) (lf 17046683732) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1130533264412213352) (lf 1433647) (lf 1433647)) (lf 2056403) (lf 3490125)) (node (node (lf 9961448974183116652550) (lf 1130504670667014152) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508503) (lf 140751985098774) (lf 65424767508503) (lf 65424767508503)) (lf 7986864231) (lf 878296495806578716)) (node (node (lf 1677893641) (lf 792718756500865044) (lf 1677893641) (lf 1677893641)) (lf 12953559213) (lf 9224480056519836713138) (lf 1134992876326060048)) (node (node (lf 11745419399) (lf 1130511270421233712) (lf 11745419399) (lf 11745419399)) (lf 59928551661581) (lf 141304291885248) (lf 10469769244))) (node (node (node (lf 2617434119) (lf 9371756731943835041836) (lf 2617434119) (lf 2617434119)) (node (lf 26941189365777) (lf 140754334679156) (lf 26941189365777) (lf 26941189365777)) (lf 16913244316) (lf 3342697)) (node (node (lf 1543675923) (lf 140754333794312) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 8560181059691454447664) (lf 1515577) (lf 1515577)) (lf 9076870068535266164902) (lf 1335392)) (node (node (lf 972878684850667656) (lf 792718756635082774) (lf 972878684850667656) (lf 972878684850667656)) (lf 12953575607) (lf 8523800631) (lf 94562832187408)) (node (node (lf 15637880999) (lf 1130511270958104632) (lf 15637880999) (lf 15637880999)) (lf 14430134419) (lf 3244303) (lf 11543511084)))) (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1062957274601717828) (lf 15772000427) (lf 15772000427)) (lf 9076770979996205891734) (lf 3178801)) (node (node (lf 10268778631) (lf 864791190456238134) (lf 10268778631) (lf 10268778631)) (node (lf 12148170899) (lf 9002749775282748817420) (lf 12148170899) (lf 12148170899)) (lf 1990819) (lf 3473789)) (node (node (lf 702645114753925252) (lf 1071941932861472780) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 417835) (lf 1153055658313941062) (lf 417835) (lf 417835)) (lf 17114718443) (lf 98966986031156)) (node (node (lf 6509764625) (lf 118758262923300) (lf 6509764625) (lf 6509764625)) (lf 1630403) (lf 1040507) (lf 85772107743256))) (node (node (node (lf 1409359877) (lf 688200) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 1130538759688732742) (lf 103915728511141) (lf 103915728511141)) (lf 614427) (lf 3178821)) (node (node (lf 81000834017446539126980612) (lf 698134917183275016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 1044953870336065550) (lf 134702591025317) (lf 134702591025317)) (lf 16443613413) (lf 98966985670672)) (node (node (lf 819738705199775878) (lf 1130512367651176462) (lf 819738705199775878) (lf 819738705199775878)) (lf 2056347) (lf 1941737) (lf 10200743952)) (node (node (lf 11611185285) (lf 1130512369261789222) (lf 11611185285) (lf 11611185285)) (lf 12027736550504384708614) (lf 9335178535360133824700) (lf 819738699897421848))) (node (node (node (lf 11074183301) (lf 16912449632) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 1130537662458789992) (lf 61026049810471) (lf 61026049810471)) (lf 9224371956932425629850) (lf 3359067)) (node (node (lf 11745222791) (lf 1130512367248523272) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 9002839860469435924516) (lf 101717107859607) (lf 101717107859607)) (lf 7986798631) (lf 89620667334684)) (node (node (lf 84122774184073) (lf 1130511268542185492) (lf 84122774184073) (lf 84122774184073)) (lf 12685058205) (lf 7852433461) (lf 12080021520)) (node (node (lf 15503515783) (lf 138003206242352) (lf 15503515783) (lf 15503515783)) (lf 12249124504285601153036) (lf 3219847) (lf 774704902915325980))) (node (node (node (lf 10134560903) (lf 94564443029548) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 9002650693891923230728) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1827031) (lf 3309933)) (node (node (lf 1220629) (lf 738675560435449868) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 9003074054247129382960) (lf 4362543159) (lf 4362543159)) (lf 1908965) (lf 17047249022)) (node (node (lf 1286299) (lf 1130511268676403222) (lf 1286299) (lf 1286299)) (lf 17114325175) (lf 140204310421687) (lf 864786790262095888)) (node (node (lf 15637815461) (lf 1044936279022436408) (lf 15637815461) (lf 15637815461)) (lf 12544308438262509879316) (lf 3391773) (lf 100067235512366)))) (node (node (node (node (lf 1597573) (lf 12214501430) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1130537660042870852) (lf 26941055131685) (lf 26941055131685)) (lf 14564376728) (lf 3375413)) (node (node (lf 9597722763) (lf 100062001201206) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 8707691942095406694412) (lf 16308920467) (lf 16308920467)) (lf 7852597349) (lf 3383707)) (node (node (lf 810733705035423876) (lf 140747891376140) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548459) (lf 1153055660595642472) (lf 1548459) (lf 1548459)) (lf 16040911023) (lf 100066497560630)) (node (node (lf 303139) (lf 1062939682415673380) (lf 303139) (lf 303139)) (lf 46734412128261) (lf 2056427) (lf 98966247473176))) (node (node (node (lf 2483134469) (lf 17046683720) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 129756868862060) (lf 130304007577741) (lf 130304007577741)) (lf 1810635) (lf 3342661)) (node (node (lf 85771370446980) (lf 1130485978969063432) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424759972) (lf 9076897040647423164430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443547813) (lf 138549404860432)) (node (node (lf 963870385950048390) (lf 1062934733740933134) (lf 963870385950048390) (lf 963870385950048390)) (lf 4362575917) (lf 2105521) (lf 83569326358544)) (node (node (lf 125906229502117) (lf 1062940781927301158) (lf 125906229502117) (lf 125906229502117)) (lf 1035945575395639430) (lf 115457101795695841518534718) (lf 95667980976156))) (node (node (node (lf 1105927) (lf 7084333445201925619756) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 1071986464089030764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8389402717) (lf 3440993)) (node (node (lf 26939175854093) (lf 1130531058946473992) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322663) (lf 1153018272770555942) (lf 135802505322663) (lf 135802505322663)) (lf 15638257863) (lf 12080930868)) (node (node (lf 119307280507017) (lf 1044920335634071572) (lf 119307280507017) (lf 119307280507017)) (lf 16980091037) (lf 138554908754148) (lf 622608)) (node (node (lf 11879637157) (lf 1071953478740197424) (lf 11879637157) (lf 11879637157)) (lf 1958087) (lf 3547567) (lf 95669054717996))) (node (node (node (lf 11208351879) (lf 7084369475098456277038) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 7231916385199915925512) (lf 106114751783085) (lf 106114751783085)) (lf 876645) (lf 3342703)) (node (node (lf 46731190542357) (lf 792718755963994124) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511056563710617616408) (lf 1153055656837546032) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1941613) (lf 810742501865848876)) (node (node (lf 1946329101) (lf 1130531059885998102) (lf 1946329101) (lf 1946329101)) (lf 11806208975238779568176) (lf 1144050111280365750) (lf 98961684070416)) (node (node (lf 12416589961) (lf 1071957876786708536) (lf 12416589961) (lf 12416589961)) (lf 135804250415315) (lf 3195173) (lf 11677630510)))) (node (node (node (node (lf 1597575) (lf 12885491776) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 138003206422598) (lf 59926672416781) (lf 59926672416781)) (lf 778333) (lf 3277113)) (node (node (lf 1155085) (lf 105559559340096) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 1153055654421626892) (lf 64325255864357) (lf 64325255864357)) (lf 7315693605) (lf 3539327)) (node (node (lf 84023517546404981246148614) (lf 738675560569667598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 1153056760912593012) (lf 1564843) (lf 1564843)) (lf 17114718383) (lf 107215269396544)) (node (node (lf 1400995) (lf 140748495478820) (lf 1400995) (lf 1400995)) (lf 15302435010) (lf 14020088513050675216444) (lf 10201169944))) (node (node (node (lf 4630814725) (lf 16912449612) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 138005219836022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1827019) (lf 3342663)) (node (node (lf 94568470126724) (lf 1130494775062216712) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424645268) (lf 9076861015148939018260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7449944167) (lf 1134996726496591896)) (node (node (lf 31337759301653) (lf 698140415546802196) (lf 31337759301653) (lf 31337759301653)) (lf 8389107765) (lf 16443662547) (lf 810733698323546128)) (node (node (lf 10847144912193109418018) (lf 140754334040102) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 57729259970569) (lf 17249067261) (lf 10469572636))) (node (node (node (lf 4764803079) (lf 9371729710346070769708) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 1130537662861443182) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6241820701) (lf 3342691)) (node (node (lf 1140957193) (lf 1130534357481406472) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 8707691961886615994416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 13087801408)) (node (node (lf 119309428007061) (lf 1130538756333289492) (lf 119309428007061) (lf 119309428007061)) (lf 8523358271) (lf 138554908639412) (lf 16912449552)) (node (node (lf 12416589991) (lf 1107982275759226928) (lf 12416589991) (lf 12416589991)) (lf 1071978770662473870) (lf 3293449) (lf 11543314476))) (node (node (node (lf 13356032135) (lf 819754094670823476) (lf 13356032135) (lf 13356032135)) (node (lf 12953460911) (lf 8707655911099364409352) (lf 12953460911) (lf 12953460911)) (lf 1990885) (lf 3424633)) (node (node (lf 86321931657363) (lf 1130511268005314572) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 1098997068683182136) (lf 106115288719513) (lf 106115288719513)) (lf 15906726061) (lf 107213927055404)) (node (node (lf 990895282651873420) (lf 1130538756467507222) (lf 990895282651873420) (lf 990895282651873420)) (lf 9445602264933595545776) (lf 9372058511608756486326) (lf 105558753935376)) (node (node (lf 828759099600830600) (lf 140749837656120) (lf 828759099600830600) (lf 828759099600830600)) (lf 119311441649815) (lf 3211559) (lf 139649654702126))))) (node (node (node (node (node (lf 155653) (lf 12080283700) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 138003206406212) (lf 1400875) (lf 1400875)) (lf 9076798002144061571270) (lf 3391789)) (node (node (lf 9740205143286557491204) (lf 1144013269854945332) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 9076897037348888281096) (lf 1466419) (lf 1466419)) (lf 1892515) (lf 3391869)) (node (node (lf 99516071190661) (lf 1130531059214909452) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 9076861041537218084932) (lf 12953526425) (lf 12953526425)) (lf 1957999) (lf 107214061273134)) (node (node (lf 6509797393) (lf 882795697320525860) (lf 6509797393) (lf 6509797393)) (lf 565315) (lf 206716105818168) (lf 5637767184))) (node (node (node (lf 7158066364012550996100) (lf 138551351017536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1071965573368102982) (lf 97318390292645) (lf 97318390292645)) (lf 778267) (lf 3408193)) (node (node (lf 42334217707533) (lf 138546787287116) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740197) (lf 1153018271159943182) (lf 101716973740197) (lf 101716973740197)) (lf 16443580645) (lf 94568939094032)) (node (node (lf 118209782161559) (lf 882790748645785614) (lf 118209782161559) (lf 118209782161559)) (lf 2056371) (lf 2105583) (lf 139648916504660)) (node (node (lf 10773348923200854310916) (lf 882796796832153638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12027664485213765386246) (lf 9445872513900345131196) (lf 139648178307096))) (node (node (node (lf 10000375941) (lf 14362083414) (lf 10000375941) (lf 10000375941)) (node (lf 26941189316623) (lf 1071984265065775208) (lf 26941189316623) (lf 26941189316623)) (lf 1728667) (lf 3391829)) (node (node (lf 1215997189231337482) (lf 882790748243132424) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 65424633159703) (lf 9076861016248450646038) (lf 65424633159703) (lf 65424633159703)) (lf 7449927751) (lf 783715955829489692)) (node (node (lf 3825410069) (lf 1130500273425743892) (lf 3825410069) (lf 3825410069)) (lf 12953559197) (lf 2007157) (lf 1144000075715018768)) (node (node (lf 15503581351) (lf 891809493645049904) (lf 15503581351) (lf 15503581351)) (lf 12249124504285601153092) (lf 3162371) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 819749695282135084) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622097) (lf 140754334695542) (lf 35737416622097) (lf 35737416622097)) (lf 6510338135) (lf 3178861)) (node (node (lf 10134659219) (lf 698136016963354636) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1044953872617766960) (lf 35737953558581) (lf 35737953558581)) (lf 1908841) (lf 1597536)) (node (node (lf 972878684850651272) (lf 1130500273559961622) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575599) (lf 7986667575) (lf 94563100622864)) (node (node (lf 15637733513) (lf 891813891691561016) (lf 15637733513) (lf 15637733513)) (lf 64327135043605) (lf 3195157) (lf 138550008840236)))) (node (node (node (node (lf 1138821) (lf 105565330604086) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1130533261996294212) (lf 11745452171) (lf 11745452171)) (lf 9076798002144061472918) (lf 3211569)) (node (node (lf 10268778629) (lf 9298023804341949300790) (lf 10268778629) (lf 10268778629)) (node (lf 16308936883) (lf 8707655913298387664908) (lf 16308936883) (lf 16308936883)) (lf 8929278100447367282850) (lf 3506557)) (node (node (lf 810733705035423890) (lf 1098963530625744908) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 94905178124558540946620442) (lf 1108015265201700972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1958123) (lf 1135006073083625524)) (node (node (lf 6510092313) (lf 138003206144036) (lf 6510092313) (lf 6510092313)) (lf 1663171) (lf 2072827) (lf 702645109585575960))) (node (node (node (lf 2483101701) (lf 14362001480) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 140754334302278) (lf 97318390243469) (lf 97318390243469)) (lf 104576584825608356753915930) (lf 3195205)) (node (node (lf 95118293049483) (lf 698136016694919176) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 1098997065864609806) (lf 134702591025301) (lf 134702591025301)) (lf 15906676933) (lf 10939334672)) (node (node (lf 963853893275631750) (lf 118757658837006) (lf 963853893275631750) (lf 963853893275631750)) (lf 9224227824150015983770) (lf 2105581) (lf 774702701744422928)) (node (node (lf 15369347237) (lf 138003206160422) (lf 15369347237) (lf 15369347237)) (lf 15503909063) (lf 14093884496544902529118) (lf 9371765728147973521432))) (node (node (node (lf 13221666949) (lf 17046683744) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 1108013062084804712) (lf 61026049777679) (lf 61026049777679)) (lf 1810525) (lf 3318163)) (node (node (lf 95667109314694) (lf 118757658787848) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 140751985213476) (lf 135802102669479) (lf 135802102669479)) (lf 6912794663) (lf 11544059948)) (node (node (lf 101715094462613) (lf 891797948303196180) (lf 101715094462613) (lf 101715094462613)) (lf 16980091061) (lf 68727329169461) (lf 12214255632)) (node (node (lf 100617059360903) (lf 1044931880975925296) (lf 100617059360903) (lf 100617059360903)) (lf 100344827939107644646129676) (lf 3293443) (lf 810733700471226396))) (node (node (node (lf 11208302727) (lf 94563637755948) (lf 11208302727) (lf 11208302727)) (node (lf 1369121227842879504) (lf 6124994647185017716744) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 17114587351) (lf 3162479)) (node (node (lf 15944596496403) (lf 1130493675819008012) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655833) (lf 9076861030542101807152) (lf 3825655833) (lf 3825655833)) (lf 7449976939) (lf 783720904101576748)) (node (node (lf 1269907) (lf 891797948437413910) (lf 1269907) (lf 1269907)) (lf 17114325167) (lf 140204310323415) (lf 95662612267024)) (node (node (lf 12416491657) (lf 1130531062167699512) (lf 12416491657) (lf 12416491657)) (lf 1761367) (lf 3490077) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 1130538759554515012) (lf 59926403964965) (lf 59926403964965)) (lf 14564376728) (lf 3391797)) (node (node (lf 11476770955) (lf 963870382258569270) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1153029266142167052) (lf 1482805) (lf 1482805)) (lf 7047258181) (lf 3408255)) (node (node (lf 1237015) (lf 140754333827084) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 9076870070726705397868) (lf 1548443) (lf 1548443)) (lf 2089199) (lf 963877534855512118)) (node (node (lf 319523) (lf 1130533259848810532) (lf 319523) (lf 319523)) (lf 97926681079912863791333380) (lf 2072701) (lf 100065759117336))) (node (node (node (lf 4630618117) (lf 688204) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 138004548747372) (lf 130303739076749) (lf 130303739076749)) (lf 2056413) (lf 3162439)) (node (node (lf 94567463469188) (lf 738675560167014408) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424759956) (lf 1153055654555844622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15369543845) (lf 10939990040)) (node (node (lf 1253401) (lf 1071941932995690510) (lf 1253401) (lf 1253401)) (lf 8389140541) (lf 1153052362330144944) (lf 10469212176)) (node (node (lf 8412526040113556504708) (lf 1071947981182058534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259987013) (lf 9445881521099734106334) (lf 98966515908636))) (node (node (node (lf 1006706695) (lf 783720898263105580) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 1099008061853302892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510321693) (lf 3490145)) (node (node (lf 1140973577) (lf 1062934733338279944) (lf 1140973577) (lf 1140973577)) (node (lf 135801968320663) (lf 9076861025044543668262) (lf 135801968320663) (lf 135801968320663)) (lf 15638257831) (lf 12215148598)) (node (node (lf 119309428007063) (lf 1130531059751780372) (lf 119309428007063) (lf 119309428007063)) (lf 1564735) (lf 1135041812513980596) (lf 688144)) (node (node (lf 12416508069) (lf 1098975076504469552) (lf 12416508069) (lf 12416508069)) (lf 1630351) (lf 3178761) (lf 98967589650476))) (node (node (node (lf 13355835527) (lf 819750794793762862) (lf 13355835527) (lf 13355835527)) (node (lf 11879702701) (lf 7305703361494888349704) (lf 11879702701) (lf 11879702701)) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 46732801155093) (lf 828747552983023628) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 972885284000137272) (lf 106115288719541) (lf 106115288719541)) (lf 68726792233005) (lf 810742495423397932)) (node (node (lf 85837127663780156267462668) (lf 1062934734277804054) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 141300197744825) (lf 1144050111280234678) (lf 98962489376784)) (node (node (lf 15637881009) (lf 1130534360702631992) (lf 15637881009) (lf 15637881009)) (lf 122610110881991) (lf 3227941) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 12885524544) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1044943975603830854) (lf 59926403915789) (lf 59926403915789)) (lf 761931) (lf 3359035)) (node (node (lf 15944059559947) (lf 105559559405632) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987297813) (lf 1153056753933271052) (lf 64324987297813) (lf 64324987297813)) (lf 7852564549) (lf 89620398407696)) (node (node (lf 100615582834835) (lf 747682759824424974) (lf 100615582834835) (lf 100615582834835)) (lf 1564827) (lf 17248936173) (lf 117660831105096)) (node (node (lf 1466531) (lf 140754334023716) (lf 1466531) (lf 1466531)) (lf 13222035588) (lf 14020088513050138345532) (lf 10201235480))) (node (node (node (lf 9463472261) (lf 17046683724) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 17181638683) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2056415) (lf 3391821)) (node (node (lf 1171471) (lf 792718755695558664) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 7305658333195195957270) (lf 1499191) (lf 1499191)) (lf 7986815079) (lf 10940022812)) (node (node (lf 1677910025) (lf 738675560972320788) (lf 1677910025) (lf 1677910025)) (lf 8389107757) (lf 16443662515) (lf 864776894657298448)) (node (node (lf 10847144907794593103878) (lf 828759098861748272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1925323) (lf 141304359002305) (lf 10469605404))) (node (node (node (lf 1543626759) (lf 810742495758942252) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1130538762373087342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8389369933) (lf 3178857)) (node (node (lf 26939175837705) (lf 1130537656016338952) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076626847213796245654) (lf 9002839867066505691184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781959) (lf 1335368)) (node (node (lf 119309428007049) (lf 140754333892628) (lf 119309428007049) (lf 119309428007049)) (lf 4228309039) (lf 2023543) (lf 17046683664)) (node (node (lf 11879637129) (lf 1130538758212337712) (lf 11879637129) (lf 11879637129)) (lf 1728595) (lf 3326217) (lf 11543347244))) (node (node (node (lf 1122313) (lf 864790090139303988) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 9002803816279254106120) (lf 12953460909) (lf 12953460909)) (lf 1876131) (lf 3449251)) (node (node (lf 99516071190675) (lf 891797947766325260) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 9003056044246666379320) (lf 12416639129) (lf 12416639129)) (lf 16980484325) (lf 94568939421740)) (node (node (lf 8117414155484147122316) (lf 140754333909014) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151800) (lf 7986913385) (lf 105559559241744)) (node (node (lf 1044936280432230564) (lf 140754334187576) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 135804250415255) (lf 3227943) (lf 100067638165556))))) (node (node (node (node (node (lf 90119) (lf 12080382004) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 1044942876092203076) (lf 3154485291) (lf 3154485291)) (lf 8191327264458147414166) (lf 3440941)) (node (node (lf 9740205143287027277830) (lf 98962489638964) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 1153055654153191432) (lf 3691421747) (lf 3691421747)) (lf 1990891) (lf 3416479)) (node (node (lf 99516339626117) (lf 1062934733606715404) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 1153055658179723332) (lf 499739) (lf 499739)) (lf 69826438291503) (lf 95668451049518)) (node (node (lf 6510092317) (lf 891802896575283236) (lf 6510092317) (lf 6510092317)) (lf 581699) (lf 206715971502136) (lf 6443139088))) (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 1130534361642156102) (lf 97318390292621) (lf 97318390292621)) (lf 680011) (lf 3522881)) (node (node (lf 42334217805837) (lf 138546787385428) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 972878684111699982) (lf 103916265447589) (lf 103916265447589)) (lf 15638241477) (lf 107213926793232)) (node (node (lf 118209782145171) (lf 1130511268139532302) (lf 118209782145171) (lf 118209782145171)) (lf 1400987) (lf 1958065) (lf 138549404860512)) (node (node (lf 10773348927598900822020) (lf 1130511269750145062) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12027736542807803314182) (lf 9445872513900345000124) (lf 774702703892070424))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060967) (lf 1130534363923857512) (lf 61026184060967) (lf 61026184060967)) (lf 2056395) (lf 3424597)) (node (node (lf 1215997189231337478) (lf 1130511267736879112) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93696104730989123407855654) (lf 9002803831672416895012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449927719) (lf 878297595318222876)) (node (node (lf 31337759285257) (lf 1130504671472320532) (lf 31337759285257) (lf 31337759285257)) (lf 16980123837) (lf 8389566549) (lf 11543085072)) (node (node (lf 12282290311) (lf 1130512369932877872) (lf 12282290311) (lf 12282290311)) (lf 12249052438445024641036) (lf 3187075) (lf 139648446742556))) (node (node (node (lf 4765048839) (lf 864785692898099244) (lf 4765048839) (lf 4765048839)) (node (lf 35737416605713) (lf 8707493781512778776584) (lf 35737416605713) (lf 35737416605713)) (lf 8523620447) (lf 3195245)) (node (node (lf 12013707411) (lf 698139315498287116) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1098997068146311216) (lf 31339772813337) (lf 31339772813337)) (lf 1621353597059760200) (lf 16912769148)) (node (node (lf 237595) (lf 1130504671606538262) (lf 237595) (lf 237595)) (lf 17114341567) (lf 69826975031351) (lf 94564442800144)) (node (node (lf 12416589989) (lf 1130512370469748792) (lf 12416589989) (lf 12416589989)) (lf 12544308438262509879364) (lf 3162391) (lf 139649520484396)))) (node (node (node (node (lf 1204357) (lf 12214403126) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1071964473856475204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798001593970114710) (lf 3244337)) (node (node (lf 83572078723204) (lf 963870381587365942) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388627) (lf 9002803818478277361676) (lf 12282388627) (lf 12282388627)) (lf 1876069) (lf 3539325)) (node (node (lf 810731505810817156) (lf 1107970729880502284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 140753864687732) (lf 1564861) (lf 1564861)) (lf 16040943791) (lf 1144013272338382900)) (node (node (lf 6510092305) (lf 1044925283906158628) (lf 6510092305) (lf 6510092305)) (lf 1613893) (lf 2089211) (lf 94568200896536))) (node (node (node (lf 4630585349) (lf 786504) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 127557845606504) (lf 130304007577765) (lf 130304007577765)) (lf 1827037) (lf 3227973)) (node (node (lf 95118293049477) (lf 698139315229851656) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 9076861011850404134926) (lf 134702322458773) (lf 134702322458773)) (lf 15906676901) (lf 13086818320)) (node (node (lf 963870386017198226) (lf 1044920335231418382) (lf 963870386017198226) (lf 963870386017198226)) (lf 1548349) (lf 2105577) (lf 783709901133381648)) (node (node (lf 12148056197) (lf 1044926383417786406) (lf 12148056197) (lf 12148056197)) (lf 14430036103) (lf 14093884496544902529086) (lf 9371909843336049639448))) (node (node (node (lf 13221798021) (lf 139654889193596) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 1130538761970434152) (lf 97318524477583) (lf 97318524477583)) (lf 6510321749) (lf 3375457)) (node (node (lf 9346855575561) (lf 138003205914632) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 9003074047650059616292) (lf 135802102669463) (lf 135802102669463)) (lf 16040927463) (lf 13087637548)) (node (node (lf 119307280507029) (lf 1130512368053829652) (lf 119307280507029) (lf 119307280507029)) (lf 12684992669) (lf 139104664576181) (lf 12885426192)) (node (node (lf 127005875364007) (lf 1130531061630828592) (lf 127005875364007) (lf 127005875364007)) (lf 12249124504285601103884) (lf 3449251) (lf 810733701276532764))) (node (node (node (lf 13355786375) (lf 1135001672419475500) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381414416) (lf 7305586267904576503816) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 2089183) (lf 3285391)) (node (node (lf 29139004465171) (lf 747682759690207244) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543157) (lf 1153052358302613552) (lf 4362543157) (lf 4362543157)) (lf 16040960235) (lf 783720897659125804)) (node (node (lf 1269899) (lf 1130512368188047382) (lf 1269899) (lf 1269899)) (lf 1581121) (lf 140204310192311) (lf 1144009971319816208)) (node (node (lf 15637880997) (lf 1062950677531951160) (lf 15637880997) (lf 15637880997)) (lf 65426780905495) (lf 3211553) (lf 11677532206)))) (node (node (node (node (lf 1204359) (lf 12214599734) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 140750642962500) (lf 26941055082509) (lf 26941055082509)) (lf 14564376728) (lf 3424565)) (node (node (lf 13624254603) (lf 1144014369366736950) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 9076861010750892507148) (lf 31339638579237) (lf 31339638579237)) (lf 7047258149) (lf 3441023)) (node (node (lf 47832447000599) (lf 698139315632504846) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 9076897092324469669996) (lf 2056381) (lf 2056381)) (lf 17114718383) (lf 1144021519950659638)) (node (node (lf 1351843) (lf 1071946881670430756) (lf 1351843) (lf 1351843)) (lf 97926681115941660810297348) (lf 14020088513050675347548) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 14362001484) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 138004682965102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810587) (lf 3227975)) (node (node (lf 94568470126730) (lf 1130493675550572552) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002839869819446395028) (lf 9002749779680795328532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003074085041038983332) (lf 13087473688)) (node (node (lf 1677910037) (lf 1130534357884059662) (lf 1677910037) (lf 1677910037)) (lf 4094074925) (lf 1990771) (lf 774704900767711248)) (node (node (lf 1368103) (lf 1130537658029604902) (lf 1368103) (lf 1368103)) (lf 40136939708425) (lf 9445881521099197104318) (lf 100066027552796))) (node (node (node (lf 1543577607) (lf 783720898799976492) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 1108015261108060268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6241820749) (lf 3514795)) (node (node (lf 26939175854089) (lf 1130533257969762312) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 1153052357631524902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577847527) (lf 13087719478)) (node (node (lf 101715094446217) (lf 1062934734143586324) (lf 101715094446217) (lf 101715094446217)) (lf 4362592311) (lf 138554908754100) (lf 14362001424)) (node (node (lf 11208532105) (lf 1130537658700693552) (lf 11208532105) (lf 11208532105)) (lf 1958031) (lf 3211529) (lf 100067101294636))) (node (node (node (lf 11208417415) (lf 864786792409727022) (lf 11208417415) (lf 11208417415)) (node (lf 12953460911) (lf 972874285662470152) (lf 12953460911) (lf 12953460911)) (lf 1892581) (lf 3252619)) (node (node (lf 46732801187861) (lf 1130504670935449612) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 9002893914660080746552) (lf 101717107974297) (lf 101717107974297)) (lf 13429720636300764741676) (lf 878307491996762156)) (node (node (lf 846763051944411276) (lf 1071941933532561430) (lf 846763051944411276) (lf 846763051944411276)) (lf 141300197695665) (lf 1112522164304265398) (lf 100060390408208)) (node (node (lf 15637815433) (lf 1130537659237564472) (lf 15637815433) (lf 15637815433)) (lf 135804653084887) (lf 3309861) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 12885590080) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 1130531063107223622) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 761883) (lf 3522875)) (node (node (lf 42332338626571) (lf 1135012667535818816) (lf 42332338626571) (lf 42332338626571)) (node (lf 93091568025198314593337380) (lf 1153012773601722382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7852564517) (lf 89620666875920)) (node (node (lf 118207768879251) (lf 1130494775464869902) (lf 118207768879251) (lf 118207768879251)) (lf 2056383) (lf 1958125) (lf 139648916504648)) (node (node (lf 1351717) (lf 792724804284579878) (lf 1351717) (lf 1351717)) (lf 125357547602052) (lf 114852565098911132447113276) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 786516) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 17181925592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1826971) (lf 3440973)) (node (node (lf 9961448974183116652550) (lf 1130500272620437512) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 9076590800270807924758) (lf 31339772698647) (lf 31339772698647)) (lf 7047274567) (lf 13087506460)) (node (node (lf 3825410071) (lf 747682760227078164) (lf 3825410071) (lf 3825410071)) (lf 8389107741) (lf 16577880275) (lf 85766739034128)) (node (node (lf 10847144912192639614982) (lf 1130504673351368752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1663115) (lf 17249067201) (lf 10469670940))) (node (node (node (lf 2617368583) (lf 810742496027377708) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 140754334629998) (lf 1450033) (lf 1450033)) (lf 8389369885) (lf 3211625)) (node (node (lf 3288473613) (lf 1130538755527983112) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 7305793455477668479024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781927) (lf 1597512)) (node (node (lf 828746454143238280) (lf 738675561106538518) (lf 828746454143238280) (lf 828746454143238280)) (lf 8523341879) (lf 8523800691) (lf 783720896249823248)) (node (node (lf 15637815463) (lf 140754334122032) (lf 15637815463) (lf 15637815463)) (lf 5839167571) (lf 3244301) (lf 11543412780))) (node (node (node (lf 40133852209159) (lf 864790090944610356) (lf 40133852209159) (lf 40133852209159)) (node (lf 1450157) (lf 9002839845076273135624) (lf 1450157) (lf 1450157)) (lf 1925351) (lf 3187075)) (node (node (lf 99516339626131) (lf 118757658820620) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 9003074058645175894072) (lf 12953526453) (lf 12953526453)) (lf 15906676909) (lf 864786796906020910)) (node (node (lf 1946361873) (lf 747687708499165220) (lf 1946361873) (lf 1946361873)) (lf 1153027620231151792) (lf 7986913337) (lf 1144019866924613648)) (node (node (lf 1044931881714614408) (lf 891820488761327684) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 135804116164807) (lf 3260711) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p20287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc5954b6b88de146a340c4dd0d012d6e03d8b5a84830e245b5423b84760c4c12042df87160fe416f4c19895a0e7a59cc3691671180e3108602982f02440604b91832a091c5c8440d897e103260ac4bf0b8d2f4e5e984e6982711042074c1188d61022607c6510c8b1a1c3224397870a0e5a0dfc195037d2fb60ca84c117d92f660ca8ba9049a2f62606c0cf0105000e001808297a306545e84c0b82aa1052604c4c117b5301e24a8c058976139a601c539096202225bdc0e10105198e2ee866309cd196e33185dc8a37146c5bd4401972a02021ffc40107fd11d630184750c42196a5f3c07917cd300609e80808d030e2c03c8403076504ee031813a8ccf1a043334bff8186178633f85e089ef086c24c83c309ed2ff60a1808097f7016c09c80e30ab52e262fc826c8ab70b141f7855b17b919ce28486030c4219ca30ec4a717110c36349861d06192fe61b385bf06fd2f6e0ca8bda97ef03840004bf58a7215c21d2c38707492fce15f8bdc97e3056401f808e9653019c5948bdc8f5704fc3d54b299652180a31bc343046d0e861c483a08c17030c2f186368bf3182c2fc4bef86c60b5c18883788bcf19fc2f34bed857e06fa1cfc38900920e7a5ebcbd70109021e0ca808689ef13b427b4beb87da15d25f4c0e302352f9e2698b6697cb120c242802497c70e1c1628bc517ba2f565ea863887ff0ffc2254b75871613445ba4be1898a14225d4c4c5074d0b4e02d83a685a30b44169832c81130ab42ac408789962ea2000c087000202225c4c38917112f7e1b882f297bb065426681be972f06540a082bf172e021a5edc24503792f6631c8bd503792f5e2ee8b298c4218ec5d042318016006c59442278462089c196440d881a180a5eac64d0c012f4e5c0865c97a3091c0de440d8c4218ec1d3440b881610e42064bcf8a7212c42464bcd89622e2a5e5c3891651001602b811b000a02125e4c13d01092f1e16285b4978b13241f783a89787198404285db8c9a176a16fc4dd00de0eca16ec2dd06320b7a5e0c03d0d35046602e8118816f064c05b45b5832a16d25aec195048a06f405fc0bf0cef17f42f1c6770bc519be007800b025517a60ca81bd172a02122dac4c100c606fa09dc19501c604ec15f81bf0ab7046c2ff82bb8cde17a215bc2bb06220ada2abc46f0a2a16d2098c36d16b904be0988017025d11ee2ad847b0aad2efe2c4845d014a0f3c27a8221177b1a2c304c6750c11227e2a4854b113d2eee25a81b49773024c0584bb786d20b5a553caab154d2ab6072812c95572aac2c18aac976b1e440c587f68cc7188433145c78b8e19720d2c193006608740d24bb38126033234dc093016915e62c7858d0b8515d62ba84810af118a61c18bb28c3f1a6c18686290c3d1eb62b285610f592ece3d0817f0f851e5e5d88bb3031e1e5a5d9c7a11763062c0c4882282f705ac0bd4baf82de05ac0594ae995d22b925d6c05b171d2eae590830502112ea616081be974f0d941bc4ba580b600b45c746358baa171e2e38635074d2e8e00c848c974313341d3c387074d0e6e1c4839a973f0e1c03383a8973b0a241964b9b82b6042a5ccc19909b612325cbc1bf172b2c942ea4b93810617ce2f986810bad183e33b860e9723139c0de8b250cb9182e33f860a971f0e1c1d380830c6a19fc2ea4b8d8afa2772323c67d0c8d2e2e1c48043074114fe24685910a7e112a5c4c04d07412e1e29e8552970b0d641b9467b8d1216142e7c5cf0cf50e561c28394970717c45c0c67f0c6916b60c981a48b3316242cc459780d6023a29dc5890b2d02ee2c8853b089502de14c8497006e069a006c0b7001a02ea20ec58b0ac216b21e7c33d09ea16721e4c3c9083a0f3a5bfc44f08e116a61b385b68707062c0c2878a822716342d385a90a7212ac246410d821a003c089438187060c3c1c045cb809a0e722e4c0090b9617225becb230c9d2d161398b4495d32b642c08ae896f70db42dc4b79894e0e6a5bbc49703492d9e1c58b6696eb0fe41d94b7385220cb25b8c28905b116e62c785b88c3719bc30d4b6f8712065c02780248bcb1a042f2466d8cfe19b249bc937126a112a5b6cb690cbd2dae25a804f073d18c6326863096d31a042f94b6787f60eca073c0e706592d96072804b055e043a04cc16f01312d8e1ea83d304b107460cc81d096c303940954b5f860a0d0c13e837896bb163c237851b0b6d2d6e0cc84e103a118be31785df8cee177a5acc34706fd2d4e0b58b528cd319dc3344b578b1a16a2316c6810c591816343860496ab1a143284b5182d62d425a9c34502f52d46230835302f52d3e2a4833b0b352d0e13b8b428d231a443498612969b082412a4b4b88ee15ca5a4c4d70ae52d1e5918682968b0d0c1bc4b3d86722cf25a1c30506f12c7e1808b1e9683066c0ce832c967f082411e4b2b8b122caa59ec58908be15242cd42c986ae0b222f5c6870bd51abe59983728c2b1a1c30a46ad8d5e1ab40124b3b87be0faa59cc289166f08241a4832c966b1624177854906e61664599c6850c492cc61a58b2f820605e2164c28705912cb617e81629657117c2cd4b2989620e82593c5f1164b19fc2fc46278d360dcc2e9c5d30c4d19662e3865908e91a16343868496471a4c3484b2185fe2c7e1a083788bdb0d2411c45d18ba217b20bcc16b02f12c7627883270895) (ReplayFast.packedGroup 6 0x2abc04880cf179d2de661c809f15060edc5bc8b04971f2c540ef8ad5013e2a0c61f8a970052312c61e8aaf07aa2c2406d8b15098e027c5c78a82987b131c01480cf1879315624f81a698a30a2416d4c4b813e2a0c02c81df15a930fe0fa8b01187e2c540ef8ad5098e027c541805903d62b440168c4b037a093455783d5161204645eb4c4b813e2a0c01686010bb6021404081191887310c5844119813e2a0c08c83b700922c12621c09f15060f5406a8aae987f027c0a48a82987b09340418b95037930ee04f80db15052f0604f8a8302722b145f38b0c8f572ffc2ea4597827a2b1208cc09f15060edc61e409f961a165c04f8b0900de00f45e0409f82322c0404f84bf1885027e08c8b011886165c01e87ab161a027c5768c3b00da2b540348aaf1812180431c805302322c040ae83a907da105a61dc597007a2c345e0c11916020574047459782322c040f08ad5013e2bb42cb8ac500c607e458884c103da2b4454b8033042e192c2f88b2517b62abc0de82471875165e54b81191602027c57681ed03f207845688b1115aa125c2608c590be22c946048aaf18aa30e2179c1530b2d04ee1b18b208233027c576813b15aa2f0408c806b00d22b145578c53048a17f42f18c3e8233027c576813b15aa2c345e08119155e017c1228bdb0bfa178c20c8b0d013e2bb40a98c3f1589046604f8aed02762b54586811917820f541eb8bf116122c5455d8067048e06f42ff86010c3618e41d583ed082e04d40a98ac506e20afc179829903e22b4209dc1e502332c442c18b17179a2c1408c8b09076a312a08cc13b15aa01b45888b0d09c20ecc1ea8b6707da2abc5628419026a05640eb8abb15a2038c05b81190bce17c25e9cbd3074d312e09d8ad500da2c445868583162e2f345828c5117822fc455d84e70cbe2da462b8c4a82772c442c18b17179a2c1404f8aed0276014c037806916122abc1da8bc4989b017c626413b9622160c58b8bcd160a314404f8aed02762a5c62e8b09076a019c5bb8b1507ae2f145574c5d813e2bb45e083d5155e316e02f8c4e82772c345f88abb178200f40478153158a04ec1f6841097db0dc41374bc197da2c4425d84bf17812fb65f684cd098e2f065e08b0898b300cc10b85ac98af00e414c81a698ab019c0358b0d02a6027c576808f004e010401e8ad1152e085c2d685f1164a2e045ee82bd025e0fb41d54c5380c60afc0df4c51892a124c5828bcd162d313e04880d316b931360488b5c9897075c5684c49885e1022623c11f01d131165b4865f09cd310e0fc8b109883019c2668bd0987f03646184c3d984a2c1261dc3d716292fb60f28ad497c70d0c1bc831b0479027e04f8be28eef010c1ce409f961a07cc580809f155e017c3bb8abb03ee07a45888ad1016e17c45928bed158a054c20c4bc187a62c523bbcb0d0eee2c240378bf08eef2c340ac803f03ba2b545f881f300d607dc58082dd158a2c443bb87ab876a30f23bbc2bf0f55027e0fb8b110eee2c1461d8777160a07a456881f7162207cc58081dd15aa027c01f8abb016e17c46148c388eef07cc58081f7187e2c4204fc09f03ee2c4204fcc41070a2f0424a8a97006a2c340ac815d02a62aec5808ac501c6077456a82dd032a018c5f685fb0c5a17241ca809f0eed3106034808e987f2f342c18b1697830f5c58a84bb007a07a45688bc1187b0e745824bc1978230ee1da8c3987aa2c225e0c03b092e139c32f8b690b5a08445e04be383ba2b52305c2cb0c162d6a5d4c4cd00ce091c5f1460b838204ba063c2fb06f101860308ba90492182a062c2890561001e0638007018930de0ac810a986b09242844c33812a083a618c05d018d18be24c8091006a086c055862f072930be1b5832c985b12b41d04c2b80c62fb2614cb81174119d62778674893b12741cb4bd5837e2f541d44c27892a2dda5fac4d117e903062f080c08eef0afc3bb4c25894e0e82611c9871312112a610cc1d092a00e432f862d072d302602f8c08983f13040de4c1d892a139a60dcbd517b92fce0308bc497c72efc5d0441582a610525ecc091179f093433bc0c30cee06f25e2cba1099a09145dfc63b0c0606f21d9c4e107652e4602f8b5c8bd301642f44b7789822e425a7c49109cd2c762628bd88ab7019c2ad4693867a2efa343c593163919fe02a8c088cfb01645ed467587122f3a32bc06717c519561c38bc48c9b019c5f9464b83262dda1e7c589079d1076234841c8b3f16242cf41a38326068a0d0c1930341069e0c981a682eb059c0ba4399870a0e62164c2e5059106e60ca81b887530e1c1d441bd832a06f20ddc195037516be2c585ae8b67162c2d945b18b1616c2321c589169d166e2c4859a87570e1c1d5459d8b121672320c6570ca9188632b86428bbb18842ee45cd8c9a173231cc64d0c7118f633a86408c2f19f430b46198d0e18f2216c693085917163498618801319fc004442d8c9610b2004c5c5001117362e68008975301845d44bdd80ce2f725ddc1971775069624d81a48aaf163c2ab4ba180ce2e822e5c3890b952d161b28b448b53163c2d44b7987122de25b3c07916cd03a60b680e88a8716442a1420f8336083a2dbc58f0b6d05de0b5817682fb05ac0be41b5832e06d21cec389073913c62c984f08b4f16342d345a58b1a16921d9c38b076516ae2c685aa9657)) (q (ReplayFast.packedGroup 6 0x13ee27f84fb0919312e2348c4a98d70d6c2d842338466319e3dd8c67105d031e1b180c698d31eec633c1850ea108ce119881a9803062c3a8482d98021a62119c2330f321b7e3a8818b105d1b7617c8378846720a41a186df0dba20ac22b8c6718d62004634883104662d442308833015e02b40bc80eb01f6009441784670a9611c4328864507d60f7c0b1882c98d30c14414882b08ae1b7436f8c6718d620042a6833b0b361a3432088291056115c1a18c69105d31ae1a18301020605940bb8161007a02b4035802503520a2c1584c67905220ac22b834318d609f4417830106f204ec6338367101e193c4198b2318df119c5884c6b9056200463788310a9a31aa637c34308c205e40ad8c6d84fa17041c04c6b900220a4415845706860cec2cd868d0c8220bc1828c698502319e1bc836718cb20cc233847098c70a045fc4c61980a166a62fc1a905613176357859a98ab146412a4c4b8ac216c20b1c123060a022c0b1423386ce0d0c2de837f16a211841198b568b4306a462585a10471312e0d482b2962f0d0c1398b169887152c2c24c3f860a09f41c04c3b860a0e0261cc305168930d60398024981b14045ab4c058d1a3006320847097ef11643214bd5817615625e8c6950d0a190a5e7c379063608e25e4c4590a8e166a5d2c54716552c662c286978b9e1a5a58bc36506fd2c562b385b096230d7c586c5630b612c2619b8457014e2c1607b8174957b18843464a718d1618f41e54a6f8382094a536c36305f60df2032cabd14de019c0328a6c94df2af4538806314dd2af602b805900b62af2580c4a118b12b5602a80d7010117ce0a38c570be60002568c4cd03792b1662c80dd17252aee06d8000893b0f9424e4a9787da0af45ea4a838c260a82305c299034111e624f829d010217cc0d343f1892e3162003c0070a4a2c620edc60f04d905260148bac817f00bc042409f890e11e42ac4007800e076c562809f15062aec04f8a8302922a5c05f86610bb6182a003cb15017e001c58883f115a2125c6024aaf8052015460643f1955e176c33083f0955f076c562809f15062abc55dc05900b62b5455d8b0895db0fec1d94abb89c22d9c5864aaf817e027c5418149152e182e01480db01050fc605f8b15000e2c4425d84e7183a123c1f88b0483b7027c5418057017e2c540038b110976076c5848635017e027c5418149152e11ce02b802917910fd6331808283b7027c5418149152e036c04f8a8300ae02fc0a48a970052020c2ea85e107aa305c55740bf800e2c4405f8ac507ea2b4424b81da87eb027c541800716220eec1208b0487e3013c1d040bf82922a5c0038b11013e2a0c1dc8b09161a30ec58a8b6709c20f5456a8aaf00b2093404880bf1781076e0a48a97013e2a0c61d802900ae300404f8a83000e2c441dd8b0502922a5c01485d716d2069c1cd85cb09622aec14e8b1683130fd41f8844a8293001c588809f150605241dd8b0500920e720a4cb15000e2c4425d809f150611cc56884970292062402c8ad50c16076c57684e70cc2176c5fb460b813e001c2398203013e2a0c0c48055155e024c02c8ad500a6093c06641898292001c588847315a2125c5d28b150976027c5418663010905260038b1108e62b4424b8b15097605243318bce829304d40c48b09013e2a0c02b8059158a2b540a48b0d16020fec3054bcf974a027c54180830312310a239cba5013e2a0c5e88abb18722abc02a8473010a020c0a380d71602079c576447398722abc58a8007162212ec2ea85db179e19b43308aed09ce11cc61a4bd197a22abc61cc18918712f460238ba5187e2f445764c3f813e2a0c02a8b15000e2c4425d824901ae020c2ec85db0c1e19841368c1d09ce0844582849317760abc58b4bd1813e2a0c02a8ba5179e03540414bcf813e2a0c02a800716222c542ea8b2503a62b545e0c24d183d2e9604f8a83005a00bc5688b050e3712d41cf4189813e2a0c02d8b15000e2c4425d818900922c1438cc49517a50dde09c80848313027c5418b15000e2c4425d8189155e2e9406a8bac83132c5404f8a8300b6001c58884bb074e024c04f8a8300b618ec2ee8ba5010602140708149027a050c0c4818b15da2c045628abb00e2039458c83770e321c6c0124ba5813e2a0c016802f15a22c145bcc4b50741001e04f8a8316f22bb407080068233129c1cf400796f22bb458a809f1506001c584805b174a04641db8a97160a00a430e8abb179e175c2ea8b69164a165c56a81d915a2085c0d0829917812f3e30e8abb013e2a0c54b802917f92e9658a800716122de45768ba517522b525d2cb15000e2c24262809f150607645d28ad0979701345e5400787aa001a5e0c1e31601165e2638bd0800f2de45768b15013e2a0c55780071602165c592867d03c62b522cbc00716022f3c04f8a8316f22bb406b8055162a17540418081187e2a5c048859715762f0458484c503c62d7456a4597813e2a0c30e8b05076e165c5844c3f82322c2404f8a830b2f2c345f38596979f027c541802d03de2b42003c09f1506001c017802b160a187455d467d898e19f25c7c29b18a9001e5bc8aed162a092404f8a8301ae01545c785d50bc2001a5c7c09f1506020c0408141028e2c345628abb17ce187458483b716092de658a809f1506312c61f8a9703be2b542638b8f16f2) (q (ReplayFast.packedGroup 6 0x5cc3e5465b806a0c54193823d009601040b7816d16de009c0d78673043619ac462894901ba196c4d286b1848e131c02c826d0bf206f232dc16f02da2dbc0ea81d913c2281c0a384bb0d4e2d3c32d8aba8d4f0c7419183b913fe280c5ad83b309c22d9c1fc82da8cd7086c0b583c3093213dc42a87cb10be19ac1238631072a0e6407b893f115e07641dd89528ce713b4020816f02da2dbc47c88ab093219cc47781d9120612ec6454673848e131c02c8673037900d618a8327047a05b418e816f0d4e1b040cb819f16de1ac4012838b0d9e00d410d86c3121623e447e88ef19220954123890303e222ac1db8700806b0e2c193816b063a241c5298a0b144200d412a89b3048e1c1405386c6806b131401a81d703b2235452080dd076e016c041865b18391b3e18a8327047a1b040b7816d032e1b3a360c6a7062a0c9c11e816d063a05bc3608a1717b609540cc86cf8d9e00925edca170de21b24224816d087e05bc37d8199004a0e2c1ed4a17942e323c4834a17842e086c4c946fb8df6092412289b48df7112421f8437088a247437cc247126d1b260b780cc8d830c54193823d13a21b0447946a7862a0c9c11e86a713a223cc35886c1930208740b6816f0df20f0c4e08389004a11f41d046b191e6274418a8327047a05b40b5816f032e2dbc01289c107861bec36480a10d611a9e18a8327047a05b418e816f0d4e285c1eb82530d82065c5b7802507162f6c47788e511f223f402f8bc5076a0edc48181f111552f6e10d8c9b0de11b0618e8315064e08f435383d704a6285c0b6816f17b6086c36086f1004a0e2464dc6f907862694122892497b723bc47288eb048a086437846c1862a0c9c11e8a1702d6086c3608c9b0df305b40b786f90df6009250bc315064e08f40b6816f142e2f6c0124c9b81461a925edc907032e264c10b83d70d4a034c4994a17862a0c9c11e86a71366241c1c4838b1416288401a84cd00ce285c4c98217094216b42f88b2517b60f5c4994a1793660e2c51084cd0712282c01a8a17148207c446a80dd19330edc5d64a1793660e2c5108067099a0e2450583b5142e18e41d34a1780ce13340b78601181206f4499824301991a9e0b6816f033200941c4838b142e241c5058a21006a1a9c4c981d703b2235452080dd192f0eec64ac4bf17591a9e0b582170d4d285e1c4838b0d86086424d86fb142e23e447e803b0a46240c25f83b5192731143254a1787860e242928a168d870e2c1c4816b1926086c353c6fb0d86028c3534c9382da05ac47c88fd11d612640ea81d703b223d44558903005e0eec02d84bf09ce19842ed8085026a051c08588e69923242c4838491062a0c9c11e88f302da0c740b788ef04aa091c378821911d6065c5b7802511f20e2c47e8067076a2dda378c16d02de1bc43768024991f08644754c8d82de05b45b788f9097606646458025071623f41da81d705a622aa645c16f02da2dbc47c80270082012c45588e70776139c33085db1916051c0ea88f49917021456a805b11ca32261ea88fc8f73063c3dc4c7996a2011459a41c9839207fa2a8c2af18f1153e2a785510919321e24084770ab109e613c81c1176e0804190852104a910ee220843b0811304e2358c1307b53216233882699071d3c3dcc1850f7132061a985a698fb0fcc2254a7188ba29c463f4c7588c231f259ac46116690ade08182b68d230ccc1308c748c0b169c29685aa85470a1c3028691054531e625981b498d31184634425b88d60ebc1ed425784b60c6c12b475186961d421e7c451180a0f3a63ac207044131ce28b8c728fb715bc3ed46978b621a5c621c2ef188531ce1b685b698d3040c59ac35302f1084e2a484f518fe2cd43418689061a185c1094c678a0a06dc1b2825498cb114c3214c01905a2c425abc20704c61a4a5a1c0fb01d30f8c0744b0d868a20ce1b28b42906330145e4482f83820b72415c34716ad206e1a0830106f9203e63986888fb7049416d45bd86ce16f41be479988da16a204cc3bf01311d4608181768dbf162c2b182870c3e16c22f5c2cb00ee2d82119c75110361b7c3cc882f060a20ac2df883308ce08cc3418b231622203c1b1828306f20d14634423384661f6c2f58831067a31e2415c75110361b7c3cc830510550f2e1e5842308e120060e082548bd71d4440d82330fb617ac19b880105fe2c262e0882b85060e02414c4b3095e16aa2f5c8290bd620ba3f7c36504f60dfa3ddc36305f20df22f5c5eb0ca21144632875110360d1c2de836706fa0c1460087988c0b119c58645eb8bd61d442e0881a8bd71d4440d83470bd613cc5ab846118cd17ae30285eb04661f6c640875110360d1c3f78c750b4e118441787bb1056060458487990602200263ac2330fb61d4440d83470c0a32043f783050f3231d4230882f03021eea63ac2330fb632043a8881b068e31d44174c818136029c5a887ba98eb151430a86050ea2206c11987db0fde0b8c182879903021eec0bc80eb055a31d440047ef87020df412f83650fde088263acc750542097c143837f06c6203a63fc4f508ba167a63ec35316ad31ee22e83ce98f32f244154c7784420a8430b860698eb181430a8c7484270c2c109829e8fdf081c3f74165860605922c2c5470b0931d6110830b054131ce32383ea98e307345db423384661d463a8818f105d) (ReplayFast.packedGroup 6 0x1eac3064007941601fc4c9895709ee17545928b810cc6001c5108ba10cb5001e5198b75000e07640f789b3010e27ba331c0590cb707644d944f781ba18340418a3312ea016c5f38a2080ff037458085f70bb601fc510805b076e020a03fc4f7160217dc2ed85f10bc201fc55783d5126501fe06e807f07a60f5452989330cb3024412480c289ef2c042fb85db15762b541db84f687eb241c013804f0086013450b899311aa255c06e83f5146618344ba86591482192c2f88b250cb62aec04083b900b2288457689b28cb705b409a81470cde04b44f782bd07f60b2c5108bdd13651966013860d12ea2f9c510805b17f9183602b8139010113de49984db87aa28821fac5d716d216b4247839a81e7156429c8a568157024406980aa815302a418a8327047a00d407983f504361b0418a8327047a00d407980a909b60fd410d816b118a013427b88ae89b70fd410d816b008600fc26d894909ef037c28344db807e086c1e1866b07860f4c434894d076a148c4a943f5804e22ac021804111f2285c47584db0932192c5b4865f07a623f41da84bf09cd02a607980a907ea0f4c47e43f5815203cc01a802707ae239406b83f509b7148c48140a981e600d40138315064e08f406e84f709b602a41fa83d7125d0fd602d8491077212fc1fa40a980b60e1c06e821b004e02443068659140e013c026898f12a6064c0d285f10bea17dc00485df0bb602a407680808cb303741db84c28c1b12441dc84bf0cc62aba26dc02707a6037410d8a1d0cb2175c2fd860d04da090c32d804d129a0f5c4948c0915aa26a409c814709b607444b682cb13c9196e32d89fe8cb31244224816d087e10dc222816f0c5a2da40d28c2316de27fc317c3c307760e52308c5f70bb62aea29bc54710dd14260b587cb01ee21b227bc52301e5130e1e1862e873314dc32c40f3898600d4013861101e61ac410c849b0b5a17c4336839911b2010c507439984860c9c18e84ed0a1213141cc804316c627fa1ccc327063a2d8c46440f3862a0c9c11e82430cce0c7412c80f3073213b433488ab09ee19945b1866d17c22322334c04101be23aa1ccc8d90082265a079c499004e05ac10c85ad0be217d42fb866d0cd218c4338890b11b20f0c01f87cb01e60e62338c4ed0a1213dc2628c888ccf009c33886671156010c02088f9142e23ac24c826d0b5a1b0e5b4860c8ccf086c136860d0cce2da427b81a50d631ac4027804311691ac64628041130919c648588d90436010c507865b87861d92308c327063a130c12a8259048600d40138611142e196c24d85ad0be217d4336860f04da0c9c18e824301ba242c5b184ed0a12131447e4611864e0c74261825504b2090c01a8315047a05b40b78b6f0c22037448586f516c613b447e84c500b614241d386390ce11846025816f02da2dbc12180270d621b0c36786f5043609b430686110cce176c27b8081129204d409c814712d2278439bc2cb0cdd1bd647c83b719111b3e0b7816d16de020c2ea85d91702183c136821b11f2126464681d912051b0e4858a0f04360f0c0d781c103aa217c43282e913e51ac60b7816d16de016c64486cf043609b4306866709ee0f544ff465b804e112421f8437088a285c475899701ba09b430686110cce176c27b8985009a24f42b58737010115ae0b68135028e04e44c1895f059604aa261c035062a0c9c11e865b142e1b0c3d384c30ad622d406e86f50d6225fa37ac65b0f4e15ac26188b501ba0c54193823d006a1b0c50b80270dea074443181e3130623fc2ec860f17d923fe06e8027089210fc21b844511fe020c02d80571846257c5f3898a91ff03740138449087e10dc22288ff15aa020448d873780b61cda47fc147028224f44c5895f009a2f9c4c283b7130d218e01388b501ba080c4c782cb12be015c431808301020eec09c8985009a24f2431c4bb0922112421f8437088a17642ed860f0cc22154273891b07721cde1ea8c228deb12e427084d5130e263c02d849107720fd22b5c4c30f4e0c54193823d006a196c3618a1702de06942fa860f10aa15ac06688ac8ad7130c18a8327047a00d432d86c3142e06942fa86690c1e215427b816f126e037450b8035009a05bc0668315064e08f40b589170a0f05cc39b44c38f4e0c54193823d006a196c3618a17086e10fc22484450d0e009c47588ab093616b42f88b25098623bc02c8596898713b4475849b004e16b45b4865f0be2179c0c98011002624fc48184d503c6074428388f9070a130c32c853709d61232261c4c3098a243c47e8b7511fd141e47a88eb0326004400983150646013425388e70562123414c85370dea214432c84c30a0e243c2b58862927f12ec27383bb077223e447e88ff009a2bb41d98b5b11ce23a41f682bd00ae04e45f447a7862a0c9c11e80350cb61b0c50b87a70d92239412487d28f4f00d40218315064e08f432d86c3142e05bc3d381a50bea19a430784f710aa24de066892490ab0924069826c8f4f010c0b789850786215412480cd12351b0e50b89971216009c0d285f70bb61b0c021804d11b2256406e8449087e10dc222814315aa020449b805b0d9f0f54512466b82d619aa361c90b141e1b061e187dc81e702344ac80f30f4d19ce1ea89368cb700d418a8327047a05b40b5816f16de012c32d8a0f121625641e1821b0cd7)))) (q (q (ReplayFast.packedGroup 6 0xc74247851f0a5a17340f081d706f6126410b899a8933126437b45cd864e05ac18e82550d921bec36386f1014e1c12247c55102de05b429b80250716001c01a8509002611241938315087e0c74108823703ae17642e689ff134a12fc033848f0a1226941eb8c4f124917661c589af143a133403385d907ae313c49745d987161124193843f063a123a2e6c38b064e0c7428f82550d921bec38083b5135224a45128c090bf221522a8c16f02da14dc012838b000e00d447e850911f214ac03189028a6f001c0098327062a05ac18e8197033208dc28f852d04aa1b2437d86f10d8a1c0c05389128a1312b45c54401880223e2283c449087e10dc22288fd042e308a27bc92f048a26ba277c7810e7e029c3b14401842e26121f2c197008200920fdc327063a05bc06683d904a907260b6816f07862dbc25e40d3860607ea061c083172a165a028c0590802165a01ac0d300260f9401a8903148a23440e4805109de26bc02c85970bfa178c06144ef871629140b6816f03320094026804b140e263c58085f10bc2030e06184c587aa24ba061c0dd00aa1962028c1c901a600d44688013120603741f28a45064e05b418a831d02de0f5412c892f049201445b78237131e085c3af40518026034c01a88d103920f941ea8903125e0244522824900aa254c1c580dd005205b40b784c5135e0664012805103aa030c4f585e3028e176456a44c58122015406e84c716b9072606980350026240c1f280070392291450e84c511a203740148c99140d136e0b6816b00960aa40ad8108897b00a401788f889330dc44fd448f84aa1b241ed4473848e1f4a1facb2703790f9628f8006878700b401488ea872b0edc1ca4399809615421cac3d31439034e003851f01a502a61e982e107760ee405442e191920ed446240d38466004c00380d305c20eec1dc8395039223e21cac38f072a0724507439587aa07244c28925042e0fc43618854871f07244ff42e181a608cc00980071156236445a821707e217d43078855115a0f5446483b5118a0726256839a81a708cc009832702da0c740b78b6f039222ac46c88c5076a23241ea88ad04b2034c124816f02da065c1c5802502d61ce43b681ab014e1d7a0e4c16f02da2dbc0098327063a0eec1dc88f9141e27fc06e84bb07aa0964492809100aa2d744d281d50d4d069649a895912ee19fc0718139136a046c15e81d0821b015402b892d16ce2462085c09d12d103b60338b7680c3024406980608157147447040a987a627fa051c4ef173101fe0b6816b0215004e01a89cd002601fc4e488f30466028c45e83bb07362702051c043007e27044a183b5138a05cc046816b013a258c09b878a813b05b41fd812c80ff004c01389c9006a23cc0038327062a123c25684af0956270411b807f00a2273445e83bb117a26040b5820303fe056c2f5810d12c60a540d385f70bb611ca03fc9d51302270418a816b064600fc4a182b907ca0a743e6886101421dca009c9c9006a27340038c2d138205bc0b68013004a0e2c4e28063876a08ca009c007185a270403f8035139a23cc0cc899f04660ed44e28b6707a60f544b189d312420344031801280ff05b40b78be4806b14ac0034013898e2f62003c315064e08f401a800713a223cc03f89c11392013c02689430086009c00989cd130206942fb85db043a064c45e816b015602a44e2838700b60ee405180830f9203b404e85cc81532d9c05440ab939a22f405583b9138a13840ff40ab930222f40b680a3026a04e40e4812b12c5004e027898113a223cc0d285f70bb617c4592804d1286010c45e80270022004c05582e1138a1354268805b133e276c5ee8bfb010e0af44b189bd02aa19ba170c4a7130227440d285f70bb617c424d8193128602ac4e28523070e2744224843f086e111434389d3091a13b4262839881572f9c054c3d512c62484067860c814718440d2407f800e23cc4e8803509320f0c03f821d1302272402088bd004e028c1ca862b0c662c942ee804b1286010445e816d157604d409c814712c626f4337812d03aa0af41fd899f17ba2712051c327063a0c8c1dd83b7139a27141e98b7517ce0f540f781d916c6274c4ed82e1124226f44cf824d058221d203fc00711e627441e18035062a0c9c11e807f0096028c0d7885e814714244a1407f886e0e3c00388f313a20f0c01a8027062a0c9c11e807f00a202a405182ad10da16ac29b89d4815322f44c083c309320c9c18e8323034a17dc10181fb0c6213541ca83b7138a27245b38b7516c60b6c0e840a38146056c4e440a382d6043203fc16b0f9600fc0b98942800f00d418a8327047a02a448383f51416001c46a8041142e01fc51080ab12660c9c0b5831d0d920f5c12a84bd0ec61f240518868897b0ed40f28a40815700fc4ab816b01a6141a03fc3d3015200d400388d50082264c18a8327047a0fd45058907160217d42ef8027142e294c119831d07aa2d8c499824901560e4442b4007815200d41fa8a0b120e009c06e807f1326012c0038a41097a325c26d44bd815200d41fa8a0b004e241c03f89930096001c52083bb01ba24cc55785d50bb628cc5928661181226cc6038a53097a0f4c5d68a20897b12f425f8a5714420fe41d9400792ae282c06e8007076e288451984d307a60f545b38a53126625d4048824900aa) (ReplayFast.packedGroup 6 0x28bc2ea84db0c1a254a03fc001155e04f4474405f824a058201fc16b0f720e1a01ac16b0c521caa018c0a70e69001e003800b006a282c1198031126601d40348a2111aa0ee46128a40806300fc4d98233006a282c003805300160c9c18a831d064602f4018897500d601e446a8a210772290408c84a70c3a08c4483895714aa00a4067805f132608fc15c80f3053a07d44e88253048a285c428405f8c3a04641938315064607ac0f7823d056a2eea018c0351416001c005805f006223540168b79132500c6003805f006a282c005848f120e022c01880d080bf00d4505805f006a282c0038053091e241c048807f0116235408480c18182175203fc0351416123c483816b0e6a05cc4ab8007001601fa084c00700a6002c040860d026a034603f895680bf123c0688906807f08cc01a8a0b000e014c039807b00da01dc4998a2111aa25d41dc8a4102321874118890712ae295401480cf0272076423c8992806b08cc01a88d507760edc0178a41144200fc4c984a10a62001c00d800b0b3a26cc4c980751266014c193831513a208e406b824500be241c0488c5917fe17c202fc0070016176201fc00700f225d400d800b0b3a26cc03a893300a607ac4e88537048a050415f8ad5172a06e201ac007001601a4037893314420ed45208a3303e20c9c18a816b02de00d448380b103ee08e201ac16d02d600d461b8956806b03440b58034800f0c540b583230212290402f8907000e0fd450583e5049e24cc11983bb11aa00fc02081f312ae264c4f782b102e6034414c873a849f05bc12743e587ea282c02f8007021229040b783e5049f0f540668a21049e12fc1da89b300ce13ba1f2c3f51416017c483810914820c9c0b6831502de08cc1da83bb144223541c583d3004a0f9411f8933033226cc193816b063a294c12e824d0d521b1405086ec87eb0fd446a805f000e07cc4f7810914822f342c18a5487eb0424520816f02da0e241fa8025033226cc260805f000e01642e6893307aa28841dc84ee8b9b05bc0b6838907ea00940cc89b300be241c0848a41064e0c7405e80cf0d5a0ee451083d314a6097412686a889df05bc2e643f582de05b45b781091482010c46a832700be0c5411f8007120e05ac1fa8a21097e0ee402d84ef019e24cc2e6c0cd0486093c1d38bbf13650fd6026895700862354193805f062a05bc0b68b6f047e264c483816b06460f5449980cf073612c452a82b9053a1cec3b080a70ee10726258839a80bf0424520848f1416017c01e88d5077608ca02fc1091482072451083d314a612ec1c5848f141612540b6816b02de02c42ce802507aa08444d981971266264c02f824d00760fd20e4c10914820724119448f80922eba0e4c3b911aa00f45d741098212173446a4109864e072424783150212255c2f582390bbd17ae08c8a0b005e05b40b78197008e07640f78025136627bc1c58059028e17aa084c48f0232282c017832702da0c540b5816f008a176411c819703b206a401289b302120e2c02c81350bd728841db8bd68bb305ac0b780b0891f0464505802f03be07ac0fa89b3132627bc02c848f0be217dc59285db010e295c2ec8957008a2eba2ecc02f028e176404245df82d600322ecc3b714662dd4510448f894205ac0b785ad18ae08444ab8045016107264838007039228841ea83d31266294c04885cd11aa033c02a81df091e26ca0e4c233000e077c4d98067120e173446a81c9076e282c30e81f5094e05bc0b68b6f01b603ce4c98957062a0c8c4f782b1028e02042eb85d516d22c945c7808701e629522e6c327062a05ac0b781f103ee004c11c803d016116760b6816f033201ec0124551894200ec5c985ac87eb0fd42d6453783de27ba261c05901050f960b6816f07c9123e12684c70ced0e1e0b5838702d614da1f8c45f067e1672136c50900de24941da892884d30eec501403387e21b0c1364009802622f400488ad00e600cc029840111aa22ac10d83d7117222f40de88d8806714ac01941bd848e2e242cb4033802600244568073117222f420088ab0066091c1eb88d8806722b403988bd11a2080445680731172014c03a88c9099a06f42fe860f006623542fd8b6907e222d425780711162002c0b58269042206d418182a9115e05cc09b872884d322b403988b900a601d446484cd037a17f4307816b04d20e1e39a80ab830e1d62004c0130012232445e807b1172091418e80bd064e094c2a84033843609b2004c48f117a173412488d9119a0e1c45580910802004c005800903b223445bc83a3118a0b8426180ab11a900260098077116222ac45e8053001622d400488af0066148c101403382da05ac5cd40098066085c0c980e3001217c41f8860b11a2078c46045cd8026123c0e1855188021d22247c8b9002622f426688ab012210040298b5c8803004c20088f301b6034445e80691241100607080df01b222ac03488e4806b05cc39a4013800e00d40098327062a123c020803f046e147c20086c90aa2242c472824901b21d222a8c0df0aa2085c3a3455181be05ac4cb891b127a09240b98738880308cc0038315064e00d42478041046e147c2848013063a096412a83d503ca126406f87470802085c28383b5131d14de641877c893323e448183b511f9123e003852b0aa205bc0b68537004a001c01a8013062a)) (q (ReplayFast.packedGroup 6 0x9640498c34813b0cd45e44063808e08d40da406182da05bc05b405587f215d2024c29d034d009e126825d0fd50006000805500de02740244009811e05740fe400785b62d6a000c0010012001c45e805502d614ac4688baf001a009c023821107a60f5445a864b11b222b42fa824901b2076a02ac001000e02a402a800918320b841194055813a02a403080070a122ebc02a8013017a02e44e28063138102e603680b9135223f42608c4c817b01a41368232817301b425f8233076a126462689a48153018400089cd11a2287404e8baf00aa004c481806d00d226bc49784cd18990276005803d002502060338b1c80ff00ec25085ac80c314ac0034001800e14ac0004055975e1002028c01b174501265d78012800301f4003832702d60c740308001183203cc02483b9077609a44ff8baf0016009c0228047015225244c28a0f07aa096424b892500aa035c124873900fe020402885d70baa26945b485e709c20ecc5ad81a716ce0fb415e80ef023625a203fc1350272042a024c00100c2001c60c80f300fa05ac0b78a07076e28741c580490b3a02e2024ca2f076e28740178327063a002c02280bd072a254c52283d5125e096402a8049010201442ea89af0bce13841d98b5b16ce0fb415e8be912e1012609a8139013a25c2000c001139a01fc4d78049143a030c07084cd0181030e5d78060816f065c02380248093018403f8001135e273402c8049140e00bc05e80830baa2c942cb83d3148901fe0008061139a0124503807f07161674022804712a6263c25080bd0be602dc4f5805712e21cdc0aa8a2e817b035c26240b7800201844e68049140e01fc1c5859d008e263c0b585510422003203fc00702d605bc50e80b700fe263a05bc049140e2ebc022895301c2128402d802f000e020c2f985d70baa27ac3168b69170212740d38a49145e0a5425585590a72293432a897102aa1cda024cc19000d0006030807d000e030c1c58001004e00bc016802b0b3a3064067400181860f4c03080c300020e2c05e859d0092011402389c1016e035c1ea8924817b0184061800101a2001c60c89a503f601644e0892501ae020c4e086fb017903460058bae80030004030807d175e011c0ff40bd8baa176c5928661183e0342000c0c3071601842ce8045000203d406b80bd07aa245a07ac3d501aa248205ec3d30716167402384e100f6125406b8119029212ec32f866118422da42ed80f5010a0f54086400180c2030c1c5859d008e011424a81090002301c1e989588003030c1c5859d00c201140238495021200042eb85d50c5a2da459285e7072e0f4c03d838b0b3a011c24a80f5008a01f4193816b063a02f412c8b5b04060bf416581731302069c07b878c82e71384086807b180e06941f683b2817b02f40a4cc07023100060a180008233112421f8437088a19ca084c00b0cbe19843168b690bb60e5c041800100ae04d407a893b013a254207ac0f50ad502de4c28949092e283c25d84e70cbe19845b485db016e000430689e1026a1cdc4b440f581ea069a05cc0b9046a07fa067c985129212bc11a81b505520802061c061019e030c0848027005e00b4003816b02de02e411a8c2d130904265d785df008e002c224843f086e1114108810916d2192c61180e11929042608485d716f504260b7805b00b201544d4892904a20332061c9c500b6001c0b5816f018604245d740cf819e0182084c4bf02d6011c4c0800d04220462067c16b019e016c25f8109175e003401380470422265c08cc64b17060e9a084c4bf02d604245d7800d004e01240238211130a125c6494109897e016c2e38c06819f05ac5128baf091e0034013804713fe08444c38c0716da192a061c027005a260411a80b88183009c5d6407f846a011c05c4061800e004c200800b00a6033c03080730182046403f88ef0052020c2ed8661185a034203fc01300c201cc0608007019e0464061807100a610042608109097a00a401588f311fa23a403f890b11ce03b45cb849311ea300c48641098982004c0298401010617545928c1f0212091c5d689c4821313042008bad1449030e00980530802273448189af148a00a406140c187ae018203fc90311d223bc48783b90cad0186067801300a61004030807f143a24a447e8091021203045574109877609044ff407f8026014c2008109077212fc0b98077029212fc1dc88e50c6a01fa0b9c3b90026014c0b9802911e623945e288ee82e712fc1dc840117590426003892f1206004c00581090802014c01480830baa178460b4061819e004c0298401000e0f0c08c80830bae2da40308a1d138a141c325898680c310041e18007019e046464a801300fa07fc0e580770802014c1e18007019e046404185d51702175c5b48019139a263c481892f12e22c0456280610caa281c24f8a45149a19d452441198026002c0848a1d07760e3a084c3b9076e30b450340cf802601f403d80cf03fd03ce4e683bb1381033e009807500f601e4029840100fa08041e98241019e274c4e0899f1242273447983bb1879033e06780f3126a24bc48e8c27124903ce03f85d50bb62c9433080d10cfe19f452240d1935e26d460389a4819f090425e80d1019e0eec13489a512d2136c33f89490c02176c30640cf81a212f4481897109ee024406740d1925e0eec49240cf97fe) (q (ReplayFast.packedGroup 6 0x273c194831707b20954339c37906e221ca338c1e903e2273c0eb89b10ccb091c3328a468cdf15cc4dc466d87f619ae0a9812e828b0dc40a287a88cd3164c2c88197071212d42464667896615fc5254665848a0f6449846638b0626da32dc4bf098226aa32bc65713f22f342be89f68caf160c32b46598b0228ea32bcbcd0b02298232ac5091469192e50f8a09076e234a2d6c4950926284a137c5ad0d8609ba2fcc34502ed04fe09f8bde8b4b00bc25f8bc3183909ae03382470b2e17e4135453b899a2e7a1d5cb81075511761a385a4885b117c2388b5516550f0633d838e860f151c22e858907be11945bf864f0ca2191434283e70b3614ec18383c1085916de13e8343018d127e1728372864f0bbc2db423f97ee1534407411d847e0eec1dc8ade80930bf408e4037806e012218ac327000213cc18a823c84270cf410940a9893e02a2151c35f054518d61af86de8b430d242d0427986d209e2319c35b0d2d0a4e0b682928c630cf42cd43e3901a030c41340fd81fa0f8a315c46708ca2122313c4670eb91846235840688730a0c09d42b188720ac211fcae1076e2b8a105c48d041608fa307ca7914e60ed453a460d88ce31aa00ec319061e0aca007c01d001e02d22f9c1970be5182e23085aa8beb0d045d3426984d205e22f9c19b04711206279800087c70f8c24045eb88a2113c3c245df8bbe1d1a2f3c46116a2024c06845e1894a12a415945c785fe170a2dcc6290e56060439a45038e8e0f3c3ad43a187420044246448988fa122428144818516311a153c15d083100f601e85bf0571028605280a10f7900c6018875283730a9c0dc44338b1e0a24617435d8962154a0b2c16509010ae63dc874f030e1cd201ec533007908d61a5816b168208d4196403d88de145401e85c7069616ec2df84410ea22cbc081809b08660f6c1ae852f16b60ae42dc87d90bc21fb22dcc5cd031e1d4c0b287470eb61d54146874885730c0c15c435d86060db45b5835d04b112063ec87ed04c61d3a15bc48101a711dc2a9403d8a6600f42dd85bf0882034c0b5858f056d034e2df803d08821d445d9806900e6034a15bc36d166e05cc0d48b8706060ada1aec32104d9034e0d480d2851b081c2a384f506b900f601e836d051905960b287d304ca1d1a0b2c26104ce1d2201ec46f0a2a16e414680c902ca106420881030ea20ff405a803d0606057a0b2c5bf051a032422081030ea202d401e8164851b16fc1468751088117863a7882516ae20722efcc7b0eb517665ab87d88b9b114c228844f1149171e1b585bb0a2a11bc2dc85c70b7e11063cb84410e55171e144834b02060bdc1364441831a1d3a158c44107b509b615a8539056209b22dec4f5067a29c22dbc35b0c4e312a1eec55d07ba103a2d4c3ad081d167e23d851115e5144e25985548a23144428988888a231524288459d8116048c0af439783560e5a26dc0af020205da12bc0cb04ad0ce619c845b1609047608e84da8b33208c0c187c288eb2ccc5c241bb849a2b4a0cac19508ea06ea125cb2304961094588453f89ba14fa2bbc305161115ae59a8c79021d15460d681fc8a6f007c00c80cc8a27152c45345118a8e221a278c51109e221fa288c2ef05d2222a287c287053d143613881c106d22d32149c59105260cb2125c2870495141e0d5808d040513fe0cb819903f9092e2c5856304950e1e1b5838689ef134c24644f185d621ea277c539190e15ca05bc0b70642033a26dc28f019d1076282841c898b2cf425ecb4718950dee13d836506f512ee25285548167007c00880b287d712ec1f588968977158c2b288a881730d9413d80b8895f158c58c4221892e069a00ac3330441002e00a800b016904160d78104879313d41c883c9157a31ea10ac2150b31128626f8576893f066c0cc825483b716440ed42ad855a03d2170c5391696154a083c34b020e0b8224ec68517910ac615884b30569126630c8645078e109c1f3435d867a08845de859e83a3042444d406d83fa080c03681d084970d7459185c504960c32200c3670801123e1b385bf103506ce2e0837c82130cf40848bbd036511e626e85728893137c2b9444586ce16fc1bd443f86c22132200c5bf05490ab61568b3487eb0824138823882430484638423f89f608fc24643eb8ac222521f2c349020e02bc0bb43c3807a023a1dec4d10ae50ece1b08c4a82e713fc0b94397815e08da1cac46b06d615bc191438f866a166a1c3c56f0b710c8e28a85b8861710942d8424b849616ba170c1af05610b2e2ae8b6a854b145415241318b7604c2082c10505610ae60d481fc854b11bc2db424b8616092c163429d833e0ac2146cbb300161a6a136c553056909a607f810700490976259855284a30d643fb424f85d6205a11fc3bd09e108d61458024808b05e4022817a83f70d5c40b4045808a02d20edc28d065907161a4823903730a9419641b389ea029411041a58a1a14442464173869209d40d98155841208e20a4c50f0a26123209cc44f07d5030613a80c08093127c024411b86d61f6a08cc0591781030e1af80c2821b019c568410b868e16f201cc0390939042619e8c7e80c712bc03140f588c23202079c07b076503be0278bba81a305ec63c80b4819f07045db40c388d22c52060c1c50a262d3205ec5bf0b5102e62e08b58816f0da453740a984aa) (ReplayFast.packedGroup 6 0x1640208201000a163c25c848308ee019426e84d70c3615d415e81bf0c02176c04089050052036c116c041077a020a040ca47143e0104023822d036a09a44988081073e192a134c22d008e0c5c21a819700e2024c1348bb880cb0dc40f58119149e16442c6806483d713a40f543778ac229920f5c19709520ddc0f58399023200142c985910cd212341db852f14590ede18f8325092600bc1db849505b212d4192831f05b2163c39085630e2112d64ee89b9099a1c4417685e914ca091c2908a5c892b124c1db85910b1e15c42b983ed07fa0af44d68c1b0a75124e2978a1887330dc4020839911a512461fe85708753133403385910b1e15c454b8572873314bc47143778b2616441c584f686e301042728201023216442c6858304ba14cc531422f896a16442c68552828b160c46e411982320dc209fc58d0afa0adc4fb4119934604644f3813f13da125402088c3076e133402c8bd2827f0104461811913ce0edc0f589bf134604fc5d489f4827f14844fe41198b2616440cb838b023227b425484f68233268c0028041118604fc4fc84cb07160eec0a284d913ea307432e8b2502320f5449141458b2616440cb848d036208ba09fc5910b1e100c26e8570800b01042c8831f0b1e0c9416b814503d6001446189a313da259c260813f13f20ddc1cc89e3183a0ea44f384dd0af60fe44f443a98982016432e8661164a2e042ed8bdd0752045c05f43998082230c0f589ed06ee01642c98447065610f421a8197071212d429f89e7182a010446181eb13da0ddc2c8858d092227dc1cc81a90a25124626084098926139a1ccc0ef062e1634192839904d90dde1dd83b913c6279c26e8668827f010400288c3134601644b3814503d627b45e386010bb604fc1bb83bb06e10dde2be89f70732251c0158376845f16442c6857d0a2627da09fc14503d600144f689a312ce2f1c2fd862d0082230c117822d13e223dc09f83718482278a15fc4c109cd04fe01484910c5d00160a281eb000a14cc52840658afe154c52540058b0205140f58325063e0b5c02085910b1e0014032847911bd01962c8858f00ca26e426e857b07f226b2032c05900ca1374527897b1856050430085db017e090450a40bf877602fa032c38b0b2616442c78197091a12cc03286590af60fe42c8843d0b1e110c2b9840880cb16442c78a4f0af60fe45184005828a07ac192831f05ae010409f8669000a192c03282bb87720eec500406580820dc4465400580ca16442c780050ae6237a002c2bb000a159a15dc5910b1e15cc4bd4005857e0504002864d1856287a002c5910b1e17fc30082bb0bb6001404283ed005e15ec50a45678b22163c337413f808201940a281eb064a0c7c16b858f097204fc4d888bb12c226ac4dc83b90ace17545c08beb0751159e0a083b915760214478802b045a25041cc8662827f0104032814503d604fc26b8a4f11be25ec51583b91856050430085db157602142c1891100562984116839912b504fe0208065028a07ac192831f05ae138c09f82bf12e611dc2c8858d0b06154c4bc413f897207ac02081bf0bfe180415d85db0c7204fc1f68567143e25bc4658141000a195e1dd82411401159e02083a906e20ee41dec2410c950dc602088d3076a090446342c594620ee4467414580820804274814483db28641db88e2828b065c192831f05ae010410084a901a6164c2c88669091a10f4221838b081e0c9418f82d7028a0dc40f688df14560edc50a41ed8b1e07b416082c512cd0dc645d89ab076e269a0f6c7170ac21c520a2c43d08860e2c2078325063e0b5c2c787110e3a1c842b389f913720afc4bd40d38b22163c1de40418b220c7c2c7832503ae07b41198041028a0b5c1b8847901a60c9418f82d7087a163c22184070ae9034e16f8241064a0c7c16b8657076a278c2c8858d0b1e160c2b980d31425195e192831f05ae16442c6858f13ce160c2b980d314510dc6020823303da0dc432b866d0cd616044f3466b876a19aa336ca2b076a285232cc58314c10dc60eb81ed028a07a432c8325063e0b5c18b8379135a272c4f48a3b06e20b04406466b942a16044f1465983da07a418f806f062e0de421a8bf102f2105615c85990eb107c64fe858114c905160f681d7063e0c940a2868105b219b40f681450d021054020414583d2075c0f68233008207c4120806b062e0c7c192866502a60ff416c837916c219641da89e7138e26ac5158145129d196618b831f06f20c9416c8a15134e278c4e1894b028b0b040a241f1863e0c940f882d90cd6105632c89e883e31054332866903e2272a332ca1b076a28120f8c47709ae286c194831f04aa0c5c1da89ad13d228dc50282470a120e7c32a8379047a24041b8821b10a504fe2c78574808307c409f804105e628c230dc3fd146104fe0f881d71362199450f81e903da27b418f832505ae25cc32682bf0bfe186c4e789ed0b220c5c18f858d06f20dc409f888d052a15242898a4a8ccb07a40f889cf03ae26c40f686710cca26c44f68973057e0c9418f82d7065219d41ec82550ce519d64d889ed12e60afc192831f05ae0ca433b467183e2075c4d881ed13da07a4194831f064a1a0452782d9058219c433a867784a619ce4e789ed062e0c7c33946758ce207c40eb89b103da27b43408a4f05820c9418f82d903d2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c04385fb16d22e3c53186010bb60b044be805700ea009c5164075846207b2013c9bb06520c7c03a893907a6009c52f4081947e020416f81e50b220c7c2c7832505b20b5c2688490865716442c6832a85bf02042c8858d05be0cae252855285bf034c53289fd0afe298a040c9fd01020b4e001899d0b1a0a5414d847b14c502065288a3f01020b7c51684bf0006267424b82d3179a286401d83b5188a069a169ca5113fa160c5314033842e00ca030c01b00c2004a0c0c7b103021e3a154c10318bd08f62b0863280371b9400d823c84bb191c31f41bb86c60972066c2f516e102f655281bb15dd006e00d86e5017a1bac36b8c6f16fa033200dc2a90b6e006a12ec2f518a1006e00d82a8848331bc5be8b7e819b1bac370802188ce2dfa00dc241068a0b4c12e838b00360e340108045085e0332169c30506ca09dc1348240859f0d9413d8378859b0d1406342a586520a92066c0cd07b50afe5a38c7a84bb097437242bb85f62d1212ec25d0a4e149461d823c855f09f413442ab985217c408742a984ba1b92152c003047108f611e86da84831b9412086be84d30d141bc425d8d6e062c3514241830a1a8a05ec0bd047b063c351403d807a0a9205ec46f0a2a02f436d422f980a190a116c2f506f907be1a286dc83d7116c0f3c54b16750346230835301a231d20ecc3511819034628080d0837f17040d8c501105505f610b817482ab14040aa414786a605f20a2c33518b9050e19d86af17ed050614482f506c60b5a09fc57106ed047641685b081b7047406d80e11519047653d80df14cd046618085f4821f086403f40e58686318a06ec4af162102162a3842c80af015c01681410109035e14a8554817f02fc07080d914d102fe55080d514ed020e08e860e810307c452840638afa28a202dc5910b1e137c1668572808329442be8a6280730aec46583b5118d00be31485b90eb100ae296837e805311043cb8758800f15f446e400386520c7c1928041000607640e981d5046600a427080f30cd200ac0178007146100be07984e106520c7c19283bb000e233a015c0f309c20ca418f8325140a001e5b18b6707f2001a014c2330052000c0ec80411196195c50f40298052010400181d911a6075446185910b1a00ac2c1855311b900ae00181d9008200a446981d5118612cc0a240298746000c0ec804100560ef400181d90056016c1d1802f007218ec2ee806300521c6c4824039805e19a425c82d2805f000c0ec802b00b60e8c504802f0072018e00181d303b2273c070822c8073016c2ea8b810072293c26483a6809f0de42bc403980b600141f683a48057000c015866909be00e42c18581045e298201cc003005619a426f81d5027e27e2015c3b9097e016c00181d503a600e401589bf13c627dc02781af0352307401786610bb6020c06e80d711ee1a6c491402b8072000c0158063147202040a089790b0229841fe800481030ee402d85a480c716442c6825c809f16442c68512805700e4509802b026a051c0a0894b16ca25aa015c03914260ee425f805b074e18ec31c85dd0cc2021455d8b4f005623ec506894b055e018a01cc00303aa00e42c189e280730ee425f805b0e3100162c8858f09be15c2001c041000a000c02788bb0482269c1dd80810cb6307432f862d009e000c02088bb0482269c1dd8005010226ac4d68143136e00e44a0804b02b60aa408780e512c2016c33085db027a02fa040c9ad028626dc032857d137101962c8858f010101662be89b680ab16442c78478809f013c32e8b25008200140f38059117e000c0a188dd0afa237c4678055057a0b3c2da88b280ab16442c780551692232c62088da809f010400281e700b216342c78065118e238c2e3804e80cb010402c80030982019446e88cf0b22163c2be88df183a0ed4465808189ba0fe42b840658286001202cc00300ca02041dc8059081902060328b250cba000c0408241140a0eec6038a3707a6286a040c241000a050c03286010bb601640018081017e04d420c40818b1a163c5008a130afa286450a805505f2170a032c059000600140f3806507760ee40a181bf036204644e18a010b2e020208cc38900b2065c0f58c090b2e07bc1e9811883df164c223832b087a10d452d8a270a7e15f452e41eb8b26111c195843d086a271c4eb853f171906fe0df804f138506fe2cb804f140202061e98a10809f03bc0278329062e0202032c0050b221634032800503ce000c12081bf03d619842ed81ef00b200140f38003048206fc32e85971812284449383d9185228020f7c02f01c2130a0f5c5ad057d06fe26080591386050c4eb84090cbe198431685db007202fc4a2813500960aa408780e5027a25920a1c5910b1a019208cc3d71255019615585128007046400281ef0082234c4d881e7139e01640328a1f07a60f545238931098e165c06b86011722176c001406597522fcc0328a46823300140f7804111a626c402c81e7139e0904504864b005e28c41e98a47048e165c2fe86010bc6176c1ea893101ae2b5409a8c3112e601e41fd8aad02862552040c71b185a08f2032c3d7126100160f58371023200142c985910b1e065c0408065071612342598a4b037e100c2b841bf8afe293a032c1eb06e2020433489b10232010450f864b0752293c333806481030e641b881eb1362) (ReplayFast.packedGroup 6 0xcf43ee4007800e009c0328317063e013a003c0270066001c01b8533143e00b4469843d0b1e110c4e78039008204d40a8815d02ae25cc203895501c607844d882fd0ab615d4527404180d2000c4c883c3011e078448280431362085c504806700fe17c4592859707ae291a01cc9cf007224c401688d306520c7c0f089b104a609143a4403981b224c201bc0070066009c01688d307aa24c401b81f301b2273a01bc0270a66001c0198027005a234c1ea893107a6291c194831f0b1e273c038825500a626c401b80510ede1da402a8563149d00de4e784c718b62412016c02d0a66273a016c003132200b4296857901c2290c1b78219093609ba003c0330006015c12f8039000e01f40ff4007800e00cc02b80390082009c02b8037060a15e201bc06f062e10d41e1817b0652097c18b8003046e0164296803680b306043f1405180de0bf41e14007804e015c12f823300f200e40018329063e001c02c852504aa014446f89b9133228ec52e815d00ee019c12381bd10b2063c1354051804e08cc02b803904be01e402c85250066163c02d857500a20ff4162866500d60544021808e80a310f422184070a5a15e41b782a700a1016e031802680a322ec46d805104d50166292805d1356097c194831f04aa11cc5134007804e015c12f823300f200e432d800306520c7c2c7800700b2016c4c4849700ba14942968255144e288c276824710b61bbc2b1855f032901760018989043214b4511405b8aba015c013843d0886016c02e815d00e90176001898d0432017203cc3170a5a0a9203bc43d0886086402e80758a5a105c01b840f00d60f0a02ec6550cc9016e1da802700ae00e402c857d0a4a15e41b7826b14b60174508405993560ed44d3805d00b100e602b825f004e016c0f080710072237c00382328073009c02b825f00e2078402d8039046501c6194831f16c62d6c031c2f90af100e61dc80391456017403140078072017400340578066009c03280711342015c194831f0af208cc1dc89c716c60be45ad4071800606dc0ff82a713950196299802680bb16442c6835c80af078445f40538492247c223843d086a110c12286f880a3000c45b821911ad00de0018051006e2652028c219042e2422020c25f000607fa01dc069176500de10d88ec806714bc013c033145a009c028803b00b626ec26680368077014401d8a51006628b40138a650992078c4dd8037806628b40338041007629440138003133a07e40fa88e303da277c01684a70c3a0e7c4ae8915042e00dc1d585f0806f000c4ce85910b1a00dc0d080d714c5014601d8a51006628b401383ed00a229941f78a3f181625f2028c5910b1e13442b840418076294401380510036009c0198a2d0076294402085930b22163c0298a5f099e07d44ef8057091a1c7c1f685910b1e04fa02bc003133a129c2518a1905562962029c03b14a200cc516802703ea2ea44ef4041807629440198a2d004e010452f80530c76180c0f189bb00ce165c0fa89de80a714ec028c1e31375010601d852314a100ee0198a2d0006267424b84e5004e0ca42c883170b1a163c020805b13760144471803b076a28645e681f30a12298c4ef8a590472086429a8b49057a2f742fd8b69034615242a588708077014447180270082016c4dd8003133a125c0198a2d0752135c52f80ed007501460198051145901060198a2d0082238c028c3b9046501065328233006628b427283b500822862019c01b0b261644019805114a2134c0294041979a0102028c03300a2299427281c9008100ce0198232807707cc4ef4033943228fc0138003133a015c52883bb11c601bc0ae83d314be0f0c48a803b09c226ec0f989df048e037c019403b80de28fc013815d078624540288a650006267401d838503262d9c1ea897d127201745f8895d01c602442e485fb178e07844dd40578006267450c803b147e009c5f3897d00ae238c1ea852b03ea24e452c89df021e17dc2ed813d15a9015e0fc802680a7129c1d0405180ca28fa013c02713fa01440698a650afe0cac531405193fa16342c78a510b0607c41708a62804f01440298a2d01e6009c52881f107f228fa013c05100a628b42708027063e0c9451f8b7516ce0b6a029c01b00a2066404089fd000626742c983290b220c5c192805314a2135424684a5094e128c2f081df14c607b452c89df04720a6c10c885c80a727f4001899d0102238c01683b9092e014c4be80570bae2da416981a680a7014416a81f080a30af44fe8003133a0204471802d063e163c19289bb05b20b5c3408a2d17ba17ec5b48b8f14c628fc16983fd034e2fd424b8a50804f27f4001899d0102238c016831f0b1e0c9401382bd00a2014c4dd82d7025201e45168bdd0bf62da45c78a6317ea0b4c1108a5080a7071c0134051863e0c9416c807705b5009e4fe808111c6164c2c8843d0886009c03d8077145a25f40298a65081e0b0c1f7888f039607b41dc8051094e2942029c5910b1e1122013c02714ca014c02a8a2c80a726ec266802714ca27f4001899d0102238c01685910b1e28fc0298a63171e17c4592810d18a625f403883fd127215ec12684d714bd014e2c6858f05c1009e4dd805313fa000c4ce808111c600b416080870bf62da45c78a63004e01e451680751651009e4fe8003133a0204471802d1376)) (q (ReplayFast.packedGroup 6 0x1d44218842f015a0044091874f0eaa1d6c2a3838f0d1a190408e83af081e15742b783c105d61d3208ec62716fd03ce08e804f023a0d3c01e81ad0eaa1d2c2a582ef06621d241ac85eb0eb62fdc07980590d12097c2ae8617072a155c086874d06360a1c14f819f0a5a08e208ec441007a06b43aa874906b21d2c0c986270eba18cc2b1874d024a06dc59a8b5101d603ec056811d002106de3aa874b0a960bbc23d85c305fa2c0a0d6c03d0e9d047623581ac807b063c1a784410326047441381b701fa1d44056801108822cc4218812308da040c1d7840f18d200f418c830304d906de0c78441023a209c0db804f104906de0c787ff103a063c40f8bf70d1a190434486470a9a11445bf842103630f9c1c88232823b063c40e8451103e1fb40c9836108d604743ff81a7104a2cd45a880eb01f602b40088123035b0ebc2338b7f0a96193c3288b230c8a16c41ee8138823b11ac2338193166203f43a88431015a004409183af023a103a0d3c46700c90696210802c83470d3c15441378292065c2bb813681130d8c09f808906f906862a58586833b02bc008419b86d220020ccc2d10a8212820a4c847108a065c1b78757030a052409b8b0d0f81065e4228821031e1d5a0c9c34f09b5052641088450eae06143e087570326052208ec55d023906562338240832704dc22981810c562124238864f16460a0463782cd102906061b3817d860a0aba0bdc5bf18e50466139811882eb0db401e415584fe15420a8c22504560cb20a4c7f5106e2d5c3f0414782060582080c101015e17e209fc59116e504f613e8110826f21143ab818b0f3d03ce2a480f28257029c54e4055806e0152089c461037d04461b181ee821f2f245a38c6e821b11bc19140b3811a01240458010809b01340e480b3000d038e25284a301ad01360268bcb185a035a059cc1901ad028e63d826108e902666078470810f0f1c12e83e8810309945c2407d86822e7203bc27f035a13ac101405584120c44147823901c6011c008404f8a0216ec63a404388a62f44637401b86a6179a000c001003501060008054806f0004027402b8002010a012c0010081007e000803680230094000c02b014611f40868001003e122c04c82ff0aaa0c14108801100fa01dc579407d88fa122c2aa810d00020dd408789d700fa021c0c580808133043404c402b805602cc086819b032e18dc000410f82d60d3c5a0410d8506028a082c349086503ce177814481e306b41fa40ed8386095a071c275167d036e22985490cf6190a06bc3530c15034e0758174819b127432840c981ee07aa05ec363019902c618b82a481230ba458c408f8b12084a00dc0550035014e00181b880471ee42cc401386060412008c0130d9a06640cd825f00220c3c1a1834f18aa023a008c0110046097c05186d1162e0d940298090811f023c37f40138d9a004c051402b811e1b62009c25f068617cc121819904be00ac29b80130a520dd427f40138a3e004a015c25f0055004e12f80131562091456b40a986da0cb200fc6a1003e028a03cc35100f1007e00f80a90b820d1c23081b1008902461b28273012102a637181850d79028e36c86a1031e1b8a047c6bd03061a8203fc4590a8e0f02003c461028d000600382ff032e00041878007033a0acc23e848b1612154a00ccacb15ba086457f400780321654003800106ca0d8c1b386cd0da201fc36a86e9090a11f424585730aaa158c578407f84c61a8200cc00700020d941b1836706aa006401186cd0dce1b4c37486d50da2081c14383370aee04ac35a82e7011e158c03f8613054203ac0788b350d7901fe2c58b230b8a0c34163842500fd023e1b186d505ce0d9c374858b050e0d54242848b0ae6158c4ec8abf061a04dc54140138a0a02f41248247153d001e00386f30a961bf2003c077000215141b2836306ce1b8c2e080f50026119c36983370a961b2c383871302ce001a009c70f0a961c92003c2070c6900060038013068e000417f83788003004c0cd819d068e0cb421b800109e616ac23e848b0ab1004e23e848b011e1b340098341068a15540088197003e01dc05880a28027066c0ce80130659028e051821d04362b1a051ca8b04322a3a047c00116820d041a2808f065e028c23e80110046122c0cb801f01621a7c35586a5060a2eac34e8555010203c45448ab7042e2ae2051c011003e0e04058869f0d660fc434685d108be1a94355848b032e13fc29484bb0152020405140a995922b6c10b8a9281472bac567829902f9023e0008b41068a004400f80b10032122406d808f060a02661c0852f09fd004e0088019003e05ac05880128123066c0ce83430be6120419640878e16152439340818d66152435540158d161a3c30485d3002a0c241b9407f848e16ca03cc27502a901de03c80770e1901e62a4807880fb1ae42a486ba80f704440af40798a961c8a03bc5470e11014612c805104a5014e0018329054a08dc28e805280eb0a2417b82b480e30f1c21383e880d70cc4193406784c22e12032cbf700c72d545bf405d86ca09dc590405b841202b4064809880b3152417783c08037006c1054057803608d202ac01b0349014e00d80a880a3006c051404f803613ea021c01b0291010600d854e8073006c5cc40378036044a012c01b004900ce25e809c805b116411f40279076) (q (ReplayFast.packedGroup 6 0xd41808b08843b11443e3821b808e1eda069c5d101a6083663d833d09ea083210cc7c7030a1d720cfc7350f622d5c3e24027841602ec022803d06020d043a987dd030a098c10387bd18d2040c3a8883b004e20d404d8bc90d161824247821f107a067c08780c5102103363e387b10f7e119c19e80cd16fd08563ad81850f8907d61a081f484271d740c587a4841b1a0c345830d0c120a1414e82228417065c10680bb031e084c10585cd082a01143a9803d0696040c0bb809b02ca1d5414687468427082c108c18f0eb5083640e80bb0416209401e85d90e9d082e15c8c69008907fe22a844f0f7d02ee03187e8811302ec34c40638112018c0ff4201807a0c1c0a440638e921fc43f983070fea080403183cf0fa505465988435020605ac180834106c60a2416681510189080623384010ff507fe3f6818f0e91022604487f918d21ecc0c2874883eb0bfc141844483e70bac03fc56500fd07c614383370c4a07c430a850e83e316243118625061a1a1410a41ef8a222c0a048c0910b61001e1a984611052001a0f5c39115e907962b08b190765070e172850e836b0afc625412d87222a52019c35b0065039e22b8b3a815305ac1a780a881b7159406d40b5812a02d2058c1c50882100405840c3841a07aa058c18d03161d3c07385b9031602c40898b51001e002c02281370826170409681e31586045c3a640b1808a04dc0c584670eb606d4228818b08ce11c43278b2301861d3432886850c9e2c8c0e183b301621d220bdc413158101f606183b30fd501160e28035888200d40f2803502f611443d2803d0e5606143c5834503de1e8c2308045041a01f4023879483df05ec01e878f08ce0f3a0f6c4ad096211720bdc03503da11b40bd844083db00f40c587470b72189c220875d08a200d402383cf0e9a1d6c5a88c79016a083403e41eb86d22e7202ac00300a90796236817a81630bd405840358882100401a81c58ea6062c3cd40e783161d7205dc4510c8218841e5407d966a16341a2816b06c601f4073856a806b00d4044c79103161d2201ac441038a170404485b9007a00d400d80d108c231d407a8b51012e13f427c80258b1a11ac0e680bb0896009402083ad0561078e2e083470f75022622081c50b82062c2dc875d01ea1514044874d05da12bc63740898b8216e463a84fd16a2034404a8b3501ea05ac1a3808883ab011c40c41c5838a00f43d1878f16ae1caa0e2c18b007a189c28141b5879e1d1a088c2830221051e180814683470c0c0d1407d86c601f2058c2730be9014e5a2820906ca09cc18a834300a5023e177808e802b0ccc00a40a381620712012c34d004a169a033c33300cd012e19a80a2808f119c6004007836a012c0238006839b11ac5ea4055841201520e1c74b18ca1d6a036c2b70a5201b208ec36304590306060820903aa070c08e83f5032a0a4c01b406186c604fa02ac1cd00aa018419640558522073c02a405380a608da0f0c46d070d077e290820082db22142b1887880e7190c420406980e601a410040e782da039a0aac4eb02a907662b782dc825311b428d40a98b1e082405441278252049c00841cb913e22042a3887c839310c4624409d8eaa1d3c04e875a835b082413881ac837f0ec40e584e283570f842a140af815e06ac11d41ad869e0e5a0d3c2b10c210676056806f824601ba0cac0ad0339047e28080d6823b082413a823681e7113c2288834807b018c01e8415005e1cd41a180e505021d7407980dd0eb503ce063874d18de1a543428ba50ea9018e01e841500c600ba06ec5c1187d018e0c280e50f8e0d0c14080c7030a1edc63786990c82119c5bf87be807b0374031875308a200f4220834f01e2044c0ef862701e61d2a06ec0630882062c3ce818b02261e8c3cd81bf034e1e4a031c34f007a20cc06e834f007a03c431381930e9e1d543ae8063013a1d6c2308b3516a231a40ec807901d603ec056874b033e0044198854b0546048c3a6808b05fa09e206ec34f007a03c408f8b4502320aec08982e30b9a03744208819032a213a06ec0dd023a20f206ec0dd100a010c40940dd88ce151c06e80650ff9047e0c7834f007a03c4104816b103e113c642882708e2047c3278825164631a403c850118de035c40684b306d204fc2ac40f188da146c2b4856d006e03c4000411f831e207c227816b08ce019423887ff0c9e2cc4591843518de2ce4406406f823e004201ec03d035a01bc0e481df82260a04072813b0c4e1d743ad872b0eaa1d342a382ed01b907260d6803d01ca189c089874b0ea61144079c22f0eb501be01e834f020203cc5988c6902060c0407e8751086210bc05680110246057c037840f04da0c641408b1e837b152c63785630121058608f80fb02c106b601e818b035a06f43ce81bf8502039409d87a5032a1e520dec3e502060c0407e8751037302b42ce8010835b062c01e80f3035a044c3d141b796fe1e720d6c18b0f361e4c3ce81a788a2190c346864103162dfc23384010f4903ce01e8113007a060401e85cd01e6213c23384710c9e2c8c637881905020b32079c0f3107a200c0d3883481e71734079811d9016210c2a5864300ca1a242108647036103ce01e80f3100a010c14082cd102503ce233803d034e2dfc140864f059a2c8c63787fc807b110401e85eb032603cc6348b3101fa) (ReplayFast.packedGroup 6 0x842298005010a210c14082cd008d01f6591807c810b00842ca820080e7019c0398595004200f40a4834f08ca114c002881d103e0f7c04784710ffe193c3288103164619141f180750a8a06c2039c7b90e79019e039808500ce0854039808500ce0e0c01080dd010a01cc3dc80678316019c3d180670042209414082cd0b9a0752033c18b16a2026c03380f3017217040228c75026e13cc0e2879101120eca033cb3501d600846348113007a019a042c073010a1d0c0398085010e17040328729187e0082043c0730e7a02163ad858b0e9e044c05c85c1001e00840038065008a03d439787310e5a04dc2a2841306c20cdc10381e5159a28f41d982970c3d01ce002884f00e600143e3407380e6011409b407380e6062c00287a5166a03ac63480051086021c4054073800a1d7202cc347018d01560028120807f0d3c0b5805b0a3209d41048369027e02140e78055006e08e2013c273059900162c7840100b2003c1a4802706da082401f803d000a0cb2013c05900e61004013841518d21734232812b08e21944342809d031e2094183881e814f05ac1a780050151016602c84010ffe02860c7874a80b3016420082b880b301642008441004200f40cb835308c205e407580a1031e021c3aa40a180b20d4c230817901d61004220881f004200f40438196808b011401e802080b31004050803d014e065c14a833b0162063c229805901761574086874c816300f40cb846508a6072c630400586da145c042800516d5029e10884011049028601080d28133119423387ae810b09d45a6406f80de2d0c008402d80e61e4a002c0050059000e081800280e70a540534027852a009a032c1350161010e1a780c0805b0c840cc4021805a1f7c0218401005a003c3ea80850fca2fdc346864100421f9a016c00f010a010c0328345005a20142e680730d062c8c024881301860a0c5fc4065826600b6119800f010a11ec021802d068a02842a580650b7e2fe458784110a4e1e62032c54b013203ac2fc809b00ca108c233884f0b7a20f2032c44f08e2019432881151075026604c8049022d0286404833d17921a343208b7f08ce10044054099834a0192043c44f08ca0262042c577008500c62e781a0805b00b4018818500861f1420080cc805b00c400787350e961d6c07b802d08420212018c23300861704006808700620614050812d0f7900c600780310e95021e2e081ed073500c639a80310ea603dc04341298e9606143da41218186204a023c0471025045e4278841037a2062047c46500c9010e04780430fb104561c88498811f010c08a8825103a023c119411580860ae4079cb51166a20740a3881e80cf019c40e408f98f61a2c31e868d0c8213d4079881e80cf114403387ff1042026440f406788ca2082025c3950b85010e090812b00ce003c0c7874b05de059c3ad85df00961a0c344868f0e922c8c2e286170ba6010c047874d01b615742b7860d022d023e2a4833306ae0a1c09c81c3011e085c21585bc8087063c08a81250e9a010c16481170aba04a20b3c18f02560ae459a8b510eaa051e075809b010e08ca097c125165903ce228839116fe108c1e2408788a20e44038865108e2108c210808680e31864322807080cf003c15c812f028e065c033800f02ce119407983cf08e2210432883df0a9619140d8416788ca0f3c4044067831e03cc15c800f166a03ac3a5875503ce0bbc32486450ba619e40338c4305961d220a3c803106a20dc0798147107602ec02c88110aba04361b5810c828f119459a80eb013302640f3413986ae127a097c18f032e18ac00781170e9608f43aa40db85fa20ba05dc2e901b5003e007844f01761e740c587548177003c2268b3103fd003e00780bb088104ae40e818f0ea504860c787468177003c14a80bb004e0ae42328c69024102ee0ba80bb18d2003c08b8467024311c43288685013a063c41287d90242207a08bc827031e1d7205dc00f0571018e0318745030e1dfa031c185031e1f42007c063052a003a031c063052a017401383ed022d018e24780bb052a0174031802702561cd43ae83b30d2a1a145d28132825704bc19e81850f8e0ecc34a8685179204ca05dc48f017631a442780470092206205dc12f06020d0414a8215021602ec2e0802714da00341f68575027206143ae87530ac204aa09cc21d0f7904ce3aa81850f7d04be3d881850e8d048619e8830823b19ec31841178092041e00580f98822051a024c2830599003e02e80a680070d2c181800f00060312007c30306960a24024800f0242041c00840bb869a0c0405d40c398de210a05dc5c106f5003e0b780c280171d44007800b0265029e01380bb01a6029c3d2836118961a643208465036d034e2008440814f1104053843907da15d4097818b04261d342b0811702f5029e0fa8440806b0d0408e4027826e082c0138035091e0c042288341017600f410f80f9042a08642c48361033e059c0c2833f0e8e177c10380a701a61a3207cc21f007a00d424784510176088407c804708721f5a07cc0bb006a123c01e821f04420d842c587510136040c0b88301026a11441a0836f040e088c63d8b5709ea0834344868b0eaa0644215842902d2191c31e85470bde0f3409c85e5072603e2111c035091e00f41108451008e10e440c4221909e1d745ab87e6843f)))) (q (q (ReplayFast.packedGroup 6 0x660028003026e001c000847b0a22012c278802d14fe2bf41dd8af70a5a14cc07780190036010c3b3401b800a000c09b8001000e012c278851108f600b453f8afd07762bdc00d85cb02bd006e002851108f604941fd84f115f200b453f83b915f9001e001813702d611841a98b35000e056c0a6801b01ea31d4643809f0956007a00dcb35000e055c0ad8001003614cc05f8044800f000c09b8001000e03d463a84ab013e2d44230816b004b034400d80970049001e59a806b0296056407d8c790002001c5a883530b1a05ac045801100360254023853300a9011e5a88c79166a03ec035808b0022025404b8001003616ec0a58159009a001c1a984610b1a000c09b816b00de011c03883ff0a66001402287e304ce2ba2038c35308c2102c2778604808f000c09b816b008e0ffc06d82dd02ca077456c404788160b4402381fc80df001444e889903d6226a035c001000e14cc101406981c603d41a98461000604dc0b58c87013e007e00f843b039900b6002889910d6220c3c188a3112207ec0164067800a219c44e889911420f2444d4065800a11ec0f7405b8ab20f8429c8c1080ab001427880b703fa05941688ae8809300143ba82ef0ef900ce002889905de220a000c0010066000c09b8305187e09f40b18161032a0102000c003026e00cc080817d060a30fc13e8319000201bc05680418a5a2f8a000c005000200cc0be8367027a13bc13e8c3f060a04040018137073a0fe404585770a220114292852f008201a412d40418a5e0f441198083006f038406c8a6a800300cc02a847b0002000c09b804901f605f4182827d063206ac0b1819516a62f8c218842f006e0eb42024001800200cc02a847b000604dc2358281020205f4182831900de06ac05685f916a62f8c0a784310b5200da000c003026e00cc02a847b02fa0c140458077063206ac000804109d206fa02ac113006501260c9834f02f205dc0ce81c8808f149c0d3403b800a1dd401d878880872b9c0708a80807f2b942c18ad88067001402380490b8600cc1048003026e016c13a803f0a3213c4288847b160606b4076806f0632010c12a404980660d3c00180f1026d011e0198003026e016c08f82750a0201e428c80af096603b42ac853d00dd00ce01980450016009a019c005004e011459a8b51013603ac3fb800500a208cc1988839107e0e44177845700e21894040400b800a0944005402b800a167a005c8070fee011c42540038056000c005834b1065000e019802b001600840018048806731a4015402d84ce00b2015c05100162c34015402d86760dcc0328144805701542a4800500aa009c01584f1005a00cc002833b03f6015c1338015028a0dcc4498065883e07c2019c02b00aa165400583ed014e170c2ba803308f62c6a015c045004e0154015805705de0054031c0051071005613384f5014a005463d4057800a1f8a015c00b06d205ac1a78209027e14340e082fd02aa00aa02ac055004e0014234823d107d0156002884d000a212c098800b800a002c3fb402d800a1df40318786801700b4005805500a20fb40838281163e0c640d1405580aa01260298065004d002e0248005005a0154028834b02060a2403a883f000a15140168051001610fc22c8057071e1a0c5918c4b1099015e0d1806a8017002c029c005107d002e01683ed00a6019c028805700ca002c07c802680ab001402a406780a6019a035c00510ce1df413182070a8e0742033c02d02d601441a5810308660bdc0628751035e02d2029c02d00ae014c0328181004d01960028817049e01fa031c00503e61de202bc005005a01560288c691095014e1a7816b00a2040c3a8810505ee08a40624051800a201a027c2e9049500ee5fb8786805b001401d802d04a21fdc3ac804784ca0bbc0a1883e8077009c0028295005a00ec2ca85110fee1d643f18263040e042441c403b800a16541f680e50502144423d82cd0aea00cc578875901b2037c0708ab3153200ec5424033800a0faa016c03d000a212c019804504ca01ac002884d009e16ec3f1883901ea31d4052854509e61a443038647000a2cd4016883e808b00143ac403d800a1fda019c0270aee0082016c0eb01cd009e002882280430014425400f909a0016002800f031a063c3954005801e063c010803d0eae00143ae8755004e00cc3ad4027801e063c010836f082a1d54002875d007a1d5c2328c69047a0282007c027008a003a013c02d00420d0c14080c7001e0614013833f000a1d743a6810f0ea9009e0078027008b05c42dc4027801e009c0108171082a0854094830118d9009e0108027187200b600781710571009e0078027004205c406e8214804f008400781850ed605c40028063007a1d5c1d986950c8a03243bd400f804e16e40138067005a011c0328595008a052402a827b000a1e4c09d84130f5a15d451d800f068a0b3c13d836502d608241f2805302e6076c05180ad00a2032c02b402d80ce009c032802d00ab0014022809908a608ba023c441004f019c0398027000a1f1c010834308a60a04063821a804f0084039834300ce011c1678119004e0b8c010803d0b2a05242328453000a11c432786510ca62c8c34285cf00aa2fdc183816d0b09011e03980670042165401e814908ca114c0028047107a20d404784711006193c0a8807c808f) (ReplayFast.packedGroup 5 0xc400b85770015005e018800b0056005c055801e806301145d880310b820082018c031004100ce052806280630114018813500660d1c3f7817f00ae0064028801d00c600f41038263014a0cdc63a80f5166a0a1c17384f30a8a03ac63b4031808a05fc0184033822600ba018c019055a2c22016c02d0046007a016c01f00620004018802d0136019a018c797003d00b63a88006805731a4003402784ee00f2012c4871866018200dc693061206d2001c02700060bac00e4003804a000c3cb800a8007009c0018049000e060c177801a80070b8c20a82890006040c1a58c69026e0314136812505ba075c0af402585e22ec400f4005800a1e8200fc0050ef900760028816803700143e74017800a1d02005c0050e65002600287888003006c13e830516be16dc61f8c3906320c6c00081a90b42007403685ec800330fc182827d0082000413e8b5f06ce30e41aa8c3f060a31b400580250a0e005c00f831f063a0c645d98009005600b401f80d9154d00b601680d915cd00b65558aa880572ecc0ac82f301d2004404b8463031211ac63e8525182500260028511006e0022012c52f187d005e18280170116048c03d401f860a31b423d400b800a05243e180050016201a00dc0230003000400183030346040c09b828b0ea2064c0dc4019800a1f0a005c84d000a1314425400994fa035455140078002000c09b80070016006400481f9000a11ec288806503ee13c40248af3024a059406f80b3016e024c54d4019800604dc59a8159029601a4071852900b6035a005c0070016002400284e508f6144454380190eea012401d878700621a2200cc0e10a6200aa005c0070002000c09b816b08c22d44071800901ea027c01240098a5e001e002800900320574003847b0a22002c5874019800a002c0048007000211ec28882e305fa2a1c589802d00320112005c001000e00241718003026e011400285110b8611b4005851b0aba006c3f1884b002a20e200dc00510ce227445084590239002e005800510ce228444d8b5710ed0026002801b0012001c0008003026e11ec2888065162613c40198125011a007c58783f916160ed41ce8b06803f001403284f105ba036c0ee81650055006e0048007000a144423d806516262a1c024803300330ee406a8b0b07aa2ad2004c005000e000c09b85c308f61444004839509e22bea004c007000604dc00c80010eee00140a9851108f6170c236801b011a022c00f84f1005a2bf457b83b50a662be400483f90a362d6a00fc11b03c20764148851d0a1612dc01c401b800a144423d846d03d2075c0ec84f1005a2bf457b8add076a059457c83f90a35)) (q (ReplayFast.packedGroup 4 0xc14419805d00420e04134831300a216fc00c8b3d001e0044341805f03362c8c20e8148804b00c41218016803f005400f803104be015c131803d0047017418283810b7e004200fc0150062097c17d80c70702015c188831304c600f40e080cf0336054c0ef4015803e00060008002800f001c20a401180a2007400780230062015c19b80110029008e02085c2802b005434180510836190c004401580a2007400785630076152c029401186be158c591830b0055002e01d841b084a166c01586828007015c001830100160042001c00b005a0084031805700060052008c02100c62d5c01f400b8082002c1a6858d051200a4017836302760bd4085816b166a2d4463c832d004e03fc1138095048600441078025038e11fc0a080bd024e15c2005c595001231a420a830106c6002a009c04518d20d342c680fd004610540208289024a04ec01a81bb028207740e3801303a604bc00882b307ee0fcc0b783bf0b46112a020c5950011008e1808022807f009c2fa803c80770d7c048403980ae00c4017403780320ce4029403180020112015c56306be162c174828716461714027830d0b5e0b1c01e8027040a319a005c3470365002601880050012002c1818305003f001c011400b80420024584800a802f015c131803c801700ac01140098012) (q (ReplayFast.packedGroup 3 0x445484007802e00540f180070042006c09b400180020054141834517f20024028800f0042002c00e4001802a000417f8345002609f40d483810a5a008a009c05d003e2ed2004c283068a17042ca837f06c60022003c015008a009c01282cd003200c4003802100ae014422f80330c861a342e88036800f004c003828300b20052013c2830029009609d8014803b044400e4015808a0054014402384fa2f3a005c5630a920cec005401f80ae098c103811100121a4c03140178062005c00f801504be008a00fc01f002a00c412f82fb002e20cc1c081c106262fbc0cd814b03bd007e0128015003e097c01e83650172) (ReplayFast.packedGroup 1 0x45002a10040008019007200cc0bf8005001e005401880170506000c0068063000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20287 : (runProg 6 (evenMask 217) (s20287,get4 s20287 0) p20287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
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
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h44 h60 h64 h72 h79 h80 h84 h103 h104 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5237 u15 15) u79 79) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1040 84),Z6536,(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z2232,Z3505⟩,⟨⟨(R Z162 u20 20),Z5606,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u120 Z1242 120),(R Z6866 u44 44),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨Z496,(R Z6076 u44 44),Z496,Z496⟩,⟨Z1451,Z7725,Z1451,Z1451⟩,(R u120 Z2775 120),(R Z4384 u100 100)⟩,⟨⟨(R u16 Z790 16),Z6354,(R u16 Z790 16),(R u16 Z790 16)⟩,(R Z1657 u80 80),(R u60 Z3061 60),(R (R (R Z4859 u72 72) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5262 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z6582,Z1119,Z1119⟩,(R u45 Z2302 45),Z3613⟩,⟨⟨Z261,(R Z5745 u112 112),Z261,Z261⟩,⟨Z1330,(R Z7111 u44 44),Z1330,Z1330⟩,(R u49 Z2532 49),(R (R (R Z3982 u15 15) u72 72) u79 79)⟩,⟨⟨Z546,Z6122,Z546,Z546⟩,(R u93 Z1493 93),(R u120 Z2871 120),(R Z4588 u100 100)⟩,⟨⟨(R Z904 u20 20),Z6404,(R Z904 u20 20),(R Z904 u20 20)⟩,(R (R Z1762 u100 100) u106 106),Z3195,(R (R (R Z4932 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5296 u15 15) u79 79) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,Z6654,Z1147,Z1147⟩,(R u109 Z2322 109),Z3675⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z5986,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1369,(R Z7381 u44 44),Z1369,Z1369⟩,(R u49 Z2579 49),Z4130⟩,⟨⟨Z573,Z6184,Z573,Z573⟩,(R u93 Z1527 93),(R u113 Z2934 113),(R (R Z4763 u72 72) u112 112)⟩,⟨⟨(R u84 Z967 84),Z6454,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1930,(R u120 Z3305 120),(R (R Z5067 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5436 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,Z6704,Z1203,Z1203⟩,(R u109 Z2365 109),Z3799⟩,⟨⟨(R u16 Z370 16),(R Z6026 u64 64),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1412,Z7646,Z1412,Z1412⟩,(R u113 Z2617 113),(R (R (R Z4228 u15 15) u79 79) u106 106)⟩,⟨⟨(R Z614 u80 80),Z6244,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u29 Z1568 29),(R u60 Z3005 60),(R Z4800 u72 72)⟩,⟨⟨(R u84 Z1023 84),Z6494,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u109 Z2121 109),Z3382,(R (R Z5216 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5245 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z6548,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2238,Z3531⟩,⟨⟨(R Z167 u20 20),(R Z5645 u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1281 93),Z6914,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2517 113),Z3876⟩,⟨⟨Z506,Z6084,Z506,Z506⟩,⟨(R u29 Z1474 29),Z7789,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2810 u39 39) u56 56),(R Z4442 u106 106)⟩,⟨⟨(R u16 Z794 16),Z6368,(R u16 Z794 16),(R u16 Z794 16)⟩,(R u113 (R u65 Z1695 65) 113),(R u45 (R u29 Z3115 29) 45),(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5268 u15 15) u79 79) u100 100) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z6592,Z1127,Z1127⟩,(R u45 Z2308 45),Z3620⟩,⟨⟨Z268,(R Z5856 u112 112),Z268,Z268⟩,⟨Z1347,Z7125,Z1347,Z1347⟩,(R u113 Z2552 113),(R Z3994 u72 72)⟩,⟨⟨Z558,Z6134,Z558,Z558⟩,(R u93 Z1497 93),(R u120 Z2877 120),(R Z4733 u72 72)⟩,⟨⟨(R u84 Z920 84),Z6414,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1789,Z3208,Z4991⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5302 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1158,Z6662,Z1158,Z1158⟩,(R u109 Z2326 109),Z3715⟩,⟨⟨(R u103 Z342 103),Z5994,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,Z7517,Z1383,Z1383⟩,(R u49 Z2589 49),(R Z4156 u102 102)⟩,⟨⟨(R u16 Z582 16),Z6194,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u93 Z1531 93),(R u60 Z2959 60),(R (R (R Z4770 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z971 84),(R Z6466 u44 44),(R u84 Z971 84),(R u84 Z971 84)⟩,(R Z1947 u40 40),Z3319,(R Z5092 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5464 u100 100) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1222 u20 20),(R Z6741 u44 44),(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u45 Z2394 45),Z3813⟩,⟨⟨Z455,Z6038,Z455,Z455⟩,⟨(R u60 Z1417 60),(R Z7671 u44 44),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u120 (R u84 Z2661 84) 120),(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6254,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1590 93),Z3037,(R Z4814 u72 72)⟩,⟨⟨(R u84 Z1027 84),(R Z6508 u44 44),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R Z2158 u44 44),Z3427,(R (R Z5222 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5249 u15 15) u79 79) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z6556,Z1095,Z1095⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3550⟩,⟨⟨(R u1 Z195 1),(R (R Z5667 u100 100) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z6981 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2523 49),Z3880⟩,⟨⟨(R Z510 u106 106),Z6096,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1485 93),Z7835,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u120 (R u103 Z2819 103) 120),(R Z4476 u100 100)⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z6380,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,Z1723,(R u109 (R u93 Z3150 93) 109),(R (R Z4923 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R Z6632 u44 44),Z1135,Z1135⟩,(R u109 Z2314 109),Z3639⟩,⟨⟨(R Z294 u72 72),Z5966,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1354,(R Z7169 u64 64),Z1354,Z1354⟩,(R u113 Z2556 113),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨(R Z563 u79 79),Z6148,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u29 Z1501 29),(R u120 (R u104 Z2885 104) 120),(R Z4738 u72 72)⟩,⟨⟨(R u84 Z924 84),Z6428,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1811,(R Z3234 u64 64),(R (R Z5058 u15 15) u79 79)⟩⟩,⟨⟨⟨Z87,Z5418,Z87,Z87⟩,⟨Z1193,(R Z6672 u64 64),Z1193,Z1193⟩,(R u45 Z2331 45),Z3759⟩,⟨⟨(R u16 Z355 16),Z6006,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1401,Z7559,Z1401,Z1401⟩,(R u113 Z2603 113),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z599,(R Z6206 u44 44),Z599,Z599⟩,(R u93 Z1535 93),Z2990,(R (R (R (R Z4774 u15 15) u72 72) u79 79) u100 100)⟩,⟨⟨Z988,Z6474,Z988,Z988⟩,(R u104 (R u103 Z2007 103) 104),Z3337,Z5147⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5492 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1228 84),Z6809,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3824⟩,⟨⟨Z471,Z6052,Z471,Z471⟩,⟨(R u60 Z1432 60),Z7685,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2731,Z4316⟩,⟨⟨Z671,Z6270,Z671,Z671⟩,(R u16 Z1623 16),(R Z3046 u124 124),(R (R Z4829 u72 72) u102 102)⟩,⟨⟨(R u84 Z1031 84),Z6516,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2217,Z3488,(R (R (R Z5226 u15 15) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5256 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z6568 u64 64),Z1108,Z1108⟩,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3572⟩,⟨⟨Z244,(R (R Z5712 u100 100) u112 112),Z244,Z244⟩,⟨Z1321,Z7034,Z1321,Z1321⟩,(R u49 Z2528 49),Z3885⟩,⟨⟨(R Z534 u15 15),Z6106,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1489 93),(R Z7848 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 (R u103 Z2823 103) 120),(R Z4534 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6396,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1737,(R Z3180 u64 64),(R (R (R Z4927 u15 15) u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5280 u15 15) u79 79) u102 102) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,(R Z6644 u44 44),Z1143,Z1143⟩,(R u109 Z2318 109),Z3649⟩,⟨⟨(R Z298 u102 102),Z5978,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1358,Z7235,Z1358,Z1358⟩,Z2575,Z4070⟩,⟨⟨Z567,(R Z6168 u64 64),Z567,Z567⟩,(R u29 Z1506 29),(R u113 Z2921 113),(R Z4754 u72 72)⟩,⟨⟨(R Z957 u20 20),Z6444,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1828,Z3263,(R (R Z5062 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5426 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R Z6688 u64 64),Z1198,Z1198⟩,(R u45 Z2335 45),Z3765⟩,⟨⟨(R u16 Z361 16),Z6014,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1408,(R Z7636 u44 44),Z1408,Z1408⟩,(R u113 Z2613 113),(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z606,Z6218,Z606,Z606⟩,(R u29 Z1555 29),(R (R Z2996 u106 106) u124 124),(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112)⟩,⟨⟨(R u84 Z1019 84),Z6485,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u103 Z2022 103),Z3353,(R (R Z5211 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5589 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z6823,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,(R u113 Z2507 113),Z3859⟩,⟨⟨Z480,Z6062,Z480,Z480⟩,⟨(R u84 Z1444 84),Z7702,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u120 Z2762 120),(R Z4334 u102 102)⟩,⟨⟨(R Z720 u80 80),Z6284,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1653 u80 80),(R Z3050 u124 124),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R u84 Z1035 84),Z6528,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2223,Z3498,(R (R Z5233 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5238 u15 15) u79 79) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1041 84),(R Z6542 u44 44),(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z2235,Z3506⟩,⟨⟨(R Z164 u20 20),(R (R Z5612 u100 100) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z6876,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,(R u113 Z2513 113),Z3873⟩,⟨⟨Z497,Z6078,Z497,Z497⟩,⟨(R u84 Z1453 84),(R Z7731 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R Z2785 u102 102),(R Z4386 u102 102)⟩,⟨⟨(R u16 Z791 16),Z6358,(R u16 Z791 16),(R u16 Z791 16)⟩,(R Z1658 u80 80),(R u60 Z3067 60),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5263 u15 15) u79 79) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,Z6584,Z1120,Z1120⟩,(R u45 Z2303 45),Z3614⟩,⟨⟨Z262,(R (R Z5781 u100 100) u112 112),Z262,Z262⟩,⟨Z1332,Z7115,Z1332,Z1332⟩,(R u113 Z2549 113),(R (R (R Z3984 u15 15) u72 72) u79 79)⟩,⟨⟨Z547,Z6128,Z547,Z547⟩,(R u93 Z1494 93),(R u120 (R u104 Z2872 104) 120),(R Z4666 u106 106)⟩,⟨⟨(R Z905 u20 20),Z6408,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1765,Z3196,(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z6656,Z1148,Z1148⟩,(R u109 Z2323 109),Z3677⟩,⟨⟨(R Z323 u39 39),Z5988,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1370,(R (R Z7382 u44 44) u64 64),Z1370,Z1370⟩,(R u49 Z2586 49),Z4132⟩,⟨⟨(R u16 Z576 16),Z6186,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u93 Z1528 93),Z2942,(R Z4766 u72 72)⟩,⟨⟨(R u84 Z968 84),Z6456,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1943,(R (R Z3313 u112 112) u124 124),(R (R (R Z5068 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5442,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1204,(R Z6708 u64 64),Z1204,Z1204⟩,(R (R (R Z2381 u102 102) u106 106) u112 112),Z3800⟩,⟨⟨(R u1 Z408 1),(R Z6028 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z7654,Z1413,Z1413⟩,Z2626,(R (R (R Z4234 u15 15) u79 79) u112 112)⟩,⟨⟨(R Z616 u80 80),Z6246,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1580 93),(R u60 Z3006 60),(R (R Z4803 u72 72) u100 100)⟩,⟨⟨(R u84 Z1024 84),Z6496,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u109 Z2122 109),Z3385,(R (R (R Z5217 u15 15) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5246 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z6550,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2239,Z3545⟩,⟨⟨(R u84 Z175 84),(R Z5658 u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1286 93),Z6956,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2519 113),Z3877⟩,⟨⟨(R Z507 u106 106),Z6086,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1477 29),(R Z7795 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 Z2815 120),(R Z4450 u112 112)⟩,⟨⟨(R u16 Z795 16),(R Z6374 u44 44),(R u16 Z795 16),(R u16 Z795 16)⟩,(R u113 (R u65 Z1701 65) 113),(R u45 (R u29 Z3121 29) 45),(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5270 u15 15) u79 79) u100 100) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,Z6596,Z1132,Z1132⟩,(R u45 Z2310 45),Z3632⟩,⟨⟨Z270,Z5954,Z270,Z270⟩,⟨Z1348,(R Z7152 u44 44),Z1348,Z1348⟩,(R u113 Z2553 113),(R Z3998 u72 72)⟩,⟨⟨(R Z559 u79 79),Z6136,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u93 Z1498 93),(R u120 (R u104 Z2878 104) 120),(R (R (R Z4734 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z921 84),Z6416,(R u84 Z921 84),(R u84 Z921 84)⟩,(R Z1791 u39 39),Z3209,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5305 u15 15) u79 79) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,Z6664,Z1161,Z1161⟩,(R u109 Z2328 109),Z3733⟩,⟨⟨(R u103 Z345 103),Z5996,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1394,Z7519,Z1394,Z1394⟩,(R u49 Z2590 49),(R Z4162 u106 106)⟩,⟨⟨Z593,Z6196,Z593,Z593⟩,(R u93 Z1532 93),(R u60 Z2962 60),(R (R (R Z4771 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z972 84),(R Z6468 u44 44),(R u84 Z972 84),(R u84 Z972 84)⟩,(R Z1948 u40 40),Z3320,(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5468 u100 100) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6745,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u109 (R u103 Z2419 103) 109),Z3816⟩,⟨⟨Z459,Z6046,Z459,Z459⟩,⟨(R u60 Z1420 60),Z7679,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u120 (R u84 Z2667 84) 120),(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6256,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1592 93),Z3038,(R Z4815 u72 72)⟩,⟨⟨(R u84 Z1028 84),Z6510,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z2159 u44 44),Z3452,(R (R Z5223 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,Z6560,Z1096,Z1096⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3563⟩,⟨⟨(R u65 Z221 65),(R (R Z5675 u102 102) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z6987,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨(R Z511 u106 106),(R Z6098 u64 64),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1486 93),(R Z7841 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u120 Z2820 120),(R Z4486 u106 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6382,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1730,(R u109 (R u93 Z3151 93) 109),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,(R Z6634 u44 44),Z1137,Z1137⟩,(R u109 Z2315 109),Z3641⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5968,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1355,Z7170,Z1355,Z1355⟩,(R u113 Z2557 113),(R Z4042 u72 72)⟩,⟨⟨(R Z564 u79 79),Z6150,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u29 Z1502 29),(R u120 (R u104 Z2886 104) 120),(R (R Z4746 u72 72) u112 112)⟩,⟨⟨Z927,Z6430,Z927,Z927⟩,(R Z1815 u100 100),Z3237,(R (R Z5059 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z5420,Z88,Z88⟩,⟨Z1195,Z6674,Z1195,Z1195⟩,(R u45 Z2332 45),Z3760⟩,⟨⟨Z356,Z6008,Z356,Z356⟩,⟨Z1404,(R Z7577 u64 64),Z1404,Z1404⟩,(R u113 Z2604 113),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z600,Z6210,Z600,Z600⟩,(R u93 Z1536 93),(R (R Z2993 u106 106) u124 124),(R (R (R (R Z4775 u15 15) u72 72) u79 79) u102 102)⟩,⟨⟨(R u84 Z1016 84),Z6478,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u104 (R u103 Z2009 103) 104),Z3339,(R (R Z5208 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5521,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,Z6819,Z1229,Z1229⟩,(R u49 Z2491 49),Z3825⟩,⟨⟨Z472,Z6054,Z472,Z472⟩,⟨(R Z1434 u20 20),(R Z7686 u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,Z2734,Z4318⟩,⟨⟨(R u16 Z682 16),Z6272,(R u16 Z682 16),(R u16 Z682 16)⟩,(R Z1628 u64 64),(R Z3047 u124 124),(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R u84 Z1032 84),Z6518,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z2218,Z3489,(R (R (R Z5228 u15 15) u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z6576 u44 44),Z1111,Z1111⟩,(R u45 Z2297 45),Z3585⟩,⟨⟨Z247,(R (R Z5720 u102 102) u112 112),Z247,Z247⟩,⟨Z1322,(R Z7035 u64 64),Z1322,Z1322⟩,(R u49 Z2529 49),Z3886⟩,⟨⟨Z536,Z6114,Z536,Z536⟩,⟨(R u93 Z1490 93),(R Z7852 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u103 Z2833 103),(R Z4536 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z3181 u64 64),(R (R (R Z4928 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5283 u15 15) u79 79) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R Z6648 u44 44),Z1144,Z1144⟩,(R u109 Z2319 109),Z3651⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5980,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1359,Z7285,Z1359,Z1359⟩,(R u49 Z2576 49),Z4114⟩,⟨⟨Z568,Z6170,Z568,Z568⟩,(R u29 Z1507 29),(R u113 Z2927 113),(R Z4755 u72 72)⟩,⟨⟨(R Z958 u20 20),(R Z6448 u64 64),(R Z958 u20 20),(R Z958 u20 20)⟩,Z1834,(R u120 Z3292 120),(R (R (R Z5063 u15 15) u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5430,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,Z6692,Z1199,Z1199⟩,(R u45 Z2336 45),Z3774⟩,⟨⟨(R u16 Z364 16),Z6016,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1409,Z7638,Z1409,Z1409⟩,(R u113 Z2614 113),(R (R Z4212 u15 15) u79 79)⟩,⟨⟨Z607,Z6228,Z607,Z607⟩,(R u29 Z1557 29),(R (R Z2998 u106 106) u124 124),(R (R (R Z4782 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1020 84),Z6486,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u103 Z2029 103),Z3357,(R (R (R Z5212 u15 15) u79 79) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5593 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u120 Z1236 120),Z6824,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u113 Z2508 113),Z3860⟩,⟨⟨Z486,Z6064,Z486,Z486⟩,⟨Z1445,(R Z7715 u44 44),Z1445,Z1445⟩,(R u120 Z2764 120),(R Z4336 u102 102)⟩,⟨⟨(R Z721 u80 80),Z6288,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1654,Z3051,(R (R Z4852 u72 72) u106 106)⟩,⟨⟨(R u84 Z1036 84),(R Z6530 u64 64),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z2224,Z3500,(R (R Z5234 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,(R Z6544 u44 44),Z1042,Z1042⟩,Z2236,Z3528⟩,⟨⟨(R Z165 u20 20),(R Z5624 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1254,Z6881,Z1254,Z1254⟩,(R u113 Z2514 113),Z3874⟩,⟨⟨Z499,Z6080,Z499,Z499⟩,⟨(R u84 Z1456 84),Z7761,(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2787,(R Z4388 u102 102)⟩,⟨⟨(R u16 Z792 16),Z6362,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u49 (R u1 Z1669 1) 49),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4869 u72 72) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5266 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,Z6586,Z1122,Z1122⟩,(R u45 Z2305 45),Z3615⟩,⟨⟨Z263,(R (R Z5800 u102 102) u106 106),Z263,Z263⟩,⟨Z1335,(R Z7117 u64 64),Z1335,Z1335⟩,(R u113 Z2550 113),(R Z3990 u72 72)⟩,⟨⟨Z548,Z6130,Z548,Z548⟩,(R u93 Z1495 93),(R u120 (R u104 Z2874 104) 120),(R Z4670 u106 106)⟩,⟨⟨(R Z906 u20 20),Z6410,(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1787 u39 39),Z3206,(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1154,Z6658,Z1154,Z1154⟩,(R u109 Z2324 109),Z3708⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z5990,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1380,Z7390,Z1380,Z1380⟩,(R u49 Z2587 49),Z4134⟩,⟨⟨(R u16 Z577 16),Z6188,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u93 Z1529 93),Z2946,(R Z4767 u72 72)⟩,⟨⟨(R u84 Z969 84),Z6458,(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z1945 u40 40),Z3317,(R (R Z5071 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5445 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1209,(R Z6712 u64 64),Z1209,Z1209⟩,(R u45 Z2383 45),Z3810⟩,⟨⟨(R u65 Z434 65),Z6030,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z7667 u44 44),Z1414,Z1414⟩,Z2628,(R (R (R Z4236 u15 15) u79 79) u112 112)⟩,⟨⟨(R Z617 u80 80),Z6248,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1581 93),(R u60 Z3009 60),(R (R Z4804 u72 72) u102 102)⟩,⟨⟨(R u84 Z1025 84),Z6498,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2156,Z3413,(R (R Z5220 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5247 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z6552,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2240,Z3546⟩,⟨⟨(R u84 Z181 84),Z5661,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1287 93),Z6977,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2521 113),Z3878⟩,⟨⟨(R Z508 u106 106),Z6090,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1483 29),(R Z7825 u44 44),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u120 (R u103 Z2816 103) 120),Z4462⟩,⟨⟨(R u16 Z796 16),(R Z6376 u44 44),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u113 (R u65 Z1704 65) 113),(R u109 (R u93 Z3141 93) 109),(R Z4911 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R Z6600 u64 64),Z1133,Z1133⟩,(R u45 Z2312 45),Z3633⟩,⟨⟨Z281,Z5958,Z281,Z281⟩,⟨Z1349,(R Z7155 u44 44),Z1349,Z1349⟩,(R u113 Z2554 113),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨(R Z560 u79 79),(R Z6142 u44 44),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u93 Z1499 93),(R u120 (R u104 Z2880 104) 120),(R Z4736 u72 72)⟩,⟨⟨(R u84 Z922 84),(R Z6424 u44 44),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u103 Z1808 103),(R Z3232 u64 64),Z5001⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5306 u15 15) u79 79) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z6666,Z1167,Z1167⟩,Z2329,Z3756⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z6002 u44 44),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1395,(R (R Z7551 u44 44) u64 64),Z1395,Z1395⟩,(R u49 Z2591 49),(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z594,Z6198,Z594,Z594⟩,(R u93 Z1533 93),Z2965,(R (R (R Z4772 u15 15) u72 72) u79 79)⟩,⟨⟨Z979,Z6470,Z979,Z979⟩,Z1949,Z3325,(R Z5120 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5474 u102 102) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6766,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u109 Z2420 109),Z3818⟩,⟨⟨Z460,Z6048,Z460,Z460⟩,⟨(R u60 Z1423 60),Z7680,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2682 49),Z4314⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6258,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1594 93),Z3042,(R (R Z4817 u72 72) u102 102)⟩,⟨⟨(R u84 Z1029 84),Z6512,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2189,Z3456,(R (R Z5224 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5252 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,Z6564,Z1102,Z1102⟩,(R (R (R Z2292 u100 100) u106 106) u124 124),Z3564⟩,⟨⟨(R u65 Z226 65),(R Z5693 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z7000 u64 64),Z1307,Z1307⟩,(R u49 Z2525 49),Z3882⟩,⟨⟨Z512,(R Z6100 u64 64),Z512,Z512⟩,⟨(R u93 Z1487 93),Z7844,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 (R u103 Z2821 103) 120),Z4492⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6384,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1735,Z3158,(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5278 u15 15) u79 79) u102 102) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R Z6636 u44 44),Z1140,Z1140⟩,(R u109 Z2316 109),Z3642⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5974,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1356,(R Z7171 u64 64),Z1356,Z1356⟩,(R u113 Z2558 113),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z565,Z6154,Z565,Z565⟩,(R u29 Z1504 29),(R u120 Z2888 120),(R (R (R Z4751 u15 15) u72 72) u79 79)⟩,⟨⟨Z934,Z6434,Z934,Z934⟩,Z1821,Z3258,(R (R Z5060 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5422 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,Z6678,Z1196,Z1196⟩,(R u45 Z2333 45),Z3762⟩,⟨⟨(R u16 Z358 16),Z6010,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1406,Z7625,Z1406,Z1406⟩,(R u113 Z2605 113),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z601,Z6212,Z601,Z601⟩,Z1553,(R Z2994 u124 124),(R (R (R (R Z4777 u15 15) u72 72) u79 79) u106 106)⟩,⟨⟨(R u84 Z1017 84),Z6482,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 (R u103 Z2010 103) 104),Z3351,(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5523 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 Z1231 120),Z6820,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u49 Z2505 49),Z3830⟩,⟨⟨Z475,Z6058,Z475,Z475⟩,⟨Z1440,(R Z7690 u44 44),Z1440,Z1440⟩,Z2754,Z4319⟩,⟨⟨Z696,Z6274,Z696,Z696⟩,Z1639,(R Z3048 u124 124),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u84 Z1033 84),Z6520,(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z2220,Z3491,(R (R Z5229 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z6578,Z1114,Z1114⟩,(R u45 Z2299 45),Z3589⟩,⟨⟨Z249,(R (R Z5733 u106 106) u112 112),Z249,Z249⟩,⟨Z1327,(R Z7036 u64 64),Z1327,Z1327⟩,(R u49 Z2530 49),(R Z3974 u72 72)⟩,⟨⟨Z541,Z6118,Z541,Z541⟩,(R u93 Z1491 93),(R u120 Z2868 120),(R Z4568 u100 100)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z3182 u64 64),(R (R (R Z4930 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5284 u15 15) u79 79) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z6649 u44 44) u64 64),Z1145,Z1145⟩,(R u109 Z2320 109),Z3672⟩,⟨⟨Z300,Z5982,Z300,Z300⟩,⟨Z1360,Z7323,Z1360,Z1360⟩,(R u49 Z2577 49),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R u16 Z570 16),Z6178,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u29 Z1509 29),(R u113 Z2928 113),(R Z4757 u72 72)⟩,⟨⟨(R Z959 u20 20),Z6450,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 (R u103 Z1911 103) 109),Z3294,(R (R (R Z5064 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5433 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,Z6696,Z1200,Z1200⟩,(R u45 Z2337 45),Z3793⟩,⟨⟨Z365,Z6020,Z365,Z365⟩,⟨Z1410,Z7640,Z1410,Z1410⟩,(R u113 Z2615 113),(R (R (R Z4214 u15 15) u79 79) u100 100)⟩,⟨⟨Z611,(R Z6232 u64 64),Z611,Z611⟩,(R u29 Z1564 29),Z2999,(R (R (R Z4783 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1021 84),Z6488,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2083,Z3359,(R (R (R Z5213 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5601 u106 106),Z141,Z141⟩,⟨(R u84 Z1238 84),Z6826,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u113 Z2510 113),Z3861⟩,⟨⟨Z488,Z6066,Z488,Z488⟩,⟨(R u84 Z1447 84),Z7720,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u120 Z2771 120),(R Z4342 u106 106)⟩,⟨⟨Z722,(R Z6292 u64 64),Z722,Z722⟩,(R Z1655 u80 80),(R u60 Z3054 60),(R (R Z4854 u72 72) u112 112)⟩,⟨⟨(R u84 Z1037 84),(R Z6532 u64 64),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z2225,Z3501,(R (R Z5235 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z6546,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2237,Z3530⟩,⟨⟨(R Z166 u20 20),(R (R Z5633 u106 106) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1255 29),(R Z6882 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2515 113),Z3875⟩,⟨⟨Z502,Z6082,Z502,Z502⟩,⟨(R u29 Z1471 29),(R Z7767 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2805,(R Z4394 u106 106)⟩,⟨⟨(R u16 Z793 16),Z6366,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u49 (R u1 Z1675 1) 49),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z4884 u72 72) u106 106) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5267 u15 15) u79 79),Z35,Z35⟩,⟨Z1124,Z6588,Z1124,Z1124⟩,(R u45 Z2306 45),Z3619⟩,⟨⟨Z267,(R (R Z5845 u106 106) u112 112),Z267,Z267⟩,⟨Z1344,(R Z7121 u44 44),Z1344,Z1344⟩,(R u113 Z2551 113),(R Z3992 u72 72)⟩,⟨⟨Z554,Z6132,Z554,Z554⟩,(R u93 Z1496 93),(R u120 (R u104 Z2876 104) 120),(R Z4702 u112 112)⟩,⟨⟨(R Z907 u20 20),Z6412,(R Z907 u20 20),(R Z907 u20 20)⟩,(R Z1788 u39 39),Z3207,(R Z4957 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5301 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1155,Z6660,Z1155,Z1155⟩,(R u109 Z2325 109),Z3710⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z5992,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1382,Z7509,Z1382,Z1382⟩,(R u49 Z2588 49),Z4136⟩,⟨⟨Z579,Z6192,Z579,Z579⟩,(R u93 Z1530 93),(R u60 Z2958 60),(R (R (R Z4769 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z970 84),Z6460,(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z1946 u40 40),Z3318,(R (R Z5072 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5459 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1215,Z6726,Z1215,Z1215⟩,(R u45 Z2385 45),Z3811⟩,⟨⟨(R u65 Z440 65),Z6034,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,(R Z7670 u44 44),Z1416,Z1416⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6252,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1583 93),Z3018,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R u84 Z1026 84),Z6500,(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R Z2157 u44 44),Z3422,(R (R Z5221 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,Z6554,Z1091,Z1091⟩,Z2241,Z3547⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z5666 u100 100),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1292 93),Z6979,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2522,Z3879⟩,⟨⟨(R Z509 u106 106),Z6094,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1484 93),(R (R Z7831 u44 44) u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 Z2817 120),Z4466⟩,⟨⟨(R u16 Z797 16),Z6378,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1712,(R u109 (R u93 Z3147 93) 109),(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5272 u15 15) u79 79) u100 100) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R Z6630 u44 44),Z1134,Z1134⟩,(R u109 Z2313 109),Z3635⟩,⟨⟨Z290,Z5962,Z290,Z290⟩,⟨Z1353,Z7165,Z1353,Z1353⟩,(R u113 Z2555 113),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R Z561 u79 79),Z6146,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1500,(R u120 (R u104 Z2883 104) 120),(R Z4737 u72 72)⟩,⟨⟨(R u84 Z923 84),Z6426,(R u84 Z923 84),(R u84 Z923 84)⟩,(R u103 Z1809 103),(R Z3233 u64 64),Z5046⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5312 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,Z6668,Z1180,Z1180⟩,(R u45 Z2330 45),Z3758⟩,⟨⟨Z354,(R Z6004 u44 44),Z354,Z354⟩,⟨Z1396,Z7558,Z1396,Z1396⟩,(R u113 Z2602 113),(R (R Z4196 u15 15) u79 79)⟩,⟨⟨Z595,Z6200,Z595,Z595⟩,(R u93 Z1534 93),Z2979,(R (R (R Z4773 u15 15) u72 72) u79 79)⟩,⟨⟨Z980,Z6472,Z980,Z980⟩,(R Z1950 u40 40),Z3333,(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5479 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1227 u20 20) u56 56),Z6770,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R u109 (R u103 Z2422 103) 109),Z3823⟩,⟨⟨Z465,Z6050,Z465,Z465⟩,⟨(R u60 Z1426 60),(R Z7684 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2708 113),Z4315⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6260,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1606,Z3044,(R Z4825 u72 72)⟩,⟨⟨(R u84 Z1030 84),Z6514,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2209,Z3470,(R (R (R Z5225 u15 15) u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z6566 u64 64),Z1107,Z1107⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3566⟩,⟨⟨(R u65 Z227 65),(R Z5701 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z7029,Z1309,Z1309⟩,(R u49 Z2526 49),Z3883⟩,⟨⟨Z522,Z6102,Z522,Z522⟩,⟨(R u93 Z1488 93),Z7846,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 Z2822 120),Z4512⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6386,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1736,(R Z3179 u64 64),(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,(R Z6640 u44 44),Z1142,Z1142⟩,(R u109 Z2317 109),Z3645⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5976,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1357,Z7212,Z1357,Z1357⟩,Z2574,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u16 Z566 16),Z6156,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u29 Z1505 29),Z2893,(R Z4753 u72 72)⟩,⟨⟨Z936,Z6440,Z936,Z936⟩,Z1822,Z3261,(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5424 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,Z6682,Z1197,Z1197⟩,(R u45 Z2334 45),Z3763⟩,⟨⟨Z359,Z6012,Z359,Z359⟩,⟨Z1407,(R Z7629 u64 64),Z1407,Z1407⟩,(R u113 Z2612 113),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z605,Z6214,Z605,Z605⟩,(R u29 Z1554 29),(R (R Z2995 u106 106) u124 124),(R (R (R Z4778 u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1018 84),Z6484,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u104 (R u103 Z2013 103) 104),Z3352,(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5537 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1232 84),(R Z6822 u44 44),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u113 Z2506 113),Z3854⟩,⟨⟨Z478,Z6060,Z478,Z478⟩,⟨Z1442,Z7694,Z1442,Z1442⟩,(R Z2757 u56 56),Z4328⟩,⟨⟨(R Z718 u80 80),Z6278,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1650,(R Z3049 u124 124),(R (R Z4839 u72 72) u100 100)⟩,⟨⟨(R u84 Z1034 84),Z6524,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2221,Z3495,(R (R (R Z5230 u15 15) u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5261 u15 15) u79 79) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z6580,Z1116,Z1116⟩,(R u45 Z2301 45),Z3596⟩,⟨⟨Z251,(R Z5736 u106 106),Z251,Z251⟩,⟨Z1329,(R Z7106 u64 64),Z1329,Z1329⟩,(R u49 Z2531 49),(R Z3978 u72 72)⟩,⟨⟨Z542,Z6120,Z542,Z542⟩,(R u93 Z1492 93),(R u120 (R u104 Z2869 104) 120),(R Z4586 u100 100)⟩,⟨⟨Z883,Z6402,Z883,Z883⟩,(R (R Z1761 u100 100) u102 102),Z3183,(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5293 u15 15) u79 79) u106 106) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R (R Z6652 u44 44) u64 64),Z1146,Z1146⟩,(R u109 Z2321 109),Z3674⟩,⟨⟨(R Z321 u15 15),Z5984,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1368,Z7341,Z1368,Z1368⟩,(R u49 Z2578 49),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R u16 Z571 16),Z6182,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u29 Z1510 29),(R u113 Z2933 113),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R Z960 u20 20),Z6452,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 (R u103 Z1912 103) 109),(R u120 Z3299 120),(R (R (R Z5066 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5434 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R Z6700 u64 64),Z1201,Z1201⟩,(R u45 Z2339 45),Z3794⟩,⟨⟨(R u16 Z367 16),Z6024,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1411,Z7643,Z1411,Z1411⟩,(R u113 Z2616 113),(R (R (R Z4216 u15 15) u79 79) u100 100)⟩,⟨⟨(R Z612 u80 80),Z6238,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u29 Z1566 29),(R u60 Z3000 60),(R Z4799 u72 72)⟩,⟨⟨(R u84 Z1022 84),(R Z6492 u64 64),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u45 Z2084 45),Z3375,(R (R (R Z5215 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨Z150,(R Z5603 u112 112),Z150,Z150⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6836,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,(R u113 Z2511 113),Z3866⟩,⟨⟨Z491,(R Z6074 u44 44),Z491,Z491⟩,⟨(R u84 Z1450 84),Z7724,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u120 Z2773 120),Z4378⟩,⟨⟨(R u16 Z788 16),Z6350,(R u16 Z788 16),(R u16 Z788 16)⟩,(R Z1656 u80 80),(R u60 Z3056 60),(R Z4858 u72 72)⟩,⟨⟨(R u84 Z1038 84),Z6534,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z2229,Z3503,(R (R Z5236 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20287 ok20287)
