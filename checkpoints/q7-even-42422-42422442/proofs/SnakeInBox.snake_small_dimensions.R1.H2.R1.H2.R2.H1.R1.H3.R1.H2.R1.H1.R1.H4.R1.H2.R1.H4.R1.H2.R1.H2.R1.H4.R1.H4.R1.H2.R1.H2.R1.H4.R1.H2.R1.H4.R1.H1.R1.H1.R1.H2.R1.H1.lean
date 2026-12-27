import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848888547205148) (lf 134148203937862) (lf 57349)) (node (lf 3825541157) (lf 8264898036627138740254) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472097415308) (lf 117659958689846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 1044909887320424456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490266249) (lf 864786790463569966) (lf 13490266249) (lf 13490266249)) (node (lf 532521) (lf 6641602578033813061672) (lf 532521) (lf 532521)) (node (lf 1549291054346977352) (lf 1130480481410842632) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2089211) (lf 738668409583337486) (lf 2089211) (lf 2089211))) (node (node (lf 12147925139) (lf 13691543628) (lf 12147925139) (lf 12147925139)) (node (lf 1400987) (lf 7895990184446622285868) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 137998776188950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473693) (lf 82469278122006) (lf 3473693) (lf 3473693))) (node (node (lf 10671546511) (lf 7527046286976412385308) (lf 10671546511) (lf 10671546511)) (node (lf 7822338331541218279556) (lf 7527172397661583638574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 138005084799046) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 91265371258918) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 864780749256523806) (lf 140753863868496) (lf 1597575)) (node (lf 127554691580040) (lf 7895990176750040891422) (lf 127554691580040) (lf 127554691580040)) (node (lf 16309199059) (lf 9371864829330008408128) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 140746615816200) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020136461) (lf 1008913530995081268) (lf 3020136461) (lf 3020136461)) (node (lf 64324987297813) (lf 95668786282536) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1107970729612066824) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 78071231807502) (lf 2089087) (lf 2089087))) (node (node (lf 30238650327059) (lf 1135023662652096579) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592303) (lf 7527091331768779194412) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130533259848810532) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1044917583902081046) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 7527082315773431414812) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 138004682096728) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211625) (lf 1107993268392067128) (lf 3211625) (lf 3211625)))) (node (node (node (lf 78582687194285503361908741) (lf 1134996726899245086) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7315234853) (lf 9371765731446508404766) (lf 7315234853) (lf 7315234853)) (node (lf 121510330671253) (lf 112163608428616) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 738667310608580620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 900825483422752832) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 105564391079976) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 137998105247756) (lf 6241755165) (lf 6241755165)) (node (lf 17249050849) (lf 8560027921910960783380) (lf 17249050849) (lf 17249050849))) (node (node (lf 100615985488019) (lf 17047249022) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 16845045816) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 1044925280483213348) (lf 3440961) (lf 3440961))) (node (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490487432) (lf 9298023803242437673012) (lf 13490487432) (lf 13490487432)) (node (lf 15906726093) (lf 140754334679156) (lf 15906726093) (lf 15906726093)) (node (lf 3482023) (lf 140753863868472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 1144006675268616232) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 9298077834343338311710) (lf 131403384971431) (lf 131403384971431)) (node (lf 103366625961301253300994070) (lf 138552156323916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 1107962482066505740) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 106505) (lf 1135014321366990912) (lf 106505) (lf 106505)) (node (lf 35737953542185) (lf 9298113868637915480104) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 1130485979774369812) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 81369766690836) (lf 3383707) (lf 3383707))) (node (node (lf 1269899) (lf 6346436651858344083484) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 139649520484396) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 107762542116932) (lf 16443547813) (lf 16443547813)) (node (lf 3293515) (lf 1044925280483475492) (lf 3293515) (lf 3293515))) (node (node (lf 127005338427527) (lf 8265105201110486532124) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388872717) (lf 7379562420672666271798) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 9076437670186895654920) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 1071964470836396100) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548871) (lf 10940022812) (lf 1108015258624950342) (lf 548871)) (node (lf 57728185999397) (lf 6420241643651337650206) (lf 57728185999397) (lf 57728185999397)) (node (lf 14899822734) (lf 139650191573046) (lf 14899822734) (lf 14899822734)) (node (lf 17248936173) (lf 882780299661443080) (lf 17248936173) (lf 17248936173))) (node (node (lf 2885787659) (lf 954858784151855150) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 7527046293573482151976) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 137997836550152) (lf 778323) (lf 778323)) (node (lf 14020088513050675347548) (lf 882783596854050830) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10537312389) (lf 1135019269370642508) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 9371729710346070769708) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401323098192) (lf 1130537656955863062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 882787995034877974) (lf 3408159) (lf 3408159))) (node (node (lf 1302685) (lf 9297933718055750565916) (lf 1302685) (lf 1302685)) (node (lf 12027736550504451858498) (lf 7822338317239982850094) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1108016365787996326) (lf 17181925446) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3318163) (lf 1044926379995037734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 918823944785068062) (lf 1108019656671527000) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9371729702649489375262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309182611) (lf 9298113881832055013440) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1153049057083326472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 1135006073083625524) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 8264952085320225423400) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 698140415009931276) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 1107963581578280974) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10256777044239291965458) (lf 1135024762163740739) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523341879) (lf 9297978762848117375020) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 137999849816102) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 140747555405846) (lf 3244337) (lf 3244337))) (node (node (lf 1466531) (lf 7084369465202851627036) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 9372080992216517935150) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742763) (lf 1130533264412213352) (lf 7315742763) (lf 7315742763)) (node (lf 3342697) (lf 129749620408376) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 1144001175226966046) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 123158724870216) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980596) (lf 76971719983116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96217938911371) (lf 918841539252813888) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418983) (lf 7896107275837910876200) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 1130537656284774412) (lf 16980386013) (lf 16980386013)) (node (lf 1157564759124213952) (lf 9002758786880050085908) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 118209782145159) (lf 6198817663272125448220) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592313) (lf 9298077842039919706156) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 138004682096696) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 882795692824231972) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 109961632350236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839309448) (lf 9371846808334429126708) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307900154029) (lf 630578718380752904) (lf 130307900154029) (lf 130307900154029)) (node (lf 3252619) (lf 1071964470836248644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 864785690951942188) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 9298113863140357341214) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122060220809366) (lf 123159530176596) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204310323383) (lf 1098955282677628940) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1204243) (lf 954873077803057219) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 9298122875837170237480) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1130511268542185492) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606860) (lf 7527028272577902870556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55530505150469) (lf 98967723868206) (lf 55530505150469) (lf 55530505150469)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167)) (node (lf 3391829) (lf 9076861023945032040484) (lf 3391829) (lf 3391829))) (node (node (lf 8486322021408760414342) (lf 9371954881531346681884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827885064449117683724) (lf 105565330604086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958123) (lf 738665109437841416) (lf 1958123) (lf 1958123)) (node (lf 3408255) (lf 9003056050843736145988) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 1134992876326379548) (lf 130849266401360) (lf 1106053)) (node (lf 7046766601) (lf 7379472335485979164702) (lf 7046766601) (lf 7046766601)) (node (lf 130856783528078) (lf 109964048269376) (lf 130856783528078) (lf 130856783528078)) (node (lf 140753462198504) (lf 74772159971336) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9297933724652820332584) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 137997836746760) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 1098956382189060110) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14295408773) (lf 963886874261880899) (lf 14295408773) (lf 14295408773)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 137999715598372) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 82468741365782) (lf 3195173) (lf 3195173))) (node (node (lf 1843359) (lf 7379481341585722294300) (lf 1843359) (lf 1843359)) (node (lf 12027736550504384708614) (lf 9371864819434403758126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282128667113555558440) (lf 129752774836304) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 8781695105466144456742) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 954870333990141982) (lf 9076870070726705397868) (lf 2483101701)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610133) (lf 9371909865326282195008) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 666609714423037964) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 112710479093893) (lf 900819991971561526) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566751380) (lf 7896026211044618059816) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321749) (lf 85221546852364) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099733975230) (lf 6124994653782087483412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282159251) (lf 1135030259721961539) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 7896071249239915102252) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 137999850078246) (lf 1990891) (lf 1990891)) (node (lf 3211577) (lf 9076897045045469675542) (lf 3211577) (lf 3211577))) (node (node (lf 88255274378863047984037892) (lf 100066027552796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 100067638165556) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342701) (lf 134148203872312) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074183301) (lf 918841537642201128) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7527172388865490616350) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 7896161338824648720460) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 882782498684698636) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671480967) (lf 1008911876090257472) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220161190) (lf 7822338313941447966760) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 85221681070094) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 1044916484390191124) (lf 3260675) (lf 3260675))) (node (node (lf 1237129) (lf 7084261378811794538524) (lf 1237129) (lf 1237129)) (node (lf 565315) (lf 9371900847131911159852) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 17181925432) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 1098968476817080356) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 7896125283639350624284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 116560312827956) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 8559919828922833928200) (lf 16980484301) (lf 16980484301)) (node (lf 3449251) (lf 107758045757508) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 1008900880973979692) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 9371909846634584522782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 123159664394326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280365750) (lf 1062926485121859596) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161191059) (lf 1135017070347386952) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 9371954888128416448552) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 1130533258775068692) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 738672808166719510) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 92369446043676) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 9371765740242601426990) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 10402529350) (lf 7986864231) (lf 7986864231)) (node (lf 3539287) (lf 1044926379994841126) (lf 3539287) (lf 3539287))) (node (node (lf 31338833174565) (lf 6346436652957855711262) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 7822338321638029361206) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 747672308692598792) (lf 16040911023) (lf 16040911023)) (node (lf 711654507528044572) (lf 127550328799302) (lf 711654507528044572) (lf 711654507528044572))))) (node (node (node (node (lf 1597573) (lf 774706001822973982) (lf 1062977062656868432) (lf 1597573)) (node (lf 128104447385737) (lf 94568603549726) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 7896125303430559924288) (lf 6510223433) (lf 6510223433)) (node (lf 17181802728) (lf 74772696924168) (lf 17181802728) (lf 17181802728))) (node (node (lf 7453250302387237781643) (lf 1135014320159031342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 7379481348182792060968) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810587) (lf 1062934733338279944) (lf 1810587) (lf 1810587)) (node (lf 1153060609606975724) (lf 78070694854670) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 117110136348821) (lf 14227767331) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 90170356006948) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 1098960780235685910) (lf 3162407) (lf 3162407))) (node (node (lf 123158188507292) (lf 8264925057125391384604) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 138005219033168) (lf 15638257865) (lf 15638257865)) (node (lf 3195235) (lf 9076861025044543668262) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7527091324072197799966) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 138551351017536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 675616915825278988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918820095354028164) (lf 12215148598) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772698647) (lf 9371765736944066543656) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 137998105100300) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 6125057704176870785044) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14429708439) (lf 16912769148) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 9371810775139363586092) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 140754334040102) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 8560036937906308562980) (lf 3506491) (lf 3506491))) (node (node (lf 125905692598437) (lf 7527136358968959959068) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429645) (lf 1108015261108060268) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260783) (lf 135247849783352) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1105927) (lf 1008913530189774888) (lf 1105927) (lf 1105927)) (node (lf 3154436111) (lf 7822338308443889827870) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254295) (lf 117661435084876) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162455) (lf 76971183226892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 122893) (lf 12885450816) (lf 122893) (lf 122893)) (node (lf 9076653868811560468630) (lf 9298077839840896450600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976408625308) (lf 85221681332238) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3391749) (lf 882786896194338836) (lf 3391749) (lf 3391749))) (node (node (lf 253979) (lf 8264852999531353325596) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 138001863196740) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 1071946878650286116) (lf 3293511) (lf 3293511))) (node (node (lf 100616656707719) (lf 9371864809538799108124) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 9298167918430513791028) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 639585917635510280) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391869) (lf 1098986069003206724) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11342520455) (lf 1135001672419401772) (lf 11342520455) (lf 11342520455)) (node (lf 385065) (lf 138549069316126) (lf 385065) (lf 385065)) (node (lf 53332287332425) (lf 139653010145376) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372058511608756486326) (lf 9076464695083194810382) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46732801122323) (lf 954875276826345539) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056383) (lf 6715398563727063498796) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 1130493676490096662) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 747680007421476886) (lf 3326231) (lf 3326231))) (node (node (lf 10551960965571011592206) (lf 6641602571436743295004) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 8265006131814288850990) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 16845045830) (lf 7986798631) (lf 7986798631)) (node (lf 3293529) (lf 882796791798988838) (lf 3293529) (lf 3293529))) (node (node (lf 2751782921) (lf 7379454321087469649950) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 9371864823832450269238) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 8560036922513145774088) (lf 17114718443) (lf 17114718443)) (node (lf 864776894858919964) (lf 135247849717830) (lf 864776894858919964) (lf 864776894858919964)))))) (node (node (node (node (node (lf 155653) (lf 1008895937198424092) (lf 17180590150) (lf 155653)) (node (lf 2751766537) (lf 92369580261406) (lf 2751766537) (lf 2751766537)) (node (lf 16040681615) (lf 123157516910646) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 140746615619592) (lf 16040911023) (lf 16040911023))) (node (node (lf 900812293645844612) (lf 878307492130979886) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369129474180087848) (lf 6715389554328785485864) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1549291054346960968) (lf 1130493675550572552) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2056435) (lf 747675607227482126) (lf 2056435) (lf 2056435))) (node (node (lf 14295408787) (lf 13690830915) (lf 14295408787) (lf 14295408787)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 137998776336406) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490077) (lf 1044917583901818902) (lf 3490077) (lf 3490077))) (node (node (lf 12819095695) (lf 7822194192156302082076) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 7822320302841473335342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 135250333057094) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 1044926379994955814) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 864777994370547742) (lf 1099005860212703320) (lf 1204363)) (node (lf 127554691563656) (lf 8264925058224903012382) (lf 127554691563656) (lf 127554691563656)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 1044909887320686600) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167620109) (lf 12080021539) (lf 5167620109) (lf 5167620109)) (node (lf 93091568025198314593337364) (lf 9297942731852075089960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 1044913185855504398) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47830836371475) (lf 1144030862041055299) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592287) (lf 7822239236948668891180) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1130537657895387172) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 1062931982679998486) (lf 3195179) (lf 3195179))) (node (node (lf 1351843) (lf 7822230220953321111580) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 9371954891426951331886) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638012073) (lf 138005084799064) (lf 15638012073) (lf 15638012073)) (node (lf 3228009) (lf 5369282616) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9463472261) (lf 1134993975838007326) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 7527136360068471586846) (lf 7315234829) (lf 7315234829)) (node (lf 134704470204565) (lf 9298077857433082495048) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1153011673955860492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080497675) (lf 918839882200645667) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407855654) (lf 9298023796645367906344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 1130531059214909452) (lf 8389369885) (lf 8389369885)) (node (lf 17249050817) (lf 747678906701889556) (lf 17249050817) (lf 17249050817))) (node (node (lf 118209782145171) (lf 1144052854756982908) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 127553751547960) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 140748494667812) (lf 3506497) (lf 3506497))) (node (node (lf 8412526040113757855906) (lf 9298023790048298139676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127556839309448) (lf 9371810779537410097204) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726061) (lf 140754334695542) (lf 15906726061) (lf 15906726061)) (node (lf 3195253) (lf 107757508804676) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4764852231) (lf 783720904101576748) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 9371864810638310735902) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 139651667968076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 76971720179724) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5435924489) (lf 1144019869408149568) (lf 5435924489) (lf 5435924489)) (node (lf 11511056563710617616424) (lf 9371900844932887904296) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8523604055) (lf 1130493676355878932) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 1098959680724140052) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 6641584557038233780252) (lf 1286173) (lf 1286173)) (node (lf 42336097181701) (lf 9372080991117006307372) (lf 42336097181701) (lf 42336097181701)) (node (lf 15369543845) (lf 107760394633284) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 1062939679261392932) (lf 3391821) (lf 3391821))) (node (node (lf 6715398561535624495238) (lf 117658213859356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 7527136373262611120182) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 1152999579059339272) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539325) (lf 1098986069003272260) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 10469531676) (lf 1108019656671526982) (lf 286739)) (node (lf 57727112224777) (lf 6641602572536254922782) (lf 57727112224777) (lf 57727112224777)) (node (lf 15973564558) (lf 9372080996614564446262) (lf 15973564558) (lf 15973564558)) (node (lf 17248936169) (lf 8560172030501967134728) (lf 17248936169) (lf 17248936169))) (node (node (lf 5033287691) (lf 1008901984982138926) (lf 5033287691) (lf 5033287691)) (node (lf 12148170899) (lf 7895981175048344272936) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 1130511267736879112) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 78070694739982) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147990677) (lf 1144026466477916236) (lf 12147990677) (lf 12147990677)) (node (lf 4362575917) (lf 6715425585324827770924) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 1107970730551590934) (lf 17248821471) (lf 17248821471)) (node (lf 3490079) (lf 882787995705966614) (lf 3490079) (lf 3490079))) (node (node (lf 12953313437) (lf 9371720694350722990108) (lf 12953313437) (lf 12953313437)) (node (lf 12027664485213765386246) (lf 7896125293534955274286) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 10402594896) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 1044926379995103270) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 918821190502998046) (lf 140753863868504) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 6715425577628246376478) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093899) (lf 1135006070465912884) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 98967321215016) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 1130493675819008012) (lf 1663131) (lf 1663131)) (node (lf 141304358953183) (lf 9076842997451894620174) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10256777044238822162438) (lf 15033172035) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 9003056025554968707094) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 7527091322972686172188) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 7379517383576880857140) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 1130534363923857512) (lf 7449960523) (lf 7449960523)) (node (lf 3195245) (lf 134148203790392) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10000375941) (lf 878297596123529256) (lf 10000375941) (lf 10000375941)) (node (lf 95119165653132) (lf 105563719991326) (lf 95119165653132) (lf 95119165653132)) (node (lf 1098995421161226388) (lf 138551887888456) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041812513849524) (lf 1098955282677432332) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671480971) (lf 954868679756505152) (lf 10671480971) (lf 10671480971)) (node (lf 135802505322663) (lf 109962437656616) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 698139315632504846) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 81368558534676) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 6346391615862070296604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 9371864818334892130348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 138005084799032) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 90165322760228) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 9298059818845317169180) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7822338320538517733428) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 630578719320277000) (lf 16980484325) (lf 16980484325)) (node (lf 3277175) (lf 1098986069003124804) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9597689991) (lf 878307491996762156) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 9371900839435329765406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 138552693194836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 1107962482066587660) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 499739) (lf 9371909852132142661672) (lf 499739) (lf 499739)) (node (lf 1843423) (lf 137998641971220) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 9076861015148939018260) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 7822176177757792567324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 7527091332868290822190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079)) (node (lf 3424597) (lf 91264163184678) (lf 3424597) (lf 3424597))) (node (node (lf 8486322024707295297670) (lf 138548935098396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 9298023804341949300790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 738665111048454152) (lf 16040943791) (lf 16040943791)) (node (lf 3441023) (lf 9076843027138708570180) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 1135014318951071772) (lf 134148203937872) (lf 1138821)) (node (lf 92919941079177) (lf 7527046288075924013086) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973843176) (lf 74772696842248) (lf 15973843176) (lf 15973843176))) (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9371720700947792756776) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 137997836812296) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 1107963581578018830) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14295670933) (lf 963886881576763476) (lf 14295670933) (lf 14295670933)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130511269615927332) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 82469278236694) (lf 3260709) (lf 3260709))) (node (node (lf 1581213) (lf 7527055294175667142684) (lf 1581213) (lf 1581213)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 138004547862608) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 9003056034351061729318) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 963857187447791646) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 9297969747952281223198) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 123158187999296) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 675616913677795340) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112711552835717) (lf 963877534855512118) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098977826827436180) (lf 8264961092519480180776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321741) (lf 882790748511567884) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 675621311724306452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 1130531060959739942) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 747687701855387684) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414891845003001860) (lf 9297978754052024352796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 9371765743541136310324) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613)) (node (lf 3162479) (lf 127550328864824) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221666949) (lf 954870334661230632) (lf 13221666949) (lf 13221666949)) (node (lf 129753983254668) (lf 8265042151815214858270) (lf 129753983254668) (lf 129753983254668)) (node (lf 65426915254355) (lf 116561923440716) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 1008913531800387648) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 7896125290236420390952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 1098959680723943444) (lf 3285391) (lf 3285391))) (node (node (lf 1220745) (lf 7526983236581629083676) (lf 1220745) (lf 1220745)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 107756837699611) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 90165859713060) (lf 3162439) (lf 3162439))) (node (node (lf 100617059377319) (lf 8265060165114212745244) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 9298113875234985246772) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 9002641686692668473352) (lf 16980484269) (lf 16980484269)) (node (lf 3187075) (lf 1044942872669454404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 11543085091) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 123155906297886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 138552827412566) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280234678) (lf 1107962482066653196) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14161436819) (lf 1144024264971190339) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 138549740404776) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 1130537656821645332) (lf 14967038111) (lf 14967038111)) (node (lf 3227927) (lf 8560027923010472411158) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 9297915703657241051164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 7527136368864564609070) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 16844980294) (lf 7449927751) (lf 7449927751)) (node (lf 3178841) (lf 1107976775717552166) (lf 3178841) (lf 3178841))) (node (node (lf 22542605918217) (lf 6641584558137745408030) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 7231871349203642138632) (lf 2089199) (lf 2089199)) (node (lf 878288799225069596) (lf 129749620490310) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 1138823) (lf 878296495940796446) (lf 1099005860212703312) (lf 1138823)) (node (lf 92919873962120) (lf 9297933719155262193694) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728595) (lf 8265060184905422045248) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1044909887320621064) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 1144021519413788718) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 7527055300772736909352) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 1130533257969762312) (lf 1827027) (lf 1827027)) (node (lf 1153060609606975708) (lf 78071231725582) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107741) (lf 9371756731943835041836) (lf 8389107741) (lf 8389107741)) (node (lf 876611) (lf 137999715794980) (lf 876611) (lf 876611)) (node (lf 3211559) (lf 82469278318614) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 95667980976156) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 17181925456) (lf 15638257833) (lf 15638257833)) (node (lf 3228003) (lf 107756837699640) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 8264961087021922041886) (lf 3020251173) (lf 3020251173)) (node (lf 134704470319301) (lf 139650862661696) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 9076473701182937939980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891447050372) (lf 12214362166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508519) (lf 7527136365566029725736) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 85221547048972) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002305) (lf 738671707447132180) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12282159239) (lf 16912449603) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 138001863180344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 7822284264148849655836) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 1130538762238869612) (lf 68726792233005) (lf 68726792233005)) (node (lf 3285391) (lf 1108013059601662008) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 11274616867) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 7896125284738862252062) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003799) (lf 123158993305676) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 76971720097804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5435940877) (lf 13087801408) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558581) (lf 9371864816135868874792) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 81369766608916) (lf 3416479) (lf 3416479))) (node (node (lf 1286299) (lf 86871887822876) (lf 1286299) (lf 1286299)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 107762542051396) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 1098968476817162276) (lf 3342663) (lf 3342663))) (node (node (lf 127005875314855) (lf 116558702215196) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 138550545711156) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 639585918575034376) (lf 130307497500845) (lf 130307497500845)) (node (lf 3416479) (lf 140750642348100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490004103) (lf 1135014320024813612) (lf 13490004103) (lf 13490004103)) (node (lf 532527) (lf 139648580960286) (lf 532527) (lf 532527)) (node (lf 12691792317210438565960) (lf 9372081019704308629600) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 675618014128947214) (lf 1024123) (lf 1024123))) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 7084333445201925619756) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 8560036930209727168534) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777399830) (lf 6715389547731715719196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 105564793733166) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 138004279394374) (lf 6912794663) (lf 6912794663)) (node (lf 3342681) (lf 882796792335859750) (lf 3342681) (lf 3342681))) (node (node (lf 7046766631) (lf 7527028273677414498334) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 116560447045686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 1153012773199069192) (lf 140203773485231) (lf 140203773485231)) (node (lf 878307490923020316) (lf 17180524614) (lf 878307490923020316) (lf 878307490923020316)))))) (node (node (node (node (node (lf 548869) (lf 1008913529384468508) (lf 1099005860212703302) (lf 548869)) (node (lf 7046766629) (lf 9297915704756752678942) (lf 7046766629) (lf 7046766629)) (node (lf 16040845455) (lf 9371954895824997842998) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 882780298453483528) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 918841538044854318) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 7084324435803647606824) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 1130494775062216712) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 9076545759876487626766) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626131) (lf 13691805772) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 95669054717996) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1130531059885998102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 1098960780235571222) (lf 3522845) (lf 3522845))) (node (node (lf 14966579343) (lf 7895981168451274506268) (lf 14966579343) (lf 14966579343)) (node (lf 8412670170696942895236) (lf 109962840309806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 138005219033158) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 1107976775717666854) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 878307491057238046) (lf 1108013059601662040) (lf 1335435)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 8265096213702441074752) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 1098953083654438920) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167751181) (lf 12080930868) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025196665124454420) (lf 9371729708147047514152) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 140747018469390) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 7896026213243641315372) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1130538757407031332) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 1098960780235833366) (lf 3326251) (lf 3326251))) (node (node (lf 1368227) (lf 98966515908636) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 138550143057966) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 138005219033176) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260777) (lf 5906153528) (lf 3260777) (lf 3260777)))) (node (node (node (lf 10000343173) (lf 1135014319085289502) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 7822284265248361283614) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 9371864833728054919240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 882782497342423052) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080497671) (lf 918839888039215168) (lf 2080497671) (lf 2080497671)) (node (lf 93696104730989123407855638) (lf 7527172394363048755240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 1062934733606715404) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 747678907909849108) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100615985488007) (lf 1144052852273938499) (lf 100615985488007) (lf 100615985488007)) (node (lf 9371810785588483047582) (lf 7896125292435443646508) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 138004279394360) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 882795691616272420) (lf 3522881) (lf 3522881))) (node (node (lf 8412490009117514285188) (lf 9371810766343270563868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839309448) (lf 7896107282434980642868) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127639757) (lf 5239505895649074839560) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211639) (lf 107758045675588) (lf 3211639) (lf 3211639)))) (node (node (node (lf 2617434119) (lf 878297596391964716) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 8265096195010743402526) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116164759) (lf 9372081008709192351820) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 1044912086343876620) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 663565) (lf 1144019866924638272) (lf 663565) (lf 663565)) (node (lf 1405154423445291048) (lf 8265105207707556298792) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6376054815) (lf 1130494775867523092) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 1044916484390453268) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 6715371533333206204444) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042086981) (lf 7379508373079091216430) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 138001863344196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440973) (lf 1098968476817227812) (lf 3440973) (lf 3440973))) (node (node (lf 8486322024707362447522) (lf 9371909845535072895004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 7822284278442500816950) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493627318318) (lf 675614716802023432) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3359103) (lf 1107993268392230980) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 13087506460) (lf 127550328864848) (lf 548883)) (node (lf 3825541129) (lf 6715389548831227346974) (lf 3825541129) (lf 3825541129)) (node (lf 130856783528078) (lf 7527172407557188288576) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248919785) (lf 9002893888271801679880) (lf 17248919785) (lf 17248919785))) (node (node (lf 5033517067) (lf 1008913530592428078) (lf 5033517067) (lf 5033517067)) (node (lf 16308936883) (lf 8264916056523206393896) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 137997836664840) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 78071231610894) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14295474325) (lf 1144026463994478659) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 7084360466799689891884) (lf 4362575901) (lf 4362575901)) (node (lf 17248821469) (lf 1130538756467507222) (lf 17248821469) (lf 17248821469)) (node (lf 3522847) (lf 882787996242837526) (lf 3522847) (lf 3522847))) (node (node (lf 15100797085) (lf 6641611578635998052380) (lf 15100797085) (lf 15100797085)) (node (lf 12027736542807803314182) (lf 112161863598126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 16845045840) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 1062940778773020710) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 918841536971112478) (lf 9076861061328427384936) (lf 1089541)) (node (lf 11611234443) (lf 7084360459103108497438) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 8265105220901695832128) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 639588118269378572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835723) (lf 1144013269854871604) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517749035156) (lf 7379517376979811090472) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956932425629850) (lf 747682759690207244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 9076861011850404134926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777044239291965446) (lf 15033983072) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341871) (lf 7527136367765052981292) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 137999849930790) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 9076843001849941131286) (lf 3424567) (lf 3424567))) (node (node (lf 55528894275589) (lf 7822239228152575868956) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 7527091336166825705524) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235)) (node (lf 3244397) (lf 135247849635896) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074117765) (lf 878307491728326696) (lf 11074117765) (lf 11074117765)) (node (lf 129753983303844) (lf 9298023791147809767454) (lf 129753983303844) (lf 129753983303844)) (node (lf 9003002017000365523092) (lf 139651399532616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 882782497476739084) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11745222795) (lf 963875879145463872) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9298059825442386935848) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 698140415144149006) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 81369229623316) (lf 3195139) (lf 3195139))) (node (node (lf 1237141) (lf 6641539521041959993372) (lf 1237141) (lf 1237141)) (node (lf 17248559295) (lf 116559775957036) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 135250333057080) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 90165859631140) (lf 3227973) (lf 3227973))) (node (node (lf 88858040197222780681601030) (lf 9371846795140289593372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328511995280900106) (lf 112162266251316) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906676941) (lf 630578719991365640) (lf 15906676941) (lf 15906676941)) (node (lf 3309943) (lf 1107993268392083524) (lf 3309943) (lf 3309943)))) (node (node (node (lf 10134560903) (lf 954857684640227372) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 117658348077086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135254360342678) (lf 139652204838996) (lf 135254360342678) (lf 135254360342678)) (node (lf 135805189939383) (lf 140746884251660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 123156577386536) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 137998642118676) (lf 17114603743) (lf 17114603743)) (node (lf 3277077) (lf 6125057705276382412822) (lf 3277077) (lf 3277077))) (node (node (lf 10537312397) (lf 7895963154052764991516) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567)) (node (lf 3359063) (lf 91264834273318) (lf 3359063) (lf 3359063))) (node (node (lf 1384489) (lf 139648446742556) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 9371810780636921724982) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 8560027915313891016712) (lf 17114718439) (lf 17114718439)) (node (lf 3506559) (lf 9076861041537218084932) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 1144000075715338268) (lf 135247849783376) (lf 1204357)) (node (lf 128104447402149) (lf 7822194193255813709854) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448841) (lf 9371846814931498893376) (lf 5436448841) (lf 5436448841)) (node (lf 17181819116) (lf 1044909887320539144) (lf 17181819116) (lf 17181819116))) (node (node (lf 11476787339) (lf 1135002774548742190) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 6715398561528040243240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810635) (lf 1044920334828765192) (lf 1810635) (lf 1810635)) (node (lf 141304224719069) (lf 882783597659455502) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99516339626117) (lf 1008922871206674499) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107765) (lf 7896017206044386557996) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 90170355925028) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 1044917583901933590) (lf 3309861) (lf 3309861))) (node (node (lf 1843357) (lf 7822203199355556839452) (lf 1843357) (lf 1843357)) (node (lf 44535120453701) (lf 9298113871936450363438) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059530792) (lf 138004682096720) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3539297) (lf 9076843010646034153510) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 1008895937332641822) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 9371756724247253647390) (lf 15771984011) (lf 15771984011)) (node (lf 102762974726248130400632900) (lf 9298167925027583557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 675616914617319436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 1008913531129298998) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566636692) (lf 100066832859176) (lf 134152566636692) (lf 134152566636692)) (node (lf 8389402717) (lf 1130511268005314572) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 9002686729286012026900) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546503) (lf 1144037461594194016) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 747687702794911780) (lf 3359035) (lf 3359035))) (node (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333810761) (lf 7379562419573154644020) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478797) (lf 1130534364192292972) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211631) (lf 129749620555832) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221798021) (lf 963877533915988008) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 109961766567966) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 9298113888429124780108) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 9076680866765797359628) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745353871) (lf 12885426211) (lf 11745353871) (lf 11745353871)) (node (lf 1107986125593821334) (lf 8265060171711282511912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 85221681184782) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 1107966880112902164) (lf 3293443) (lf 3293443))) (node (node (lf 10067542152) (lf 7822131141761518780444) (lf 10067542152) (lf 10067542152)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 107762541969476) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 1044925280483409956) (lf 3211591) (lf 3211591))) (node (node (lf 96218610196615) (lf 112160655638556) (lf 96218610196615) (lf 96218610196615)) (node (lf 1925323) (lf 117659824472116) (lf 1925323) (lf 1925323)) (node (lf 15906480301) (lf 9076428662987640897544) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 1062957271447371844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 11544059948) (lf 11208417415) (lf 11208417415)) (node (lf 4362461229) (lf 9298167906335885885470) (lf 4362461229) (lf 4362461229)) (node (lf 48934106603593) (lf 139652339056726) (lf 48934106603593) (lf 48934106603593)) (node (lf 1112522164304265398) (lf 9076861010750892507148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7748434236364146507923) (lf 1144024269602144328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 139649252048936) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1130538756333289492) (lf 2089183) (lf 2089183)) (node (lf 3277079) (lf 9002749780780306956310) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 9371702679952213475356) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 7822284274044454305838) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 10402594886) (lf 7449927719) (lf 7449927719)) (node (lf 3211609) (lf 140748628885542) (lf 3211609) (lf 3211609))) (node (node (lf 57727112241189) (lf 6715371534432717832222) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 112162400469046) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 747672310303211528) (lf 17114718383) (lf 17114718383)) (node (lf 878296495806578716) (lf 130849266335814) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 1204359) (lf 878297595452440606) (lf 140753058463824) (lf 1204359)) (node (lf 127554691580068) (lf 9371720695450234617886) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839167571) (lf 112163071557696) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1098953083654373384) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946263563) (lf 864790095440904244) (lf 1946263563) (lf 1946263563)) (node (lf 64325255864357) (lf 7822203205952626606120) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 1153060609606910172) (lf 1044913185855422478) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 137999715860516) (lf 942147) (lf 942147)) (node (lf 3260711) (lf 1107967979624726550) (lf 3260711) (lf 3260711))) (node (node (lf 319523) (lf 9297942725255005323292) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 9371909855430677545006) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 138004279394392) (lf 15638241481) (lf 15638241481)) (node (lf 3309923) (lf 107757508788280) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 7315234859) (lf 100066161770526) (lf 7315234859) (lf 7315234859)) (node (lf 117112149942421) (lf 9372081002112122585152) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 738667309400621068) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828892453707914) (lf 13087719478) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508503) (lf 7822284270745919422504) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 137998105182220) (lf 6241820701) (lf 6241820701)) (node (lf 17249067233) (lf 738671708118220820) (lf 17249067233) (lf 17249067233))) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (node (lf 17114325175) (lf 109962706092076) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 16844898360) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 90164651556900) (lf 3375425) (lf 3375425))) (node (node (lf 125906229469349) (lf 7896071240443822080028) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595131529) (lf 8265006135112823734324) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 140754334613612) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3309935) (lf 140753058463800) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 8265060166213724373022) (lf 7449468943) (lf 7449468943)) (node (lf 65426780905495) (lf 9298167931624653324364) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390070) (lf 1044912086343794700) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 122889) (lf 1135012670153392192) (lf 122889) (lf 122889)) (node (lf 31339772813353) (lf 7896161319033439420456) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 1044916484390305812) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 9297870667660967264284) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 138001863278660) (lf 15906676901) (lf 15906676901)) (node (lf 3195211) (lf 1107975676206120996) (lf 3195211) (lf 3195211))) (node (node (lf 100617059360903) (lf 9298113862040845713436) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 139650057355316) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 639585919246123016) (lf 139104127393965) (lf 139104127393965)) (node (lf 3441021) (lf 1044942872669519940) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11342520453) (lf 1144021519279570988) (lf 11342520453) (lf 11342520453)) (node (lf 368681) (lf 9372080983420424912926) (lf 368681) (lf 368681)) (node (lf 1549291054346977364) (lf 139654889193596) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1040507) (lf 675618015336906766) (lf 1040507) (lf 1040507))) (node (node (lf 10182981059645083369476) (lf 963882476215304259) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 7527055302971760164908) (lf 1466523) (lf 1466523)) (node (lf 53332690018385) (lf 137998776074262) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 8707610882799672016918) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613777399822) (lf 7084324429206577840156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377182341) (lf 9298023799943902789678) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 138004547862598) (lf 16040927463) (lf 16040927463)) (node (lf 3359067) (lf 9076680881059448520742) (lf 3359067) (lf 3359067))) (node (node (lf 31338833174537) (lf 7822176178857304195102) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464460) (lf 9298113876334496874550) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 74772159856648) (lf 16040943791) (lf 16040943791)) (node (lf 900805692213452828) (lf 127550328864838) (lf 900805692213452828) (lf 900805692213452828)))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 1108013059601662022) (lf 155655)) (node (lf 31338833158153) (lf 9371702681051725103134) (lf 31338833158153) (lf 31338833158153)) (node (lf 15973728458) (lf 138550679928886) (lf 15973728458) (lf 15973728458)) (node (lf 16040960233) (lf 882780299124572168) (lf 16040960233) (lf 16040960233))) (node (node (lf 1006739467) (lf 954858784151683107) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 7379472340983537303592) (lf 3691421747) (lf 3691421747)) (node (lf 761931) (lf 85221278416904) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 1153012773601722382) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283283) (lf 1135019264605519939) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372394033306) (lf 9297942734051098345516) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457315920) (lf 1130534358420930582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 1107967979624529942) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140077751713934) (lf 94568469331996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 9371846805035894243374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 17180876870) (lf 16577781927) (lf 16577781927)) (node (lf 3539291) (lf 91265371340838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 900806791725080606) (lf 1108015258624950360) (lf 1597579)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 116561118134336) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 140746615881736) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217805837) (lf 12080144436) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 7379508369780556333096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 698139315498287116) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 1044913185855569934) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10256632915856606773254) (lf 14362894422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309023) (lf 100067101294636) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 140754334023716) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1107967979624792086) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 9297969746852769595420) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 139649654702126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 17181925464) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 127550328717368) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 1144003926154002462) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 7896071241543333707806) (lf 130303739125925) (lf 130303739125925)) (node (lf 990909030104334484) (lf 117661166649416) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980628) (lf 76971183112204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3154370575) (lf 918839882200670272) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730988573316399126) (lf 7822320299542938452008) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305037) (lf 1130533258238197772) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 8560036929110215540756) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782210711) (lf 1144052856904466556) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 138004547862584) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 882795692287361060) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 7527172387765978988572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15570903176) (lf 109963242962996) (lf 15570903176) (lf 15570903176)) (node (lf 139104127639725) (lf 6124949611188743929864) (lf 139104127639725) (lf 139104127639725)) (node (lf 3228023) (lf 1044942872669372484) (lf 3228023) (lf 3228023)))) (node (node (node (lf 4764917767) (lf 864785697394393132) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 116558836432926) (lf 131403384938639) (lf 131403384938639)) (node (lf 135254830145746) (lf 117661971955796) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310323415) (lf 1062926485121794060) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 663561) (lf 1144021520621748288) (lf 663561) (lf 663561)) (node (lf 1405158271937314856) (lf 117659019165736) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8523603999) (lf 137998641856532) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 1098959680724205588) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606868) (lf 7379454319987958022172) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412128261) (lf 7527082325669036064814) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 1153049058962374692) (lf 3457357) (lf 3457357))) (node (node (lf 8486285992611741450374) (lf 123155772080156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 6125057697579801018376) (lf 17114718443) (lf 17114718443)) (node (lf 3383707) (lf 140750642413636) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134996726765027356) (lf 129749620555856) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 7084324430306089467934) (lf 7046897705) (lf 7046897705)) (node (lf 15973728398) (lf 7822320312737077985344) (lf 15973728398) (lf 15973728398)) (node (lf 140753462198504) (lf 1153029265873731592) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 94569274638376) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608356753915930) (lf 85221278613512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 1062927584633225230) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12147925125) (lf 1144026468625399884) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 7379508371979579588652) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 140754333909014) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 9076680872263355498518) (lf 3178789) (lf 3178789))) (node (node (lf 1581215) (lf 7084333436405832597532) (lf 1581215) (lf 1581215)) (node (lf 98531217821732469624815622) (lf 9298077843139431333934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760168) (lf 138004279394384) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473761) (lf 1098969576328855590) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 954849988058832926) (lf 1153055660595642472) (lf 1409359877)) (node (lf 15772000427) (lf 7527082316872943042590) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 117660629778496) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 639588118806249484) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95118293049477) (lf 864791188510081078) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566751396) (lf 7822239234749645635624) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810525) (lf 1130494775330652172) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 6051207677487115059220) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671546515) (lf 1135030262339436640) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 7822284272944942678060) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 137999850012710) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 9076861016248450646038) (lf 3178809) (lf 3178809))) (node (node (lf 88255274414894044227608610) (lf 8264961085922410414108) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 1108013062084804712) (lf 16040943787) (lf 16040943787)) (node (lf 3309933) (lf 5906235448) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221601413) (lf 900827139132686376) (lf 13221601413) (lf 13221601413)) (node (lf 129753983303820) (lf 9371810767442782191646) (lf 129753983303820) (lf 129753983303820)) (node (lf 1098999269653250196) (lf 9372081006510169096264) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 882782498147827724) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96217938911367) (lf 1008911880586788928) (lf 96217938911367) (lf 96217938911367)) (node (lf 855784546461073558) (lf 9371846801737359360040) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353237) (lf 747682759824424974) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 81369766494228) (lf 3219847) (lf 3219847))) (node (node (lf 10134659209) (lf 6715326497336932417564) (lf 10134659209) (lf 10134659209)) (node (lf 17181450430) (lf 9298113870836938735660) (lf 17181450430) (lf 17181450430)) (node (lf 6778560549) (lf 138005219033144) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 1062939679261245476) (lf 3293509) (lf 3293509))) (node (node (lf 88859811084653856798556166) (lf 7822338307344378200092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 9371864822732938641460) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 630578720528236552) (lf 15906676909) (lf 15906676909)) (node (lf 3342711) (lf 140750642266180) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208302727) (lf 963864884029186092) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 9298122870339612098590) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135254830145686) (lf 9372081013107238862932) (lf 135254830145686) (lf 135254830145686)) (node (lf 1144050111280365782) (lf 1044912086343942156) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12013707411) (lf 1135017065582231619) (lf 12013707411) (lf 12013707411)) (node (lf 516123) (lf 9298167911833444024360) (lf 516123) (lf 516123)) (node (lf 1827031) (lf 1130531059751780372) (lf 1827031) (lf 1827031)) (node (lf 3162391) (lf 738672807629848598) (lf 3162391) (lf 3162391))) (node (node (lf 14832345237) (lf 8264898035527627112476) (lf 14832345237) (lf 14832345237)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535)) (node (lf 3408215) (lf 91265371144230) (lf 3408215) (lf 3408215))) (node (node (lf 2751782949) (lf 9372080982320913285148) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871749) (lf 109963377180726) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958119) (lf 1153011673687425032) (lf 1958119) (lf 1958119)) (node (lf 3539327) (lf 5906235462) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 1144021518205829148) (lf 17180590160) (lf 1335429)) (node (lf 128104447402121) (lf 7895981169550786134046) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 7822338327135587500096) (lf 6510223437) (lf 6510223437)) (node (lf 17181819112) (lf 140746615734280) (lf 17181819112) (lf 17181819112))) (node (node (lf 13624270987) (lf 1135002771931029550) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7084333443002902364200) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 1130531058946473992) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 9076680867865308987406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108525670533) (lf 1008922877850550356) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 98967589650476) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 137999715713060) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1062931982679851030) (lf 3326245) (lf 3326245))) (node (node (lf 1843393) (lf 7895990175650529263644) (lf 1843393) (lf 1843393)) (node (lf 48933166964805) (lf 9371900848231422787630) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353596925313064) (lf 138005084799056) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3162467) (lf 1153049059096592422) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483134469) (lf 1008893184392585246) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7084369466302363254814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762089264516544363790356) (lf 9371954901322555981888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 675616915288408076) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 774704907278172292) (lf 12214255651) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 9297978760649094119464) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 85221546967052) (lf 6510321693) (lf 6510321693)) (node (lf 17249067261) (lf 9076473705580984451092) (lf 17249067261) (lf 17249067261))) (node (node (lf 12282224791) (lf 1144037463741677664) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 747687703466000420) (lf 3391803) (lf 3391803))) (node (node (lf 95119098552453) (lf 7379562406379015110684) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852041) (lf 7527136372163099492404) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792478765) (lf 1130537662727225452) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244399) (lf 134148203937848) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7231862348606289805445) (lf 1008898686447255592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 9371846796239801221150) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 9371900864724097204300) (lf 48934106488855) (lf 48934106488855)) (node (lf 65428660084791) (lf 1153029266142167052) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 783713206178758790) (lf 12886237248) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974220062870) (lf 112161460944936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 137998239318030) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 882786895523250196) (lf 3350935) (lf 3350935))) (node (node (lf 237595) (lf 7895918118056491204636) (lf 237595) (lf 237595)) (node (lf 680003) (lf 9371909854331165917228) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 107760394485828) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 1062939679261327396) (lf 3260743) (lf 3260743))) (node (node (lf 127005338443943) (lf 9298077833243826683932) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 123157382692916) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 1152998479547695112) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375485) (lf 1071964470836330564) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152082650513412) (lf 11543273516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 385069) (lf 9371954882630858309662) (lf 385069) (lf 385069)) (node (lf 53332287348809) (lf 138553498501216) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050110474928310) (lf 666610813934665742) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1220629) (lf 954875276826345507) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 9372080988917983051816) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 140754333892628) (lf 1826975) (lf 1826975)) (node (lf 3293463) (lf 747680005273993238) (lf 3293463) (lf 3293463))) (node (node (lf 10551816850382935736334) (lf 6420241642551826022428) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907571875973) (lf 7896071250339426730030) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 8255111238) (lf 7986798663) (lf 7986798663)) (node (lf 3277145) (lf 882796791127900198) (lf 3277145) (lf 3277145))) (node (node (lf 3825541159) (lf 7084306415907579953182) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472097464516) (lf 9298077847537477845046) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958063) (lf 747672310840082440) (lf 1958063) (lf 1958063)) (node (lf 878297595318222876) (lf 134148203872326) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1335431) (lf 810734798842003486) (lf 1108015258624950352) (lf 1335431)) (node (lf 1044928033423917192) (lf 7084333437505344225310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 9298077853035035983936) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1107960283043332104) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167489029) (lf 1008905279020490804) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864341) (lf 8264925063722461151272) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 1107963581578133518) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7379517379178834346028) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 140747555340310) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 9371729701549977747484) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 138004547862616) (lf 15638241449) (lf 15638241449)) (node (lf 3178857) (lf 107758045659192) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 9297978755151535980574) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206597) (lf 7896125307828606435400) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 738667310071709708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828892453707908) (lf 1144014369366499382) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633258007) (lf 8265006128515753967656) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369933) (lf 85221547114508) (lf 8389369933) (lf 8389369933)) (node (lf 17249067201) (lf 738671708655091732) (lf 17249067201) (lf 17249067201))) (node (node (lf 14429905047) (lf 17046683715) (lf 14429905047) (lf 14429905047)) (node (lf 12819226783) (lf 9298059827641410191404) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 16844980280) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 90165322645540) (lf 3408193) (lf 3408193))) (node (node (lf 99517413499013) (lf 8265006121918684200988) (lf 99517413499013) (lf 99517413499013)) (node (lf 15570903236) (lf 105565196386356) (lf 15570903236) (lf 15570903236)) (node (lf 16980484331) (lf 1130538762373087342) (lf 16980484331) (lf 16980484331)) (node (lf 3342703) (lf 1108015258624950328) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1543626759) (lf 1134999476013858856) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 112160789856286) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 9371954907919625748556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 1062926485121712140) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 663567) (lf 1135012667535679552) (lf 663567) (lf 663567)) (node (lf 35737953558569) (lf 116559507521576) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523620447) (lf 140754333843470) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 1098959680724058132) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 9371657643955939688476) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 138550008840236) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 107758045659163) (lf 16443547845) (lf 16443547845)) (node (lf 3244363) (lf 140748494864420) (lf 3244363) (lf 3244363))) (node (node (lf 127005875364007) (lf 9371900838335818137628) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 9372080995515052818484) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 639585919782993928) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473789) (lf 1062957271447437380) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13490004101) (lf 864786796906020910) (lf 13490004101) (lf 13490004101)) (node (lf 532525) (lf 6420241649148895789096) (lf 532525) (lf 532525)) (node (lf 1549287205854937160) (lf 698134917183275016) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072827) (lf 9076473702282449567758) (lf 2072827) (lf 2072827))) (node (node (lf 10537312403) (lf 1008918473160097859) (lf 10537312403) (lf 10537312403)) (node (lf 2056371) (lf 7822203208151649861676) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 1130511268676403222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 82468070162454) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572064459407374) (lf 7379472334386467536924) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 9371810776238875213870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 138004682096710) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 91264834388006) (lf 3391835) (lf 3391835))) (node (node (lf 57728185999399) (lf 7895963155152276619294) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 9371900852629469298742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 74772696727560) (lf 17114718439) (lf 17114718439)) (node (lf 918841536836894748) (lf 130849266401350) (lf 918841536836894748) (lf 918841536836894748)))))))
set_option maxRecDepth 524288 in
private def p30824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c09586f50f761d5c1c7857301ba3d641338e808dd30954374873b0f7e037474082671eb2169c2b985e48dcb012c06e91551d010dae02e83531a36346406e80e11d0238fc0478f530b3e168c8ca8f47006601dc37287d50e960dac1b683db085e3af48cbc16d009602e28cac08f034a0d640278383070a00ac1f983f1084612b42778185223e13d40e98672a30f3d1c2a48f5f1ead45f602e917685930b2416583068dcf3d6c30e85150a221ba4373873b0f121d6c38f838f22fa114422b91871e6d464e39d87cea3231f543cc851ea31f06940f4518d8aaa16928c5c20d1e7d441e0ce805b0af315e488351898c3a1a4c3234f5f8c1a3d7a8c3c675059a3bba8c2c6fd0e11460e11983068f471e8c3a55181833a15ec0e8517f8fb61e34280517d86a606742bd81d1071e0adc2288674a2f71ba48bcc73b0eb6440a8bbc3530aee11541c747a98f521c828a3c2b9053e436c8a351758fa61b8c03b51738f121c7a8b8c53f0b2545be8b48592a2db164c8b5d10122d3438c3cf5167805e053475e516584b6073a8b1c5310c8d45861a8854b085a0db2237c0dd1d02443c12f912b07ea09321c5c3530eae0e2a236c46d093611ba8afc41f08d545760a98ebca2b710bc1b65159a2a2454e8a9812a8f2f0d643cb5157809645560b6910e8f531cec3d4858ea2a7450c3ab51518aee11741c7514fa25e01743d3807705af1e2437342d585aa0bd416b514d8086447286fc19b21bd452e323828d0c95451e0ce9146a293067415d81ff03a243c42ca50f9833a07f40e790f900ed451e2b7806503a145160ce80eb05720744095871d22871eec37a51418376046c15a513f82b219f426f832f0d4640ec0bd513d89de119a89dc13909e611aa89cc10d09a2112289bc4f50be61ab2843c341210d44d6187830906162c62899c49709220cf43584651879e1022325c6510a46192a898c40f080e025c06b512f8ada164a896c563039110f621e84aca257023c05b51298c3a1922893c61d0abe1922892c339059d448e30e9114a2430464158511f811e035a88ec08f017519de340867f0d9119ce339852b0ced446e0d281eb8b0e07aa88cc3332115445e1ac84c5098e0e1a162c2c50fd71fac396c7d10e5944562c186a90ce1444e1268253045a02e2888c6710cde0b34234510f811e02e2886c16102b602e2885c4210c511f0e3ea87c2a213069c116802aa20f0aec0e85105803e14ea881c57b22030d4c1c650ff86a601a41c750fd85120c1a87dc1a50b0a14ea87cc7450dc543de2758408a1eb01ac86c4dd581ca039c6ea47a38faa1b92394c7a30f921ca2879c1cf21e31d143cf47278fa61c9a877c7530fa61b8a876c3b9073e3232875c22b04d1352e6a5829b19e51f6621a87dd0ed71f443b546db8fb21b6c874c78d0a05439e1a8836aa1cb0d4c1c450e38fa61d4a0d8c19b03611a2e33d868a8d1319ec344461f8d06187a870c3510a860eac1b5461f8c3e12b286fc29b0a8a00ec0d950dd8a860ebc2c950db85ca1c643e9872ea1b308ac04a80d6a1af190c34d50d5827213cc0c340bf89f20d0c35940bd817a004c05f50d3899a0dbc1fc50d18d0213c433586b0a19f18fc31c853a890f0c642dd868e87db1e443c9874287d30fa424383eca19b0cdc35950cb82ae140c21881668d3b134c34e50c98cfe1a6c34e861d0ab214ea367c05307011b3600786cf0d99431e28286a5218b1f943c550c386821ad2860c55506fd42fe2b48594a17b15140d8443f867a1aba21dc43b087e12b285dc4fb033142e604a825f01ad42de1488306a16b0a2416847778e221cc2369c6d30eee11fa0b9c15b02e540d681a89d5216702944c346b58d021ad2399c7bb0e6542c61ac81a300aa00aa857c2a9060d42b626684aca15742a42c946eb800e000437547b38fa61eca854c7110f41429e2b1805507051d3e3c4874e8dd703f4375847e8e2f1dd4388c7d50e2103be07783068daf1b5c38b409982c20262852c41f0295428e3d290a18f761dda83dc29f17a11c1e83d8706a13f131c84ec3cf07f142468488706a137178413746e18e0e1b843c58504a1331a040f585850b0e1ad284bc58703d142560d281eaa127035413750918fce1e2a847c103022200aa846c0d5211708ac1375089899a111a843c68109ea18143595085883e1132376c7bb0dd91eb63e487aca0ef187432346eba0ee1baa841c67f0d3942063ea874a8edb1f9c3b6507f8dfa1e3283ed0410f1941ee3f387d6a0eb41d4527819312bd41d60c790748e2b1d3c3c48714a0f3134c1ff50778faa1dd283ac18913891abe34086aea0e7164c838c74b0faa1e82837c72b0fa21f72836c22b04d541ae2908670a0d31b743f05067813641962d9905ca0c7160c338506185f609ca82fc1a703520c1a82ec22b049d416e1e984aca0b319fc2ee869ea08f19ec8235057a0920d2a82ac73f0dfb1f6c37e5053836a092a828c35b06ba12b2231c41d08c5413e144904d84560c1a825c1570986059a824d0410e7d411e261868c8f2f157c1c247458fa61c6236fc6df0e891b2e36587970a3d4116076802aa087107c22450418fb61f6281fc73d207b1f9c383503b8fda1c2e3c9870a8fcb1f9c3f250398136093a81bc7e50fce1cf236ec6dd0e0540d605080a3168d14260ac84e1064605ea283c509090a141a819c3d5080d) (ReplayFast.packedGroup 6 0x1de23acc7890eb11bde3c486f68ecf1f043b3472b8fa21caa39bc7db0e6d1b663ed86d880831f6c02047638fb61d8a3aec7e70eb91dfe3dd87ca879b1f241e647258faa1c92114c7d50451147e3ce851e8efb1e6c28f448f8f0e123a3b0c781091d1d7e3c1848e8ebb1df424747398f0a123a39bc77f091d0f363af83cc8e4b1d741e647238ec20f32179c73905e51b6639b82f284531c8c11446d18e4a08a2020c6d90081003e368800e8dab1b54007510b80d24602881c3a522f943ce0d1912ca1bf1a0c88550d58d0244da868c069220543360ae90d48d3b19fc34e50c18412437a367c3590d9d42fe34090cca1730d6486050a780e642e207ac15f01e918a63418628846f069c11b46ad8d021ab2358c6810d611ace34086b283cf06940f341e5834a07920e4c1a30391071e0d181c68387068c0e141c5834607120f1c1a503c50e061ac8380870f0d641c345b18d0a16c234dc67f0d351a6633f86988d2f19fc34b429583520a520c3c15d030d1a7e33f869ea08f0c6c823438386b20e0a1bfc35906fd425e03a9096a0b313d43e7504f867a434205fc681017d3d761ac90a69eb7134c82c4f538ade0e327a5c2fb05ee0b421c4c56d06a645bc1c44f47883e119a777c12f00550e361d7917a80070e340a88eef0006019c7a54f3f80de020a79bc5f70c253af613d8b849d0300f48ad45138ab6144a3e9c339209d1c0e38182f30f261ce2390c73b0e411d4e10785908af307fc2bc4003871a054c00146f587a60ff223fc1fb033a42fc12d90f2870b0f3c1fe41e98b064572001cebd00063d2c2b68f3f1ea607a479b81ff22fe45120f4cf4b00063cfc7a983a31d7a15b41a9838d034a01bc8bf8eef01d6115c740838f1eba1d4c3ab85870fa61eec3b986f508fe0dac2158431085e0adc7ad8f4703d2157c1ac804901020e128bfc151071945167778457228945ee01e90dd20e2456a8a3c1ff228d1be68c986f8a12f069416690969d030d4c7405175894611c2373c6e7025545ce27b9171879e101a8b5c43522cf1e343b4c7db0ed1456e1a8854322b53d7e1a98f5ea2cb008c08e444189ee066221ec44108790db61a8836c83a306740e84579833a15bc2bc515d8d5219ba0f5c075034a0b340f551598ab246228a8c56d2201436e0178076a18f03340154f5f88ae0e3a7acc19d22c93d5e04984ac9bd710dc8bf8768871b0e347a546e38ada45aa1c6cdeb00ba000c1d3856d06a61b8c1c64f558ad616423e7c60521851b8e00183a70ada08443ac87530f121f4c3d386e300ee3d7c8b88f568f33179428f87b50faa1e623e2c06522891efe26684488f6f137c863400b8ae2002a3d5c7d50f55103e1e784ac8817102c24e840e88df07f415d90db08dd1cd63e487b68e4f090c2a483e507e1000e7a580031ea63cfc39a8f37074a37ac39381f70af601a422b914522b91d2e2f287210e761efa39acf5300063d541d283971bd61ba47a340598fce1cd4179400b8b4e197c3e287cf0faa1cec3cc86f90a3e002c095400380b2000a377c4eb0a1d0b0630e866e80b33d2c160806f00da016479b857b1e7e3bbc1a9874a858337ac7a58059058201d479b814d1e7e07f475e802f1eb10b066f58f3f1e9601647778f5308ae1bbc1608f368ddf0d4c37742c1858237aa740c45d057a4562377c1fd0af61bbc22742c180e60b02227c2b92301112e2258493089d00b6034802c9c7f01a48ba846e8dcf1be439d877a80073d5400186e71bd534661ac83848ddf06141c746e79e961b9c29e86ef1a320ef48c34d199e7e16942c08d191e6d1bbe37787268dcf1b9c3934d1b894612742334d1983ee2b2a373cf3f1e960d4c03386e71e6e15ec3a5c2b91ea6115c1c787590f121c7c0fb91808e930bec13446e79e961bbc0338353034a160437481e91e8e0adc3738f528ddf019c79f835303da085c79b819d0af60ae437781d08dcf115c373915c8e4f054477747198e4e1c62377c7210e761d6c1c784571ea51ba62c08217077a4632373c03d085e03ac1b6812b0e921f4c377400380063d52372c2bd0cbd15e615c81d08a97128c233451386b2013c8bd4003a316000a016d177030a11ba001cf3f005a3d2c06e8e8101c238fc7a985130a22346c68c85791eba15fc0018f37034a152c0f381e904be0b222bcc05d22ee11543ac87530f121f4c3e686e30cbe01dc15e91988a9716047a9805d0a7a346c68c85a3232a3d1c019854b0dce01da2bbc3cf081911be0ce857887e71d2c21787d50eea120a1f8c5a70b790dae075812a805b462c0168f4a8583037474040f18a5a14bc015402d80ba0dac7ae802d1e6e0b04777916701e10b061a982c122a246040c2d1730eb103c61b58f5d00ba1ba42bb402d86d63d740d2805d1a36346406e80e11d0238fc04785770ea61f4c371919b005a00cc0178f471d7a0d64372816d00560fcc1f880f1095a0614237911ea337017403b45778aee44028bdc3f507053d7e0708e3f006600bc7a38ebd07ea1b921b5cf5f06d545e61f983f109590dae7a5836b1e6e016c7a9917b1e7e016c8bc515589de12b2001c00322a945e603b8003800645e48ccd1671ddd45e602d82b908ae04ac1c5c6f50f760e2a8bad1790e41455602d8f59a2061ba68ba875286d73d2c0d28f570afe0d4c02e836b03ce07a415b82cd1dde1ba403b80031ea6)) (q (ReplayFast.packedGroup 6 0x9aa91cc3410d6548de2c381e4a46b03fc919c42701e948c6249846a82ff139c197865b02fd489603981e28fbb48943ee522f865e139c352409987ae0262916c55d038947b607b91ec82ff0494353903b02fd426e060909a838715740e1522b838648a62b0855d0d3d121e25f8486854718d4151522781ee10da912c76b0871488e0ee9124a443173c2e1853aa43f0c94351521d862a18d434652198c0a486290dc22b24330d041375217836a0ab290ac1b50435484e14482b0a42312741fe5049a0921a32907c55b1a3148360ec82cea4171124904c4a307f91fae3f586a285470c54151868ca3fb13248fe52078abe0e0a902c1e50bfe102a901c58503c948063f286a4a3ff108c07a51fd8d82479a8fdc24b23f315740e351f78636130c2d9868ea3eb042c15851f3836a47c4349824ca3e306d415751ef883e11a28f6c62b056147ae039802aa3d301e411151e78ba6420a8f2c32f0d46478e81d817ca0df187c32642a3a0de0a8a8f0c2fb0499477e17b824ca3bb1ce43f651db8ed610d28ecc65b0d451c0638083e682d703ec0b547018ece1c023efc56103850fae3ef876707d5475e08f91d58ca60b4a8e9c1d304d143be02d83a50af601dc877838ea3a3011c0e25161a04e0a741724715807e409c38a916082e3012c08e815b02e212b28ded0fd0c99099e0398266a303114415b9180a15f004c04a90af038d437603991bc8b1f15bc86e402f805e0ec42c751cf809a0712715c5631c55473610a81c6a3970c1c3108294a337158c02a91c8a2ab01442b082ab038d44b60278380a153158c02a8386a03f08dc18345af8b5e08da715c0551a311bb637681b281d303a471580e7203d41ce029912ca06308548e54f598aea3d62816c16d2255409e14e854d0365402608982b09fdb0f442d842e58eee0b92376c6ed01f93efe1cf85909f3341cc8734f69807a0a6c0d94f2f80ca0ae40e84eeb8ac2071a756c03f073206cc854912e9ceb0a2419c82d29b77044c8214db9826603d23aac55703891d4620f91548e6313341c246d7807e153c2c7829b0ea21b5c0d9458f885e0db2074c15101d23ab406f901e81d3473473a80431e5e409c03580e901060e4c2c78f9900ca402422b857b071e1d6c390919b1f7d163e2c790088e5f0a3c169458f80d603a48de9031239a39d402180830726023c79790271b7636e403384570ae60e3c3aa90810b1e40b41de91cb0b023fb47b481e70a9e00fc873825f07b6093405d458f8b16184a074c081204e473473a80e91f7d15e622b839d071d03a60218f2f01d23da40f685790e621cbc39987110e8a1e942c78eeb205a085c7cc910b20113bae7758f688b1f01ac15b82b91f323cfc133902d206215142b4858e8af33da40f68579056e473c15c902d042e3e628e7cf6903da01ac2c58545043a099c81885690b1e1e843888eeba1823baa2bcc2e505363baa074c1ed011e01ac10982191f7e3e6481680650ade15e415c871d0e8a450c3cf90dd1fda42c4074812b08ae40228e6c0e5203d472e2c085572393463c0f381c70fa607128e3c563038d47162b181c48da71b4c3ab50cb89de15da775c1531dd51bb63768712880315bc86543fb87f6125420051c38af601a412d87daa3831754309509da13a0f3c248840684cf099c8dfc585212946f613387d0a1f343e479c4f5f80ce3d7a8ddc78b0a0546e6198834ea36f140c8dac7370f1946ce14482aca363161c0f351af82da0ad28d6c29121bd46ae3f486a4a35308cc29d51a784de0bec118802b01ea469624d84a30819468e25084ab0811097612e85e48887110c1c3516d8ada150c8b651a189ee061a8cfc5af012208da8cec1310055466e0fb844ea1c30f7c8705199879e0fda8cad0a10ead464e3ce86eea317156c1c3518980ca15e23a3c75d0df50fce1f98746a1e3131422350cba1e2432a0f4c61d03d1461e2fb86149e7300e479c518183a206141c7517f89ee0cec0c3517d809245ee2aa8382a2d344048b48594a2df115c3e2515d8eae450c1b5515b857242628a7c09301713cfe10b8f3ea29315fc16047d58faa3d040fd8f32a28b111c25183f88b2f15ec0fb87c48b2b165c2888594a26f156c1c2512d88861e5a888c4f9030d345e1e980989a2b345468b84ac85b30bec16c50f9a0e242f2878d0f12179435e85e8543007a1e84840836ca197018412c856f039d42f62a18590a13343447a2c18522153ce61f090e08fb71f6c8684e818ab60e0a3f3c49b094610223edc75b0e42073a3eac20f03ee3ce23e8c58503cd1f2e3e58f4d072a3d223e5c3a9073a3d123cec4910f391f2627586508f831bb400747bb8e6a17923cec49508111e6e25b90ca8f27161c88847918ade45223c4c05b21f11e1e1d3914e8ea714fc3a9447f8ade11fa237c05b08dd1e160d29098889f01a42274783833642f2243c67b090d1e0633f90d682cf055c0b3417782b205da0bec15902f91a4633d8690835f066c0d741b3833606ca0b4c15702d105ae0ab816a82cb055c0b2417f82b205fa0bdc15902f505e60ac8178839b06740e6438f86a60e3a0e7c19d039d1a9e33e86a68d4719f4351468d8cf61a321c8c35307211a3e33d868e8d4b19f43524747875e3a02386c7470e191c163a387048e731e4c39c473b8f261e42368c73b0da11c8e3c487228dab1e2436a47798f12) (ReplayFast.packedGroup 6 0x4d56039918ea6a70a0413f8a8ca6a34714159534f96f209e455f534da1b2447c829534b851a0c1a9a4c0c702f94d1e29185210ce94d1612882b2a6870c1c82f822f0a754d061ad8406a67f013c1c3533d850209ec54f533b8c4614ea99cc06f03c54cde1b783f6a66b025411b533389f20d0c35a5331823205ca997c6630a754cb60e9808104414cae1178feca0af0c7c82b53298dbe0d2a993c5a30c254c96272817ca6471bf49565321816a093a2fdc5fb1fd94c7e05a905ca63b0cec183531b836a4b0415653038b464c0a98cc12509ca05ea98bc1b525820aca98ac4a307ed4c4e0de8222a623130c928530f851204dc169530d850209ec13f8af117462d740da92fca6170dbc2255309837a14ea128c2fb04a14c1e0b682aca60b17a42f7853aa6070204980c1b504454bfe0e092fd8456093297dc5eb0be214ea857c161215d1b8e1ca86e28f6f19f43db50ef8af643ba6b8c2131ae14a4e02d929280ef0e9403b4ead8a9e3ab27dfc56d1f7d43e61d590f888030eac20043f3875e0fca8b6c39922d949762af925ca26f0f3c89b446389ba118a97cc41f2479163e0ff858e8af3019c2bc46d1833e1b42114c19f04510f361aa83cc8e4b0d54392472386aa1c8a053c317014d4b9e27392e6a3b30ca48ec52f789d615da97ac4eb01f94af618d92bca5e7131c1c2521d897648728e6c55723994b6e27b92da8887157c22151c580aa4712978c4d70d3545f61de917ca1e7015487952ef8cfe056c34f85d70b8a12b4212853aa5db0cbc81e87e509ce4b9c0bd92eb8ca6047c23540a78982029a974c11702e54b9e19786a2a3db0c6c26186fd2082059c8f69046a5cb044c32182b0a5c7074c89251d989c6476292ec37f09aa4972970c4bd24a14b7e273903d0fca4b760bd82bd0d454ab626092aca5b70cfc06a8186a5b3137c2815137a26e0fe296bc22b0496093405780a90056075410e821b0c0e01ac13652d5a5a214ec341828d20994b4e14591eaa5a3075c2f8906ca59f042c15a82ad0c420a2c29d85f123d54b3615692cb8c1a4b02660c4dd096e140a65fccc1197e12b28bfc14722fd03f6263850e810f103424a850e806b021c01a80fca59303040be52c78a064b1686286a288c711cc23151d38672474a961c5f3017d4b0617d92bf836a09328f5c26b04de023c8f551e1a3c20aba95ec4c302d14aee17b92b98baa093a95bce7f1cfb115473e52b582d24ace38287e30d1d10f6029843d241d4ac62ee869ca55f1b840be52ad814605a2955c5f322e11abe1a085f50d5d4aa6156810522114a9e33b8d9aa2230d0c88852958ab24a52952c0330a861e1a951c0310a8a1e1a221c0530885466e2c3918ea20b13341e78750a1df3d7c0c28f2e9ae301bc2c3919a9ac32a8413d8ac09a17057c0b08d0a9aab01c40a54cd199a235d46b883a91aa933466688d61073a356a668c397072a362a071c59719a2038a81fc15108d5038e81f80e28fb701a43ed50db807e153c0d8503f82b6058405b8f698baa02e26c8c02122091f6e2bd87da9a87153c7b44d0b834601340154cdd8a86439a66cc2111a853356026855d04920712668c01125111e8e1df808281c7038c6c846ed8f46436a2a6c54d05421bb2662c30102b6058405c80bd009a093264cc0430105038e64c80e3198a0c041268ccd8956056c24c8161017a02dc02783f69933038c66284ab02be12640b0804d199a12ac250840900d6039c64c4ccda1620fdc88640e3999a038c64c4ccd81b6333466e4ccf89ce05f2666c06b2511332e2c690711e7132de261831b0d1d32c6092865b1a1532b681f834a9953056c0ae819898ff0d1c0cc47c1859e07dc15c8a9481fb1f0407e45978b2e31fa653c45721dd165e944806d00de01ac6548cd9196e115c0a98ca701b2334466785971995329e6588cad0b2e329a65bccb701b23352654cca901b2333266cccbf01b23362950c56d21794a7e0518a88a53b057c0b08359009200aa94dc5f704d5479627391e4a51f04fc0aa4c7fa51e31fa6a1c20d1a854a6629885dea52f01741c752958b5a43ea03bc05d040e01da949c1fd00ed03c60af816101e14a4629485de991f115487747af873244ba3a7c7af0e9e439a63fcc7f01ca323a947c0e701c232ea946c4e124b14a2e2c086128e971d2c0e75289a51212ac2508406a513468c0b0815d250f17dc06b528586460d2a855c58b04411e0e10290ab0f0545de0ec82208f03133c3c046d388aa1b4c8bb40a7814e05a2941c1d304414a0608981548b8317042e6853a8e830d74234472d8e5a1d0293fc1a7034a09a293ec4df0cfa055c25b8736a4f7107c2235279846209ba93bc35906b60fda93ac5cb0b7e14ea939c63b0c8214ea938c4dd09be30c2937c52b0a421932936c1d3224a088417d860b04d549ae25b9250a4d30f3c92e83f6a4cf12dc9289265a0fe140a931c4b724a2498683f8504a4bf16641df525d8abe41cc68c925b816205ca92cc17d24af424428152558fca40f4197922f02fa17840608410a2eb13bc8ba8410a4a7107c89fc4ef227a11a4329811f227d494618b80a102d1493e26f84e1149d49360e9826ca497076416a524989ae420a923c10b056949162b081c8a487075410d427189de1042136c27105ee09b2920c5d107ed48fe35e92398bea48e291ec10d088d48ee0e98f4b9e96))) (q (q (ReplayFast.packedGroup 6 0x3b614580ed0559472617d82b2a1270c3c3464b5d8cd61ad2581c5f30d69022613f808916062d64085828115da06d442cd3cd0559215e0eb859b16ba09b2044c089272102fe2fb909281130a04581867f017e02242e991e925621a649e293c30c76190442c885725f64e148e451e98ba60a0433f832523d24f0c99e896f15aa08ac82e830d255a0934026910d0dfa1f4c39f939d069547a62e9827b1eb64e3c0da93cd16b6093415693d3016602b40d3822f02022234939802b0b3647a29dec5e127794f362e992c0a793044c15a530d8ca61784353425184a20ab25adc1b504a52c0e0448c76817f02fc0448b5b16054b5e30190c70815453634f93d724e52d6e5ad93cd2492174c84389d296bb45341104b5b850209fc5ad86b7261a174c5ae4b5ba79231ec497893315de2d6c1a081b527564b5a9ebc23326d54d869b08468a7ab0f545d0c5f90b612c0e05f808916062e842e992490d6e4c329e9c22b23e54ec69d88a9e8d2b1a548289272a7a341649af858704d54f3e0dd82aca6fb06ec15a460186821804135858726651e163c2937d26654f26340867f18f54ece2f993b2974309ec5d053c78d6e421a05fc0bf01124f1c9e489d30d1606629e6d08718f54f2684393c918f54f1e04493c6a79713d42bb53c98ba64c329e3cc790d6e31da9e2c27b267a2c0c5d0869d278706d42e9911325824f0608782ac8d3b174434e53bf8baa093205fc0bf1605222e18692ac817f02249df819904f62e8c445888d174202fc2e986990bce17b493953bf811209ec5d186b717414ef60608576a71f0a045765385867e066296eca9f018e2802969d2db03314b3e99487eea4370bd417d92d2a3af4b9c84dd03b02f53bbe97391d702f524d627b85f712692fce24984a307fd274e13f8b5c811302249c8493581aa15da45ac1a926d11a2e2fa80be811324d43d882810112056c085868b05120ce43e991f5055a1a0c3428561034606d442c853b25f6077c836468b82160c94115830f13a606d4829868b248e093415680af0fae1f8c2ac85c303520bd436f92cf069622d496f81891071274e0859365061e2acc56a84bf03122804572868d13a618ac17a91f495cb0c9477749d382164d9456a84bf10ae1a3c34685b30c564bfc8fa82ff051a486a044c325061e022414489d3036a074c97182ad029e086a4e9c339045625bc83387e90e124e345008803a45e426c6674089864a08ac1878089036a414c126809b0b6617542e185cf01c6274c34787d70fc21f8c36e86df257a2fcc1a5880510064b7c96a833f12b102261928255061e25bc559808920ce0d2c3f4870923b22b9496d8a0109ce4b7296dc13925b5486e345885924364bec2d9938ea6af4e340cc521181364ad2833d0410dfa130c95e90670d1d4236248921098bf181484649358f62317c0ad810b26ae24d449b8281261a2bc42e185cf036a4b5417a82aca6af042c9b2815b061e1a041a085f5270a4e3c82f85b30b86173c0c493570502486c3f186df06964e7449692d4a4371a3c34584bf15a9317e187921b13d2130c98685b30baa1a3c62f87e10dba4ab290dc7b104560c3c34083410bea486c9d5906d034a0a049c293bd277e1f8418f93570dba22d45598bf3019202cc82953bf8bea0d0483681a504560c3c9de87e10fc61b7436f834b273a06d4829824d013616cc2e185cf257a038c40292d4a77b17d41a0906d243608ac82c858726be06d43459053049a043c2ea910ea777042c9b253af8d0a08bc183534989ce4d22777c7d70fc616a696f9328826b04d47774089898608e439f93af0dfa410495e92ad208e1a3c04485470b514ee603580828d1706d43455365816a4d929dbc959018e26629dac28d05594ece27a86b2825f04bc8ff537f81a24dfa345c2ad056a4b0431585b30d154ec650093a115c944e620f91388f6309ec5cf46d189861a3a2d4c5a90da21ec42de53af8e7e1cf433d815723da0a1402c53ad865605f2863c0d3218d4eae0af828b20994ea68f882ad0c5603dc08589bf274f130c18d939f02cd033e146861d23e1032606780c8a74b06fc08782b4a747045492d53a1818e0cac9925205a44a48125bcc27916f14e7e8349046a73b2bb416f8c0297e726bc9568bf2a73706fc8875399a23e004488e5389a4424e2429d527b86de49ea983c245260d4e5e8f68708a72b191c1585393820a0454015539184fe2d629c7d2ff23914e3609b92daa66f133499b532d8b464cb29c5c36f07f54e262ce8612a70f0ad48e2844aa70b0a242fa83410d0208ac826906d093212840718597034a430c2d98cc525fe49dc2fd932ea70710cc86b538185f60a9c125537f819600aa3c2c1eb0f0a01cc888537d84ce1e1403a8186a6f7026c95e537985f60c048d4537785f60aba064c0c900554dd60de808104454dce1ad8410a6e30a34314536f855e0ac402881c493a712fc26189d2a11b0d04846536d823213440b9824905694dae1ea85b0a39308ac836826f20ba09340d2808f00e633140da81bf239241342969369851600aa98ac4cd06de4c5422252b38632130c9599310a6cf09f455f536589aa05ca997c669265d4d8e118802aa6c3128c203535f84d64d54137535d804e14ea666c499095633341fe535b809e0f229acc10b056546a682f91a9060d4d5e191831f14752c0e13d827f1605) (ReplayFast.packedGroup 6 0x50a62d18616a84f1bf49285425a73e25baa11c61d20d6191aa10c4270959045608a93cea39f50748e782ac9ddf139c1978eeea83f1a0c1834eefa07a1f94777541d855a158415852ab89ea4aaaa0cc7630ed20f9c2468434a7b30f3c20685e927b1483619d920ca63b0a2498e5309a8324d22890c11922420ad41469308a8370f3c9e954198e160bcaa0bc2af0aba4dbaa0ac21d044601bc84a541189a6174434f537d821e4df2a07c0810b460882398c5b30e61502e1c283f72813013c89553f9973e09dc9fbc0f116b14fd688f801122554fce27c92aaa7e313341fb53df89ee15da9eec33727654e7e9cf9310919f1c1446753a9866e4ea299ad335060d407e254809707aa407a9ecc40d0bde14ec2e093d38abe0fda9dbc491088d4ec62528497088d4ea635f93b2a72f1bec196903d26914d3e0da9246a67b174c97e50558afa503a42cc1b502162162301d055069509ce88f8011221d078604c86030056078413952dd80d601bc13452cd89ee4142911c13b244503c60788838a5970bec154824ca56f4cf49a740f181e24adc0da91df8d86174c8ef834ea58306fc9ec52b781e2502c95ac33325531b0c1a75211837e4fca8f8c6bb069d475e32085d90d31466e273832f05120b444f0909b8ca6047c8eb50678146059281dc46d00de466a348c31b255903c634893dd01e20ccc6194c95841a08440fc8f70984b17849174b798bee09b2348c0f105ea2de40da91f1055a18ac9ee80f1192a0cdc17b8c770226042c81d8c25137e1c1425d831b0fc61a442d9824c96f34f740788c95066e2afc9ee80f1192a0cdc5bc4c95a7ba325407882f518ee419c0da93a8a0cf4f7464a934ea07703dc08589bf19b30c6c8254c9581e20cc464a82f705ea33640da9053049a0ab42ea9197003642540a985810445325607882f5192a33627b4c5d50c2938a6910936b0a7533660788335063a0bd463b8cd904f22e7a66cca9f14022bc49a4870923da064c4b74c95836a4f9410d4b99a7760662078c0f110734f746194805865e139c84d922e8b8738a41028dee81e32e640788c7710724ec40d28193100a170a49bc1530445170e11581b5049a16cc07185c290732e640788f6903be07740c9818f069e069463b92ff0d7e17dc88c80c1192a20e44028937065e333c5118708992b4fc434186850a75321e66c8c95041e321a7b4cb9901e2064c0c7822b18ee2e8c2fb9119018231e4539832f199e1c2451189e69747181482c858726bd2e6607885f720d92db6197903a94470c6c83349e185120b3a4d7c09b27f1234e18d84c32569233e3f18690911b3da4125416f8fca4762078d3dd01e2234c467816f269e06d44d7828903b2076c15689e1111a06624f0c11513c12236144815d275e47c40da93dd119e234c44681370446504416949afa7ba03c40b7934f036a233c4698a230332058c08589af055a088c14692c10b024882511d3dd01e205bc9a781b5111a288a0b7d3dd01e2233c469816f036a086c9e9888d033201e44f0c1b513c122360da93dd18ee054c0c482ad242226fa0b7d3dd01e24d3a082d37f234103c663b834f259a03c40da93b1031e2db414481d923e20ab43158b9902b64fd40b6811902de04148298253060644242d99159111a20e4828891705a6031c26d84bb023e05e4383868897330a241568805029a043c089810105a644248ac824c96db06d41a789af0446279c5b682ad02da18341294b6d836a26bc96582228d5719d435591ee935f06d40d293df00de4f4c84a934d0a5a26bc4f0d36920a60bec95449afa76e25644d7815108da278409292b71cf5288e111858127ee4252078d2cd18ee063c07849999912083c64b40f1869e064c5b6828901e20b4c3298b991332288c8f687e925ce1afc5d14b99869e064c5b6828901e20b4c13c8b98a46f182c2054b998ca60a249cb92dd140219ac8f28af081e30a2408f8075029a04fc09881e7055a4e5c29681bf221203c4183868104f226645118b99174647b4272832f0e1205ea5b6d203246e078c912807528121afc5b653f780e64fdaa09c647055d4b361a7940b036a086c966821ca82318742a9853aa76306d418d921123e20ab431580f7208e41a4825521189860c6c17d92c120a616cc90852cd836a054c966539792de4e5c9d8540f8afe1ad2a06d0d9223e093aa05cb9f281309e4576540789de101a9e9c1b5008a010c9e9540589de4d82a01c58700e6079a5b6d17516d950062bf8670a7ff01ac041801301ad4ff6882814a96db2db45cc8ba314464fee272832f23b2049484d4dfb9eea37ec1038f3aa7f31b7495e53f780ea46829fac1bf022a0ab29b4c0af26d14fce021824a8d4f194c35353f18fa64eac0b080e30b2e00ac2d980b319894fbe03890d8a07708ac134906d0182178481d8ccea7db4d7c2c0826aa7d701bc8d853e984de09a42c293e780de463a9f2c15305594da60b680a926d20ab29f1c3330bee422a96ac3930b25170e97f85c325a94f86111821d27bf01bc88d51bf80de46fa9eec347011140ee81d922ea41b051490653db845602fa97fc5cf25fd02fe19f80bea7b302bc12553d3a0a64f3617d82aca663134499853c589de0cf43358b02a417480c90553c3897e0f8c347539d816a13541c2538f8fce11a29c2d23703c601d4236520ba44a102a8f4c4cd2415)) (q (ReplayFast.packedGroup 6 0x138426e8a6ca92f09fc54751e3882e30628cec473184d08de0c4815b0be613d43408289067a0c1c82f86b50cc619a4a59933109a241448ce8237275e52aa11bc4f50be610340ad84f50d021344828833d05120c1c99880910be61ad482f84a307aa4cbc11b8645249a478a8cec289060e024482f9497059e5094038919ca96717cc27a833d0d6a1adc144810b295d4966270832324b152c674680dd1bfd52be158861d272952b60c0937f051647fa9cad41d272952ae0ad81192662134412290510566191429d4a7f84fe09ec1408a7ea9531adc2f9859f0c1a14ec32383d5239216c2a53c419082e3102a52c4dd08bd528e35f94a1966a09dc5bd547da30a4c6200ec01d0022047253bc325064629da368c31b0dfa410495e86d1013651f2a4fc10d02e552761c1844aa5f3134497c5497a14e0b226aad481292e14ea5d7d49b1aa92afe5d78ab315520b6c55f549b8046007406b533ba0a24cec256549985c230caa4bcd91004e035aa4ac295060d524e0dd807d0435511e312829482d70c4c25e816a8b5f04c42d742c5824a0b12974c4d1015e4ba28b2d165232d4d2619693488fbf0ce4a2341c38fbe070c34c549189de4bb2a47c45902f55236187868ea917013c88e543b884a12b2990c1d316f1426e2ea93208e5b0ce40e9832f09ce4b8c84d82d085870a1c18f943b0e5a0b0aa44c5e128d9521e0dc8252a90b157c3265483837208728dec55f23795206012801f01ad51fe302946ca8fb16cc129547b8c4e109c14a547985b650eaa3bc5dd28663d6aa3ac5d328661a62a22c3332889517e619945f180551ce14882d0a8e3074c19c8b6ca8db074c19c906c8c5310a43144dd7a8da03940738dd6a8df3a9406e8e20a8db39b40708e20a8d71a0c14983069007008c00a80b8825b40f43f28802825303646674007825a001c0945069a87a41a490e5469826e46823f7c31b0fdd519e0db807d04451fbe3f487ef2653412c99454658346069410e5463836e02cc1295461808602e2a2fc2db17ad301618f83251809491610e9245044151768918448a8b718743384b5d867a2d72a2cc4d30ba20e12a05c4d30ba20f3ca0554578d6e4b0aa2ac61d24de19c2a29c33903a6514c38587ed25ce48bc32985e11e95514e19784e7199e05ec060811f28a3474c17d92e2a0970c6c825473181361cc22d7c28f25c5098e13185aea89f03048e95245808e4912162c3290cb60b148ec544d83ba09a20e3c557038d512e81e8ccea89346146675447a07a1f9477782fb100551161158a230fd21c2440154438aae094aa20c5b307f550fe63d84a321a550f618984bd01f6059a151c4c301f60a8aa1dc31f0695200e1978802a87308aca1c5319864e4c62a1ccba30c0a41b2a1bc6fd02cd471e02a91c6a0971bf4820904b053e411a5d7d437175e0b845f3543785ba0b7c5de543586660d3a467c4c30636233c95e5433849e09340268eeaa863009400b80b8a85b1f54a16942f840a080c700542d84021f52a12c04d00960ab2345c6b70d15507e6018c790cb631c241cd2fb243502260448838a7f30a249fbc16d239d4f0600d801101754ed600c825ea71f009c00c80b6a6ef06ec9e052df86524b7c37d536389ce0cbc0bd535d8c86133c34f5351865e4b7a954c15324d9333e1978cce81134fe419992a9011149e626683ff09461132936c25f008e0ab2906c5f70aed478e08c93510899466e2ab85530569460e277938e96f303545bc45318bc2030413645298a6214a433a5049883e31ee1b79088986b16ec9594c258b0e19d253ad04906950226044883893d308c404c4959834e06941354937a18e27a2044c193011124ce9988119239d24be917832f09ce478a12fc2ad283a0712112c1d704d90506342918281e31f94612867d064e056481e87e5199e0afc0608059044a09ba044c141033202244df80f101122ccc61a93110e0a1f8c9fc8487126a306a0a0c25f05124fe4199834f0d7e4fdc13e8959125e24cc5778c7b03a64b8c8cd8a75126e48340c0814105620abc8e9805126c525669fc833312b20d3a4f4c26d24f2077401549378c5650940e992e3126e0b440a381e892b31afc14493f90666063c4ac862b056205340a9926d15d925669fc939f284a27a44ac81d3233524de971818124990afe19484e725ce0afc0bd425fa7f217dc9fb827d276a4fe4199834f0d7e24dc2cb942d15da31dc18c89e725664c442d9823d0b761bec12f89e702ae19ec199826b26ba0a14a17535d83ae06949a582b1055e0c1c0878101037a1a149ae941e84bf0bec9bb825f056206ec0de8153022608842d18d1907f6316aa17c05918f20ca4601542d866649fc137826d24f20bec158810f0202507e57681d5125a00aa9dad3f70c5650c249bc0f127f20ccc1a793b5279e44ac05b942d24fe009c0b0823124f24d2c30592fb037a24dc15a534b8d064d2a9e7c04b009a0ad29dad3f901e250bc9e7943327694f3e17d8231016e012c9e753b5817a0ccc1a7941f0446086c306859b0b3e182c0d2826f1fda44ac00c804b276a14eaa0fc33303460aa42b081bb225602dc137802702c2507c97d54338666010c89580b70bee49e2a18c9e7273e31daa12d42515dd50be0788b5904fa2bb2a15d42b04dd50b689580b7003608c493c942b84d216148c745af812a16ba9d1c4d52745) (ReplayFast.packedGroup 6 0x18342cc859d2686277454580c1069a063ca8183cf07fa101ca03809b093e128426d950b26aa41b4a0694d101ee2794a8694d5199e1c2437e816513624fec4f1550d8a061e2c3c6903d0dfa333c0b2895a93cb5404281878b0f1a40f437e816512be279498c89b4aa171f4ca69940caa13297c53c869112b54e766e480e51bf94d0e0c98440a59b2a94a5b8a068883486c80f8a8b019e13ec36485d30d3e190496683c3070e0f3c9ce8441080d4b3627d80cf0d92174c545869f0c76190433b859925965424a8592cd011e466405c52cd849e417417b8301045e4d0c9668d54aa170d641c383cf080e12849a182f7049a068c714550995161a7c320939d2a05541e25984b111f55416039940ca4370f1c80f921b22562a2c306859d070a540e1c383c0a9fb4d0445a521ba03e033c27d921b0786064c36494fd0c25486e306901f1516042c0b9911d079e49dc203940709ee4fe40aa825f175e06a490d550198ea11cc636501f878e407c0df860d04a64f36126804b2799407e1e384fb019e005c00c860d0b32167480f93d70a760a341e0805300aa0ab280fc01700322a2c902815d09ee101c819853b051a533c3648335203d533e00b8019152749cc34f4a8b8922533a541ca8315262a2c9fd89f09c03137c9634df98332060ca64905f2749325664a8df903f6083c6f84df9992a37e40fb8e00a9ff134c1fb52998a464a62a7ec5cb0ba20e1aa7dc4d70ba6174488e8172a9df13541fb54ad82b61b2433b84d7095921fe0f58466819f17cc067840a90cf18342cd859f27ae188a431c1a329dd08de051894a823713843708178819f17cc08d80cf046e1afc27a93410d0213ec0cc818102ba0d0c06a8113250201f4a5681a90a72149c297934310c621fc13b886690c709fc13d88628a6b149c29a85dea3a315748e84db9851636e2948c5212521046e11b86bf09f6046c0cc54f984a6093488982fb28494cce7ae9332a9ef191415754f5896a12dc25989d6a1bf18f486f54f3a38a4cce22382ab08894816009801101ad1aae1298a7e823717cc20580cf0d564814a6693b90236010c06a86bf055a0bec1258a7ea40b53c40674c0d882e3032355c0cf0be6034406a920509ea4d0499983430302044ca78807f295a278429c852f0d5553c608994c893bb12d425b84b113b953be0d2821aa9db3fbc80683a71c31481627a920523620cf435a454b8a96101aa75c55b06fd4cfe2ad933ea987292ca618a02a9d30cf43319472a9cf043c02b54b384fe52caa72c19901aa29fa185c30d06160c3c4c454e1808e020a848d09102f5033e2f980cf0815495e270925702f5537e05280a112a5533602393b8a99306040aa53a5821e04049bf538981020f0a9a2c55f0c8d472602780532689287ea668a1e819f17cc27a9171019d46760e0855323c14156306859f1a320fea3c2d19d185d033e35f8237019e42ea311c53b12b23552159c101021e431a067c23709ea17cc9a0868102ba0d0c999862320be033c3338661244240cc309853b0aae154c8898253049a012c8e440cf8c464e2427a82b301a2032c2f99341080e128c1a1868102ba417c9998181019e184c8ac93a500560a2ca6440cfa68e415433a80cf0b49188e9c484f5056603542f980d101961adc9a094e506861e149998529268e177c30990550b4a19d429c828d0c46524c01581352993040407a53898be64ccc1a1815d056613d49a0868129c2417ca6486670cc240cc9c454c98d6e17cc9999347068613d40c094df0cea4154a648387077d537e14694df02a652baa70c5f309ea5384a72d4070946538e09c8468a9c30acc06a85f3266614a435b93470bbe184c35f85a314fd537e1e08155021e0e1a159c6bf046e0acc85d54d380e201cc4f054a384fe27c2159c5f309ea0cf435a86690cc60a249a0823702ba528c05e910f28624ebc02581bf24424cbca6982b2a94705742f984f5067a1ad4334866305124d0434094a3275e417c910932f2886184aa51c0d52945531625a84b314c108de11b94c4a9bb12d4849548b84ee2dda11bc237031217cca6d933102b613d434084d120a20464a4592e929ba0d049d5905f218d5376a68911e983f12d42598c1ea9b713d4203548b89460f3ca4584469887106462154d98e76141211bc237298b17cc2054a97a98a13842824a8581ba037c70c4a1f941e09dc50f4a7f94fe2a5c13c8a84a9af50949e7914b0ab2534e2a98612a87314ac2908646a827068c0d49412974717549ce4237974608dc0ad86b70d02534c1a09439209a4bfc0da914b248d534e0c4810b0be613d4a6954d594da11cc53354d3a2625346038806b02a9504e29c852728252e8e5d18341031217cc27a810b25564e640b994cf892a101aa54c27b2951533613f827b1411532e2708323255d530613f8a1893ef53044fb54c980fe0f1aa63cc2708f23042a62ca5f1432121c53c54c385be28f2a60c27d141d52fe20b89faa96f0cac9464ba38be613d4340815b20be08dc0c4810b296e0bec145828d1746528c9a090c6a947528c13d94bd84fe2c12a5dc275143152e62ba87c4950b09dc54254a98832105c5c04afb882e2b1254bca9704fa2bea5d1c5f309ea1ad400980190022035c1358ba30b0e06ec03e94a9044552de08585f309ea1ad435b94aea96b12d425984b118a952ce1408a8ea957)))) (q (q (q (ReplayFast.packedGroup 6 0x374624f84a9080d2b6625a84b315b1050608982b51eba112a04ac28929a6035c0b08095060d03b686f811b019e13ec0768df71ba20664361834d0226033406986130b66038c0aa8141079e13346f2828b22b5379615684070936127ca798307214e08820ddd1c507f105062d980e325220504144828b269a052c11184ef037653f20a0c141283a177a6e8c6132662379432185d11ba137de27d80cf023603b486f8df703320d346ff5307896a12dc4f55281896a12dc4e54dff8226526c30985b301c60554a6880d7012a025c6ff915b060e127c203515b85fe0a249fe4dff8226184c1e392051d024c1a6fbd2050c260464a7d8de583261b22076c4fb019e046c306935d0d9203b41e784cd070a4fc41bd81932255219e20c80e71bfe37946fb915b1c25188e20c8277153103b627d80cf023618349ae86c9069a437c98e80d327ae188c94493610226034c940936f214e08540e9934b01da052c43384ef26814dbe135821b05f63d74158863d10ce0d745458446a6c3044c8cd919d0b4a16042bf8a8b04d642d417d82ad266642940aa46238b321674993934d26de18f408993b50c454d3617d828926bd4c7608d90df240a044c8cd931d0b460e0c0899306a63b046c86f811323361834902825f05f60a349b58d550b320e0c983ca8b29a2111c24d9130a5af105c20c89c6a33b0054145810704bd437ea78811a93330ecc0c786c8909b02e40df93cc90970a3486f444182ba4c721d9c5d326b90ace4cc820d04223512132c84d04f6212a08dc11b0882099415985d523820d348b9919d076608ac836824d0b0247ce0da85a4876747041e792051516542a159c26503264b5c220951f02361b0ca09834d296a0304067930701a603341158df923e6414c125860d251206fc9a583b3279e13bc9a082b3116a4e52983c26525ae1b0ca5a84410182033c9a693cf09de4c1c0389360a79f5354a559501294e4e663708ccea69b4b5c13286c3023611040678dc8a60f13bc8984dc9aa3e52d46e4940d269a18341d94dc9aa3e030403880731b910ecea8e8afb201a38647e883b3159537266e48e191fa23ebc78d8f871fde0e6c106915aa5af063c13251f3a9ae02e2132c11b0882033c27d86c90ba609941e784d3282253fc1fe8641009e34626fcc0cd04564174126804d0171099608d84fb1bf2066408580cf0d92135c0b980af0882174c34f925d259619040ad867701824c1c15694d123e60c1c0d1940d04ca184c06785a50afe14b496b8857273250b4a635399a7323fbc7c38faf1c323f4480a82bb03ee0e6c84c53999b922bec25984b10502305a9bbc67108e137e627d867702ba060c82f8df8a59b0c340b45163a2c63f741cd8ffca517069c12652258732384a8b1c3a707663f128a6c4b30962305a833c4b309622e224fbc9f70502528a82ac22114fd37e68b194c89ba34f3c88e4755823e11b208dc441019e13ec3aa811b2a361b24a8d81932a3237440dd937726fa539c2af914a9ba34154309920f213936e60cc815d1bf1215e2138db88237046c33f86c309f61d5442b819902ba13dc9a08df8931f263c4be827b12ed263e13f8277131d215e085818909ae05cc88e939910ae006400b937d0d26453208dc75509f6033c3649515031e52d422080c1069a064c2cb8dd10c1a529c1108223152e429c0de95090bbe046c342811f060e0a9c0aa4dd189f61b240c9818f296a547c6e894a71cce2a5c9358a190236047c0aa80f720ce2d1a54bd4b5152d399e4ea8987014a37347338e4f0b760ec44e54dd189f61b240c794b52a3e3724283878b0f1a40f437e90411ba249ac5a380a30d22393c59f8361169d374627d86c90326063c9fc89d5090e27aa6e4c419082e29449458c4493e34b3426f85030f161e3481e86fd29ca333c0b3831713e11d5627d80cf08821d54a8d86c9069a063c0c989dd2a3254842d9860d1b924fb4a099511244a32526e4c0e52a4a039c6e8820f1b91549620c8acd12ce4acc5435521879e2a2c1fe4a978dfa1c143c687e3152d5446060827d192a286485384e10236141408f878b02aa04b443e82b2a9cb25d46678948a7f3252c667898a9547489464a8a9b951e25c413b8aa3186a2a6a912c07324494a2e197928c8eab1d5436184fb29ca042c0c484d702e6473c9fc911d27320bd417d93cf04d64d7c349928aa85b5354a5394cb282f12cc258828115a14d5609f89e0a2c713dc9a093a48eab13ec06786c9069a063c0c987550c2616cc9489163282e0bec144935526be4814916942d27db2a3c57992b312e11d5627d80cf0d9211040c7834d2a2a1834a8882fb05124fb49028755294e000ca908a8f2a47090411f8e66aa4308041018dfc95f7106457d522583ce14ac912551f9eba0dfc367855f05695476a8e820d041e388aa8ecdff04223eca912c07303ce489429082890c8e4dbaa8dc4d3281650442e89268aa33535c89555178b3642528b1c55922c6177aa8ad4d722395436a8695139c3203847315511aa1e16949b7852b0c8d543e2a98557055d543607380e51b9d542e30683f72a07155468c5343896a12c461447eb8cb630ba163c7eb058d486e4e280a31841110622091c98b460f1a8c5c95b203f499c50c49e5896e12cc25889ce80ab01548e44441a03e486c22083c30c2647048c5444188821b0c90d901f019e) (ReplayFast.packedGroup 6 0x42961898166a073134491e420b84164a8a03bc03100ed10060fd8400825f040c09745fb846617ea4f4c0cd13d118a614986288bfb17f49eb43018602038c2d9824e9ccf49fc8d34dc989ae4bba6e2c95923d5364626a9268999b139c92a4603861a180a5b8c15f28d52b7626f8dc90a050c861928321063e2dc254bc2af20e60ab242bc3190d19213651b91d9149d19de0df82ac8c07180c0b446238202215a220c4df09c213745384405893e10221fac55f070d099606394b683cf47b495e82fb20710796270832f258d051606393ac81db037406c80df1b9902562778468805342bc22080ed012a033c13286c3069a10142f086090bee17bc2f4915b03261e740f283cf0ca20fdc2778029022641cc71591e080530f3c30483f707fa013c93b85e90bde05540a28029283634620f2c7e70f3a4c04a7c933303ca009c1ad8021109a10240f384ef23410796a7c81c129ea1624980853b051a188c0f381e500ea006c1698665109a0fd4a8094d5294e19da311d301192a2bd457d862284cb42bc2208095019e4c0420586090bee17bc2f485890f3a13ec3648a930042079c64a8264950b039c0728dc48883110427d80cf012a03b4205860926ba17a42f7811302aa1b241a6802909de107c09f879d28ba119a311c7b714060cac55040298f3a1f9c22484470c8a18f40f483591b2243ec29d90b50052052a220c4050bde17dc30490af01da025406784fb08820664361834d28260f1c5428623150713bc32846238c1233342f785f701da02540678a97271e467c9a5866f15364c1498981e7192a42d456e8a830c46429254dc01b002202da54bc79d07092a164ee951f017a437c54d815501ee2a14a538e67152e40d40b24a9b827a04fc84a8c9504422a6a86fc0bd13ba437c54244418bd217bc304819302161b2426b869f299e05cc320863b078e110405d8025004e4c12848d0910a09468664a822115ba0fd28add0af078d437e9e794a701b203746e650af8c161012818c4e10df61bf481e878d1c5f05f406f8504950b02f4a8649998892111c3228695809e0e0a33bc32f0f6d11061e784d524d20fdc1c28e2b235d0fd68188ddf01c238ba155c3f5267d08d625984b115a105fe11a85b0828b16248f082b103821a52076c441019e13ec4cc82ab0c1602542fb85ef08824c040a28c95215e18242c485e909ee057406784fb031e19dc364817f092a03b2131ca85214a039c6ef417f8bd217bc2fb86090bc2033c27d86c904c605fc4f28afb15ea2a8456083210f6d42be15590a78c160f1a56ecadd158e11cc5644add88f211dc56e405580aa0e02714c53b045e38a2155c18f055542965428ea08557025427b857726e6110406784fb0d92174c20883d703120aac4268252a0ab458c82a42ab834606fc15550559c124894711503181b203746e74dff894612542244441812a1104304840a9bef53643f64de5a58a14126e4d2010f152ce613b8b389b73137c90f4aa384f609fc58449f1867651a2433c3d70811218e17a82ae828b480c0f3833b028a468234ac28d26090aae24a83d70d3e04d415581548883025406784fb0882218c20285ef0bd2063c27b815d0d9219dc3ce80ec8883063c20285f714fd101604a840a82ff17a42f783cf09a65044a7f941b299e3462076c6950d3d025607686090bee17bc2f48095080a11040bf91e1038235541469008888353c4202c0ed019e182430585f70bde17a404a89f10d864c0486e8c9503262774202840301820d340c7940d00e2534c22083c71546478412992cb2846026c15680f708da219c4b89501295653540b292550df5219e64a8df710ce53b2551c1c11c5635541fb83fb09322a8a220d40d00e213ec90289dd0b12030422084d922260f1c18083031b9207049e7933b08d92a8e122934a93e313ec06780ed0c12100c2f785e9080a02542c482630cee182c98090dd192a17dc1328db88b13068c9454441849a4e6c12742638b121b220a0c4d70d3d025604a80ed0bd217bc2fb860b0c12033c9ae8263080613ec364834d031e05fc1e38141199a4fc41bc8dfe82ff191431e8d54812b03b413184050bd217bc2fb860b0c12178406080cf08821b0c1a68de5032627749fa8aa3199a0e141fd934b0926125c6aa80952626158c2af826720c60ad464a80f713e2119ca8094d5156a05fc5734aa3a7ea098c5518597262637fe9a58d549bcb063c220c0ed080a17a42f784030bee182406784fb0d921104a4081990b1352b426b835d1525110627d867701da098c2fb860b0882099c82a411b864a1eda076c11b01da0ecc06784fb0d92162411592ff066609ac6f283cf0baa47049f8824d0b020dbc8f94de58236437c27d80ed0766033c364858901a60ccc6f2811304564bfc6fc860d1bfe092c156910f05120a2c0278a8b02aa42942234dff8b66038c08981bf078e0e0c22593b1055241326f2c959045609ac0ad811926624ba46f2860d04924c049b482ad0a5a4d326f2c613049a3744818458981da13ec08d83b3019e1b246f2860d0b9e175486f834d0b1209cc0899301240a0554a6883c727de035c1c1824b08964ec4857458989f6046c07683b3019e1b241a68de50c1a437ca40933126da447c31e802100e201cca6992210b1250143394de581da046c86f8de49bef4a045c294b714a93796a06811329a1)) (q (ReplayFast.packedGroup 6 0x155c16880330d0a1a0c0d18db70cf214ec2c0857d1a6a470c6da467990a610b46cf405d87c20f7c01982d1077e2b1c1b2836702a619e46618c8100ba1b8c3d74679806633546d487871935163e01981bb15ad06166768ce705a200cc33f82ff03464ec40c285610aae507467983bf1529061624f84a5030a119c67a845515cd06160c284570cf233842bd909719c906163428683093e129442a8469212e33940c2872719de1d643d3858e830b15fc0c2485590aa2b2429d857f077d19e6341868108a2115c670909719ca01a488090990eb20adc3d386790b1e15fc677471d8ac21c72375c4550dd61b4a649c15319dd1ece3d985e49923438c3428683109e14ec2c390d11a552a565668ac70c6a2a9a38ec0330d0619fc8aa93b10c8d0b4654a83930066155c2d2857d0afe160438e82f905fe0b446488d85194e34f2648ccdd19220e746494cdd87420e946c641bb806606ec66a84a9092e0fda0ddc0330952125c0dd830325712a5654a871d192e35ec1d28cfa952b1c743e0d0ed19220e9c6b9471d8066011c38e81c7238e1f047ac8d7a8f8300cc38e91c7008e071c3e08f591acd1f061cc8d368e3b3374035849f00421a14254868303461c743e08d7b0aae341429d47c199ba01b4680806f1a5a01ac66b80330952127c17c82ff258a061c0ff82b9059e27d40638a950bee104238eccdd052e0be4035806d00de00cc18182ff0f820e8c96282cf1a6207fc681844f05721c74399826905c609ec54a47c199ba01ac24f806d00de00cc2548d490f8234162be84108f830be4181826919b634cc12c8d051a660be417f87c11a89352666e80210d0a1a0c0d1927f0a76155c6b38d37872e367266ec393006653823e3c7c719ba35e41ca8d8c99bb0ea41cb8d728f8f35646ae839d1ac91eee3dd87c68fb7363c1d48d9c806700cc6b980e700661f6c6464033806608543ed81ed1a6e325c2b68f45192616543cf90e319ba322c93f8587194611548724cdd8fb634dc6488033042a1f6c69b8c970a863d142b681ed1f7e43e43d0879f1902420487190ad19ba157464d4cdd8ada1a1433f9151215a000464d8cdd049235227a2c033042a1f6c69b8c970746324a69bc033042a34dc4594d4987b6177a69bc3a70ada01740f69168859b1a0c3408587059a19e2686c6830d02161c33748b381ce363a019c7db006608820c2c6830d0219bc3388451056e3522019c59b0346155c6868d3711661f6c342868324fe14ec0c28d5900663d141d68d729e8b07b434186811e8a34b46c291070e3e0b5c9494185830a0e6c2d188ec9e8b19bc09f86709a933d14393418583da1a0c3408d2b0af635246b6866f0ce2114415b92c72216061494b4d499a5607b4883871f0eb2440c6b24d0d9a1a34dc3ed8c97215649fc6a48c8aa157321418182f905fe15fc2be82d1194609ac9458c9c9a930d7c6468c851a92328c963857b00d207b434186810cde46043384d49991a32140f682bb213232341ca8c909a6f34dc69d927f1a1a166c6a24d378fb608843ed8c891a7a0e6c69481ed1a6e470c6a44d378c163542686c7db2155341e871915099f736741d38c9291671f6c110859b1165329e18182f904d634b49458d7e917b35bc1cd8ca49167068c17f82f9059e1f6c11085571a0e1a14341927f0a760bfc17c82cf03da22cc6448d2919fa350469e8ca71a7522ce24f84a508e222f467d8d2d1a6234dc22a82bd116522f696388bd2546343245ec2b91179329e0198ca6a59f196c6a78d3705723432963d2c7192635e41cd8d64a58f4b1c64583a51ab14b1e1cb83b11919341e3428683093e1a042bf86790e8214ea3edc7db1a0e45be8b78d79076a35ca962cd41074634f2945c2bb04b62dba8b7c3a3073e36327accf5907320e8c6b24f599af20ebc6ac4d0782a208641098d331a8a34140f68d7b0af6054c6ce916f19dd1f6e10c82131a0e07b43ed87451a8a34cc7ac81511a093d662278d7a9a0f1f6c8718745042607b417c82ff02a20b3c945856f1a0e3cbc6a08f5f1a79341e341849f0d02129467e92a31a1a340423480690cf23d642c18d06a547340c0168d00a517084c0a887db21c633ec9348d2d00ce440271fcd2f00d235ca3edc79f042608640f685951a8a34cc6bd8e3f0432084c0f6879f0b2a34cc6bd87db043236c46bd82131a6607b4341868104b636ac84c9281856e418a93fc6850d06068c1ac85630a7549a62b6856f1a5949563048d6ea44b150c2a08d6a9c83090472050ff80de011c1098082a1df157c82147af8a861eba856c39507be1524880800121cd1f0e1e790ac8eeb07c487746378c6e1f0c3ba4e17a44a495470b4dfb80a637be024815483fb37ec0fe81f11bdd1d3e87f874ea4ab3f3c1d89002a44b4894713839b1fcd48961cb83a51c1d1c6638c8282a1ff43fc7f38395202d43fe1ce92248e9f3f3c80183a924491c9e2bd90fe80730f9401c874f0e4d48f67d183971f3948967ed83971ff5480e12090daa3e711cc66051eba59e487a6fbc4df1bee487a8d7c4c50889469e25184950889468624d850e99332a6c64c4de589be37928cfc2f7069d1b16362869aa0871314821515b8f1a1bf482092bd196e026ca2050098512402241cc28d1071437e23b8506a15f1b0c34e4fed8bfe536a2e2c5c51fd9175e2eb863f0d3d1f7690e86350fb9) (ReplayFast.packedGroup 6 0x195e2c285570cae10b46c68d8b09d6414232bc01902c6009c22280b90906155c47d80a3197639b465e850b20a1120e241892d080316142ab84c30cae241433c85070a0a10b426d84e109ba10041ae883129c6244a33cc657120a0d648ad46578b0a195c3c686fd20824af41f28cb68caf155c26186568b23028c38045858aae1614261892d0b224af437e878d0caf141426d84e109ba0d6c41f8927081206043a045918aae0d647ed809b014624141fd8609213916161ac8fdb1aba356c2c845578aae16122c7c3250695155e00c8163004e111405c890506b2028c2ab8e571966142c2c745858b0a24b22cac0891141163e1ac8e57196a163a2c8c50b0b1f1434828458586b216143c686fd2082163c95e8cb7013616cc1fd89048b0b16142c8891f0802105c4824591a3e6249a2c2c35b0b0a25042f994068b1f0c6c37e904127864af22c2c6a106b614dc1ae913d280e025409f90628ad3105c416455787c20f7c469448386b20d7426284830aae111a222c4c70889155e31580f7274d120e1ac835d235d11fe2f98406888b0d6c1ac927707f216cc219c09b11a510b6216842f274d10061ad835906ba133422293f107f218ac2d9809b119d0db61ac83b7074a3f0a173c04326b50b4620f93b723dd06ee32190088363111c9038448807b00fc1b6403989921b12019c241040206c2016c6830d0a00cc168803906b247142b1927f007a363469f82e7085642a40dd8d8f005a43ec8e0402d9a5e083c6b98e3f005a11fc6cc85831b290b9e01e8d8d007249fc16882e71b1e15fc2c08d731c7e1b4c6cc42e7807a363469f80330072471c14b82d1041e16543d2873321420b9c241834709f64a9a0ddc1bb007107167af8cfc807b00e493f803d0b06374201ec033093e12940e2803d08ce2b9a01ecdd1007a00e493f85850309071601c856306b21a0c0d18401260a0712200c5e11ba107166bf8dbf08aa36820c2c1fb041e34a201ec1c5007200f41de8d9d1af649fc2b1835905a21a143418d4508023204699403d807a00e493f8033238e47141688f5d1c5606142ea8d7c830b044c2158297093e0bfc25282b1086615fc23385d5030a33c43758d9e886735146778d9d080234cc2c386eb1b6110060fb802d238636c42c18daa838b07140738c8c838b1a1401c83590d06158c640803924fe07140738433192d071616881c501ce321464e81fb23850716073803924fe160c1688c85194601a43c88c88837710cc93f406388d219ca01ec5b3007249fc21980390ac60d6434181a3260a184a01cc03901ce018a01cc03d007237443058d88807300f46468063007a35646bd85691afa0f7c02381bb05a200cc17f84a5034600e465c81c51a5a07ec200885119ae01ac2ab41c59ba200cc0e240398a8600e406c858f1afe437466b4569807a35642a1806305a200cc66a8cb91e7242043d080d919ae163c86e8d7f0ad216322c7cd2d24d207ec87c4557811e443c01580ff02a203d2202c15319d5018e6b9803d80c610146c7803d041e34fa202cdd100c6182c6cd4063807a00cc6e880630c16037c66f90dd1a7207dc6a8406380c600cc20283df07c2155c6d48cd51985155e6e88063080a0f842ab44059ba200f4019840501be336c86e8d3303f2325c1df94cc880b374420285578952127c204803d006643742ab804d0b2208442c78c848b2307ec01e458f80d61e8a2abc1fb195d10162ab806303760b4404d8303049e10146d48243077e2cea2abc0631ba20b443048db3080b15b42a18cca838b12a424f858e80c73744031803321ba34ac01e81f71a75018e2548404807b06ec1688033007a155c6749155038a359c2b692250cae32d42c8879f21c6018c8ab8cd280c7018c8a8465781360714019803d0aae33a402882d10cae08e4121922d1ad1195e1818d6f077e37445438609049d155e01e85571ad249546e8455781ee00f40dd82d100661a14341867f0d02068c2d981c51ace15b429f85910f3e195c4278acd158a16ec54386130cf2324487d8d6d0aae34aa33cc2d10066125c33f84a50ac207042268a951ad5195e0e283be8b1f43742044557a1c61d141a9819d22161c9c32b865b0d962bdc2da8ada838b00f40e244338afa37420e2cd6f00bb182c6e8403d837600cc2c787af007a155c02e80f705a200cc0d181c527621a0c33f8646838b03dc3428683092e12942268d970dc610cc4298786807b163c02e803d01ee06ec1688033092e12940e28561089a19e42b6871d2706365a38ed0e120e24a8233ccd8f1b5a0f7c2198ad0838b163c2a4805d007a0b440e2856d0b22435c3d0842f210243846c641c58b1e152402e803d03760b4401986830346363c1ef8ac510a2439c1e1874d008e1eb40e2823907e24c146d5458f80ba0b4433c8d930b1e363c2b690d7085e363233cc71d00ba03dc9d882d1006619e42c583bf158e10bc2198da28cf3017407b93b103760b440198c9b10aa10cc5638853077e19e401986850d06068c66a855d0f0e330a64dc03307c22b442198db71ba2181c6d64c81a1f637420c2c6811b524524074405d8066125c252818522aa111402e4855806636dc66a8cc88f5f0f7c56b47878b3214ea371cac7085a363202ec05d030a00cc8aa8d971b1a10b456f458f8c1a366a02ec033030a45542c783df00ba19e43038dd08cf3))) (q (q (ReplayFast.packedGroup 6 0x93414e8241161d150e0168d270a5a082c6524537856e35440168d270a5a32941038d391b12442c38f82d700ee369a299c6830d025002296c52d1a721a0c24f8681094a14cc3c984668a67369c6c485330a6e0b346e18455188d14de6c48da71aa200b4693849f05fe1294687846908ae054c67b82ad05362f12299c019034a1a1434183a3072e36cc6b785810aaa14ea296cda7005a349c6a881511a1e36243ba839d1b350f8e290866e87c30c8c18684b7206205a21efc019067208ac14487d32756058418094250056534ca26418b83160f8473183df1ca10f861f183e51fa1062e8078e7107c23f7a019c10b242d006600c803311d9006600c818b05022172292c76b0ec9006600c88da88c7194c23143ed896e4b641f6830d0b1d0b1e14382c688130cdc8f8440189be1ae21aec6bb217d0d6e25a885686b31f54100820503de3dc219ac1590cfa0cbc984418b86b2168c9c4401983160064299852d0a4a0d6c29b8407081613dc95a8d548317064c33c40278db61a3a010cf3303f237a200cc019081224b200cc5e10a86006401080270e9a046c2f08543003200840c580270e9a23243fd84df0f6e141417487f2804f0d641ae90390316008400c85430bc2541c0c480268317008400c85430bc21612013c11b0f6e0cbc41240218a86105c2fb8885004209ec4644021882e150c00c85f7110a178426f832d0d4a1fb438593490ad2062c2f0801909be105c2a185f7110a0cb435287ed0e161ffc200802126921b0c19a85688043105c48440198e9e1ddc47380190d86153a00cc74f0a86243c20b874f0eee239c2a18019004e00847368193017100863a7877711ce150c4878021004e03640518ea5102e062c94347778bee1d3c13d889a866b0cd41a7454f8326153a2c2c18f03261eca2a1c7f507b60d6c1ac85850f5e1354a7783f90c123f6c7fd901d106215b42a187f7000633540f690bd1f321e7c0008d068b0b16143fa874f0bc2153c40684b708021edc3e5832f031e1dda3fbc543007e08147cc47f586b60d642c287f529de19e23fac7f50c0e17542d985850e9e0d643fb8419077e23d23fbc7f70fda1c2c4098845269217dc44c48138fee1fb438587e9208212d4347831910364d242fb88648fef137c2f0922f0d4a0cb42fb881c8feb16142d985d5107e1fd40c588130fee21ec13f88e08fef12d43fb868e902716142d985d5107e1fd40c5874f0fae1f94409887d11ce09d449a889a9027178426f86a5064a0cb42fb88828fef0c3c18c886a8feb1d3c2f0881710261fd426f84b5063217dc34787f70fae0cb4900483f8c0e1614200835908320efc478483186b23f6c7fd8399203920b618b824302d11fce991878c8a9f153c4a347cb91c2046c4a347c7805a0c0c12647b38e9a137c3db850505d20cbc3c687f3264620b23d7c35b06b2181ca7747a58a021e3e3b3878e8f470fb41a54791819e4eca3bbc7770fe51e1e81e93188eef1004422474f86b611fe27a847e8e9b12dc25987fe8e970cec98747458ba61a622c2c4d30b091d0608693648e67133c387c6c323cd1c0636187808dd7117479244f389e6538a371c3251c011b163c6904124391ae620b85048cf32034200893c8b0b0d6c1ac92408a9f100440b450b899213b435c850e88130d6c27584090b0a00840138191250d0a8e14382a2889f13a4234436d866643aa171c33320d900ce2a782e30d8a0e74019844f06b2182c7eb857305c61b141ce8033089e0d641c9836d247a142c010801901063cfc0f6815102a63de47858ed90cf21f12362c35900660e4c1b6854f05c6113c7cd850b004200643058fc901063cfc0f6815102a63ddc7848ed70cf252e2019c2e3072614b42928397075e0ea401985a51fe119e617184771259153e1ac874e889f0d642278fc7076a3f0a227c3a3073a3f4a171c36d06b21c040f682e30d8a085c2278f7b0e9e1b14305860d0cf2153c7ef46d3899213a4287444f85c60e54227900f06b21b8c362444f85c60db438083590d8a085c1ca8f870dd6086436981ed24061c3c3a2844f0e4f054478d46eb9f3e0e547d7454f8b4e15cc2a745759ce6117471c42e386b23f141b6870105c63e0410b86ea85c73e94393870106da3d340e583591f8a07b410e82e304fe400c86d860b02a21c3c7ff8f130e8a15d479742e382a2054c7898edb0572350c14d877705c51c9e1ac8fc50e020db410c8ffd0ade150c7d281ed02a23c4c3d491888e030e4c29685250b4a1c0238ec1f71f0d1c061ac86c506b23f14375cffd07563fba371c60d0e9d1b4e1ac87cb00051b2e11f8e708d8b1b147e8839920191b161cf83951fb919e680883951fc1195e8b183a507760ec47e34483872e0e8c705436d86da0d642418e091c260e5470c448386b2120c1ac8fd107363fba2cac4e1064e42422c2c4eb2681142e1ad835906ba1d3c286850b0f8e3344256454f80d2096c3a5403386da0d643a78fc3075e3fc410c82171f46000c7bf803f0a9e16147fa825b0aea18347f985a700661ecc387458586b23f0c1d78ff10c161d3a1b6c36d06b2155c702839d1c0d155e1d483971c21120e1d683a11f890db61d8836c888b1644348442d833e068436c44018802120c216891720d21652216c445090616142ab81630032009c05c86570cf210b447d80a30a1a39b233cc50d202d) (ReplayFast.packedGroup 6 0x1d9625b92d88e9f13840a2411789ae045c92d474d89ae177405a83848db7177498f46ad89be12c436d921c8873459c21c4099845602a406680988bff13c435645f98bfe17e402e4247848e0c1a03dc07f00f600aa38fc7e722791c5615a91c524f1160e2c190830b5a018a376c2d70b5a18e42ef46d78962140a01accd9006a4af2327c4e70c9d19e637d87d70cf10dce1b980b107f119e695e8cb7013616cc979464f865e40f43f28ccf0d4a03042f092f68b830bfc33f802d055a193a2c9c4e91e8d0aae02782ab070e157c34f4019803220e22c5c0191c5115ae00c8a928ad3006445a456780324e922a7c019272504d600c81348a8b006449b453b80324f620f0c01903c114de00c91208a5b006498241058032041224fc019218d11be00c937e819300640644405803246a21c6c01926f10e2600c932e85f300646e242dd8032342a16bc01925290b3600c9220858f00646e4421f80324bea102c019211d078e00c9274838b00642e041b3803249ca0d7c0191ccd061600c9108829f006487d40778032433a031c0192191017600c853a80570064015402f8dda00ba013c4b509be009a01fc04b205900f620e84bb0fb900de0248380806300f401686830cfe0bfc018855f20e60ab43244031803200f40c2802d05fe0abc5e3854f00a6018c0d28037006201d48224031830a00b417f82af178e1a046268031093e0be4252803f08d60b4c6238bef0cb60b746a7403f893e1a040318683094a1e4a01bc019007a061401682ff055e2f1c2a7805301ee19fc6258681189a00c40f68063034a127c17c84a50036008c0a6810514aa00dc4f4803f1a1a4bb437d8cd902da272201fc2f9030a127c3408c4d05fe129423582d3188e4fec5f74037a3620b4c0f1403180c600dc01f84a5095200b424f84971a2a01740c280310ca6119c62340318032018c01b803f094a12a4016849f092e345402e8031030a069434286831a4a161c29d853d07110176016845108aa115c69282cd19f100fe00c803100c600f40c281a5005a1a14341849f0d020bfc2528545007e157c839853b055a159c2c3859308ce1e84388805d154e2f245e281b303b600ec5d5865b19e9017600c80310a8a018c0c286830d0a069401e803f0abe14ec8398587006e017403b8455071101de69e829b19d5017629b8d4e807f0064018854500c600dc01e8185034a072c01686850d06127c34082ff094a0abc01f855b0a76159c2c3859308ce1e7c6238acb189a2f1c87184e303b601747af8bef08aa0ca4163403f805a0bfc1578185007e351c6db829d178d00fe0188545006e061401f805d0a9e15b4897879f0f4e438c16b8f5f00ee053467e4077853a01dc684814f193d00fe01682ff055e061412087c7161d00de01e8185006200b4254849f092e129468e8d410a8a08246bc912f0f421c448608ced20e6368c2969027035e00dc65f8513038900f60c28031007e35940168d1d1a8208242a286830cfe35e4756912f052e14b43d090810e2200f486d842b0c9e15640e2c2411b3d00fe0c28063006211bc2a2803f1a763564104856d225e1e843cf87a70e22438c16b90c11ebe01dc6748cff029e322a01fc03f1a7a08142b68545254a44bc1c68c890f3e339c0a790e3038900fe2a28683093e1a0425282090e2a087c20292a51b0215a401f85450d0619fc8408711007a436c0d9842b052e193c2ac82411af910162a2867f191a327c756912f052e1e84840803d0856192a10fc209043e10122b4c7a11eaa1e4c6c244058dae101210fc2090dae1c542a28683092e19fc2528ead225e0a5c3d09081007a10ac0a98cf30ad2193c2ac821e88df00b4254849f092e12946898d150ada00b4688820f254a0e34641815319c5087e6788cf50ad611ba0c2d16f0061018e01880630f8200c42c5802d00c6087c0c28aca80c7054403180308b1f15bc3e2406385f20bfc167802d0b1608740c2849f0d021294031846b0b1e2bd455a8ae70cb636941da8d9880c7127c34084a500c5163e3408acf05f20bfc1678aad093e129423592cf1591161634184970cfe1294324864b0abe111a2b4c64b224e111a296cd41053a368a02ecd81053a34f2018c52d00ba00c22a7c02d0a9e3444691829f19c5153e6a5829d0542339a2a1c581042e4f9a29bc02d1a4a0a6c67a452d805a150c2969465043a01bc29b801905fe12940a8807d01ea00ac2a78cc301ca363a2a7c08f19b6037c6c7453782a6150a296c543005a347c6a282010a5a14dc2a78aa68a6f14dc2a1452d8a8600b468f8d450a6e14b42a7c29b192514de01682ff27c914b60168d1f1a8a080429687db1acd14b60168d1f0a5a2a04120823f0a6d150e4598c968a6f330c2898da8841700b429b820b1a4114de120823f198d14b601683030496144c3e3446f8a9200fc12087828417090c65542078afe19ba018c0311b6614b4652802d1a4e082c6c440319aa200b4693852d194a0bfc6d380311b820abc14e8bc7074a3622018c0190a86370c2968ca51aa2369c0168d27040e00c434286830aa611bc29d85811b12323c69c446f8a86370c2968ca51aa2369c29b802d1a4e069469c82bb08de22c414d83b119ee41cc6b745438a6614de6c480190a6e06942968d51005a349c34283030d060bfc2a18db30b0214ec2a985550aa2543c6e088bd1b7a)) (q (ReplayFast.packedGroup 6 0x5c1ef4019802e006224cc017093115ae00b856a902f005c99d4567802e159a2a7c0170a9d04d600b81348a77005c29d4537802e14da296c0170a59041600b8104893f005c24f446f802e11ba064c01701910e2600b8388859b005c16642c7802e0b1a10fc017043d204e00b929c840b005c10241e3802e078a0e2c017038906ce00b81b280ef005c03b4063802e018a02ec01700b900ae00b802a901f4cdc2518c7a840307dc1008de68a9b10c401d854c83fb033c96141f383fa3dd47a181f31c0507c60f88f96901b3ef47ba81f51e8520262f993ca900b06e497e47ff83aa034c13647dd98ca4ab44f745ad8c2e16b430c47a3851e48ca2a6c0eb0a991ca621087c28d63056c278841f22f24be2344c5530aa21a5a2ebc245059117064ae921d12a9162e060811f23050b0e18482c289430ce425045898d061702123c02d048d0dce26a83728a8b00b46b8452f898a1bba16ec6b705b9149e26985d686070bdc18144ab8b924caa0f0c52f03c10b0e16d82c2894325642a24055a9d6015224cc52d0b150e3617a934c86070c0c1c6435d866e0d72242c41f01290d7635d86b106b910fe277920c835306a42598ad6835312c40d48ade86931adc34e41a9834e42bc0d48741292e2b020d4c4b712e1069e25a84b115c22b6425b897303260434561936504fe2a420d2c22b213502fe3d18502802f005c21f80bf11ae09ec44841a38cfe0c1a05fc017069212140d192fd0ffe23740d281a7034616cc29385d511c6231425f824b286206a43eb903d0fca14c405f8820835306a40d1868f0d120c5431593591139121600b843f832612621a4c349002d0e9e1a0830686930d240d183a70baa4bf21d3c1a3034e50c4125434983460d241878309267a12ac4544349834e068c12580b50b1216cc140933d0a4e0d242508339074e12ac3ee43a7834a4a14394873f1216250c82083a68693149c2d981a706922014192843f0696121439f9041291a02fc42048058312211a21fc255034a069c192834b0e7a1cfc3f290410d4a1784135833f087e20a41d3c4bf29190d2629385b304aa0d24406880f10121fa4820880510be10fc1d3480f8a4e203426f880f032a20d2407c1a7017d20364308847067e0e9a404c1a5034e1a942f0826b067e20ea402d48d097e2402394c72925090b1614382c483df13043014021804207bc1018df08fff005c2e985888ff7031ca6547f7805202223fac6b727651fce18992ac8fbb22e416d88a48fb711dc66047d5a462143a359c4ed0d651f1635e92c28ea713b491f47298e7a40f43f285308d8f0b6c18790570d191ace35e80fc8a63333c298922e8caf12d4281455789be1a9229cc4c90a6b1b043774017802e09fc43a45278682128200bc01711ad12860d281a72535082e35e90d4804b135c0b9401f81ae102a00bc0170666224413b8874802f128400f8875002e00940c980b7041616cc95988088943007c2ab88750062064c29385390cfe19242548017004a02dc407820b014214d466490d30941155e00f867f095706a40d182ad0226504a00fc1a70352007c18344a19272229431a891a803f007c9444499802e069c0d18025111a162224bc4e9098a143a21fc841067e2252172c29b05ca43021d3c1a5034e5194303826a85bb16fc16e86b30922420a16ec2f7210612542d842d7871210fa153c6670bfd0a0e03e81b7043506fe3218dba820f074c85a40ed81da2a146ee80e11c5900fe12a8347047206fc180803f06664eac11582fd284a0be41a7810705620ab40da860b05ba4b740d183df22460a0c643941d0c0a448c2f0815b0942129c0ae82a715ea448c25084a702ba0b5c4fa865b08ce27fa141cc8701c632846d78d831a9a0e9c2b687530e520a0a16bc5e10942129c4029445023e11c424b8cb105ae2ada24bcae905af18ec10f42a792ea25244b2880527f6047c238896c837f00fc199822b20be41340df82d7054e06fc199803f04564eac1a7860905f2484401442d7849a07040268018854f0ccc1a786c7011106fe01f87d3066641341159053049606fc1538569019a50aa153c22b04960ccc01f905d0aba4d2c82f821f223201cc1714107845600fc199810727020c041834107807e0ccc9d5822b069e012c17c860b0456041c1268333007e0a9c18382dd09320b5c25583f725ba070402583c70226346216bc3330456041c126803f054e0c1c8ab91a2820f00fc2d980e30fa60ccc0b6822b020e14842ed915704d20b5c3e0918e8907195c82a85570906381216bc1070aa2054c98042b385660b5c107820d1bd90b5e1598f41042237a2159c201285d041e199803f0b66038c826905f0096006201fc2ff0cfe1a0c01682af007e1f1c2ac864705fe00b41568333060600fc1259425069e041c3e2403f85fe00b415682af0d0a0c0c2548683092e0ccc159816d007e02f41378269029e0b5c9e947cb84de256406442b385fe00b415682af00621a0c33f81530226191ca87855926ea0acc1058a8e8f8b00b418187c70496182417c47c18036004405c47b3995a05ea3d7c4c10146180a3d0c67b09761cda246c3e7091a10da094c30d0fd21fb437e870b025205a22e2c2330b8903fe26b80ff02e51e7e23b87938832141a3c1d1830816047c2f088048eef154c83b46b18b061ac23bac4dd0dad1dae333866100b9) (q (ReplayFast.packedGroup 6 0x1eee3dd87f10ec21eec40884b50326062441187d9103e4eec40ac27f103120460c488428f771d843dd893a8f4312c40ac84dd0f4219f44a285030f1640f43a79059112d1e8625887a08f77056426e87ba8ffb05643ddc35506ae19ec25a87370f1a195a3b0c00512621ff40c4883702b2204448a87610f75204600281930e82234413f8870900312ec3ec47fd800a13943fe47618cf60d441ab8355097618d43b047f9832600143fc892a8ffb062441b47f991b213743fc835106ae5044315891d096245ac28147f98e8209fc43b47f1831220ba3d0c4dd0f410bbe1ab835502b246da175c35706aa140c177878b05da0bac3ae47c38fe21f0a177c35706aa02fc17782f1236d1fc6211846e888713d400b42ab89ae0aac012805308860e1c2ad81408f77022444f47a5877a3ff23d0c35706aa46da3b3c09b0f4a0f9a292c92b000b065c00288d8886f0f9c2928436888b0d441aa84448e8f336426187468ebf063c424472d85121cb22c8c3cf0ea2107c0b0815f0b2204f48f74591840a00ac1bd84468a1b193c33c44cb879e131c2e886c128b253fc34b804f0f2d001600284cb12062494359893f09d614340ca8591101514d622f84ed88b24b9a265c00509d221ec27684cb0a1b240c49d86c101f913b600289030d6624fa265c67b000a0644228835706aa055c26184ed099620f2276c4c302ae0c3c33d83570a32146c1aa882b04f6139c0948737245e1eec06d44cb89ce1d7433c40058a1a13b400286bd0a1e132c3d0450d8a1a200426285348a1b0644002835106ae0d540ca850d0cf612fc3fc88110fe21ff40ac84e7082a1cdc3af87090ece20fa408c4bf0cf60d5c1aa881a8ff31fe4479450d91de143440847d986a20d5c90e86350fb120060c88005102a209c474850d1001209e0ca8826907f333c06c83e6904f12e433e800506ae0d54405881b82ae206c273875d0df6222a40dc50d104d20060ca88008f431e844054815800a23cc0ca87f98a1a20523d0c8eb0a1b105428647898ed643523b8c67d06ae0d5427191dd23b11c7e37e937a88670dbc41f862b262a469c2d9843321a5164626185908dcb0254a029183084a109c30583bf0a5a0ddc2374005800a064441e459184fe055c33d835706aa138c3ae86fb0fae4af413d948d0136224c2d9905d10ed14be315868f0b664c52286c35106aa222c2608590897b16cc0a040058a72001222fc15906ae0d54247870d02f505de68d9406810f0c3c9424005800a24ec0bb845f097a1af427683230cf605641ab83550a1a1cdc384817d018217cc043450d895e143a25ec0051276117c0ca8177064619ec0ac835706aa12f440a84c30eba1cdc37d8709259a03640be44bd800a24ec22f8177064619ec0ac839309f60d5c1aa887d0e6e12f43f48709291e487a25ec30f0cf605641ab83550e6e206c06d445f89ce24fc0bb86bd210e0f5e13d889282ef05dc0cb87f908be23941eb86ef0be62a2a1ebc1970ff20f5c22fc4bb0cf605641ab835509ce1d7437d87d719b210c482341778ee205dc297819707af1af4472417789ce220a06dc3230a3a14643f487090e7e4b9c0bd86e52509001622f8177125213a400284c5083e0d441a98d7923de35d47e283d7095900160bb887506a605dc22f892912423fbc6bb8323097a0654408830d01b6139c4a286bd09d205d4002850e81b705641ab8355091e1c34382817d01b605a20bbc87b08be0d441a98177098a13ac4928d7923de35d47e2875107af04f4099837507ae00aa0bbc45f02ee1432002d2f5000914360cb88d882ef0d441a9850d20d224947e290030f121c7c060817708da5014354893e8f3b0ae47c0417786a60c8c08f815102ee384c38486fd01c24af238fc71f1506460c20590a9027e05343549123056a22b23c4c15906ae0d5427387830f4203043848cce800b1254249839306a2001428c8353280e3f143ce8469027e054413383c71c263e947c085550f120e1c12a92048a1b0d4c442850d200522160ac86ef110a139c35e8922910b130c33d835706aa123c3ae87050cf2222c47c43d387a60812441c67b02b20d5c1aa81970ff2130c247875d0e0a19e434888c68ee3065c465476f81821e0a22fc4e502b20d5c1a98355127619ec3b888bb11061c243b7846108be047c329887d091e1c140ca880b028a1a4466c92bd1126240c07b809b1cea50fc453943d123921f643e893a910724ec33d8159108e21f6261887b832a202a3b8c4e506ae0d4c09284610ee21c3498c4875832e237a25ec4bd032a20423fcc195032e1fe23b0d1db0ec121ae27a8b0290cb06e42cf8222830f03240c3486384560a3c126905d009a00aa430c33903a609ac17d872c90bf310c62e45c18b82253208bc3cf0a4e045c0ad84cf0cfe12b4394821f0846217624f857690ab20a4429d07f0fe521462e986b72491213e25f8400908f0d541ab8736908b0ce491d484186de13340869039228a108c055807b078120fe26693a7208e03dc3f089af228920ee43189e090732f5c634863518ed20d628284df09c229ea418c5d520b920a62598400904b116422a8efe90430bd4830481d89d645c240dc4810ef21f321aeceff1e0e115478041cd832a443a030c25900c2073200bc01706b90b5e00b82d680f7005c03d45f9802e17e23b5c0170ed5160e00b858287bf) (ReplayFast.packedGroup 6 0x1407b8583214a044c4554329800a24ea178cdff08fe036a174c01702ae0d541ab8525096e1384423878d091e1c3437940db800a14942708009002e12dc0ab835706aa251433d831b0b06123c39c884701ee1c143f0878d02d2411c347850501364f0c315879b0b6624348f48922800b036c0ba801702c6001463f88d90d760bb206dc0db0a4a138400b84b702ae0d5c1aa82f1091e1c3419482e908be162c0be43298a4a138400b84b702ae211c3c6850506aa0d5c247870501ca05a2178c3531b0d0bb6004893e81b7036c29285350a4a2494004893f09c2005c25b815706ae0d54194848f05da0bc417a8337067a236445d857705b64b944534329924a002449f870d263222ec19e82ed80121fd449f40db802e149425b851505da1384281878d0dfa05a417880d92519002600480db031e20f206dc52509be005c25b835706aa49f433e8157236e1c243f4922f199e4d8c97385e10182047c32991750a322492004c3290cba20f4292835706aa005c93e87e91b7212dc33e815709be46dc186851900121be406d465d8a4a137c00b84b706ae0d5493e867d02ae46dc38487e9104648bc28c8ccf26c64b9c2f088cd0182179e08f84618ca645d2194c3290a4a137c00b84b706ae0d5493e878d0a0a19f40ab91b70bce1c143f4865d0de2106493588c110d24e341e785d511024cdc196817708c1197629284df002e12dc1ab835524fa1e3428285e70e0a1972194c52509be005c25b835706aa49f43c685050bce1c14194865d81ca4b32194c52509be005c25b835706aa49f40ab87e9115e0ca43b88177119917e626780770d2d179e00b8525096e055c1ab83550cfa137c2474591883e52422c1c01702ae0d5c1aa87468aef0c3409284e50f6512e61e790d285bb179c16e43e786f20dec2fc87c30aed0f56266859086e70f3ca034351812600aa00bc0170a49049e03e85af00f200aa08bc4591f99005e4058127022e14d43b081171276005c25884b903261bdc4654017802e137c33e81930312236441e832502b2117c423811f0fd21c24973922f199e0bbe32985e1018245d20bbc6a50d4617843298176802f24fc0938761022e005c49d40ff804a03fc084802a858f04f42de80b1829a009200bc4d70cfe056c27a853507aa0f3c2568425084e005c1b9940707ce11b200bc4f50a6a0f5433f815b09ae0f3c2568427002e23640c4883d0646138417780b10b7a04f4236866707ce0b1c8d2925d093e160c13d84b111110bbe1a88353004a0534177846d1f9e41e43339159058d16f605580b100550f5629a8189107a135c27a801711b20c8c27087d905560f542c1c35106ae0d4c1aa8d531aae1cdc384817d018246941f3875508bd0f9e354858287ab14d433f815b09ea135c2568d1b0a6a19fc0ad84f509ae12b41ea86670d6e018a1b9c4d5079e2a0c1b9940700e200ac2fc808f226d045e3b0893b024e1d842de81170cfe137c0ad810d004a026c1f3865c8b7b045c49d84df124a11dc475810d004a026c1f388411205045e08685bd12760624012809b107a2494270847711d6045c1f38902822f31ec9b2849b10ee09dc08b889287cf0d441aa84b3082e0f9c3c785048b7b16f40c492f906ea1344086927b107a121408f813d026604fc0158695121a22fc25984170b291a5620f810d09a2056c34084f1095a024c0b945bda5f244e42af810d127624fc01285bd0d291d860c48193107a138433d84b502b2211c384835506ae1d743c588d90de7138425a800d864638ba004c00d00120d5c1aa815906461d7422f873d02560af41a54535924a11cc48e451986ae0d540ac91dd065e14d2230c8cd08e6232a06dc35706aa056439b80da824f202c23085250a32049a378c417118d146625a867d0a2a1462177c05320e6483c0a0412785de1184292880b024e19f40c98189119a208c28a84b124a6232a177c52508c219f4405812703120bbc37986f1021a2484417851509721bde13f874d10d91bce41989110a2a12cc47e874104fe21ba378c6f10de6494c42146f18cfa20bc37885148de719fc33e815b107a1454259865d0de312e49b2827f10d90bbe26f867d09620bbc41e451ba20a0f3c3418031266e07141b7925e88c3202c230851b127624fc358c6b7249216fc2e587888cbb441448146578bda0a9a2dec67f0d620434012451d86821e4208cc4d7083e190c08c84488a37049c49244618a4a118428cc189107914561ab835502b213848db446189c21ff2175c3432199049e40585250ec2240c3b084dd024e105c25982eb021a0aac1a8835706aa14046b18d5f23690bae259835106aa1d9c01241278f42064c29284dd0fe219ec09388c7082e0d5c1aa81890a02208c3c581590eb9049e26e851d001a00241ab85190a2a146c1a9830f0f7609fc32b82eb0f161e343b69041294a1184347827b057a049c37886f30dee1eac39a87cd0b7a197420b85e502351e86002835106ae241c498841709ba12cc3d080f7021a37ac49047a1800a24c425984dd082e0d5c1a987f90a021e2c3b694a50ca605cc268818912421e8442147f9800a24c425984dd082e0d441aa87668fe3001425a84bf11fd12e600287d9122a12e447f47d9896212cc47c47bb8cf60bba3b0c7f90ec213743ec87fd0f761d0443c819304fe237a3ecc7bb0e82064c0c488151045)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1e19284df243a18d414087d70fc21b1c3fc87e50e761a9441485e128da28e2415d365029a0fc2413c827227e0fc42498427027a05340b987bb81521eea413c1891495208e0ad822b06721a5c40fc5d3267a05042b0864c9037174c82e48098962202240cc28f03452056054802a87e311b432991e50182460a01ac0df199e4794384870b20821fb4a6e948d243a48bc30d86330b4e0fc447b85710069021e270811b0a0a532c3c5878d0f2a031482086df0fca4b9c81e850929ba5234043861b0a8e4d440054811836a4cf2407c5d30281202e25884b314b120262598c5690030c3c90e868d146218ac140934f14051ff626f85050f2a1b7c184834b04f60b6c5b747f9896a52fc4fe86c50a091fd613d8a288fe318d451847cf845613c41a085f50f9e2d74330866726be0b3440284988fb304cc01547a1a26204f4a02478f8f5a0b0ca1a87a10f960ab416187ad0ba61abc9588679069e0bdc19b824d036a278c62c84170f1e20d23e5c18f05851eb615686c305851e3e3c686fd0fe62f52357c19305851a561c486ae8c9f398c06c8ea08c3f074ca39458ba8124662161c2ad0a720b0c638445f879e187c29d43d3a7164cdc4078a9b07a50b0e6178695055a117c617874d05860f8629a819885871d342e884d3070a0d4c04d827b05860f8451045359eb64cf42b085d120ba0134115815d0a6a0cfc77581a325a2188410f84ab00b9117e6178695185e117c2c5864f04f60b0c5c5870d911641fc414458b8f1e0ab42e985f70b160a0438684170832184c56985a3187d1c360c48a6d2996030437bc5f70815162e2598c5888bf30bc2c582ad08be4f1c13f8b568b170ab43e582ad0f5a1c3437b84170b151c3615685d320ba33143868c748def19e437b827b1716288405183e08f97214463a47ada8ae4f6c3d647bb815e00aa3ccc49f04dd1bde4cb87fb12ad003e8a1800e8cf312dc25989d08b8f17642e3805c855b0ab4639464fa7b60662156c2ad0c9e065c37b445f88be1e62327c2ad032e0ab43c787cb185e0a043dd89e315ce29b43a985f728da1f6432786788fb331d462c80a3002e30023e6c4c302524b9a3e5c19505591eee0c882ac8f5b09ec5ce42c3937a09ec4cb42ad98e20b0c15693a9031e29b463a89e30f57138425a832f20624af407280d927311e865cd827915cd0b0e0c982ad85860ab40cc478981ca1412156c2ad0def30bc34ac27f16a90ab66388c2f0dee056c161870d034a08ac140878908821a5425a85f70d9229b415687a10a0a105c62c47a1896a1e2c3c6903d208205f4a6e948d01821d7c2d9826d25d24bf48e68610855b08ac08592ff036a4b04829801905591e2634a830f13fe2bac569884f0f161e5409686df06720d2c9a88ab08e1b08ac34083410bea0c1c836886b05930b243128c248def117c3cc8789058630b45bb8a470e9e1c2481e90410f1630b452384e1096a1bdc8f18504858706243c793db0e1a09fc4c28b5305862d5c3be893516890b0e27c87cf0ca60cfc3c88b79271a2c540e582c316491c3659889bd186a1c323cccb0104f62cc23c7cc2f0f1309ec5cd477d8d2241fc4274771862605a23b3c74f207a1e2c27084b30d711d861bd844a8ebf1d7c5ea41278b3e049c94143e78d0213e439483e68ebf18d463347559e6e473417147478d7e48e239cc7230a3d1cd6300851e8e1b24d460c46f7a7761d0437b46f9896a141483e84868def2eec90e8c2283cf1bf40f346f18832498a370d18524d51b569cb86908d9b1384370874e8c9f31d43278a6c8d7716e4354c5e50e6a197234bc683216d03d607a802a8d2b0c941918a70806b1eb432e4005800a00d2007c005001d002e002800a8cbb00143be451f800a147a307c0052321180600286d48b6f0014366458b84f62e2a2c1c5d5230d15de979920f213d14d619f815d0baa08ac97f905d26961f1c059821f27561f2a297c33d0d7a4eca292d1a50846127a28cc22b067e057434084f90f9e17d4300830720da189416486748a2b14bc346448f800a0c6419784b50a0a1edc3c5878d0fca410497388570d1e186c2b885470b6e1e6223fc3e101b20394a65445f84fe522a222ca230f190f5e14491ec86af0b34431435589ae1c3a1a9c5d309ee05747ad84d3079e53fc30f855f0a5a45ca176c7450ba6475c31d852d0932166430742e98e7a0afe81e81efa592202206dc32f0cfa056481e87e5057e016200bc4c1065e07bc96f92cc80131b0c8dc4005800a002446c801725b60f5a00bc525002e249426e853505da0014a2b893b05d2036c481401785da001400b8525096e055c1ab835506a6249426e91b70cf6515c49d4353802e002446c830d000a0bb41a1868102ba149425b94570f224f1449d88a71176200416d831f123a0d2c30191050e7e1d0c48190410e764f0c2834329883e13ca178c6fb0f161f5c95e93c30a090ba600b831b0cf6149425b815706ae0d543ae85830df61f5c07b92bd208e1a3c04d862b0b6647a2002c005107900269d4800500121d7a06dc0170a4a12dc20b8444800b036c29284e1002e12dc0ab835706aa0014194867b0636123c39c88470e0a1f843c690470f360ba49d488ca800b001433d8328800b005c0ab835506ae149425b84e10e721f8400282f10c56411c1944005802e055c29284e1096e0d541ab848f0e0a) (ReplayFast.packedGroup 6 0xcc36485d300520a9c0cc815302a2051c0c1931b2416531c07a80551e3620542b38fd0837f133c0df456797ca2f8c1b08be0829313c491c41438292050c08c44f389de14b48b8437f82264122190c57f078d01561bf855f00a90a9e01984fb064206620e0c5f3019e1e4415385ff05ea198424c81c129ed0c86194803309f606649ed883d09e60c3425b8007028e0c841a9827b05022e3420b92ad0dfa1e344218829103d051e8bf8567028d0c8627d86c9096e0c8413d86770baa3da430c85e110924b3404d80d901ca094c6eb8b5b07f63a941de94cc90931bec3f28557174d19de186828104f612dc5c98b8d082e4ab483f8842828f0a2419d8147246619dc08248438a0a141c26f8479170e4c0c55244f3806613ec421819883074b6c09c930309e6460ca02846d280610940c1935520c5210e01992db106520fe2f98372907b0d0c3c880069057272423c89da88ff12dc23f4827896a12dc4e146e586f602cc1fd45e997be31bca1e89ee89fb2f7427e8c6c800f00cc27d81990652001a1fbcc1d014627020bac41710bd001e41580070baa0f3c277815d02ea0dcc2f485ef027213cc2368493094a205c1b883f682eb001c1a9864b27b600cc27d81750d921b943798827107d1b9637287fd0ff620f46258419108520f6356906913d9209e20c90208ffb09ec5b446e58ffa2f1c419883d20d2312a0bad3f3000f00cc27d8199000e05d48f3849309e505d60ba81390dc905d60198175298e03d4283878d0dfa27945df89c10fe6429407d8c1682eb001ca2b93db006605d4a5385070f1a1bf43fd88271087141c3c686fd287a20ce13d899a904f209c445827b16cd209e13d898c89fb50f44f6417593ca529c3fe882709be14143c686fd04f62e044cd87f316c9001e01984fb0332218c961864b0066001c37988332042210c20b886e800f21649ed8863258600cc27e839302ea1144801813909e6001c79444fd90d2105c27e886f103e0c94424486f98c22f3483489d49093207c42489cf18aa1fbc0bb4869872605d42288ffb027213cc78f800788da50142129281000d2166431864b10b21bcca63902a90b34f6c019886929522162436c27b174921a63fe8ebc90c713ec019819909f61b242f9813928092166283878d0dfa41043fd885917b650f44f5485984f648745b4484997962f4c3be89a2908f105c3664843982e30a43be89ba907f303c4db8bb520d2304a41ec27b170520ce6158bc31066271241bc279157920ce8348c3c905f40f43f28ccf277a48ba415c4fb006606621c5c15f2841001e003806707150a8e16d82a2904f305413d8b86903f30ac13d8b9682330464056802a902b3e1c15c8fae874f1a0411583a6821300ac3dd810902e502d605a936483f337f40fc8f6c887b138495740b582b6135405a83cf087902c609e81330f7602c2019c03309e206243e785f30f411ff623c87fb84f62e4a3fcc7f114cd1fd620b8a5e8f0717cc86a82a70cc20b3424c859f0c211dbe2d18081078d1bce5df8c390c6a309a363c2950a56463a2d4c3250f1616a43ca45db8ede47922e4c5db0b92017208cc119005510f61fc843d07f90d2e2129062867f106420b8c44830f0cfc0c34119830a345a07ac419181902be0228024806b02bc0db8252806700d49dd80f5006612d4259880902323192019c0352776188c0858033083e13449749331133202a403d87d902a900ce07a8c3b069600d407a803304f60a045524033821606d4019934f05122164a1c914b233650521a5c03503124eec07a834b106a100620b8c62869700d40c480f506960c8c270878b207a14240be811f018217dc8d280948697293c3fa8a4f0c460d2c15ec281140d03d601a810b277603d42578173015202bc3ec8485229a00d49dd80f5096612c415e827b17110af601a93bb01ea188c1a5941681eb00d407a841f25d20af499843f18fda05da07ac82701ea00d40858189080244fc249878302e648141f880a90fb1100607a80350c46042c89f84930f0605cc057849e85df047c17740f581ea00d21a5c22b069503d60c493bb08021e3482086c701ea1fe413d8a2681eb188c11580f50697414c1a592c110291b1e0c493bb08021e2c3f28db90ca6042c01280a9015e1f6423644019052297a1a5c1b500f2490a07ac281140500d601a80f5095e0d2c25884b5101231bc615827b0db62e5a07ac401006a03d22f3c7d70fc240f439d86f281eb30ec5d180f504f62e9a07ac18918c62f746368417106a1e3482080f5243a31f201ac035095e179c1a5c41f0695179e01a8ba308c312cc2588c52806b00d4200c41f09a20d2e08692e902e60af6054816d8fb2025201ac6c710561b1c413803502da2f345b484170ff505b6192827b171a105c200811b29961ff43c585e1018204fc3f2846125cd00d63638827006a2f3420b84010236532c3c585e1018240f43f285090bce4b9a01ac22b0d8e209c192823908a20c2401a80f518c210043c58795207a1f9409686df0a124b9c19c834b057a301a07ac099267a206c026816d0fb2009405780990bee174c99e881f02823bac21286210ffe03d2363cba3104e0624363882384f62892363c32514be28c4533840106121b1c3ca8a790dbe208c1a582db1479200618494788ff3200453347d9827a1f62043d44b0fad00d604384170069)) (q (ReplayFast.packedGroup 6 0x13bc291855520c648c48cc426783fe163a110ca830127001c0c784ef01261e8202ac05508d9076e2cf805c81270db400e8007031e4814110809303b601ac87a911f281a157430383bf070e05442424093800e0db40c7920501260f1c1e086070b3a0e1ca06813d0909024e003801d06da08840c782670afa1694049819304e5099e1ab8007003a0db411091b904ce063c90286191d02174c0c98c95090619da110d1b904ce063c902834f03260bdc19b910f049e181c110815106950db640682e2869711b41a5809486af001c00e93dc85c70074171434d86621a5a171d46f01ce037c6f141b7818a030c3004183a1061a64267926e803b001c00e822b007e060c41885d5016609343aa85f70039069e0ee829125120c1a0c1c007003a0ccc11582d1030604fc0c98697012e0d341668df88307001c00e82d10326069c1a68df90c120ccc1158147060e060c24a94068307064c01f822b0666060c27784ad08060b8c0db910f002a511c23341b781a60334277803f066608ac12581b7093e20543ec8b7103ae4dda1a6c00727c6007204bc1df012d06de00a81b70d8d0b460718597056716cc66242918522077c1ab424583ba0db20f5c67f099e1d420a1c3270879024e2a8944280c31c747d7401d800e0074049806b00c1024e406801c80c313bc0c787a10c12503200ec0070126007427d80610fee050c30584ef031e1e820a1c3c3238e0aca030c00701260074030841715ae429c1b940618d860182049c0070d86050c20c84fb000e007404981db0fee13bc0c7920503262b2c0f582b3192a47e4a8241eb8c1a182c0e391712225050e003801d0126076c277818f028607e486e80732261069e35f8006816b148c8354093901a024a030c1a7031e0182049c0070d861afc018801d01da026c0f584170832024c05a860b2196310205ac4ef190e325415993850fce04fc2eb8470812713bc0188afb15322b3456780b521960cb404984df0bc246aa0f5c24505a2083c91b81ea85a3001c361801d034e1e4403042459d1603746fe41eb9c36037475141db831e4ffa0a1c1a700c32a843668a028097096415c871900c10076003834d003a012c035818f02a243d488f859720a6092c10988430306025204bc66d05a9012e00e8007069a13ec025841f0326063c43287f72392025c08cc13f0129025e277949b240a107c01883d504e60e0c2cb8095029a4fbc0a1844a80970074003804b031e13bc2ea940d103e182c8b84055884a19c2025d1c9003a001c1a68193031e09cc2cb8865009604fc02a881f04424364a0681db0231012e00384fb069a00740c9818f04e6165c36187f709b213bc902803100961f649f780970bfd046634b82cc80ab18342cd81eb049d012e43287f7012a01540c1859b103e436200ec04b010200c4122804b003a01f403c811902be4412122c04b003a001c122808102a2107c1a6819300fa054c168849103610b4603e915f0cca19b416684990426444a122c04b003a020403e807902a2054c2e4803307060b420a1c585239501160248045088d02e603691ee80970074003834d009609142ea886528c6050c05c86650cda07ac02e824f095602b4305815522ee0812124c4ef07a9091600e804b048a107c07680ad02d9012e00e804b01df04fc242404b8096168c077404b800e00c407692370095091600881b70446545c10d41eb85f608bc16981858cca0172077c1eb044502e616a82d3051e076408c40938dfa4af44e4404b83261f04110804b0a564252025c193069a519c1119301221a02e4122802329290076003834d0d86012c2ea94630326024c05687d9003a03bc03c87a281df13ec00385d528c6024c05687d903261b0c43281550fee13cc325811d0cca18a200ec5d528c602b43ec801d00f2054c08c85c9246600cc14984f2803b518c05687d902aa03bc00e81b5260247843bb846c812703b412983fb010238aa025c0070d860d3427d883d032606140258043010251848868031225a08b404990fd0c9609c42b386090c1606e42b2404b809618341248222830b20f400381930f821b0c27d8185008602040a894610062172404980330acf13bc1388567084a14b20c2c007032620f41a688490b420612424c7c10b920554141921522c9061601880070d8613ec09987c109de1fdc424910d030a060c2b34849a46e519a421c2d50cda126241ec0ed101b05448c1449980660b3c148849881df02cc08c85c9043600b412280ee8b430f041e3804f0b420e1a3d1c1530f460462025c193027e055402591972226008c0da811c8acf136405c910d1ead07e60fc820d0acd0fd602483f483e320340f881ff04123cea0f8c1f11ecd207e039806b0441205611591fb20b91e460c7800683d708842778a83078a42a420f91ef03d644f233bc967158a2b3c3be8acc81df057c07745ff830612b22e4d11b08d9159e0fb8df48abb093c2ae824a89531a5c2e442a7843e0b8a0c1c4a528f60c1a0a3c4a9280d0156212947b275e0172019c59f2905001e01984fb03320ca401984fb0332015415380072586051c20c81831821051e02a92c3000e0a9c0c194c7202d033e03d94c880ab00cc02a84fb25a5015600384fb019e01541d986c880ab001c01480cf0c4613ec36480550ba60f3ca2c8f5b29fe02cc056807b0f2d015627d8007019e) (ReplayFast.packedGroup 6 0x9d45af94dd130e1e6c5a645018696100c195883f09c22a0c1b980c10bc205f438587ed245e30ea21ac62309de13540858173086a16f21c5c3cf09de19fc34e85d109a65164a7f941100520e2c027863b0a7601ac047802a880707f4201834a886b5344328440389b252ec52543d9800e287a1bfc4b5096229a2182c51b060a09221a5c09f16d10b7e23c8500813f0b7c04f81fd144a0d2c5c9819313360f6458284d909c212d41bf87db0a0a2e1420b843317190f6627085c924c62e3420c843317090d2e1a584d90326266c23984e10dae0dfe3c5878d207a47b498c828916dd0d2e0c986270dfa1e3429593a917360bbc5d342df813e07f451282df16f50bce23f899a85bf0b7c13f8b0509b211dc5c2828126062a8216fc30f064613840ac84b50cf6140c201878d0e761bf482094dd0d2a18ac16f899b069620b458242df821647d4909828516de0bcc16f823d15424d3c582434b89c212d404985028377017c3538166813f07f404f8a25174a13840c981bb0e022e4c2398b9b09b20fac313834b174d06ee0c9870110321b0c27085030f161e3481e86fd0c4e46e426c931916dd027e0fe809f144a06ec5d2435189e21a0420f837f0c46056c26893312072001c9e084ad06ea0d420ddc81f173611cc5c9878103762e9c9fd8b6e86970f6437d409f83fa207c5128ba516f62e6c04f84b309622e343868b92813f223c19184e102b2140c92c92570f1a017c09181250ec61da45b7834b03762e9c5c9867d1c022b7420e86590caa46dc04585ab0bca1ed439285b70c1e0f0c21a8417013e151c1f4481f96f6001ca5e4819896e12c44ca4815827e19b423646d1824a16520fec1fd0da2063c5bd4627933649ac58241fd831e07f43688bbe852b189c14a474b8f1a14aa0fec1fd0e951e0635b8780901b06f4a7b47e7985e11dc608474b8da2063c61d87e7065a203400384d90e9612dc7008de50f0a11dc20b83b3182230742198c38901b0cb43f3880d102a1d2e329874b0c01205626f86a30fd21bf49358b34901b1f9c09c8a7f101a1214613480d885620343b794c6901b137c9338b348fef11cc93347e7831e1f9a3f5c47313b51f9e0c489c086db0db45f147c78f2245c238ad0410dfa0c6c95e8cd90d1e026c07b85b30e29140620c85008f67105c93147a388e62f423c8c5ef079e13cc29681c506f24fc23aac4d308be5042116c22d1a2d1b4613d86d116d11c3632194108da309ec368870d03fa2e9c1a98b8d10521e3437e888b0f211c360fe8189068e263c27b815d04fe2c243aa870d15f91b460fe827b174a0d1c27d86c9174e1b443c8c18913351b4619284df068e09fc3be8b05171a0a046b08f69036a178436891aa8f1f09fc4c14775896e12cc4ea4761969a11e459e475589a61a74a2c94110052117c021912a8ea331b44f692e116c11cd65af926b13d51cbe4c591d912f51ca64f7926b16c51c762398c568caf04c439745f9802a00440a545d99c3653b41d18e108283176431f81408bdb133c31c843c82070a3c08191fe85af0f24879822280ef1adc16e82d700ed0686197903d0fca333c9b180c1023e493498681a08b972aa41438ab285b30d1c0878bd683430ce416c405189ae48a4028407785ba1adc2fc80770b9606840f143eb8d6e195c1f5434b85ba1adc2f691330cd20d2a117c22f27a9043ea4c8aec82030404087802a8d271c1c98c42e385ea0bdc158869305c506861c491ac833f067c0d080588e33131422443df8f8e0f7a381c1ab1c851866a7590b90c31130626092cc8df34b2ca1946ed8bb22012363c22b06722062353c0eb00090e9e0ad83a68d2b12d4a4645ed8d6e0b741ea82d78a420b5a1a5c6630712078c1a542d78bda0b5a33bc0a116411996118802a8b0b133c841869b0b9616fc31c858500ed18a616e86b70d2a172c84142f9809a0be230fc2310b41167e17d82b087bb026c1ee859e8c031fac5f445ffa3b228f22f8d1d9129d175e06a86f68b93105c37c42258be208922ddc5f72851168619c90fc8b3f489c01242d983a60b648e941a7805a069a0a4c6b702910bc618d84b305e1165e0ab870324a1161629685848b1f4ea44f6435789660d5a11bc0a5046d16162cc86168acf1f9481e84ef199a4d8c97384a325d5159605180a512ed0f9e0ae83e68a9f0ce430f411182221d82295c4730ee90b1e09982c689e71a0c39444d9800e1e3a255c22b23a5041e19c810689330c8c3d941e1893e0782172c20905c911c62ac86ec888f08248b0402f876200ba21ec5d30d3d100e25a840287d71adc16e83ea88070c3c05f43eb87aa06cc24986990b96078c3b5937085df1fa438492e7245e4d8c1778cce87b30cbc277903d0fca05f40bd80c1023e102c3f385e10d4e11c21eac1b30d350f0e1b383650e690db65f5848716390d5e37c84870b76122c1f5434b8c821a6219bcb3916fd05fe1ec817e8393153c0124051839201440268024815f010c05741eb89de07ac83742e3a6d606ca0d3c22b034d0ace1668df927c5088607182b30601084643f809481271e348208092809707dc025420380920e1a0f3cee503fe3b12049d1f703cd007610882031ecd001e0038093003a50d2049c093000e0b8c0c7822100d61754a0642e38126007400387910baa0b8c30c940d27ba3da48dc8071066e13cc2128094866f))) (q (q (ReplayFast.packedGroup 6 0x46749c3926d0c560bfc18582ad07b209242c489eb02ea498a1ecc4b50b92215c9cf87e10e76141420c82490b12271a185d30706161cd4a3e8c068617215c9cf87d70f0e26c217ec14304be044c2eb93870c5629e49cf895a8287097c08980090c220f148ce938724da18ac17e82a907b20abc156841f0a36162427780bd017227a40158045092a1044060830b0832050c593430b85522cec59f897f163e1a441939030855f261c5af8b270d26411a154c4b5096e262212fc25f2966002415481930f0a531c311807f00f613bc24f88668553097c00482a918d611cc23c82ad0c82312a154c00904be0abc15483c50c8a13842eb85c90c8e188c2778589193220ac18592b324d616cc37e82ef07f614ec024860510b9191e15693a90719191626d82ad0ec21906311858989de01fc03d849f13d2194405e44db88e62d321e2c3c500110abe2eb8a1904fa280a12fc009055e044c00c82af296600242eb858909b6138412f8b5f079b499c4f5437f84920ab212fc4e1022612d4281878d20820dfc12f885686ff138425a85030f1a044c936828905f60ccc1bf8327251a03049f4437fa0821bf44bd92bd208e0dfc1e644db8bae136c502827d1435136e2eb82af022652cc2c486110c82136c26f93870c564e7c3a3895e8c83499c4ad46118bae28622c4c82713ee1384308858909c2140c3c690410dfa25f43489047165a0dfe3158714855f52cc157819318720dfc27084b50a061e34820878b207a002415786412966147459a88570c5619143118641021649b4923859f05ea011c24f93e88c8b1abc98c814a8c83042c144926c855f0dfc27089dd0a061e3437e82af0e69185633c926c8c23270c9338b36855f0dfc27094b30012170c15792a913ba0c9c94680c1056e0ccc17d93e8855f0ccc27089dd0a061e34820878b0c22499c42b862b13620a2490982af005a19e2308cb2705123bbc9368b610d0219e22e1cb350b13499c4e0437fa9660dfc2b5c5d70933064c52543c585124aa21bfc00929660dfc15685d713ee0ccc1a7815102a649b417d8289051a4b74130826b222a11b21bfc5d706fe1374281878b0f1a1f9437e85d706fe292c199834f0d7e170c0a8815323b2198451e4019a70e191499893f700860062154c5d72175097e3159386846f08dca6f8a12846b105c1ab41f38a3a493a0f2c38b2299052e5f28bed096218040f240ff824a126200ed18f0b020f1a004c25f09f6175c95a8199021613ec2eb825f256a0664004802527ee0a3401492f124920aa40f1801d03e5002612f84fb0bae002408592b50331002612f84fb0bae055408f800901fe06fc01494350d3a06641558235004a4bc492493f70c8218ec0f182f505f6087c13585811c2e0f1455689f915f6165207fc14b001319fc14492230c3e00248e780ff03310e36a8094d508e64fec5fd425f8cca097a130c56b231d00762c0801c84bf14742eb84fb0332097c36485f709de098417d838d05ea17dc135858122e24a443084261a7ee375a12fc4fb0bae0664085815504c2052e2fc825f05ea0a2c0a542618cca0a2419c84fb0bae14746548199021647d4499941d04be162432394af27461684a39929904c213ec36486148cf30a24911861f0201052e2fc814b04be534403a87488cef543c2d2461f82c2187a332c0292869198619c82891cea488c89281df242646cca0e861d005a1016944840486db4a3492c832706d919765fe91d918dd189e03f81548bf730848ec8be28b8b12c4295841d22d513c613f8b4c879b028c33b408b82b2140c3c5903d0f1a0cbc56e8e01199e4d8c21685a70ae2195422d865d236e022c1e643798bea133427890c30cc2199c0e285fb0ed619141bc908488c7047c23145c392be494450e4165896e49940b2456b8b0e11b22b4c3cf266d072606680d3039114dea1b878c84df0e847fe42698926482200ec01d0b85053e112840f04d209bc2f5814f0c8a14da280c6652855110678d845d1fdd103e17d880d06050fae2e8941109a6190431d821f0b8a184c2cd856a84474f9411143d98c8a18f410f41c9839215a49fb42119fca1174786405580aa11a20e0c68109ea103a053c4d9014e07041a581fd055a064c8578679275211041088145108e1c245a2942713a1084650b89570f66296a053c1c1042207f41a58767014e001c9d4819307b20bc426f87b30efa286a053c19307d6001c4ad84350f1a1bf40538a18886b12cc20b883487b309dc4a5421186960f640e093a90422318c19584e1028a1c2c1f84211860a064c857800709de10d428082ef0dfa41043138cd9257a32dc82380f7013616cc315838507f60ad424991c51c560844a074627a4d62d7a280c00709c2051438486fd0ea110d619584e1028a1c2c3f681770b1d0f661a581fd000e09dc50c4351886a499a0e0c1c105850bc653e8a1d186a257a0e0c2f103810c2e629847918810bc613d834a83830c2c28083d909c20d2c1a88c1d0c4e1a9c0e089c105e2164461d46a78c4e270461a8b348c4f06fc61c4351837e307c089841f09a24cc44cc8351108e494c610450186160d2c1ec914d108e30721ecc1fd07b110d626f8a7a88071bf482092bd0e6232da185c2c308060d2c280838b086a0c1426c832b09c20c2c0be80c1150514ee636847918990c2e18584e10e1240f437e90410f16) (ReplayFast.packedGroup 6 0x7f401494d5203d00a614b8005013e029c25b827708a207241324005805209fc002401988061e32002c0050bae006452580050bae025e0c9895a8033025c00280190bae03d415684dd00521ecc52f80bba4ce02ae23b8a790866295204bc01901560c142eb8019000a02ec0df8107032629340f98096820f25744a98237046902ee4a58193141d02ae00c83050a3a00a40b18019037e00142eb80ab09be0bc453140ab8f66297a014c0050c2100263eb87e1207a1b74004402588663072004c17b207a19ec0ac817d033e06ea002c0f50032001401486af0156002401284b504fe2d7a012c4e10a0a140c23b827f167a105c4208b46801302ac191800500521abc00c81130012009407a84e10f161e3481e9041263205f40608225020e4864339884b029e0bd48fa862b29ba09fc59440ab800a00a400c819301ea138405580bb096a30e205dc1930a0605d459a40ab800a00a435780190226002401281930f1640f498c8be880530064002933102260024012841f25f244e4055804f0176447411882252432516c89e40058bae13ec63f85d709f6066407a8029055a00241e28005096a12dc4f7872d27f626ca002c3c5066603d401482ad000a002427080190226045437d87d70e6a215c18c862b0d1e4f24158859f0b6606f4146821f0c2608541354115822640f408a812126323022014c5d709f6066407a93070032107c0a5800500121384089850502860c6401487d710ae1a3c31585b327920ac422587bf037a0a347ae821f264d050e07a80290df61cd2014d4350c4600642fb8029028e050a0a5c005001203d4270878b0f1a40f437e904102960ab498c812117d2002407a801902260f1408a8179001203d400c8113078a045439488570c56402493589b482971e3437e878b000a002407a80190226175c27d8199078a04540a58179896a1ca20a5c019083e1e3482086fd0f16002407a8113078a0454394848710ae18ac3df926b13b1045619987e5207a04b429881d7020d001607a84e100320aa400285050a060454156847716be261c59e841708662d1a08ac0f50552138400285050032045428e898716c21df41828b46822b105c1828b48800b002407a84e10f1640f400282ad022a0486144833903a616bc91182cf292600ac08f8231289e05e208ad319164d00163c686fd01ea002414b801902260d445af800506f20f1408a40058f1a1bf43c5903d09c210ac090832702f605f44c38873000904862c88b2a800b017c0908004804b009401691b2822b2cdc4be86911659041e207863d0b3d03d600c8643022600248a092e52792167c17a828d051606f407a410188ee272207ac21f0f3102be51f8a7d23b229ba04bc5c91485009614485af0c3e488c08a802a8033006401285d729810066012856b003100960048025096a12c423083eb18d50096080827f003200240c980250d5e13843c285030f1640f43b693190a3a1e140a5872d020e30aa012c10104fe040400480250a3a00640b98193012e00640c984fb0d9216eca63409789f61b2427082550a061e2c3c690410bee13bca148c3b1872121c41784e101ea230c2474025803200240c9809703ca064c5f481930c46042c05794c7004a168c04082ab079102be193810b24ae4a3408f80c1044a084c2fb87ff00520b8c05781ae8203040400481d50a3a08cc27082ff16c2140c3968b5f061e16a459341018032002408086af039206cc11184b109660fac5a142238646496492b80c1023e0494a288b268203040425884b307162d0a080c1490201084e26b92490b7e0f52080c01902160bfc0ea832324ae047c27085030f1600240aa8b610fca40f4080853105ea084c10b822282e7064c9a140ab8c46042c9d184d502e602ac2de87d907b1009601282c70b7a0f6603c815485ff006408581c90ec2188c00480810326055459a811f027a142481e878b16c220a45a384d50b7a05ca119c4b509622d3a0eac0190367064c59a40978cfe19e4909863b051250749118339027e025c202401985fe0062080c7e5207a04b429882310466075c0ea81b30202167a1a8c33906a10e362d487df1651097e3f589e283c30cbc0bb401980320782124c0c500150066124825f071a1d841ec8018871b097c27d838d1056147420886c90b75104641583d9810219921c6c51d0492097c2eb83d92a020ab4a29838c87b3092423f89dd24a21bec18586fd286a0bbc311853b0b1200a2185c567187509262eb81e129aa29e450c895b186a297c2fb837283c32774004830b0666092427085030f161e3437e81e124ce0f143a887350e5a0c6407889b086a3074c9aa41e1930e277412484e10a061e3482086fd0f1640f4185833300120d44156862316be0c6c8f692bd19b2411c34782fb051a026c07b862b0b664df415a85fd03c206f402e43c58d7e50d21a8c009286a4c6435f8b610e5a2c9a185c24909c2006413f85c28493175c8c584df04920c2c28e895e861714741a842498a3a2872083c289020e118c97141c989b62d5200ccb3508fe261a004c009003219fc124830b021600948e782f505f64fa405781c88617006417fc5d7256a42ea17ec27d129109261448614828709242c484ef0b221d1c19f40198012097c0898019028505d60c987e7108230e42e48c1c8287097c089800909f6050c17e84e1078a)) (q (ReplayFast.packedGroup 6 0x1d3c28d81ae801709fc0b180150016003450c84e106460ba40c3400d89aa1e2c81e800d09c20c8c0f7400d8f2a1b7c3c69041000a282c50a8801243a09ec5068a1b0c522822005c27f002a002c50c84e1064606cc119800d16c2140c38583f1039106ce13f800b002a286419184e102c6056c0c3873d207a05f4060875509de0b0c2958b4c830f1384068827b10020a045a68b05151e2c9c25882df265a2cf20c0c3cf03d5003627082330019002e13f8015000a1e2c3c6903d0fca410450c84e1064614243a7817d018a06cc89a823303021a3434a854716c2061c2d48db90016155a0d9d03d09c20c8c0be80c10e9e09fc0b1815b0eaa13bc0d7c2c3030f40f498c8b2716c21f7c58241818f16001489a8b63071a2c1a005c61b001505ee04082d682f31b142954175822211242fb8524817f0c9405f4173865e0cac5bf4163802a42ea098d0191fa60f9473241038262040a0abc9b3243a26b20a7c4e10273105c09c414b8fd21c243c680d50a05050e63187df17e904be5058a2f186a28ca089c015149503fe81e87e501ab13b49b140d1800a2c5a065c2db01fd029e00289a480b303ec5db405792b600560c480a70be6044c02c8005017a052c0c09405068621ac0c080d101960814a2b80150c4e11bc097810305264d1c33a91291bfe3fb200ac34310d603540c080d1019608142f9945709f21a040ae8015020611bc545840700ae128c0224015a68e050c89480152939015e2f9886b0d0200540a186690cc62a2c203903300ba128c1be844d0ac2015a0a5c5f3068621aca2b84f913e20bac8889347029a44a46ff840c828f2fcc84441438a52511c99a4121899a1124225842306f6061a053c18f00b2029c19482c2814f0624053410780522fd2053c059000a044c08381210286105c20c898116222cec0a3818f014d051e01480cf1641050e20b8b4a8243041c089812124d6105c13f86fb031e1f942fd938d04ee2dca090c18f0226041c0908059000a105c96b89a1137200a44d580cf826e27c408180cb01a208140674121882e2762083c121020e044c26e800502862c5c42a8b46828712dc0028b4b163604e642985048243261c083c4dd24c6063c083411596c610cc5a0411380b2057427b87c6820f09fc4e040f5938202ee01489b0814f001459688551619027e78e9015012f115c7fc40598312016404b818f184d025e02c84f0811b4e345fd4059811a063c02c92db2941016604f8059012e07f4834827b28ae2e9204fc18f131e025e96d808d811a025c3e584dd0a561e3437e943d013d025e046818f13810236002834705861374239852b0f1a1bf4046943d24ce2c5a046c347131e0d1c161852b0f1a410402c808d243a09fc3458988811b001413f897880b301640468097031e03d405384df01762cbc5ba926b065a1bec3f28176814f029c61540f5a5b6025e0468059012e03d40c781fd062612dc6158b75165e49c433e832d044e49ac2cb86fb050a0a1c3f28be50d4604dc19d91d481eb025c0468059031e00146158bb910aa24d460b409780b20d1c1618097017709fc13d8afe814f2d4413a8b96812f0164002809704fe2c4c014938d1645025e13f8b50811b0164046818f137502363c78059812e016404684df014e50f437d86fd0fca1e3429580bb0f96063c0bb832d16f502ee96d87ca814f023405392db03f9029e26f809f831e001416187f716190236046818f066d023696d8005014e1bf43c6852b0f95016604b815709620d1c186809f03fa50f407d86fb0dfe1bf43f2872b0e7e1e34400852b058604e4551867d09be0c946dc85570ca615c489d841b0eba16ac05d833b05a60a1402c808d04ae17943da87b904521dfc11d865f0c360a9205dc27f04f62be204fc097271a0d1c04f80050a561e2c3c687e50dfa50f405391d904fe2c2a053d43d25c22c6a04bc097031e263a04bc18f012e027e96d82c2812f063c295878b0fca4e34397827f007b27148ec89a88053476481b8800804b11cc01e400982be108c0e04005852e00140fe8009013e025c0048029052e001405381fd004a256c53c8c3514be137405d409f8326287a012c297020e00260128297000a029c07a8009012e00a426e8451013e045413d8174804b0a5c00280a701ea002404b809f00521144089812104ea27043f38c350049048613a8c3882270a5c0028009024103d60048097052e001404f8143096a09dc13d8b368013025c0148297032600140538147260e027c1958113085613740a590090c56002407a89eb10ae1c1c9d0400996be261c18d8009208d052e0c9814b01ea26c49fd858e82974c1c23b82af167a18ac423930b168d051e14b8193012e001404f814304ee0aa204bc297000a027c13b8097052e0014090c09f022b09ec59a40978e0200a614b800503fa045450f8297000a07f40148097022b04540908297000a029c228809f028e052c0a1414784f64d0a08ac29702420d1c08a817313b904860a38121052e00140fe8a1e828f0a5c00281fd024200a404b412182420a5c00280a708a2027c0a3814b84f61e120a3c297000a027c13b81430962048414b8005013e09ec5974143852e0014132809e8243064c09090af13c9048614b8115800a027c05380290326114412f8264820f00140fe8a1881eb1b849d04029852e001405384dd08a2) (ReplayFast.packedGroup 6 0x50c053837e828703c4005805700c61f6c3c690af08062d7a078c0630016064c4c340a7a15e002a031c00b014e13840ba831700c649ac93184170df640f43a78b8d27520ccc63180f10285018e0538175062e12dc02b817b0016064c00290af07a61734219817d01ee018c0b386fb27520c1415680ff18f905f69858c7b084219220bac0a7001605d40be819309c217244ea417d8016064c0be86a10b1d05f602b817b02ea0c6425a85150fae1f9481e800b03260f4c2d98687014e27b401380d501a105ee05384e100ae002c0bd817d24d6498c93386fb082e060462093a9189a03fc068418182fa05ec05384e10016498c20b90af188105f605384e10de205ee0058193139205d425a80a70016064c20c880702fa163a0bac00b032605d44f5800b00ae001436190af099e1a6c841863903c6166c92284710c2d05d6005819302ea002c0c9800502f609f44b1417b80161b0c0c990af000a070c05e8971206a1c0a0bac27d12e504bea918002814f002c9d480a7000a04bc2d1817a825f015c0538181025e002c0c9801502ea0bf453d88550866297a097c00b00ae064c00a8005129a28cc219812e8303015c053800b000a1b0c267869b210618e40f1859902f6002c02b8193002a42bca6f80bd0d86060426780052456390c0d58949140e21544fd40a78016064c00a80a72752002a053c95b14aa029c53d417584fa2812068c3050559029e20c84df24c5015e0058057014e4ea45a880d1014e015c0ba8015142a1eac5a7417580ae00540538a1509c20014589800b215e2d0c25984170a0a1e3437e81930fe6260a068c1931305029e02b800b014e064c0ba40a78016064c02b80a7001642bc27084b101a240d45a3898702d606be20b926082eb001458b8b5f20d2261a0b1c31302c5029e00a8a1900af002c0c980570016005453380a7275213844ed926b24ce1bec37e8c6d01fe0bbc15640a7a75242bc27089db24d6498c93386fb082e00343f28c5703c2314202bc00b0326029c0ba800b035e06cc90e87d70fc21b7493580570ace163a0d9c175014e002c00a8a790e6a1bec9d4856718f906be258800b002a00140d781b3134a494437d93a90ace2f720d9c94d0fe24e7a0d7c00517b5029e005819302ea0ab40d7817909ba11cc93380a6835f0ab426e8473079905d60058193001642bc25881b309c205d423981af24a2498c37d8417207a31649d485670e9e4ad45d341afa15e1b0c4ea8847286a266a0bac1af0622002c85780bd0d8612c40b18265256a264c2b281748367005400590af29be02f4361817514bd06be00590af0d8600540c084e1001642bc0028bcd0f6626920c0c0bd000a537c5178175882e39b20b1c4b101f6018a0a4c2270669047e83a86ad12b9044e83a85f112ad01de03b82431c8101de3658f6280e701cc00e406389c214dc2814051825a46ea012ca3114ce29b44ad8a7901f60092005c11f166a018c27081b30966105c282878b0b92211c08f800b002a2dec61c8051058605249298c3a80c7047c0894051a07a292c27085c9187212cc4238b7b26322fa403b827d18760684560400b823e002c00a8051149630742708785229a105c42385c90a0a2dec61c878b0fca05240f08c3a80a3047c005914d002a00140d980510c961bcc052841706ae141c5268c290f1a211c820941916fa09f41b08ac3182602049968e2501ba0db2028c005002a058c08f800b229a01440d785030f16292c031830a80a306cc08f800b229a00540c085030f1a41042438c39023e002c8a680150302140c3c5903d058606cc0b1800500a206ec0ba406389ae018a0ddca4b177e4c6420b884717d22dec9968ac10356000a0bac2ab05862efc6138c11037602940ba85c505423d220ddcc2706c230420d9c11f001630720d7c6b1249d060626e84e1148d05f627086cd091d047e005827f168e06cc270827f096606bc0c086b9061212cc19184e10f161e5481e86df0a1205f4942811f01822c9c1708847151e514458241af84fe03420c0c4b309c220043a1873b0d7102fe26f80be82eb12cc209836108f205d43c684ff0916122421b41758ec61da4246414584f62e32031c2dd0d6e4bc4937806321a900362398c5280174aac0058b3502c6056c006851b001a001400a800b0302292c18586f318721f5c1ad400d800a00540b1800b030206bc92783db0f161e3481e87e502ea19f45258159028a333c9b192e7245e030406185e10ae2061c00688411822235461c8419091d00369a1873708b600320c3c5ab0bca1c8c3de41758f1a41043c5903d249e13545278bc3187a051425a921d10ae2dfc615862b021a05d20c0c00502c6002c0ad8187035e146c0c041af858614ac613884118221f9c3c94187830e1e2c0d787e5245e178481e8ccf0182102a0d7c00b18750606a0885d109aa056c1e781811b220dc4a774187802a002c525400da1960b0a005c16304fe002c00681b309c2061c4208349035d061e19184e1030d06ce13f80151431061e15f878a801b058c005827f002a003450c84e1030e21040d7cb3d0832141425a8b5e830f00540b1827f0016003450c832309c2149c42094110c7209ec0c3873d207a05f40608b05167a10fc20c90df0585061e13d828101a220045b08b05164e2a3c10f8860801b002c13f816302b600543c5903d1432)))) (q (q (q (ReplayFast.packedGroup 6 0x178c11184b504ca114c39b83cb013a089c2ea93370201027682086fd06364af48238cb7085a0272113c7670f562752111c00b18c217542b48c4a84271d3c81e878b0f3e1c243b3800b0012084c11185d5080606ca111c767042b0024631421380123194627819f8baa15a20a5c4e10295058e18a867d09c205643c5878d0fca03fc0cf90410d4a1a8c013868d0cb219542d386330d5104ee07c80f30276058c0ebc7330015058e4cd847f16f504ee00580f909b2174c399874f207a1e2c3cf827b03ae15a460840f381f2058c004800b03c2064c0de84d901e606dc9fd8b7b171a2dbc25984170206379414087bb0ca604ec6b041b780122e9a0b1c0f903c2064c13d81d681f306dc07c800b02c6136207cc0f9036e277413282130ece2774132874f0e121bf410a870b0fda138419586a50bc6031c8f285710cfa41040ac800b09b21954229873718d61fac48c92bd208e32dc04ec09d0a8e1ce210ac00913be49ac5a880072a01084e23981c0836f03e41098105055a06dc10a806303260d2ca5a81b7065e088c5c4888716ea2e5420b85e70d2a53743db8de50b7216d431785710d51088e1a5832f0cfa13840ac8187083a11cc0bc91b7251a495c7008add16fa16ac09186590caa010210ac105055a0cbc11341b7a96a00240db834b175205e45cb41b780121d9c38e826481f313ec07c90af036e06620ecc009096e12c44ef41b783b203e607c800b09b206dc0b1c34b1336058c5c941b7801613644f28767001a099207cc1050d5e135c27081590012002c1aa843d01e618ac111867d044e0d2c8338b93171a223c5bd8473083a05d410a841724b237dc56e91b706ca0d9c07c86590caa16ac0db851e844f1d9c063800d08c24a32111c10500122024a808265174d06b613d8a4e830f0cbc33e84e102b212c4239841d1c024a3456e91b70cb2030c0c34115869626740bc89948083030c06288290f1a12cc197867d02b20c2405f842d01b2037412e87b50b6e183c1148369035a1b6414c80408013002408a8005000e088c28c81fc8447045428e8009069609ec08a8005275213ec5cc800906964ea40eb41158012045411181fc822b00241138115146211fc4d24115845a002c0038114845b00241a5827b044f00249d48bbe826b18141a093d081a303240688134844b11fc4d3422398be002a0b1c47302c50856295841d08e610e2109cba3001504e608282c309ba1dd44e08139183908164e08c27001650f426c81f38dfa1d2a09bc9a90fe62f8a004c13728ae00220f7c62b097a0fa209bc00b0012214409b4057a0b2181402b826a83d7195c3dd813b8276492a0f0c741001507663a6800a826f4ea485d4105800e002a004c00b000e04140048115874e056c1a081e08013041408a93a90016001c16184dd096a04dc00481d913aa105c28287950dbe20044d8947f03cb0a044b841d9896a050c23f8c5f14bd002608281152752002c00382c302f2076400489da83b304dc08281152752002c00382c302f211fc0ec8c5f14cd07660058009020904de08281152752002c00382c302f2137425a8c271382050c60e8009845600242ea92190dca127a082c1d9031204dc08a93a90016001c16184dd096a041413d899b02862e32082c1d9068604dc08a93a90016001c161817904f6266c5c981e3063e2dbc082886a83c705e45c9817d0f3e17542b48b8483b304dc08a93a90016001c161817909ba0c5425a81e30ff606f413d8a250bce032c3478b6f050216cc27a85f3067a040c6b0822f0d6a1eec1c481d90065078e09b827b05e6289209bc1152752002c00382c302f2309c5bd813713821d040c481d7983a1d9c5254137a75204540058007058605e461384dd096a050c60e81d727e6292a082c4f902ba13cc1e783e70686133409b8103020a02cc1ff86690599075e25a826508661f9a08ac00b03ae045413d8c5f174904560eb83092752001c16184dd14f2032c603833d04f62e9423f89eb074e181404c811520d9078682c860500ae41b20ebd3a91871075660f93430e82209a0e4ca791446256a0e1c22b20ba0c0425441c189b2002a0dfc4d309ee502c22f41bd89a2527a0ddc7d9246a00aa0afc15f187506ce2b489cc8357138425b84450a0906063c6879502fa1bf436f943d10022ff20bec3130f1a4ca43ca405189be12dc028417b884e05b20bac4730b8905ce19c8f4a82cf0bec37c410f868e043a0afc4510c01053e5518336822b077414840579a1a015a00cc4f700310026266800881e70c8c0b940f182be1b1a031c23900c50356079829481a302b411640a789de1e8202bc2fb059100660ae87c28017018c005801503260064053805701aa045406884e101e2050e20b92610d2103469d480d0822b00144c48a1b029e2c6206ac06300322d1a02bc0630016015c00c80d50d86161420b841916750356031800b00ae133c22180190326005406880a709c214143c686fd000a2d1c4c387f3162d03460028a0b1296284c42a8a1c814f12dc25989808033015c05380d100164ea40b384e1014e050c07884b700ae018c00280190972026c219811516321dc437d86fd01fe43a200cc4e1096e2d0459f80190a06100c3f4870901a9051e1b790a50ee203dc04d817d261615640a34167814e050c0788057002a018c50d84331421050e02b83930062) (ReplayFast.packedGroup 6 0x4764820800902120ccc0698157025a288c057c18f015d042608282ad019e00b4113816502f2270a069c105055a1bf40679041005a005400587df031e1704511885502ca3152067c02d001217a40bc816a813b00b44f28015013a137c281878d0dfa070406783250dc62b7432985e101a6041e005881b01361dc405d40d3802a05cc0ef83390016195c11582210d2e171c12782f90499033e00a802d256a04e2054c02d002a13ec9ab409d805a279400a800b0382137428187950dbe024c04e8801019e206c99e804d0502443c25580a8819f00b400489b502ca2ffa054c02d001225d40b28ae281274ad400a40638b4e1aa2020c5dd20b900b600a800b0082018c0d28093001606240e080a9298a033c01680d3082e10645178a5126060a04a5f40d3864a137400a822b1bca141432d878d145628fc8208695050216cc95f89f4805b033c0498325002a002c0c480a9298a08ac0168a2f082e0a043db948913e500b60ad802c819f024c0e0800b031200a408a8a3c8153002c0c480a9019e12cc40583b3145d033e0678093064a06243fa81890382379432d8a3c819f02a426b867f01260c9400a800b0312056c3e98a2f0966105c3db80c38bc20062054c093038206240148a3d052e135c0058007002a0ce48f3933d087a206c00c804d1dd607a40f54093801606240e080930152064c0f093bb04262932016c10b236600b42d040a98312070409d81930012290c42690c51051024e00580150db6005400581890186135c0ad92b5267a10f440d8a430ac202a420b80cf0125030e25981931485024e0e084dd03120024282878b0fca064c4264063808200540058189038200240318a6303c24eec36d8a6b146a05e453e40638082070426e80150016062411580090966105c282878d0f2a410436f8193149e018c53e8695212616cc315905d015209340498a35257e0af2049c015001606240e0815b001220040bc8a4114d6033c08685630895018e0048041002a002c0c481c10966137420b85050326293c3ca86df02b6135c99e843d103615840548281019e281c5208811100228d2020c015001606940e0800b008212cc25884b500c64fec0498bf117ee064c5f183b3020e2eb2049c0930082018c005801528e20a040d44093802a002c0c9804103aa45340a0809280c701042598214808301040a1813b0382034c0a59041065e4fec005801504aa2fd460388292126058c315828117624d3c55a4041828604ec0e080d302961da43b193fb0cfa056426e8063002a09545fa84171052046c6fb94cb0f1615c432a80c5018640f407f93630246116c3ae85ab008204220a1c13b002a070406993fb0286070419793fb0016005412a8bf5180e2fa4414803f02c62ec20a1d2b517d104ee005811581e20052084c1c10016203c5fa88b71762190c5fd83c307ba07bc0ba40d3802a002c11581c10012034c08a80f1021204ec0928595082e0cfc1408bcf26062b6a09dc00918162ecc18785e70d1e16cc14092bf1571042600a800b01a603c408481c081e3056c078411581a6002c0e0815b002a002426b881b267a10f40548561019e042408a81250802165208ac01502b6002c40d80a9267a135c21e8561019e00245d9881105022ae2084c4dd00120c240658c08819f08ac19c8697043e033a069c00b02b6005406980f1813217dc06740d38382064c0048c2117da105c36840cf84560ce434b906d03be069c166824c8127026426b822b02b60ce407886970346042410f81dd01a62082012c1dd16d900662e9843d045651b4a194015838204ec26e8115004a13dc0ae81b70126005400c81f3004a07f4116885516e62e3c192802902fa2dac3cf80cf1701024e08a8093004a13dc0f9815d00122ea44cf800b096a050c00c8b90836f00940f981fd00160d4c0db822d10aa2e320dbc1f3036d04560e08025031e024c114800b004a07cc0fe822f022a21540b28b75172a2e2419281e2845f024c11481f3004a07f41a9822d10aa05945c4422d812607cc4cd422983e600940fe8009172e05944cf41f3827609ec049800b004a13dc0ae81f30032024c012820503f9089e60b8855137507ce012813903f900662ea87910ad21b949ef8031003106be0048687020a0ab426e84b518c6050c4f6416b80121a1c08282ad09ba12d462b814313bd05960f9943c8277063c01240fb801212dc25989d881e700244e2921b184212dc0d78770813b137400489c51856486c07d847302c9024e0c48025813a289409d809d001613640b580250126256c25a868709ba02ac07940938016089c26c40258016136400386870016299c012895b012614aa113c4dd0359088e109895107ae28da0d6c4b514be050c4ad416b813a05ac53c90af04f6292a0b5c09d001605ac26c800914be29e421a827b0f16292c3f286c3237217fa0b5c4d902760274004895f14fa05ac53190af035905ae2e984b709ba002420b827b01461414527878d0e661b0c34c86fd14d618ac0b58473283228d41b082ed14ad084e5168179148904ee04e827b093103e613d8a4c81e7100c874409d81e604ec07c800b09b202741a581b7065e2e9425a83150296058c82088290f3e2e3428a84031321027600584d901e604ec07c84e102b20cac3a78767018e1c2481e870b0f161fb43cf82130cfa479435286590caa)) (q (ReplayFast.packedGroup 6 0x2f7c00380a8804f00f400a800b0082009c02893db063612dc0e084dd0016003400a808b064a11fc14089f3011a1fa43f686fd0e761e240b4408da3b2155ca448a2a81171df40e0800b001a005412a8a2d0356061c20c8bb908662ed2028c77d001a00545db847f27b628ba013c00b001a00b400a8027178208949ed8a32804f0054005802d09f60f84020800d004e1bf43c688291799009e01e800d004d010601e8015001600340048bc308fe4f6c51a403d805a00344d24027979a222c5df400d807a0034013802d002a002c0e08477260e0104003805101160234a228a230fd24764219803114aa2fbc2ea80c8811b312c0a386fb01fe063c53c408b802a002c020800703821374016808b288a063c0d6408b90aa3182028c027038211cc0058015001a31aca22818f14cd001e0e084770016001c00480512a01010601681c10016001c00a800904be04044f589ed0082213c0cf89d480831e2c3c680ff031e072201ec041007a003427d80090d92009c00a800b038211dc0458583038200b400a81390052215423f8bf5271a297a045c00900a3313463e8433005a00240d78c7c8083009c04e8009005a00540e0810113da02ec99681e4807b009c01e80150012002c0e0800708e61e14a80847f00520234533403d805a1fac0e0400d8126003401e804100160704014802d002a02ec42a847f17ea14d451e4041805a005427d800b07c204e2006c0270382002c020803d002a014400684cf087a17b400c863f043d0036239885508fe003429a8a6680a3002c0168015040a02fc09c40418382002c013803d005a00544e087eb099e02fc3ba89d5082e030c08d403d808200f40288041002a002c0048a7b181230ec18f82db0f5e14d4631405180a20054004938d14f50146020803d801211fc61d4027804e00f402880150012002c0e080070456022c660878b0fca033c0688333015204b405740d18382022c660878b0fca033c8ec84b70f1a1bf485280f72082002c016801509f6034c825904707da18ac225813706f606643df849b08460342069c1c1011633043c587e5019e476460340cf81160704660878b0fca40f400580070012033c0548c0b263202ba067c08b096e0704660878d0dfa429407b87950dbe410418984dd001600b400a84fb019e411c31592ad01a61efc088849b08460664068c0d10241034e016800901e620045fc40cf801230f44008c0a8117070426e8015001608ac01680cf01a60ccc04584b50a061e2c3f2812d23b2063c4a7408b8016005419981c1031e022a069c0cf0382137401680d3096a140c3c587e523b226c2069c9c3005226ca067c1c109ba00b400489b513de12d4281878b0f2a40f436f9319100241d2054c01509b2111466040518152005419c803d004e002c0e0822b031e033c25b831319821e3437e8a230ee2026c180855d069a03d4028885514c2034c0e140f5802a417401680090baa1f72067c0150016063c0e084dd067200b4020808b096a140c3c587df12b5022e00a822b005a2574096878b10521e7c4eb819f13950106016800913d900f601381d7007a022c00a800b0382033c25b8040819f070401680f4817f133c067408b811602fa069c1df054d02fe00580270e66002c01384cf002a02fc067cf5b0a4e18e410f8018817f002c01e8027099e0274192802d002a1dd40618adc813b00b44e0403d807a022e00a800b096e0704020ccc10f1a1bf43b8809b103500f6013802d00120704045878b0f2a010481e87e50dbe26d44009319007a063c4af408b83821374005802d0012140c3cf80fb0bba06ca020c041001600b400a8009050225d4376946d0bda087a020c00b005a002439989c4804f00b400a80090082277404580cf09be140c3c5878d0fca1bf404e831303821dc4a1e809b0cba002c8328026813b00b402089dd019e137c281878d20821e2c3f2808b02ae47640e0408b805a01044ee80cf09be140c3c686fd01a650f41898015001602740458325017e2b740be82e10bc251b4570409d802a002c115802d13ba137c281878d06720144511818f14d1022e016804113ba033c26f85030f1a1bf406981c1287a0c4c820867d002a0adc04e83db1852009c823854701164e3411140d3819e010406940c982ba0ce4115905d060e02cc056828f0192091401540d3805a277400a800b0382034c1848325017e2b7417085e128da0422069c02d13ba137c281878b002a034c4dd87df031e2552069c02d002a002435689c30fbe063c08f40cf808200b400480cf038233043c686fd09f9033e016800913be27bc0bc81c08083027406980cf038200b400a8041021612dc0838764821700a40168015135a12c429581078f1a1bf40834041802a042c25b8cc10f1a1bf43b8809b0082002a085c10d02161e2a086c02d0a5642bc4dd410b802a002c1158451005a00243f2803d066604b40c78112819f070400a809d08a2033a082c02d2175034e0e0802d03b21374281878d0dfa002427e40cf8012002c1158f5b0bba49bca1988050582153c326409d805a005408289e5013a0ab426e85030f161e343f286fd2082033c8ec800b01a60c2419280bf15ba0b842f0810b28da06040ab410b821205940be8ae0821300b44b5817912e5034e00a809d005a279408282ad09ba140c3c686fd019e002c115878b0fca) (ReplayFast.packedGroup 6 0x1404e94450125012e35f80338052063c8dc93a90066001404e809926921b541a78709023e1c7c95d4033802a00cc0494029a86a0102005c6c10da5002602f800b02821bcc0048635011a27ac1408af310da50f437e873f0df60c243a98c7d09ce0684a3c8c06801331ac004804b0ebd002663581410052016c636800913b60644286803480b7050435980298052016c9d486f280b7314c01481410ea62e4c00489db11161bec81e93a10f8a00d2014cc5318da138c635800b00be002437989db064a00a43f7827f04f61ebc3528bfb169a2e4c17085e128da06aa025c1410096050402f808d13b631ac02d8c530d661434636405b80be1bcc1918451011a276c0058c6b0c6618bc0a080a30d221bec81e87e5050206ac02d8c6d0f9a139c667936311a6005c12486a480b71af48438783172609dc5a6400b80be002c0a0805b031a2692005c035001602344d2405f832e050202dc1410016012e0c8803480171bcc5ed8bd10c6218b425d830f1146050413f827b162e2da4005875317622f7457281290f9a48bc65b857100c5002e3798bdb0282064401a87fd0ea62f74a3882810349001601e8005002a012c00586c3233e51d2005c03d000a002c00a804b0066174c09d812710364cf4115809b0f82200c0269433221e140421e831d095e001c3018281019d012e01f827d002a03ec07a81430622068c204818f256a0344079814901ed00be0c9808c801700f4857819f007a001400590af0331002e85783530111001601e8005001606240ae85d109a605e434f400b807a00148578026800b002c9d48005004d002e01e8005004e002c95a804104ee00fa005c03d000a009c00a86c3069e0bdc95a81930cfe08e4399870f0ba6477c3a2824f0926124424a818328aa1f0488f880302e24254a0790a9068e07b4045809d001601040258e8704b6016c01780e880b70aec49781048097037406382591be6041c0868361021100be74b8e791d0a37842a4805b005e3aa2005c1ed02a2086481f800b0186012c74b8ea91cf2048c755404b8096017c7c28f7d22da3e52061cf0f1e4e3cb40918eb6811707b404580c3043240fc0058ed51f423dcc7dc8f531f75030e06e8e02811707b47448e931d1e39dc7418549001640fc6ec805b005e52c2002c03d031e009416180190116024c0c79457027200143d7811e811700f40c7802505860064a2b81110206034c061810102de1bea044c08b0111009e00a8026820300543f9810082cf00940cc416582ca05ac0b3816d1c2506ae0d28af28353148c1f141a595be18d4555400d898e0f3c00641a384fe08e4044419f802a02320c3c59b03b5060605190b2804b0644012417d979a0b6c5fa4025831e001c96d802482f30d4c0df41758d9e37bc1c0416d82d60e7c711416b82ca059c1da839d1c29059e1dc83b704dd05962ec94ed07760e947f84163904a3eb20adc45508ae3cb20acc04f22f5055e300815f1861052e263858b25e504de2639198804f009c0cc4005800a005409b4005800e0054013800503324c840124147877a012468c4005800a0b620a1c0050b95050600288388277001455f4139800a301209bc00528bd049e00292b6824700141f94121800a317208fc00518b5046e002847a822b001423e4113800a1202088c00517cd043e0028c02821b0014532410b800a31a2084c00514a5041e0028a5c820b001451d4103800a306a080c005177903fe0028bd881f7001455440f7800a2a7a07ac005151903ce0028a0081e3001457740d3800a26fa068c00515e1033e002896e8197001456a40c9800a2bb2061c005186d02fe02a85ef280902ee2e794868163023ca3040af8d7a413a055c6cf00a615da054c6830d0a0172052c0a912c202944b440a981424a7a04ec00518f102660028a72812700144f3408d832a009a045c00526a5009e0198026811300149b38b3280af001462440338326065401940358ff229e2019c005006a015c364803300321abc04c80f128be022441c864b1f81022620f92e902d9015e01980190f9e1aba01ac03300321abc058822b0132203c2e9933d0bee50cc01a85610ffe121432686210375014613d8006808300145cf4033800e009600287b0803300240ca801480130654004400d89d612b2004c00d03260014004800700320c54601818914e613940654009801200940d280278082001a012c005000e0064343803310724e44002810300120ce40c48027037a29cc63c80250f7500ce0038033008309fc01fc00516b100ce00280090672001c00c831502b608ac0c480270d2e29dc019810f14ea12fc62d4033a8da074c019821e805b17d41a081d3108a53a413586690462049c1814019831200b401e800500324e440034019800a138c35084510032517c005803f061229dc8f5403f800a2f9c1628a48807b001463b401982b6002419c822b0d2e135c0d1880f0ba64cf400c81670372087a016c005005a00f44e98c36807b001463b93c7001100b60028c79004f00241d38341045611440ad8056802b0014044400d800a2f5a005c005283d00260ca8005173e09ec0c98195000f30cc002c015000e00149ed8007000a005401f8104800f003401680150016070426e803d004e4ad4003818f001202a4a2287a3015606b2004c00d17b5001e013801500164ad401e800d0012))) (q (q (ReplayFast.packedGroup 6 0x394022802900e6371c0fb802c80830104002400d893e0034079881c808300fc02080df000a065404e80a5019202c406886f702b5032604e80a500a20394724815102a638cc71880d502b6032453385f7024a501416140d5885e10c472283f51c95034674681531cee10bc2188e8907ea3a42052c005032a00a402280c30143443c02783c0813b00140ca805101be530c01682810a7202743a9803e813b30744e08c3b18725124348402d80a200b4a6140758dee00fa030c15100ea0072022c6f7000e00fe6b0828104f22dea016c005032a2b040bb8970805300b4003800500a200a404e80450282150c06893ff0bee00fc40e80d4808b00a404e8543005a0014003819500a20284022864f1cc601849ff909f0bee00fc0524045800a014406d93ff2772533427585f7007e101c545815109461bbca0280450c1a0b0c09781271699036e00280d1a46e464a050c04922fa4ee43e4409d805200b40038005013a544c0508e11020e381c2aa85a50afa15fc70f8455058613a42a540a181c2048c72c409d81ce03946e78099821a372a014c029011500ce0a08ad6805300b404c803327720124014409981be0364731804d9cb204847324029809a00b40028007032a01440a8809300664ffc2fb87530051024e06f80d9004d00a6309802927fe102a014c03f23a20d6484e9405014a19cc06881a100523972026c02d000e001404593e700de4ce42c380830ea601240a88261058603d40b18029041e03940ab818f1ff100fe115826d299a092a016c02d000a0654028809304e602f4887804d25fa0014028802d032a024c275803f017a09cc887804d009e034c04c850f0c0e2a2a04cc0d30c1a4bf2049c02d007e001497a881d0c16022a020c5f7103900fe02193b8805b00140ca802d0086020c3e487c0806700cc01f8ea3021a3a7201fc0f702423a62019cea11d360444753402d800a065401680df01ba098c0198e07020e3842019c04f032100b601680e71d42048c74c402d9bbe37740868dda805300a472881091cb500a609081431c99009e7278e650286398a003c197000b009c019803f004e001c0028193012600cc0c1809901424c4401486fb0d7e234c11e809d01b6043a014c027033e00a2003c19f013201040039453005a027204cc0510131067e13b819f004d006600c86ae81a303441614009801200d20d1c1a3034e2b048fe9496834f068c140827d23fa2cd2013c051004d06963a98a7e834706ac14086f2832313ac328914f21ed063e0c78121020e3faa0c7d02502123f920adc15b04f60a0454e40518322175c020818f00a1055e55a865b15e903460ab827f01a1068673981071ca90326557828117c9001e064828104fa001c0cfc033007d0666390877a831b1b9c0894189811a113a0c2c56d02cb044c8ca814682c70d740b18fa508ba3ee20b1c45702c500e60b2803883070c6c18c898682ef0c8c13d828104fe2a84547875323fa2bd457984e709861434094817715ae0b0c44593fb0df61f7c55a416582ca1bac814417b8c56410c0d541798092012a0b8ce591cc6115c71b416f9cc2116471a416b809205ac1c0416d82da05bc7ec8107202505be08681051fc505b68008fcb01fe3fda0b5c4c50361032e7f480ff204501de0978077021a032a0b2c45708aa3cc20aec2111f89056e41b8b7482930e4c2c6411b8726046a089c3930225051e1c9838e802f0ec400b4143875e005a0a0c415002d04ee1d6801682730eac00b413586c6005a096c3b7002d049e23a801682470e9400b41218746005a08fc3a1002d04461cf8016821b0e7400b410b8736005a084c399002d041e1cb8016820b0e5400b40f7876a005a07ac0f701e900f62b7803c8047008c0bd41038aaa051a053c025014d0406054881681ff0ea400b40fb8f5a420c15640f782b63c8422e90248073402c8008f1908da11641618039055903d678a8ffd08b2401a079c429043d03c6134908d07fa11ac1e881848187030c9ce40e9968e09fc60e40d581aa2a2413f8aba81ab09f41408b2c81a7120c1e4801681a32d8432d8b26819f17340e280a92875032e0658e3d0482397a065c23f04863d3a061c0e701c2391a045c3c702ca005a02bc361002f033c608808b1392030c62680570196295400b80d1167a47f42868c4a81a3033c13f8c10819f065c02b40cb8322015a061c0c327523042061c0570ea63af2046c4932341022627487d4802f022c4e48c4101122fbc75e80a300ae1d4c00b8c4c8117065402b408980ae02242978c4c811309fc13d8b3d170a51c41408aca80c70354183405b9c562a5a025c38321de0e0201ed18903fe1ea2019c1930066012c0c7805b0079017e1158134806700cc35f809d007a08ac0c9818f066202645b681df00be0b441a682b280bf077c1158331277e070c05681a6807b00f413c8040807b063c025805f01a2005407d8193019e00cc079808904aa4d2438486c3007a018a044c0fb01ee0ccc1159445025a03c437d94770fe6032a02fc08900be0102044c1930126022404e818f002a00cc04c93490e121b0c820803d01fe100c0a09046807b1bf4a1e803d0806042a044c09d00be00cc0c9818f002a1b0c031c09900824d2438486fd0126018c07f87f30241018e348811e80bf08ac02f91d30b5e074c141849e80bf064c0c7805b8132) (ReplayFast.packedGroup 6 0x20405483db006e05040668025002a018405f8035018a033c030808102823f547bc853f1f3a00f40a88f0a818b0f6c05e823928c202144018081028201f40f6813500ae050c5338ea1018a031c0678f87033a15bc0e7871b0e2216dc86d8003036a047477080eb0e4d033e2fb91be819b02041ed803702824034040809381263f4a05fc3db0162011409840a980c2184a049c1071fe101760498e94808b016c09081431f850106066919b019a021c03080d10016010405580a5011a125423387770ed6167c5d04041801603340208623010e0184068804500ba15fc29987770ce201542d2842502a204f49be9317019e00ac00b80bf028203a202ec0d108ce346c046860b280d0116005862300c203442cc80550152054409e83c1019e119c68d84a7011a1094022860b00ba167c2d840cf81a211943bb82b5215202fc85840cd808203440a6817508da15fc0664041827e01040ba4087821e02ac04380cf01de042c242857f027e516a043c41f010d033e0a68484817f025c0b0905a810f02540a8808a80e3234c65b80d9010d0186030815100e218340ba407180c2054c0678089077e01c2044c41f02cd01c601a80bf0b66038c030815102a6002c028800701a2035406e80890b5a185c2fb91bf0be60d1405a945b0ce2177c312824727c20ad403840d5817e01840a880d1006a03360558054817f01840a880bf08d9032e06680cb01ee04e47f140bf819e497c01a806102a2034433380be819f01840a880070b660344024855b01aa038c2428387241e0fbc040846d019e19b4014406180c2039c04580d10c1a043c06e861881cf03441e3860d0c0e2a2c052406181a618341e0806081c3039c73480e11c39039e07380e51ba5042605e80910499023e0848179021a023a0bccf9d020e3e8a084cfa51f5e04147cf405b80b63f447e281111fb9016e02d8fef0212403202dc10502723ff2002c05b000900be0178004826f04dc002417782f200120bac189000900e601c800482d705ac0024167a1e200120afc19100090036006800482b714e4002415782f600120aac7190009023604680048097012c002400b80160012044c0890009052e0a58004829f14bc002413389960012093c81d000904963e4800482331d4c002410f892e0012085c593000903f6377800481e7142c00240efa086001206fd2f70009037607e800481b74bd400240d7a5e6001206ad117000903462748004819313ac00240af898a0012055c6bd000902962878004813b13240024097898e0012047c0ff1f35017e85192d480430084106820080b7109c227404795562bcc4b8906915bd010609f808e806b016c01a807d00be010c0238005032e04fc02082530c12501202fc00509de017c28740718c9603240f881aa80b700d4002819709de04fc02d92f50a1e37ec038405b827e016c047c60b280901d603a809d01ce389202dc035027e37ec0694035800a04fc08c808d006a50148c1860b014900d601a808f000a0464213802b011a1094050805b02a6025a02dc28901de016c069408f800a00d440a82890232109c01580ef09de04fc0418155011e19dc069408f815641cc7158175011e20ec97b920d0fa100d60028119011a1b0408c84270056001404684250946065c01a860b04e21284050860d011e071c355403581de0464213802b000a00d42bb808f0f9100d607781190702034c0418005015e001406980ef0c9610940cb8015004a04fca02918302da17842fb852d018202c401a80bb125e053a066d01b1fb2050c80940c9a05e40ac07b902080e301c4069409d813a01d2061c12d021a03fc70240b7835602ce3608004814f10c483d40a18c1618340bf8186813f3e9c0818f9a813b04b407f8e0c812f0a2404b813f251e46cc87f82d5001652ba04bc4e9027e47ba03fd0a3029100be26386f4802b065400a802e80eb01d47ec4017802e3f4470381231f85005e03f801702163fba03fce11020e386203ace1d002e404a039cb35090e3072038c07121720182038c4c509a2059a030c0611fce405c09d8e2680c301847ed812d1c1d018607f80171c41017e249813f092211a2022c43b26890106a59804104fa2b02020d4b3166900b601680df007f027c220845908aa3c42016c075005a116422e8e9a805b39f473d4029807e0014014805f034900a60228041000a00a433984e900e20184066802306420f04039945b00aa04cc3ec814d005a07e406190b106ea0ad400181a315560a6c771402380fe008c03d40738ce613a419083c100aa013c3ec40718ce601ac038832100a9018684b82608083011404b80cd000a082c0148041032a0544030802d03f202741618157016e01cc050409d89d61f6489e83c11a36101c2128377043d025e020800500a200a40228baf014e44f40468151214d01d674f8ea908ae39fa020c097008201d204bc00508da0b0c105809d0166025c0728e3b08ae398204bc0971e3902de6ea8e1f01c239aa059c46d058602cc06f809d202902ce23682c3013a3aa480a804101ca39ca04ec1570502057a020c04100e7023c002819500a200a403980b725ea175404e8f3701ae0296035808a813b182c40e4073800a4bd40ca80b305ce18340a54041800a00a40ca80b1014100b60028045005a0104014807307820dd40e6407386de0f02016c0c301ce)) (q (ReplayFast.packedGroup 6 0x7606d800b800a05640454001803a002c0008087004a013ca81808a804b009403080d6804b002c00e8087006e42e4045400b80160094043801d000e000406980410c96002403a401d81a2012c00e80dd0c160dca00ec0010782012c2ce8007010e168c000800b070e42a40208011009e014c6fd864b027e0074010815701c1012e00083c6808b06a40a79346807b108430e8154807702740598688804f009c7314035815e025c89640319cc639440828e5a805f39640838e4e80570574015845508ae3c3a015c1171e11009e72d81111cdd008e3068607151603f200dc02700b50036018800500a2010c04b8125233201ac88f85512512003200bc09707f60fe4306849d0149001600b80c3002e001470481051c25003e2be8126800b005c08f813b1f89000e3ce8f128003054c0a88003003612142368095000a12942538425004600f4000805f00f60184007802b1e9a3e043d28edb20764fac165803b056e08c422391bd200100ae001801b02a2121402f800500f601840078001007a008c04a8425094e1294081846d02a61144015903b27d60b2c15b8231237a0ad40178ebb014e3d42017c02f1dba401414d8068805f0b9410480651dbd00ae7c18ec31e6a430438b8112801f471485480ad005d000600d80030092054c02e845102a6054400d84850206008c01e80010056003c236806102ea00d47c68ef91f1614fc033856d028e1d643d38148806b00d47c48efb008a144428b85731f22448c7c98113053e10c431b404580c615e201ac56d02261dcc3bc90e30f4e051c0338efd0a7e0522015cec51d623b1c03381850241003e000803d00460544001801b012a1094249848502060014236815308a20adc01a866d00f601840ba8085005646cca42804b001e3b1c75c8ec9041202da015c563238a42a405680f0801f0adc8d99485001e15b417280451dd9000601e81510006006c04a8425094e12942368653090a040c002804902a60144228854500de40ec9f582cb010600ac15b866b046202148de82b5009601642b681130ee6438c0a3800100ce01e41728ef50a82015203cceaf088e3ad202cc451001e3ba4760829d1462176c5ee400f801e3bcc0338058801f0a6c0078f2b00d310c45e8404b80963c847728f61001f019c075800e8097012c75f8ee70412019614e8aaa809715b40228ef11e4a00ec223404580ce011201ec0230036054400184850206054c228804b00ca3dbc7678f011f4a3ecc81d80eb00ce15b415b803c80cb0544001801b000a012c03d8085004602542538485020611b41af815308a2019404f8f711da23c0c2a2903b01d6019c7a082b7001f0dac0cd803b001d01960a8800300360014025807b0046025421284a7094a11b4242815300ca3dac765854520764fac1658f3d046246f415a8fab08620a845e8406582a2000c00d804b00c2001403d8023012a129c251849308da12140a984510ada019481d82b700d20fd4101853d00f23ec47828ed30af2019c8ae40798ada061403380551d6501a69f5858701a20dc408085eb02fd01962288ef700ce0612025c023003605440018485020600d481d8f6f1ed604847b84023809615ec034802308a2059402f40638eae4284089405f8036000c024815300b9012e00d80030092054c025805d82ee015e9dc81248097012c011801b02a21214081815308a2018402b8f151e2e15bc0ff853f00be044a02bc4850206114403282b900ae3b7402cc0eb0319015e8c481990225012e0118151003611b4242804906be054c2288ecb1dfe027c2b7804b00c23ea429f80551f56157c005907680ab10c403f811a809738ac3cb8f3d1f5607d42a640238006006c0a8815300463e9402480d108a2012c04180b902061e5c7898edb1ffa451c800404b8f4a3c4c1338eda8047006c0a8845100d215ec242810300463c0479081ff0096051c03087591e461e9c29f92d480973c840888f1a8047006c0a88485020615ec034815308a2008c1c882b903961d5c3ad91430e4204ac0e880eb03cd008e00d8151090a040c2bd806908a23ecc011814700c21d647da87a70a7e07ec96a402382063ecc0888fae80370544a02815101a2006c01185f30bde00d402a401b82a2000c00d81750c160efa022c0eb007b454c0a34027804e03dc02240278126043407f8fc68037004c00d80828007000c040803500f201f40a98051000e0344955808700c200c40138d191c56204c3cb80b5056a40fc21382690056024403181031e6e0d12013c061026e000e0a9808100fa012c044803500f200540038061000600f402b8623008200ac02e80590212009a02ec1b501d1016604d82512069015e04480571f5e3b840be8c1700b226e202bc089183a05f47ce8ecd085e314a01ec153010201f40258089000600d400a8007001600f460e80ff01ee015c5fa89d518a631841518bcc80af0184020931b017a40d4729403d8102002c0a9807d00960224001803502a20144003803d0082016a01ec64b0012032c7db8ee71e4a086410b8f651f1e0a6c15c8bac80070f6c0308015007a0864001805d04a5000e040801500c207b41ed8037028200f410c80a900ae000c22880bd031604bc86d871321420452054c3db00ba393c129818080bb0424a30403d810205041ed803700c2005405f80cd007a062c0a1805c807b) (q (ReplayFast.packedGroup 5 0x5400489eb00023182004c005000603cc0038c38800b000c08c92ab000e0054002800b13820fdc5bd92bd06560022005c0030232005441980050006046495581450003000c08c80010146130437d903d26324e840a78b6e800b000c08c8051104601440038a4a8007000c0288007002a292c61d89c1065e056c61c831b09860024988869102d22cd460e809b00090026003815b1872014452580010df61c1481e87e327424c9498c8b7b01822fa42fb833901be422c039400382b6000c004800b001d000e004828100a2280c1408af500060004140800f001a2bca007c01503c90036140827b09861f3403884330252196432a8ad7245e216c2da86ba8017014400380150502280c57a828115e600a4a59828104f601c42d9804707be2a82000c001000e0b0a004c76f000500162ea80d68007001c0058003012e0e14093860901b5000e002800d011601240048003000200640058383017640d2006c00b000a00347ae80d70c1a036a006c00d0012000400c800b004601dc12980ed0302052c5a3400d8012001400082c322fa040c955815102a60074072803e80130014001800b001a003c10c86e90011003e013804d021a03dc72e400d801a003c72c81231b99003e0968098801b398c72d811f1b9d0026002800300020b0c005821b043a45f408192ab02a2054c0b8801d001215d472d4009821a05ba002c0030016006c0028219001200c4017810d01fe3932004c00b0036005c0008019206a008c1294003801e00140a980510036000c2c085a50aa600ec8cd844b001205b2001c00f000a0544005801b002e023c00880010586003416a802b01fe04140a0800317e90036007801b00020032007c01100020b0c00780330026022c0248383010601b40378045003d004e7ae917d231a1604010400f8026003a00fc16301ea044407b81ff1f01003e007808a8023009400082c30022007c007c00f2319007e00082c3004a004404580138092015a008c05100020044045804902a2054c1c1803f02d606a4055808c802300048bd918d002600446fd857f0b0215f42fc8173003d009600082c3003600140a8803f001b15fc02285a48017002c0218001003200340af806b004a02c2006c001001a006c01a851301f6014400580430f2e34648968e2b0a461484955866f02a2054c01c82b502660022006c00b008600b4a81800d0016010c00080190162057a016c00b0086000400c802d0f8251848be808302a6059c0468421014100b60058001255600b40a9801c805b002c0a880070002002c016806b004900b601682c2804b4a2406487c6803b00f4103400b8016022c00e860b024d) (ReplayFast.packedGroup 0 0x51000e000c08c80f3000a000407c8a268003001400180f32556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30824 : (runProg 6 (evenMask 217) (s30824,get4 s30824 0) p30824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h94 h99 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4163,(R (R Z7779 u99 99) u108 108),(R u1 Z3 1)⟩,⟨(R u24 Z1000 24),Z5203,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1976 u104 104),(R (R Z5695 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,(R Z6833 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z187 76),Z4379,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5314,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5956,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7087 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4610 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1496 93),Z5425,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),(R Z6260 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3455,(R (R Z7346 u92 92) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u80 Z755 80),Z5093,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1760,Z5542,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z6592 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3737,(R (R Z7598 u99 99) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4210,(R (R Z7816 u64 64) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5229,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),Z5724,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4452,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1327,(R (R Z5337 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R (R Z7145 u104 104) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z524,Z4667,Z524,Z524⟩,⟨(R u29 Z1555 29),Z5445,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R Z7377 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5118,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨Z2670,(R Z6640 u108 108),Z2670,Z2670⟩,⟨Z3794,(R Z7695 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z61,Z4246,Z61,Z61⟩,⟨(R u24 Z1108 24),Z5257,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2180,(R (R Z5758 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2990,(R Z6952 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z300,Z4515,Z300,Z300⟩,⟨Z1380,(R (R Z5370 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2338 45),(R Z6076 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3304 120),Z7209,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z550,(R (R Z4728 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1594 93),Z5472,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z7516 u92 92),Z3616,Z3616⟩⟩,⟨⟨Z927,(R (R Z5145 u60 60) u124 124),Z927,Z927⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5606,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2763 120),(R Z6708 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3830,(R (R Z7731 u64 64) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4310,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5283,Z1187,Z1187⟩,⟨Z2211,(R (R Z5814 u60 60) u124 124),Z2211,Z2211⟩,⟨Z3037,(R Z7007 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4548,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1424,Z5401,Z1424,Z1424⟩,⟨(R u45 Z2386 45),Z6172,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3341,(R (R Z7265 u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5073,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,(R (R Z5507 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6542 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3668,(R Z7546 u108 108),Z3668,Z3668⟩⟩,⟨⟨Z981,Z5178,Z981,Z981⟩,⟨Z1937,Z5653,Z1937,Z1937⟩,⟨Z2787,Z6746,Z2787,Z2787⟩,⟨Z3878,(R Z7750 u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4178 u60 60) u124 124),(R Z7789 u99 99),(R u1 Z11 1)⟩,⟨Z1004,Z5208,Z1004,Z1004⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5706 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u120 Z2868 120),(R Z6841 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4395,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),Z5318,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),(R Z5988 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3179 u64 64),(R Z7118 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z496 76),Z4616,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1501 29),Z5430,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6284,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3462,(R Z7353 u99 99),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5100,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1786 u39 39),Z5552,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2626 u99 99),(R (R Z6600 u64 64) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3756,(R Z7606 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4218,(R Z7830 u108 108),(R u65 Z31 65)⟩,⟨Z1065,Z5234,Z1065,Z1065⟩,⟨(R u109 Z2128 109),Z5736,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6873 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z281,Z4462,Z281,Z281⟩,⟨Z1342,Z5347,Z1342,Z1342⟩,⟨(R u109 Z2325 109),Z6038,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,(R Z7156 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R Z535 u12 12),Z4687,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1566 29),Z5452,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z6408 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R (R Z7382 u64 64) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5127,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,Z5586,Z1829,Z1829⟩,⟨(R u49 Z2688 49),Z6656,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3800,(R (R Z7700 u92 92) u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4251,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨(R Z2185 u108 108),(R (R Z5780 u60 60) u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2994 u124 124),(R (R Z6985 u92 92) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z340,Z4520,Z340,Z340⟩,⟨Z1401,Z5376,Z1401,Z1401⟩,⟨(R u109 Z2358 109),Z6092,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3313 u124 124),Z7224,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z558,Z5057,Z558,Z558⟩,⟨(R u24 Z1611 24),Z5479,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2528 49),(R Z6520 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R Z7524 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z934,(R (R Z5154 u60 60) u124 124),Z934,Z934⟩,⟨(R (R Z1870 u104 104) u108 108),Z5616,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2770,(R Z6720 u92 92),Z2770,Z2770⟩,⟨Z3854,(R Z7737 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4327,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z5296,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5844 u60 60) u124 124),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3043,(R Z7013 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z406,Z4563,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5406,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z6196,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩,⟨⟨(R Z695 u16 16),Z5079,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,(R (R Z5518 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3708,Z7559,Z3708,Z3708⟩⟩,⟨⟨Z986,Z5186,Z986,Z986⟩,⟨Z1947,(R (R Z5660 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6795 u92 92),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,⟨Z3882,Z7756,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4183,(R (R Z7799 u104 104) u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z1008 24),Z5212,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5714 u60 60) u124 124),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6848 u99 99) u104 104),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4410 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5325,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),(R Z6000 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R Z7125 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z500 76),Z4651,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R Z6360 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R (R Z7362 u99 99) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5105,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1791 u39 39),Z5558,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2651 u56 56),(R Z6610 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3762,Z7619,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,Z7844,(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2152,Z5742,Z2152,Z2152⟩,⟨Z2963,(R Z6906 u92 92),Z2963,Z2963⟩⟩,⟨⟨Z291,Z4474,Z291,Z291⟩,⟨(R (R Z1356 u92 92) u94 94),Z5357,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2330 45),(R Z6058 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3260,Z7175,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z541 76),Z4703,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1580 93),Z5458,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6424 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3582,Z7395,Z3582,Z3582⟩⟩,⟨⟨Z906,(R (R Z5135 u60 60) u124 124),Z906,Z906⟩,⟨Z1833,(R (R Z5595 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2731,Z6668,Z2731,Z2731⟩,⟨Z3817,(R (R Z7709 u92 92) u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4280,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1146 u94 94),Z5268,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨(R Z2998 u124 124),(R Z6994 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4535,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1408 u92 92),Z5383,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2362 109),(R Z6126 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3323,(R Z7242 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5062,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5493,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z7536 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z960,Z5159,Z960,Z960⟩,⟨(R u109 Z1905 109),(R (R Z5635 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),Z6725,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3861,(R (R Z7741 u104 104) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4351,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z5302,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2241 u99 99),(R (R Z5854 u60 60) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3047 u124 124),(R Z7017 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4584,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),Z5411,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),Z6216,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3424,(R Z7313 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z715,(R (R Z5085 u60 60) u124 124),Z715,Z715⟩,⟨Z1750,Z5531,Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R (R Z6570 u99 99) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3724,(R Z7582 u92 92),Z3724,Z3724⟩⟩,⟨⟨Z991,Z5193,Z991,Z991⟩,⟨Z1957,Z5673,Z1957,Z1957⟩,⟨(R u120 Z2820 120),(R Z6807 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z4123,(R (R Z7770 u99 99) u104 104),Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R Z7803 u104 104),(R u65 Z23 65)⟩,⟨Z1031,(R (R Z5219 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u8 Z2048 8),Z5719,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6856 u104 104) u108 108),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z244,Z4416,Z244,Z244⟩,⟨Z1310,Z5330,Z1310,Z1310⟩,⟨(R u109 Z2317 109),Z6010,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3206 u94 94),(R (R Z7137 u99 99) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z504,(R (R Z4661 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z6370 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z7367 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5110,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨(R u120 Z2660 120),(R Z6624 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3767,Z7625,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5249,Z1095,Z1095⟩,⟨Z2159,(R (R Z5750 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2978,(R Z6925 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4502 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1368,Z5362,Z1368,Z1368⟩,⟨(R u45 Z2334 45),(R Z6068 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z7202,Z3293,Z3293⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4722 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1590 93),Z5463,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R Z6448 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z7495,Z3595,Z3595⟩⟩,⟨⟨Z922,Z5139,Z922,Z922⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨Z2751,Z6682,Z2751,Z2751⟩,⟨Z3822,(R (R Z7716 u92 92) u108 108),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z88,Z4296,Z88,Z88⟩,⟨(R u24 Z1154 24),Z5278,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2199,(R (R Z5804 u60 60) u124 124),Z2199,Z2199⟩,⟨Z3016,(R (R Z7001 u99 99) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4543 u60 60) u124 124),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1412,Z5388,Z1412,Z1412⟩,⟨Z2381,(R Z6142 u108 108),Z2381,Z2381⟩,⟨Z3330,(R Z7249 u104 104),Z3330,Z3330⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5068,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5500 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6536 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,(R Z7542 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z970,Z5164,Z970,Z970⟩,⟨(R u109 Z1917 109),Z5645,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,(R Z6737 u92 92),Z2778,Z2778⟩,⟨Z3874,(R Z7745 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4363,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5310 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2253,(R (R Z5867 u60 60) u124 124),Z2253,Z2253⟩,⟨Z3051,Z7051,Z3051,Z3051⟩⟩,⟨⟨Z469,Z4595,Z469,Z469⟩,⟨(R u93 Z1492 93),Z5419,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z6240,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3430,(R Z7325 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z746 u16 16),Z5089,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R (R Z6576 u99 99) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3730,(R Z7589 u104 104),Z3730,Z3730⟩⟩,⟨⟨(R u24 Z995 24),Z5198,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1972 u104 104),Z5679,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2827 103),Z6812,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z4147,(R (R Z7774 u99 99) u104 104),Z4147,Z4147⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,(R (R (R Z7781 u64 64) u99 99) u108 108),(R u1 Z5 1)⟩,⟨(R u24 Z1001 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2019 103),(R (R Z5699 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),(R (R Z6838 u64 64) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z190 u72 72),Z4380,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5315,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5976,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7096 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4611 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6268 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3456,(R Z7347 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z758 80),Z5095,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1761,Z5544,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z6594 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3738,(R Z7599 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4211,(R Z7820 u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5230,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2116 109),Z5732,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R Z6863 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4457 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1330,Z5338,Z1330,Z1330⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z7146 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z525,Z4671,Z525,Z525⟩,⟨(R u29 Z1556 29),Z5447,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3519,(R Z7378 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5120,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,Z5580,Z1826,Z1826⟩,⟨(R u120 Z2673 120),(R Z6644 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3795,(R (R (R Z7697 u92 92) u99 99) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),Z5259,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2182,Z5759,Z2182,Z2182⟩,⟨Z2991,(R Z6958 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u8 Z302 8),Z4517,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1382,Z5371,Z1382,Z1382⟩,⟨(R u45 Z2339 45),Z6080,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3305 120),(R Z7218 u99 99),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z554,Z4730,Z554,Z554⟩,⟨(R u93 Z1595 93),Z5474,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),(R Z6510 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R (R Z7521 u64 64) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z931,Z5146,Z931,Z931⟩,⟨(R (R Z1867 u99 99) u104 104),Z5607,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u120 Z2764 120),(R Z6712 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3843,(R (R Z7733 u99 99) u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,Z5284,Z1190,Z1190⟩,⟨Z2212,(R (R Z5815 u60 60) u124 124),Z2212,Z2212⟩,⟨Z3038,(R (R Z7009 u104 104) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u8 Z366 8),Z4550,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1434 u12 12),Z5402,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2394 45),Z6180,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,(R Z7269 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z671,Z5075,Z671,Z671⟩,⟨Z1725,Z5508,Z1725,Z1725⟩,⟨(R u113 Z2558 113),(R Z6543 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,(R Z7547 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z983,(R (R Z5180 u60 60) u124 124),Z983,Z983⟩,⟨Z1940,Z5654,Z1940,Z1940⟩,⟨Z2802,(R Z6747 u64 64),Z2802,Z2802⟩,⟨Z3879,(R Z7751 u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4179 u60 60) u124 124),(R Z7794 u99 99),(R u1 Z15 1)⟩,⟨Z1005,Z5209,Z1005,Z1005⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5707,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u120 Z2871 120),Z6842,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4402,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1286 93),Z5321,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z5992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),(R (R Z7120 u92 92) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z497 76),Z4618,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1502 29),Z5431,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),Z6286,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3465,(R Z7354 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z806 80),Z5101,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1787 u39 39),Z5553,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,(R (R Z6602 u104 104) u108 108),Z2628,Z2628⟩,⟨Z3758,(R Z7612 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4219,(R (R Z7831 u64 64) u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z5235,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨Z282,Z4463,Z282,Z282⟩,⟨Z1353,(R (R Z5349 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z6048,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3243,Z7161,Z3243,Z3243⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4699 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),Z5453,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,Z7385,Z3566,Z3566⟩⟩,⟨⟨Z894,Z5129,Z894,Z894⟩,⟨Z1830,Z5588,Z1830,Z1830⟩,⟨(R u49 Z2693 49),Z6660,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3811,(R (R Z7702 u92 92) u99 99),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5265 u60 60) u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z2186 u108 108),(R (R Z5786 u60 60) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2995 u124 124),(R Z6989 u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4527,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1404,(R (R Z5379 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2359 109),Z6102,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R (R Z7239 u92 92) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z564,Z5058,Z564,Z564⟩,⟨(R (R Z1629 u16 16) u64 64),Z5480,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6524 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R (R Z7531 u99 99) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z936,Z5155,Z936,Z936⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨(R u120 Z2771 120),(R Z6722 u99 99),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3855,(R Z7738 u99 99),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z5297,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z5850 u60 60) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,(R Z7014 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4579 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1471 29),Z5407,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6200 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3413,Z7285,Z3413,Z3413⟩⟩,⟨⟨Z696,Z5081,Z696,Z696⟩,⟨Z1735,Z5523,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3710,(R (R Z7579 u92 92) u99 99),Z3710,Z3710⟩⟩,⟨⟨Z988,(R (R Z5190 u60 60) u124 124),Z988,Z988⟩,⟨Z1948,Z5661,Z1948,Z1948⟩,⟨(R u120 Z2817 120),(R Z6798 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3883,Z7757,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4184,(R (R Z7800 u104 104) u108 108),(R u65 Z20 65)⟩,⟨Z1018,Z5213,Z1018,Z1018⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6849 u99 99) u108 108),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4411 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5326,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2314 109),(R Z6004 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,(R Z7126 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z501 76),Z4652,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1506 29),Z5436,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z6364,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3493,(R (R Z7363 u99 99) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5106,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1818,(R (R Z5569 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2652 u60 60),(R Z6612 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3763,Z7620,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4231,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5245,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R (R Z5744 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2964,(R Z6921 u92 92),Z2964,Z2964⟩⟩,⟨⟨Z292,Z4492,Z292,Z292⟩,⟨(R Z1358 u94 94),Z5358,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2331 45),Z6062,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,(R Z7177 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z542 76),Z4704,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1581 93),Z5459,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3585,(R Z7490 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z907,Z5136,Z907,Z907⟩,⟨Z1834,Z5597,Z1834,Z1834⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩,⟨Z3818,(R (R Z7712 u92 92) u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4288,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5272,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2192,(R (R Z5799 u60 60) u124 124),Z2192,Z2192⟩,⟨Z2999,Z6995,Z2999,Z2999⟩⟩,⟨⟨(R u103 Z345 103),Z4536,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1409 u92 92),Z5384,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,(R Z7245 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5064,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6533 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,(R (R Z7539 u104 104) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z967,Z5160,Z967,Z967⟩,⟨(R u109 Z1906 109),Z5636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),Z6728,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3866,(R Z7742 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4357 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R (R Z5304 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2243,(R (R Z5860 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z3048 u124 124),(R Z7020 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4587,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z6224,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3425,Z7314,Z3425,Z3425⟩⟩,⟨⟨(R Z722 u94 94),Z5086,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1751,Z5533,Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R (R Z6572 u99 99) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3725,(R Z7586 u92 92),Z3725,Z3725⟩⟩,⟨⟨Z992,Z5195,Z992,Z992⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6808,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,⟨Z4124,(R (R Z7771 u99 99) u104 104),Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4196,(R Z7805 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5220,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z6857 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z247,Z4420,Z247,Z247⟩,⟨Z1321,Z5331,Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z6012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3207 u94 94),(R (R Z7138 u99 99) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z505,(R (R Z4662 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1510 29),Z5442,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2500 49),(R Z6372 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3500,(R (R Z7370 u104 104) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5112 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R (R Z5574 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u120 Z2661 120),(R (R Z6628 u64 64) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3769,(R (R Z7688 u92 92) u99 99),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4242 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1096 24),Z5253,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2170,(R (R Z5751 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2979,Z6930,Z2979,Z2979⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4503 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1369,Z5364,Z1369,Z1369⟩,⟨(R u45 Z2335 45),(R Z6070 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3294,(R Z7206 u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4723 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1591 93),Z5464,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R Z6496 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R Z7500 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z923,Z5141,Z923,Z923⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨Z2754,Z6684,Z2754,Z2754⟩,⟨Z3823,(R Z7721 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4301 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),Z5279,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2205,(R (R Z5808 u60 60) u124 124),Z2205,Z2205⟩,⟨Z3018,(R (R Z7002 u99 99) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4544 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1414,Z5389,Z1414,Z1414⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3331,(R (R Z7258 u99 99) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5070 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6538 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,(R Z7543 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z971,(R (R Z5175 u60 60) u124 124),Z971,Z971⟩,⟨Z1924,(R (R Z5650 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2779,(R Z6739 u99 99),Z2779,Z2779⟩,⟨Z3875,(R (R Z7747 u64 64) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4364,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5311 u60 60) u124 124),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R Z2264 u12 12),Z5868,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7059 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z478,Z4596,Z478,Z478⟩,⟨(R u93 Z1493 93),Z5420,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6244,Z2435,Z2435⟩,⟨Z3451,Z7326,Z3451,Z3451⟩⟩,⟨⟨(R Z747 u16 16),Z5090,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1756,(R (R Z5539 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z6580 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3732,(R Z7590 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u24 Z996 24),Z5199,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1973 u104 104),(R (R Z5690 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,(R Z6817 u64 64),Z2828,Z2828⟩,⟨Z4148,(R (R (R Z7775 u64 64) u99 99) u104 104),Z4148,Z4148⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4172,(R Z7784 u99 99),(R u1 Z7 1)⟩,⟨(R u24 Z1002 24),Z5206,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2023 103),Z5701,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),(R Z6839 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z194,Z4388,Z194,Z194⟩,⟨Z1254,Z5316,Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z5980,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7105,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z491,(R (R Z4612 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1498 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6272,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3458,(R Z7350 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z759 80),Z5096,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1762,(R (R Z5548 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R Z6596 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3739,(R Z7603 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4212,(R Z7821 u108 108),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5232 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 Z2121 109),Z5733,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z6866 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4458 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1332,Z5339,Z1332,Z1332⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z531,(R (R Z4683 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1557 29),Z5448,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6396,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R Z7380 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5124 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R (R Z5584 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2678 u124 124),(R Z6648 u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3797,(R (R (R Z7698 u92 92) u99 99) u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R Z2183 u108 108),Z5760,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z6982 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u8 Z305 8),Z4518,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1383,Z5373,Z1383,Z1383⟩,⟨(R u109 Z2356 109),Z6082,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,(R Z7220 u108 108),Z3306,Z3306⟩⟩,⟨⟨Z555,Z4731,Z555,Z555⟩,⟨Z1604,Z5475,Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R Z6512 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z7522 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z932,Z5147,Z932,Z932⟩,⟨(R (R Z1868 u99 99) u108 108),Z5611,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2768,Z6713,Z2768,Z2768⟩,⟨Z3852,(R (R Z7734 u99 99) u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4316,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z5293,Z1191,Z1191⟩,⟨Z2231,Z5816,Z2231,Z2231⟩,⟨Z3041,(R Z7010 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4551,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5403,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2395 45),Z6184,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,(R Z7272 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z693 u16 16),Z5076,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1729,Z5511,Z1729,Z1729⟩,⟨Z2574,(R Z6544 u108 108),Z2574,Z2574⟩,⟨Z3674,(R Z7549 u108 108),Z3674,Z3674⟩⟩,⟨⟨Z984,Z5182,Z984,Z984⟩,⟨Z1943,Z5656,Z1943,Z1943⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6772 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3880,(R Z7752 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4180 u60 60) u124 124),(R (R Z7797 u104 104) u108 108),(R u1 Z16 1)⟩,⟨(R u24 Z1006 24),Z5210,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5708,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2877 120),Z6845,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4404,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1287 93),Z5322,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),(R Z5996 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),(R (R Z7121 u92 92) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z498 76),Z4619,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1503 29),Z5432,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2477 80),Z6288,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3467,(R Z7355 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u80 Z807 80),Z5102,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1788 u39 39),(R (R Z5556 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6604 u104 104) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3759,(R Z7613 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,Z4220,Z7835,Z35⟩,⟨(R u93 Z1076 93),Z5236,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z5738,Z2150,Z2150⟩,⟨Z2952,(R Z6893 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z283,Z4467,Z283,Z283⟩,⟨(R (R Z1354 u92 92) u94 94),Z5353,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2328 109),Z6050,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,Z7165,Z3258,Z3258⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4700 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1568 29),Z5455,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R Z6416 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7386,Z3575,Z3575⟩⟩,⟨⟨Z903,Z5131,Z903,Z903⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3813,(R (R Z7703 u92 92) u99 99),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5266,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2187,(R (R Z5787 u60 60) u124 124),Z2187,Z2187⟩,⟨(R Z2996 u124 124),(R Z6992 u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4531,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,Z5380,Z1406,Z1406⟩,⟨(R u109 Z2360 109),Z6106,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R (R Z7240 u92 92) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5060,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5491 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),(R Z6526 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3635,(R (R Z7532 u99 99) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z957,Z5156,Z957,Z957⟩,⟨(R Z1894 u39 39),(R (R Z5622 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2772 120),(R Z6723 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3856,(R Z7739 u99 99),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4343,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5851 u60 60) u124 124),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3045,(R (R Z7015 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4580 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R Z6208 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3417,Z7307,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z708 80),Z5082,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3716,(R (R Z7580 u92 92) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z989,(R (R Z5191 u60 60) u124 124),Z989,Z989⟩,⟨Z1950,Z5662,Z1950,Z1950⟩,⟨(R u120 Z2818 120),Z6800,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3885,Z7761,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4187,(R (R Z7801 u104 104) u108 108),(R u65 Z21 65)⟩,⟨Z1019,Z5215,Z1019,Z1019⟩,⟨(R u8 Z2043 8),Z5716,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6850 u99 99),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4414,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5328,Z1304,Z1304⟩,⟨(R u109 Z2315 109),Z6006,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3196,(R Z7129 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z502,Z4655,Z502,Z502⟩,⟨(R u29 Z1507 29),Z5437,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),(R Z6366 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,(R Z7364 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5108,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1819,Z5570,Z1819,Z1819⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6616 u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3764,Z7621,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4234,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),Z5246,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2157,Z5745,Z2157,Z2157⟩,⟨Z2965,(R Z6923 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z293,Z4496,Z293,Z293⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5360 u60 60) u124 124),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2332 45),Z6064,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,Z7185,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z543 76),Z4706,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1582 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,(R Z7492 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z920,Z5137,Z920,Z920⟩,⟨Z1835,Z5598,Z1835,Z1835⟩,⟨Z2742,Z6676,Z2742,Z2742⟩,⟨Z3820,(R (R Z7713 u92 92) u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R Z5274 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2197,Z5800,Z2197,Z2197⟩,⟨Z3011,Z6999,Z3011,Z3011⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4541 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1410 u92 92),Z5385,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2364 109),(R Z6134 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,(R Z7246 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5066,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5496 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6534 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,(R Z7540 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z968,(R (R Z5162 u60 60) u124 124),Z968,Z968⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5640 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2776 120),Z6729,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3868,(R Z7743 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4358 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),Z5305,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2244,(R (R Z5861 u60 60) u124 124),Z2244,Z2244⟩,⟨(R Z3049 u124 124),Z7029,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z455,Z4588,Z455,Z455⟩,⟨(R u93 Z1489 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6228,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3427,Z7317,Z3427,Z3427⟩⟩,⟨⟨Z724,Z5087,Z724,Z724⟩,⟨Z1753,Z5535,Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R (R Z6574 u99 99) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3726,(R (R Z7587 u64 64) u92 92),Z3726,Z3726⟩⟩,⟨⟨Z993,Z5196,Z993,Z993⟩,⟨Z1969,(R (R Z5677 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u120 Z2822 120),(R Z6810 u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z4132,(R (R Z7772 u99 99) u104 104),Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4200,(R (R Z7807 u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5221,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z2084 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z6860 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4426,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1322,Z5333,Z1322,Z1322⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3208 u94 94),(R Z7139 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z510,(R (R Z4663 u60 60) u124 124),Z510,Z510⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R u49 Z2502 49),(R Z6376 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3503,(R Z7375 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5113,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,Z5576,Z1823,Z1823⟩,⟨(R u120 Z2666 120),(R Z6632 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3773,(R (R Z7689 u92 92) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4243 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1099 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2171,Z5752,Z2171,Z2171⟩,⟨Z2982,(R Z6950 u99 99),Z2982,Z2982⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4504 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1370,Z5366,Z1370,Z1370⟩,⟨(R u45 Z2336 45),(R Z6072 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u120 Z3298 120),(R Z7207 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4724 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1592 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R (R Z6500 u92 92) u99 99),Z2522,Z2522⟩,⟨Z3614,(R (R Z7513 u92 92) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z924,Z5142,Z924,Z924⟩,⟨Z1860,Z5603,Z1860,Z1860⟩,⟨(R Z2757 u56 56),(R Z6688 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3824,(R (R Z7722 u64 64) u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4304 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),Z5280,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2209,Z5809,Z2209,Z2209⟩,⟨(R Z3021 u60 60),(R Z7003 u99 99),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4546,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1415,Z5397,Z1415,Z1415⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R Z7259 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5071,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6540 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3663,(R Z7544 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z979,Z5176,Z979,Z979⟩,⟨Z1931,(R (R Z5651 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2780,(R Z6740 u104 104),Z2780,Z2780⟩,⟨Z3876,(R Z7748 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4368,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5312,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5872 u60 60) u124 124),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7061 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z483 u12 12),Z4599,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),Z5422,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2440,(R Z6252 u92 92),Z2440,Z2440⟩,⟨Z3452,Z7327,Z3452,Z3452⟩⟩,⟨⟨(R Z748 u16 16),Z5091,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1758,Z5540,Z1758,Z1758⟩,⟨(R u113 Z2602 113),(R Z6584 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3733,Z7595,Z3733,Z3733⟩⟩,⟨⟨Z997,Z5201,Z997,Z997⟩,⟨(R Z1974 u104 104),Z5691,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z6831 u92 92) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z4151,(R (R Z7776 u99 99) u108 108),Z4151,Z4151⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4177 u60 60) u124 124),(R Z7785 u99 99),(R u1 Z9 1)⟩,⟨Z1003,Z5207,Z1003,Z1003⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5705 u60 60) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u120 Z2867 120),(R Z6840 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4393,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5317,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2299 45),(R Z5986 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,(R Z7106 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z495,Z4615,Z495,Z495⟩,⟨(R (R u93 Z1499 93) u94 94),Z5429,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6280,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,(R Z7351 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z776,(R (R Z5099 u60 60) u124 124),Z776,Z776⟩,⟨Z1763,Z5550,Z1763,Z1763⟩,⟨(R u113 Z2616 113),(R (R Z6599 u64 64) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3741,(R (R Z7605 u104 104) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4215,(R Z7825 u108 108),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z5233,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z267,(R (R Z4459 u60 60) u124 124),Z267,Z267⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨(R u109 Z2324 109),Z6034,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,(R Z7152 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4684 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z7381 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5125,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z5585 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,(R (R Z7699 u92 92) u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4250,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,Z5262,Z1128,Z1128⟩,⟨(R Z2184 u108 108),(R (R Z5776 u60 60) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2993 u124 124),(R (R Z6984 u92 92) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4519,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1386,Z5375,Z1386,Z1386⟩,⟨(R u109 Z2357 109),Z6084,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3310 120),Z7221,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z557,Z4732,Z557,Z557⟩,⟨Z1606,(R (R Z5478 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R Z6516 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R Z7523 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z933,Z5148,Z933,Z933⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z5614 u60 60) u124 124),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2769,Z6718,Z2769,Z2769⟩,⟨Z3853,(R Z7735 u99 99),Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,(R (R Z5295 u60 60) u124 124),Z1193,Z1193⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5840 u60 60) u124 124),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3042,(R Z7011 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4552,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5405 u60 60) u124 124),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2398 45),(R Z6192 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3357,(R Z7275 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z694 u16 16),Z5078,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1730,Z5512,Z1730,Z1730⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,⟨Z3675,(R Z7556 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z985,(R (R Z5184 u60 60) u124 124),Z985,Z985⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨(R u120 Z2815 120),Z6793,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3881,(R (R Z7753 u64 64) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R (R Z7798 u104 104) u108 108),(R u1 Z18 1)⟩,⟨(R u24 Z1007 24),Z5211,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5710,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6847 u64 64),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4409 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2312 45),(R Z5998 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z7123 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4620,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1504 29),Z5433,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6292 u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3488,Z7360,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5104,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6608 u104 104),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3761,(R Z7615 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,(R Z7841 u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5238,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,(R (R Z5740 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2953,(R Z6894 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z290,Z4471,Z290,Z290⟩,⟨(R (R Z1355 u92 92) u94 94),Z5356,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨Z3259,Z7174,Z3259,Z3259⟩⟩,⟨⟨(R u76 Z539 76),Z4702,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1569 29),Z5457,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R Z6420 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,Z7390,Z3581,Z3581⟩⟩,⟨⟨Z905,Z5133,Z905,Z905⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z6666,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3816,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5267,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2188 u108 108),Z5788,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,(R Z6993 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z343,Z4534,Z343,Z343⟩,⟨(R Z1407 u92 92),Z5381,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,(R (R Z7241 u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z593 76),Z5061,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5492,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2532 49),(R Z6528 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R Z7534 u99 99),Z3639,Z3639⟩⟩,⟨⟨Z959,Z5158,Z959,Z959⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5624,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2773 120),(R Z6724 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3857,(R (R Z7740 u64 64) u99 99),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4347,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z5301,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5852,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3046 u124 124),(R Z7016 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4583,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),Z5410,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6212,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3422,(R Z7312 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z710 80),Z5083,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1749,(R (R Z5529 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3718,(R (R Z7581 u92 92) u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u24 Z990 24),Z5192,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1956,(R (R Z5669 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6805 u64 64),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,⟨Z3886,(R (R (R Z7769 u99 99) u104 104) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u65 Z22 65)⟩,⟨Z1025,Z5216,Z1025,Z1025⟩,⟨(R u8 Z2045 8),Z5718,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z6855 u64 64) u99 99),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4415,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5329,Z1307,Z1307⟩,⟨(R u109 Z2316 109),Z6008,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,Z7135,Z3205,Z3205⟩⟩,⟨⟨Z503,Z4656,Z503,Z503⟩,⟨(R u29 Z1508 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),(R Z6368 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3496,(R Z7365 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5109,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1820,Z5571,Z1820,Z1820⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6620 u104 104),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3765,(R Z7622 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,Z5247,Z1091,Z1091⟩,⟨Z2158,Z5746,Z2158,Z2158⟩,⟨(R Z2970 u60 60),(R Z6924 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4501 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1360,Z5361,Z1360,Z1360⟩,⟨(R u45 Z2333 45),(R Z6066 u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3292 120),Z7186,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4708,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1583 93),Z5462,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,(R Z7493 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z921,Z5138,Z921,Z921⟩,⟨Z1836,Z5599,Z1836,Z1836⟩,⟨Z2743,Z6680,Z2743,Z2743⟩,⟨Z3821,(R (R Z7715 u92 92) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z87,Z4294,Z87,Z87⟩,⟨(R u24 Z1152 24),Z5276,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2198,Z5801,Z2198,Z2198⟩,⟨Z3015,(R Z7000 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4542 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1411 u92 92),(R (R Z5387 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2365 109),(R Z6136 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z7248 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5067,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5498,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6535 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,(R Z7541 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z969,Z5163,Z969,Z969⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5644 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R Z6730 u64 64),Z2777,Z2777⟩,⟨Z3873,(R Z7744 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4359 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5306,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2247,(R (R Z5866 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z3050 u124 124),(R Z7042 u92 92),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z459,Z4593,Z459,Z459⟩,⟨(R u93 Z1490 93),Z5417,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6232 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3428,(R Z7321 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R Z745 u16 16),Z5088,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1754,Z5536,Z1754,Z1754⟩,⟨(R u49 Z2589 49),(R (R Z6575 u99 99) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3729,(R Z7588 u99 99),Z3729,Z3729⟩⟩,⟨⟨(R u24 Z994 24),Z5197,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1971 u104 104),Z5678,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6811 u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,⟨Z4136,(R (R Z7773 u99 99) u104 104),Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4203,(R Z7810 u104 104),(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),Z5224,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2110 109),Z5723,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6861 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z260 8),Z4451,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1323,Z5335,Z1323,Z1323⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3209 u94 94),(R Z7143 u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z512,(R (R Z4664 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1554 29),Z5444,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R (R Z7376 u64 64) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5114,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R (R Z5578 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u120 Z2667 120),(R Z6636 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3793,(R (R Z7690 u92 92) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4244 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1107 24),Z5256,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2179,Z5755,Z2179,Z2179⟩,⟨Z2989,(R Z6951 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z299 u72 72),Z4511,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1376,Z5368,Z1376,Z1376⟩,⟨(R u45 Z2337 45),(R Z6074 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3299 120),(R Z7208 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4727 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1593 93),Z5471,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R (R Z6504 u92 92) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,(R (R Z7514 u92 92) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z926,Z5143,Z926,Z926⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z5605 u60 60) u124 124),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2762 120),Z6696,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3825,(R Z7725 u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4306,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R (R Z5282 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2210,Z5810,Z2210,Z2210⟩,⟨(R Z3023 u60 60),(R Z7004 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4547,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1418,(R (R Z5400 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2385 45),(R Z6168 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,(R Z7262 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5072,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,(R (R Z5506 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6541 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3665,(R (R Z7545 u64 64) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z980,Z5177,Z980,Z980⟩,⟨Z1936,Z5652,Z1936,Z1936⟩,⟨Z2785,(R Z6741 u108 108),Z2785,Z2785⟩,⟨Z3877,(R Z7749 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4378,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5313,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5954,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7066,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z486 76),Z4603,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1495 93),Z5424,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2456 u64 64),Z6256,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3454,(R (R Z7344 u92 92) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z750,Z5092,Z750,Z750⟩,⟨Z1759,Z5541,Z1759,Z1759⟩,⟨(R u113 Z2603 113),(R Z6588 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3735,(R (R Z7597 u99 99) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z998,Z5202,Z998,Z998⟩,⟨Z1975,Z5692,Z1975,Z1975⟩,⟨(R u103 Z2830 103),(R (R Z6832 u92 92) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z4156,(R (R Z7778 u99 99) u108 108),Z4156,Z4156⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30824 ok30824)
